/-
Tests for the maps of framed HOMFLYPT skeins induced by embeddings.
-/
import Canon.Homfly.FramedSkeinMap
import Canon.Lemmas.Homfly.FramedSkein.Cables.Meridian
import Canon.Lemmas.Homfly.FramedSkein.DegreeGrading
import Canon.Lemmas.Homfly.FramedSkein.HomologyGrading
import Canon.Lemmas.Homfly.FramedSkein.SlopeBracket
import Canon.Lemmas.Homfly.FramedSkein.UnknotEvaluation
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.Existence
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.PowerSumValue

/-!
# Tests for `Homfly.FramedSkein.map`

The identity induces the identity, composites induce composites, a diffeomorphism induces a
bijection, unions of images go to unions of images, and the degree of a link over a circle is kept.

An oriented embedding of surfaces induces a homomorphism of the stacking algebras, and so does the
annulus around an embedded curve of a surface.  On the torus `SL₂(ℤ)` permutes the maps along the
slopes.  They are injective, they take the power sum `P_k` to an element `P_(k x)` of homology class
`k x`, and curves that cross once satisfy `[P_x, P_y] = (s - s⁻¹) P_(x + y)`.

The map depends on the framing of the curve: along the curve `(1, k)` on the torus around the core
of the solid torus, the core goes to `v ^ k` times itself.  Along the unit circle of the plane `P_k`
goes to `(v^(-k) - v^k) / (s^k - s^(-k))` times the empty link of `ℝ³`.
-/

namespace Homfly.FramedSkein

open Set Function
open scoped Manifold ContDiff
open Skein

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {P : Type*} [TopologicalSpace P] [ChartedSpace H₁ P]
  [IsManifold I₁ ∞ P] [T2Space P]
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' N} {o₁ : Manifold.Orientation I₁ P}
  {R : Type*} [CommRing R] (a z δ : R)

/-- The identity induces the identity. -/
theorem map_id (ho : o'.Preserves o' id) :
    map a z δ contMDiff_id injective_id ho = LinearMap.id :=
  hom_ext fun _ b hb => map_mk (o := o') (o' := o') a z δ contMDiff_id injective_id ho b hb

/-- A composite induces the composite. -/
theorem map_comp {f : M → N} (hf : ContMDiff I I' ∞ f) (hfi : Injective f)
    (hfo : o.Preserves o' f) {g : N → P} (hg : ContMDiff I' I₁ ∞ g) (hgi : Injective g)
    (hgo : o'.Preserves o₁ g) (hgfo : o.Preserves o₁ (g ∘ f)) :
    map a z δ (hg.comp hf) (hgi.comp hfi) hgfo =
      (map a z δ hg hgi hgo).comp (map a z δ hf hfi hfo) :=
  hom_ext fun _ b hb => by
    rw [LinearMap.comp_apply, map_mk, map_mk, map_mk]
    rfl

/-- A diffeomorphism, that is, a map with an inverse of the same kind, induces a bijection. -/
theorem map_bijective [T2Space M] {f : M → N} {g : N → M} (hf : ContMDiff I I' ∞ f)
    (hfo : o.Preserves o' f) (hg : ContMDiff I' I ∞ g) (hgo : o'.Preserves o g)
    (hgf : LeftInverse g f) (hfg : RightInverse g f) :
    Bijective (map a z δ hf hgf.injective hfo) := by
  have h₁ : (map a z δ hg hfg.injective hgo).comp (map a z δ hf hgf.injective hfo) =
      LinearMap.id :=
    hom_ext fun n b hb => by
      rw [LinearMap.comp_apply, map_mk, map_mk]
      refine mk_congr o a z δ ?_
      exact OrientedLinkClass.mk_eq_of_reindex _ hb (Equiv.refl _) fun i =>
        funext fun p => hgf (b i p)
  have h₂ : (map a z δ hf hgf.injective hfo).comp (map a z δ hg hfg.injective hgo) =
      LinearMap.id :=
    hom_ext fun n b hb => by
      rw [LinearMap.comp_apply, map_mk, map_mk]
      refine mk_congr o' a z δ ?_
      exact OrientedLinkClass.mk_eq_of_reindex _ hb (Equiv.refl _) fun i =>
        funext fun p => hfg (b i p)
  exact ⟨LeftInverse.injective (LinearMap.congr_fun h₁),
    RightInverse.surjective (LinearMap.congr_fun h₂)⟩

/-- The map carries the union of the images under two embeddings to the union of the images under
the composites. -/
theorem map_pushUnion {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂]
    [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] {o₂ : Manifold.Orientation I₂ M₂}
    {j : M → N} (hj : ContMDiff I I' ∞ j) (hji : Injective j) (hjo : o.Preserves o' j)
    {j' : M₂ → N} (hj' : ContMDiff I₂ I' ∞ j') (hji' : Injective j')
    (hjo' : o₂.Preserves o' j') (hd : Disjoint (range j) (range j'))
    {g : N → P} (hg : ContMDiff I' I₁ ∞ g) (hgi : Injective g) (hgo : o'.Preserves o₁ g)
    (hgjo : o.Preserves o₁ (g ∘ j)) (hgjo' : o₂.Preserves o₁ (g ∘ j'))
    (hgd : Disjoint (range (g ∘ j)) (range (g ∘ j')))
    (x : FramedSkein o a z δ) (y : FramedSkein o₂ a z δ) :
    map a z δ hg hgi hgo (pushUnion a z δ hj hji hjo hj' hji' hjo' hd x y) =
      pushUnion a z δ (hg.comp hj) (hgi.comp hji) hgjo (hg.comp hj') (hgi.comp hji') hgjo' hgd
        x y := by
  have h : (pushUnion a z δ hj hji hjo hj' hji' hjo' hd).compr₂ (map a z δ hg hgi hgo) =
      pushUnion a z δ (hg.comp hj) (hgi.comp hji) hgjo (hg.comp hj') (hgi.comp hji') hgjo' hgd :=
    hom_ext fun n b hb => hom_ext fun n' b' hb' => by
      rw [LinearMap.compr₂_apply, pushUnion_mk, pushUnion_mk, map_mk]
      refine mk_congr o₁ a z δ (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => ?_)
      induction i using Fin.addCases with
      | left i => simp [Fin.append_left]
      | right i => simp [Fin.append_right]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- The map respects the degree over a circle: if the links of `x` have total degree `k` over the
circle after the embedding, the image of `x` has degree `k`. -/
theorem map_mem_degreePiece {f : M → N} (hf : ContMDiff I I' ∞ f) (hfi : Injective f)
    (hfo : o.Preserves o' f) (p : N → Circle) {k : ℤ} {x : FramedSkein o a z δ}
    (hx : x ∈ degreePiece o (p ∘ f) a z δ k) :
    map a z δ hf hfi hfo x ∈ degreePiece o' p a z δ k := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, b, hb, d, hd, hk, rfl⟩ := hx
    rw [map_mk]
    exact Submodule.subset_span ⟨n, fun i q => f (b i q), _, d, hd, hk, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

end General

section Surfaces

variable {R : Type*} [CommRing R] (a z δ : R)

/-- An oriented embedding of surfaces induces a homomorphism of the stacking algebras. -/
theorem map_stacking {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H₂ F] [IsManifold I₂ ∞ F] [T2Space F]
    {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [FiniteDimensional ℝ E₃] {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
    {F' : Type*} [TopologicalSpace F'] [ChartedSpace H₃ F'] [IsManifold I₃ ∞ F'] [T2Space F']
    (p : Manifold.Orientation I₂ F) (p' : Manifold.Orientation I₃ F') {g : F → F'}
    (hg : ContMDiff I₂ I₃ ∞ g) (hgi : Injective g)
    (hgo : (thickenedOrientation p).Preserves (thickenedOrientation p') (Prod.map g id))
    (x y : FramedSkeinAlgebra p a z δ) :
    map a z δ (hg.prodMap contMDiff_id) (hgi.prodMap injective_id) hgo (x * y) =
      map a z δ (hg.prodMap contMDiff_id) (hgi.prodMap injective_id) hgo x *
        map a z δ (hg.prodMap contMDiff_id) (hgi.prodMap injective_id) hgo y := by
  let φ := map (o := thickenedOrientation p) (o' := thickenedOrientation p') a z δ
    (hg.prodMap contMDiff_id) (hgi.prodMap injective_id) hgo
  have h : (LinearMap.llcomp R _ _ _ φ).comp (FramedSkeinAlgebra.mul p a z δ) =
      ((FramedSkeinAlgebra.mul p' a z δ).compl₂ φ).comp φ := by
    refine hom_ext fun n b hb => hom_ext fun n' b' hb' => ?_
    simp only [φ, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.compl₂_apply,
      FramedSkeinAlgebra.mul_mk, map_mk]
    refine mk_congr _ a z δ (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => ?_)
    funext q
    induction i using Fin.addCases <;> simp [Prod.map]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- The map along an embedded curve `K` of a surface `F`, framed by its neighbourhood `A` in `F`,
is a homomorphism of algebras from the skein of the annulus to the skein of `F`. -/
theorem exists_algHom_map_annulus {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H₂ F] [IsManifold I₂ ∞ F] [T2Space F]
    (p : Manifold.Orientation I₂ F) {A : Circle × ℝ → F}
    (hA : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) I₂ ∞ A) (hAi : Injective A)
    (hAo : annulusOrientation.Preserves p A) :
    ∃ φ : FramedSkeinAlgebra annulusOrientation a z δ →ₐ[R] FramedSkeinAlgebra p a z δ,
      ∀ x, φ x = map a z δ (hA.prodMap contMDiff_id) (hAi.prodMap injective_id)
        (preserves_prodMap_realLine hAo (hA.mdifferentiable (by simp))) x :=
  ⟨AlgHom.ofLinearMap (map a z δ (hA.prodMap contMDiff_id) (hAi.prodMap injective_id)
      (preserves_prodMap_realLine hAo (hA.mdifferentiable (by simp))))
    ((map_mk a z δ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _)).trans
      (mk_congr _ a z δ (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0)))
    (map_stacking a z δ annulusOrientation p hA hAi _), fun _ => rfl⟩

end Surfaces

section Torus

open TorusPlacement Matrix

variable {R : Type*} [CommRing R] (a z δ : R)

/-- A matrix carries the skein of the annulus along the slope of `γ'` to that along the slope of
`γ γ'`, so that `SL₂(ℤ)` permutes the decorated curves of the torus. -/
theorem map_thickMatrix_slope (γ γ' : SpecialLinearGroup (Fin 2) ℤ)
    (x : FramedSkein (thickenedOrientation annulusOrientation) a z δ) :
    map (o' := thickenedOrientation Surface.torusOrientation) (j := thickMatrix γ) a z δ
        (contMDiff_thickMatrix γ) (injective_thickMatrix γ) (preserves_thickMatrix γ)
        (map (o' := thickenedOrientation Surface.torusOrientation) (j := slopeEmbedding γ') a z δ
          (contMDiff_slopeEmbedding γ') (injective_slopeEmbedding γ')
          (preserves_slopeEmbedding γ') x) =
      map (o' := thickenedOrientation Surface.torusOrientation) (j := slopeEmbedding (γ * γ'))
        a z δ (contMDiff_slopeEmbedding (γ * γ')) (injective_slopeEmbedding (γ * γ'))
        (preserves_slopeEmbedding (γ * γ')) x :=
  TorusAlgebra.mappingClassMap_decorate γ γ' x

/-- The skein of the annulus lies in that of the torus along each slope. -/
theorem map_slope_injective (γ : SpecialLinearGroup (Fin 2) ℤ) :
    Injective (map (o := thickenedOrientation annulusOrientation)
      (o' := thickenedOrientation Surface.torusOrientation) (j := slopeEmbedding γ) a z δ
      (contMDiff_slopeEmbedding γ) (injective_slopeEmbedding γ) (preserves_slopeEmbedding γ)) := by
  refine fun x y h => TorusAlgebra.decorate_one_injective a z δ ?_
  have h1 := congrArg (TorusAlgebra.mappingClassMap a z δ γ⁻¹) h
  have e := TorusAlgebra.mappingClassMap_decorate (a := a) (z := z) (δ := δ) γ⁻¹ γ
  rw [inv_mul_cancel] at e
  exact ((e x).symm.trans h1).trans (e y)

/-- Along the slope of `γ` the links which wind `d` times in all around the annulus go to links of
homology class `d γ (1, 0)`. -/
theorem map_slope_mem_degreePiece (γ : SpecialLinearGroup (Fin 2) ℤ) {d : ℤ}
    {x : FramedSkein (thickenedOrientation annulusOrientation) a z δ}
    (hx : x ∈ degreePiece _ (fun q => q.1.1) a z δ d) :
    map (j := slopeEmbedding γ) a z δ (contMDiff_slopeEmbedding γ) (injective_slopeEmbedding γ)
        (preserves_slopeEmbedding γ) x ∈
      degreePiece (thickenedOrientation Surface.torusOrientation) (fun q => q.1.1) a z δ
          (d * γ 0 0) ⊓
        degreePiece _ (fun q => q.1.2) a z δ (d * γ 1 0) := by
  have key : ∀ (p : (Circle × Circle) × ℝ → Circle) (c e : ℤ),
      (∀ θ y h, p (slopeEmbedding γ ((Circle.exp θ, y), h)) =
        Circle.exp (c * θ + e * Real.arctan y)) →
      x ∈ degreePiece _ (p ∘ slopeEmbedding γ) a z δ (d * c) := by
    intro p c e hp
    refine Submodule.span_induction (fun x hx => ?_) (zero_mem _) (fun _ _ _ _ => add_mem)
      (fun r _ _ => Submodule.smul_mem _ r) hx
    obtain ⟨n, b, hb, k, hk, rfl, rfl⟩ := hx
    refine Submodule.subset_span ⟨n, b, hb, fun i => k i * c, fun i => ?_,
      (Finset.sum_mul ..).symm, rfl⟩
    obtain ⟨L, hL, hLp, hLk⟩ := hk i
    have hy : Continuous fun u : ℝ => (b i (u, 0)).1.2 := continuous_snd.comp
      (continuous_fst.comp ((hb.1 i).continuous.comp (Continuous.prodMk_left 0)))
    refine ⟨fun u => c * L u + e * Real.arctan (b i (u, 0)).1.2, by fun_prop, fun u => ?_,
      fun u => ?_⟩
    · rw [← hp _ _ (b i (u, 0)).2, hLp]
      rfl
    · simp only [hLk u, hb.2.1 i u 0]
      push_cast
      ring
  refine ⟨map_mem_degreePiece a z δ _ _ _ _ (key _ _ (γ 0 1) fun θ y h => ?_),
    map_mem_degreePiece a z δ _ _ _ _ (key _ _ (γ 1 1) fun θ y h => ?_)⟩ <;>
  simp [slopeEmbedding, thickMatrix, axisAnnulus, Circle.exp_add, Circle.exp_intCast_mul]

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The curve of class `x = γ (1, 0)` decorated by the power sum `P_k` has the homology class
`k x`. -/
theorem map_slope_powerSum_mem_gradedPiece (γ : SpecialLinearGroup (Fin 2) ℤ) (k : ℕ) :
    map (o' := thickenedOrientation Surface.torusOrientation) (j := slopeEmbedding γ) _ _ _
        (contMDiff_slopeEmbedding γ) (injective_slopeEmbedding γ) (preserves_slopeEmbedding γ)
        (FramedAnnulus.powerSum v s k) ∈
      TorusAlgebra.gradedPiece v s ((k : ℤ) * γ 0 0, (k : ℤ) * γ 1 0) := by
  rw [FramedAnnulus.powerSum, map_smul, map_sum]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
    TorusAlgebra.decorate_closure_mem_gradedPiece γ _)

/-- The embedded curves `P_x` and `P_y` which cross once in the positive sense satisfy
`[P_x, P_y] = (s - s⁻¹) P_(x + y)`. -/
theorem map_slope_commutator (P : SpecialLinearGroup (Fin 2) ℤ → TorusAlgebra v s)
    (hP : ∀ γ, P γ = map (j := slopeEmbedding γ) _ _ _ (contMDiff_slopeEmbedding γ)
      (injective_slopeEmbedding γ) (preserves_slopeEmbedding γ) (FramedAnnulus.powerSum v s 1))
    (γ γ' γ'' : SpecialLinearGroup (Fin 2) ℤ) (h : γ 0 0 * γ' 1 0 - γ 1 0 * γ' 0 0 = 1)
    (h₀ : γ'' 0 0 = γ 0 0 + γ' 0 0) (h₁ : γ'' 1 0 = γ 1 0 + γ' 1 0) :
    P γ * P γ' - P γ' * P γ = ((s : K) - ↑s⁻¹) • P γ'' := by
  let g : SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![γ 0 0, γ' 0 0 - γ 0 0; γ 1 0, γ' 1 0 - γ 1 0], by
      rw [Matrix.det_fin_two_of]; linear_combination h⟩
  let γ₂ : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  let γ₃ : SpecialLinearGroup (Fin 2) ℤ := ⟨!![2, 1; 1, 1], by simp [Matrix.det_fin_two]⟩
  have key : ∀ β ν : SpecialLinearGroup (Fin 2) ℤ,
      (∀ i, ν i 0 = γ i 0 * β 0 0 + (γ' i 0 - γ i 0) * β 1 0) →
      P ν = TorusAlgebra.mappingClassMap _ _ _ g (TorusAlgebra.decorate _ _ _ β
        (FramedAnnulus.powerSum v s 1)) := fun β ν e => by
    have hg : ∀ i, ν i 0 = (g * β) i 0 := fun i => by
      refine (e i).trans ?_
      show _ = (g.1 * β.1) i 0
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> rfl
    rw [hP, TorusAlgebra.mappingClassMap_decorate]
    exact LinearMap.congr_fun (TorusAlgebra.decorate_congr (hg 0) (hg 1)) _
  have hmul : ∀ x y : TorusAlgebra v s, TorusAlgebra.mappingClassMap _ _ _ g (x * y) =
      (TorusAlgebra.mappingClassMap _ _ _ g x * TorusAlgebra.mappingClassMap _ _ _ g y :
        TorusAlgebra v s) :=
    map_stacking _ _ _ Surface.torusOrientation Surface.torusOrientation
      (Torus.slDiffeo Surface.torusOrientation g).2.1.1.1 (Homeomorph.injective _)
      (preserves_thickMatrix g)
  rw [key 1 γ (fun i => by simp), key γ₂ γ' (fun i => by simp [γ₂]),
    key γ₃ γ'' (fun i => by fin_cases i <;> simp [γ₃, h₀, h₁] <;> ring), ← hmul, ← hmul,
    ← map_sub, ← map_smul,
    TorusLoop.commutator_unimodular 1 γ₂ γ₃ rfl rfl rfl rfl rfl rfl]

/-- The map depends on the framing of the embedded curve: along the curve `(1, k)` of the torus
around the core of the solid torus, framed by that torus, the core goes to `v ^ k` times itself. -/
theorem map_shell_slope (k : ℤ) :
    map (j := Lens.shell) _ _ _ Lens.contMDiff_shell Lens.injective_shell Lens.preserves_shell
        (map (o' := thickenedOrientation Surface.torusOrientation)
          (j := slopeEmbedding ⟨!![1, 0; k, 1], by simp [Matrix.det_fin_two]⟩) _ _ _
          (contMDiff_slopeEmbedding _) (injective_slopeEmbedding _) (preserves_slopeEmbedding _)
          (FramedAnnulus.powerSum v s 1)) =
      ((v ^ k : Kˣ) : K) • FramedAnnulus.powerSum v s 1 := by
  rw [Cables.powerSum_one]
  exact (Cables.shellMap_decorate_twist v⁻¹ _ _ k).trans (by rw [_root_.inv_zpow', neg_neg])

/-- Decorating the unit circle of the horizontal plane of `ℝ³` by the power sum `P_k` gives
`(v^(-k) - v^k) / (s^k - s^(-k))` times the empty link. -/
theorem map_unknotTube_powerSum (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) (hv : (v : K) ^ 2 ≠ 1)
    {k : ℕ} (hk : 0 < k) :
    map (o' := Manifold.Orientation.euclidean 3) _ _ _ contMDiff_unknotTube injective_unknotTube
        preserves_unknotTube (FramedAnnulus.powerSum v s k) =
      (((v : K)⁻¹ ^ k - (v : K) ^ k) / ((s : K) ^ k - (s : K)⁻¹ ^ k)) •
        mk (Manifold.Orientation.euclidean 3) _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _) := by
  have hs2 : (s : K) ^ 2 ≠ 1 := fun e => hs 2 two_ne_zero (Units.ext (by simpa using e))
  have hz : (s : K) - ↑s⁻¹ ≠ 0 := fun e => hs2 (by
    rw [pow_two]
    nth_rw 2 [sub_eq_zero.1 e]
    exact s.mul_inv)
  obtain ⟨ev, hev⟩ := FramedAnnulus.exists_isUnknotEvaluation (v := v) hs2
  have hval := SkeinStructure.UnknotEvaluation.apply_powerSum_of_skeinTrace hs hv
    ((SkeinStructure.UnknotEvaluation.existsUnique_isUnknotEvaluation hz hv).2 ev hev) hk
  obtain ⟨-, e, he, rfl⟩ := hev
  have hid : ∀ x, x = e x • mk (Manifold.Orientation.euclidean 3) _ _ _ Fin.elim0
      (IsBandFamily.of_fin_zero _) := fun x =>
    LinearMap.congr_fun (f := LinearMap.id) (g := e.smulRight _) (hom_ext fun n b hb => by
      obtain ⟨c, hc⟩ := exists_mk_eq_smul_empty v⁻¹.isUnit hb
      rw [LinearMap.id_apply, LinearMap.smulRight_apply, hc, map_smul, he, smul_eq_mul, mul_one]) x
  exact (hid _).trans (congrArg (· • _) hval)

end Torus

end Homfly.FramedSkein
