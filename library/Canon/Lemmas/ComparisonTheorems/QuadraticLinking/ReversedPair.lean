/-
Complex spin structures of a 4-manifold with the reversed orientation.
-/
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.FloerTheory.CorrectionTermInvariance.OrientationFlip.Reversed

/-!
# A complex spin structure of the reversed 4-manifold

Let `f` be a Morse function of a compact oriented 4-manifold that is constant on the boundary, and
`ν` a field along which it increases.  Off the critical points the reflection `C` in the kernel of
`df` along `ν` turns an almost complex structure `J` into the structure `C J C` of the reversed
orientation.  As `C` is an isomorphism of the two complex tangent bundles they have one first Chern
class, and as it is the identity on the tangent vectors of the boundary they have one restriction to
the boundary.

## Main results

* `ComparisonTheorems.QuadraticLinking.isChernClass_of_isomorphism`: isomorphic complex tangent bundles
  have one first Chern class.
* `ComparisonTheorems.QuadraticLinking.exists_conjugated_pair`: the structure `C J C`.
* `ComparisonTheorems.QuadraticLinking.exists_reversed_pair`: the structure of the reversed 4-manifold.
-/

open scoped Manifold ContDiff Bundle
open Set Module AlgebraicTopology FloerAnalysis AlmostComplexPair

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

/-- A class pulled back along the two sides of a commutative square. -/
private theorem map_map_eq {X Y Y' Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] [TopologicalSpace Z] {A : Set X} {B : Set Y} {B' : Set Y'} {D : Set Z}
    {f : C(X, Y)} {g : C(Y, Z)} {f' : C(X, Y')} {g' : C(Y', Z)} (hf : MapsTo f A B)
    (hg : MapsTo g B D) (hf' : MapsTo f' A B') (hg' : MapsTo g' B' D) (h : g.comp f = g'.comp f')
    (c : relativeCohomology ℤ Z ℤ D 2) :
    relativeCohomology.map ℤ ℤ 2 f hf (relativeCohomology.map ℤ ℤ 2 g hg c) =
      relativeCohomology.map ℤ ℤ 2 f' hf' (relativeCohomology.map ℤ ℤ 2 g' hg' c) := by
  have h1 : MapsTo (g.comp f) A D := hg.comp hf
  have h2 : MapsTo (g'.comp f') A D := hg'.comp hf'
  rw [relativeCohomology.map_map ℤ ℤ 2 g f hg hf c h1,
    relativeCohomology.map_map ℤ ℤ 2 g' f' hg' hf' c h2,
    relativeCohomology.map_congr ℤ ℤ 2 h1 h2 h]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX oX' : Manifold.Orientation (𝓡∂ 4) X}

/-- **Isomorphic complex tangent bundles have one first Chern class.**  The isomorphisms `C` are
involutions here, and they are given off the punctures of the second structure. -/
theorem isChernClass_of_isomorphism {S : AlmostComplexPair oX} {S' : AlmostComplexPair oX'}
    (hP : S.punctures ⊆ S'.punctures)
    {C : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hC : ∀ {Z : Type} [TopologicalSpace Z] {b : Z → X} {σ : ∀ z, TangentSpace (𝓡∂ 4) (b z)},
      (∀ z, b z ∉ S'.punctures) →
        Continuous (fun z => (⟨b z, σ z⟩ : TangentBundle (𝓡∂ 4) X)) →
          Continuous fun z => (⟨b z, C (b z) (σ z)⟩ : TangentBundle (𝓡∂ 4) X))
    (hinv : ∀ x ∉ S'.punctures, ∀ v, C x (C x v) = v)
    (hJ : ∀ x ∉ S'.punctures, ∀ v, C x (S'.J x v) = S.J x (C x v))
    {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} (h : S.IsChernClass c) : S'.IsChernClass c := by
  obtain ⟨τ, hτ, hc⟩ := h
  have hd := (FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin 4))
    (TangentSpace (𝓡∂ 4) : X → Type) (EuclideanSpace ℝ (Fin 4))
    (TangentSpace (𝓡∂ 4) : X → Type))
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : C(S'.Pairs, S.Pairs), ∀ p,
      (Φ p).1 = ⟨p.1.proj, C _ p.1.2.1, C _ p.1.2.2⟩ :=
    ⟨⟨fun p => ⟨⟨p.1.proj, C _ p.1.2.1, C _ p.1.2.2⟩, fun h => p.2 (hP h)⟩,
      Continuous.subtype_mk (hd.continuous_iff.2 (by
        have h1 := hd.continuous.comp
          (continuous_subtype_val (p := (· ∈ {p | p.proj ∉ S'.punctures})))
        exact (hC (fun p : S'.Pairs => p.2) (continuous_fst.comp h1)).prodMk
          (hC (fun p : S'.Pairs => p.2) (continuous_snd.comp h1)))) _⟩, fun _ => rfl⟩
  have hm : MapsTo Φ S'.independentPairs S.independentPairs := fun p hp => by
    have h : LinearIndependent ℝ
      ![p.1.2.1, S'.J p.1.proj p.1.2.1, p.1.2.2, S'.J p.1.proj p.1.2.2] := hp
    have h1 := h.map' (C p.1.proj).toLinearMap (LinearMap.ker_eq_bot.2
      (Function.LeftInverse.injective (g := C p.1.proj) fun v => hinv _ p.2 v))
    have e : ⇑(C p.1.proj).toLinearMap ∘
        ![p.1.2.1, S'.J p.1.proj p.1.2.1, p.1.2.2, S'.J p.1.proj p.1.2.2] =
        ![C p.1.proj p.1.2.1, S.J p.1.proj (C p.1.proj p.1.2.1), C p.1.proj p.1.2.2,
          S.J p.1.proj (C p.1.proj p.1.2.2)] := by
      rw [← hJ _ p.2, ← hJ _ p.2]
      funext i
      fin_cases i <;> rfl
    rw [e] at h1
    show LinearIndependent ℝ ![(Φ p).1.2.1, S.J (Φ p).1.proj (Φ p).1.2.1, (Φ p).1.2.2,
      S.J (Φ p).1.proj (Φ p).1.2.2]
    rw [hΦ p]
    exact h1
  refine ⟨relativeCohomology.map ℤ ℤ 2 Φ hm τ, fun x hx φ hφ => ?_, ?_⟩
  · have hx' : x ∉ S.punctures := fun h => hx (hP h)
    let e : TangentSpace (𝓡∂ 4) x ≃L[ℝ] TangentSpace (𝓡∂ 4) x :=
      ContinuousLinearEquiv.equivOfInverse (C x) (C x) (hinv x hx) (hinv x hx)
    have hψ : ∀ v, e.trans φ (S.J x v) = Complex.I • e.trans φ v := fun v => by
      have h1 : C x (S.J x v) = S'.J x (C x v) := by
        rw [← hinv x hx (S'.J x (C x v)), hJ x hx, hinv x hx]
      show φ (C x (S.J x v)) = Complex.I • φ (C x v)
      rw [h1, hφ]
    let g : C(TangentSpace (𝓡∂ 4) x × TangentSpace (𝓡∂ 4) x,
        TangentSpace (𝓡∂ 4) x × TangentSpace (𝓡∂ 4) x) := ⟨fun p => (C x p.1, C x p.2), by fun_prop⟩
    have hcomm : Φ.comp (S'.pairsAt x hx) = (S.pairsAt x hx').comp g :=
      ContinuousMap.ext fun p => Subtype.ext (hΦ _)
    have hg : MapsTo g (S'.pairsAt x hx ⁻¹' S'.independentPairs)
        (S.pairsAt x hx' ⁻¹' S.independentPairs) := fun p hp => by
      have h1 : Φ (S'.pairsAt x hx p) ∈ S.independentPairs := hm hp
      rwa [show Φ (S'.pairsAt x hx p) = S.pairsAt x hx' (g p) from DFunLike.congr_fun hcomm p] at h1
    rw [map_map_eq (mapsTo_preimage _ _) hm hg (mapsTo_preimage _ _) hcomm, hτ x hx' _ hψ]
    have hd : (determinant x (e.trans φ)).comp g = determinant x φ :=
      ContinuousMap.ext fun p => funext fun _ => by
        show (φ (C x (C x p.1))).1 * (φ (C x (C x p.2))).2 -
          (φ (C x (C x p.1))).2 * (φ (C x (C x p.2))).1 = _
        rw [hinv x hx, hinv x hx]
        rfl
    have h1 : MapsTo ((determinant x (e.trans φ)).comp g)
        (S'.pairsAt x hx ⁻¹' S'.independentPairs) {0}ᶜ := hd ▸ S'.mapsTo_determinant x hx φ hφ
    exact (relativeCohomology.map_map ℤ ℤ 2 _ g _ hg _ h1).trans
      (LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ 2 h1 _ hd) _)
  · let i : C(↥(S'.punctures : Set X)ᶜ, ↥(S.punctures : Set X)ᶜ) :=
      ⟨fun x => ⟨x.1, fun h => x.2 (hP h)⟩, by fun_prop⟩
    refine ((relativeCohomology.map_map ℤ ℤ 2 _ i (mapsTo_empty _ _) (mapsTo_empty _ _) c
      (mapsTo_empty _ _)).symm.trans (congrArg _ hc)).trans (map_map_eq _ _ _ hm
        (ContinuousMap.ext fun x => Subtype.ext ?_) τ)
    refine Eq.trans ?_ (hΦ (S'.zeroPair x)).symm
    exact congrArg (Bundle.TotalSpace.mk x.1) (Prod.ext (map_zero _).symm (map_zero _).symm)

/-- Conjugation by an involution of negative determinant changes the orientation of a complex
structure. -/
theorem orientation_of_conj {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {J C : V →ₗ[ℝ] V} (hC : ∀ v, C (C v) = v) (hdet : LinearMap.det C < 0)
    {o : Orientation ℝ V (Fin (finrank ℝ V))} {e : Fin 4 ≃ Fin (finrank ℝ V)}
    (ho : ∀ b : Basis (Fin 4) ℝ V, b 1 = J (b 0) → b 3 = J (b 2) → (b.reindex e).orientation = o)
    {b : Basis (Fin 4) ℝ V} (h1 : b 1 = C (J (C (b 0)))) (h3 : b 3 = C (J (C (b 2)))) :
    (b.reindex e).orientation = -o := by
  let L : V ≃ₗ[ℝ] V := LinearEquiv.ofInvolutive C hC
  have hL : ∀ v, L v = C v := fun _ => rfl
  have h := ho (b.map L) (by simp [hL, h1, hC]) (by simp [hL, h3, hC])
  rw [show (b.map L).reindex e = (b.reindex e).map L from Basis.eq_of_apply_eq fun i => by simp,
    Basis.orientation_comp_linearEquiv_eq_neg_iff_det_neg _ L |>.2 hdet] at h
  exact (neg_neg (b.reindex e).orientation).symm.trans (congrArg Neg.neg h)

/-- **A pair of the reversed orientation.**  Off a finite set of interior points let `C` be a
continuous family of involutions of negative determinant.  Then `C J C` is a pair of the reversed
orientation with the first Chern class of `J`. -/
theorem exists_conjugated_pair (S : AlmostComplexPair oX) {P : Finset X} (hP : S.punctures ⊆ P)
    (hint : ∀ p ∈ P, (𝓡∂ 4).IsInteriorPoint p)
    {C : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hC : ∀ {Z : Type} [TopologicalSpace Z] {b : Z → X} {σ : ∀ z, TangentSpace (𝓡∂ 4) (b z)},
      (∀ z, b z ∉ P) → Continuous (fun z => (⟨b z, σ z⟩ : TangentBundle (𝓡∂ 4) X)) →
        Continuous fun z => (⟨b z, C (b z) (σ z)⟩ : TangentBundle (𝓡∂ 4) X))
    (hinv : ∀ x ∉ P, ∀ v, C x (C x v) = v)
    (hdet : ∀ x ∉ P, LinearMap.det (C x).toLinearMap < 0) :
    ∃ S' : AlmostComplexPair (-oX), S'.punctures = P ∧
      (∀ x ∉ P, ∀ v, S'.J x v = C x (S.J x (C x v))) ∧
        ∀ c, S.IsChernClass c → S'.IsChernClass c := by
  classical
  let J' : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x := fun x =>
    if x ∈ P then 0 else (C x).comp ((S.J x).comp (C x))
  have hJ' : ∀ x ∉ P, ∀ v, J' x v = C x (S.J x (C x v)) := fun x hx v => by
    simp only [J', if_neg hx, ContinuousLinearMap.comp_apply]
  have hS : ∀ {x}, x ∉ P → x ∉ S.punctures := fun hx h => hx (hP h)
  let S' : AlmostComplexPair (-oX) :=
    { punctures := P
      isInterior := hint
      J := J'
      eq_zero := fun x hx => if_pos hx
      isAlmostComplex := by
        refine ⟨?_, fun t _ x hx => ⟨fun v => ?_, fun b h1 h3 => ?_⟩⟩
        · rw [continuousOn_iff_continuous_domRestrict]
          have h1 := hC (fun z => z.2.2) ((continuous_snd (X := ℝ)
            (Y := TangentBundle (𝓡∂ 4) X)).comp (continuous_subtype_val
              (p := (· ∈ Icc (0 : ℝ) 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' (P : Set X)ᶜ)))))
          exact (hC (fun z => z.2.2) (continuous_iff_continuousAt.2 fun _ =>
            S.continuousAt_J (fun z => hS z.2.2) h1.continuousAt)).congr fun z =>
              Bundle.TotalSpace.ext rfl (heq_of_eq (hJ' _ z.2.2 _).symm)
        · change J' x (J' x v) = -v
          rw [hJ' x hx, hJ' x hx, hinv x hx, S.J_J (hS hx), map_neg, hinv x hx]
        · have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) x) :=
            inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
          exact orientation_of_conj (C := (C x).toLinearMap) (J := (S.J x).toLinearMap) (hinv x hx)
            (hdet x hx) (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) x (hS hx)).2
            (h1.trans (hJ' x hx _)) (h3.trans (hJ' x hx _)) }
  refine ⟨S', rfl, hJ', fun c hc => isChernClass_of_isomorphism hP hC hinv (fun x hx v => ?_) hc⟩
  exact (congrArg (C x) (hJ' x hx v)).trans (hinv x hx _)

/-- The reflection in the kernel of the functional `α` along the vector `n`. -/
def reflectAlong {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] (α : V →L[ℝ] ℝ) (n : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - ((2 / α n) • α).smulRight n

section Reflection

variable {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] {α : V →L[ℝ] ℝ} {n : V} (hn : α n ≠ 0)

/-- The reflection of a vector. -/
theorem reflectAlong_apply (v : V) : reflectAlong α n v = v - (2 / α n * α v) • n := rfl

include hn

/-- The reflection is an involution. -/
theorem reflectAlong_reflectAlong (v : V) : reflectAlong α n (reflectAlong α n v) = v := by
  simp only [reflectAlong_apply, map_sub, map_smul]
  match_scalars
  · ring
  · field_simp
    ring

/-- The reflection has a negative determinant. -/
theorem det_reflectAlong_neg [FiniteDimensional ℝ V] :
    LinearMap.det (reflectAlong α n).toLinearMap < 0 := by
  have h : (reflectAlong α n).toLinearMap =
      LinearMap.transvection (-((2 / α n) • α).toLinearMap) n :=
    LinearMap.ext fun v => by
      simp [reflectAlong_apply, LinearMap.transvection.apply, sub_eq_add_neg]
  rw [h, LinearMap.transvection.det]
  simp [hn]

end Reflection

open FloerTheory.CorrectionTermInvariance in
/-- **The reversed 4-manifold** has a complex spin structure with the same restriction to the
boundary and the same first Chern class. -/
theorem exists_reversed_pair [T2Space X] [CompactSpace X] {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o oM : Manifold.Orientation (𝓡 3) M} {j : M → X} (hj : o.IsBoundary j oX)
    (S : AlmostComplexPair oX) {t : Manifold.VectorFieldClass (𝓡 3) M}
    (ht : RestrictsTo oM j S.spinC t) :
    ∃ S' : AlmostComplexPair (-oX), RestrictsTo oM j S'.spinC t ∧
      ∀ c, S.IsChernClass c → S'.IsChernClass c := by
  classical
  obtain ⟨γ, hγ, hγi, hγ0, hrev⟩ := hj.exists_collar_reverses ht.1.1
  obtain ⟨f, hf, -⟩ := BordismPresentation.exists_isMorseFunctionOn
    (Manifold.bordismOfCollar hγ hγi hγ0 hj.2.2.1 hrev)
  obtain ⟨ε, hε, hfout⟩ := hf.outCollar
  obtain ⟨ν, hν, hpos⟩ := exists_continuous_field (I := 𝓡∂ 4) (M := X) hf.contMDiff
  let P := S.punctures ∪ hf.finite_criticalPoints.toFinset
  have hne : ∀ x ∉ P, differential (I := 𝓡∂ 4) f x (ν x) ≠ 0 := fun x hx =>
    (hpos x fun h => hx (Finset.mem_union_right _ (hf.finite_criticalPoints.mem_toFinset.2
      ⟨hf.contMDiff.mdifferentiableAt (by simp), h⟩))).ne'
  have hint : ∀ x ∈ P, (𝓡∂ 4).IsInteriorPoint x := fun x hx =>
    (Finset.mem_union.1 hx).elim (S.isInterior x) fun h =>
      hf.isInteriorPoint (hf.finite_criticalPoints.mem_toFinset.1 h)
  obtain ⟨S', hP', hJ', hc⟩ := exists_conjugated_pair S Finset.subset_union_left hint
    (C := fun x => reflectAlong (differential f x) (ν x)) (fun {Z} _ {b σ} hb hσ => by
      have hb' : Continuous b := (FiberBundle.continuous_proj _ _).comp hσ
      have h1 : Continuous fun z => -(2 / differential (I := 𝓡∂ 4) f (b z) (ν (b z)) *
          differential (I := 𝓡∂ 4) f (b z) (σ z)) :=
        ((continuous_const.div (continuous_differential hf.contMDiff (hν.comp hb'))
          fun z => hne _ (hb z)).mul (continuous_differential hf.contMDiff hσ)).neg
      simpa only [reflectAlong_apply, one_smul, neg_smul, ← sub_eq_add_neg] using
        Manifold.continuous_tangent_smul_add_smul (a := fun _ => (1 : ℝ)) hσ (hν.comp hb')
          continuous_const h1)
    (fun x hx => reflectAlong_reflectAlong (hne x hx)) fun x hx =>
      haveI : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) x) :=
        inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
      det_reflectAlong_neg (hne x hx)
  refine ⟨S', ?_, hc⟩
  obtain ⟨u, hu, hn, rfl⟩ := exists_isPositiveNormal_of_restrictsTo S ht
  refine ⟨ht.1, S', rfl, u, hu, fun y => ?_, rfl⟩
  have hy : j y ∉ P := fun hy => by
    have h1 := ht.1.2.2.2 y
    rw [← ModelWithCorners.compl_interior] at h1
    exact h1 (hint _ hy)
  have hC : ∀ v, reflectAlong (differential f (j y)) (ν (j y)) (mfderiv (𝓡 3) (𝓡∂ 4) j y v) =
      mfderiv (𝓡 3) (𝓡∂ 4) j y v := fun v => by
    have h := differential_mfderiv_eq_zero (W := X) hf.contMDiff ht.1.1 (c := 1) (fun x => by
      rw [← hγ0 x]
      exact (hfout (Manifold.halfLineMk 0, x) (by simpa [Manifold.halfLineMk] using hε)).trans
        (by simp [Manifold.halfLineMk]))
      y v
    rw [reflectAlong_apply, h, mul_zero, zero_smul, sub_zero]
  have key : ∀ v w, S'.J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y v) = mfderiv (𝓡 3) (𝓡∂ 4) j y w →
      S.J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y v) = mfderiv (𝓡 3) (𝓡∂ 4) j y w := fun v w h => by
    rw [hJ' _ hy, hC] at h
    rw [← hC w, ← h, reflectAlong_reflectAlong (hne _ hy)]
  exact ⟨fun w h => (hn y).1 w (key _ _ h), fun b h0 h12 => (hn y).2 b h0 (key _ _ h12)⟩

end ComparisonTheorems.QuadraticLinking

end
