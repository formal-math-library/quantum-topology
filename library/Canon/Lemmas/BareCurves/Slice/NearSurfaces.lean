/-
Lemmas only: surfaces near a given one are in a slice of complex structures.
-/
import Canon.Lemmas.BareCurves.Regluing.Straight
import Canon.Lemmas.BareCurves.Slice.ExactFields
import Canon.Lemmas.BareCurves.Slice.Isomorphism
import Canon.Lemmas.BareCurves.Slice.SmallDiscs

/-!
# Near surfaces are in the slice

A family of complex structures of a compact surface, with finitely many parameters, contains all
near structures up to isomorphism if it does so to first order.  Surfaces that differ from the given
one only on a small set are near.

## Main result

* `BareCurves.Double.exists_near_isomorphism`
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology TopologicalSpace
open BorderedRiemannSurface (IsHolomorphic)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- In a compact space, each neighbourhood of the diagonal contains the triple products of a
symmetric one. -/
private theorem exists_triple {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {D : Set (S × S)} (hD : D ∈ 𝓝ˢ (diagonal S)) :
    ∃ D' ∈ 𝓝ˢ (diagonal S), (∀ x y, (x, y) ∈ D' → (y, x) ∈ D') ∧
      ∀ x y z z', (x, y) ∈ D' → (y, z) ∈ D' → (z, z') ∈ D' → (x, z') ∈ D := by
  let := uniformSpaceOfCompactR1 (γ := S)
  obtain ⟨t, ht, hs, hc⟩ := comp_comp_symm_mem_uniformity_sets (show D ∈ uniformity S from hD)
  exact ⟨t, ht, fun x y h => hs.symm _ _ h, fun x y z z' h h' h'' => hc ⟨z, ⟨y, h, h'⟩, h''⟩⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]

/-- Maps to a surface that carry the complex structure `j` to the one of the surface. -/
theorem Straightens.comp {R : Type} [TopologicalSpace R] [ChartedSpace (EuclideanHalfSpace 2) R]
    {j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {i : R → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {θ : R ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T}
    (hθ : Straightens i θ) (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ R)
    (he : ∀ p b, mfderiv (𝓡∂ 2) (𝓡∂ 2) e p (j p b) = i (e p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) e p b)) :
    Straightens j (e.trans θ) := by
  intro p b
  have h := mfderiv_comp p (θ.mdifferentiable (by simp) (e p)) (e.mdifferentiable (by simp) p)
  rw [Diffeomorph.coe_trans, h]
  exact (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) θ (e p)) (he p b)).trans (hθ (e p) _)

/-- Smooth structures are differentiable in the parameter. -/
private theorem differentiableAt_apply {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [IsManifold (𝓡∂ 2) ∞ T]
    {i : P → T → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {f : P} {p : T}
    {b : EuclideanSpace ℝ (Fin 2)}
    (hi : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
      (fun x : P × TangentBundle (𝓡∂ 2) T =>
        (⟨x.2.1, i x.1 x.2.1 x.2.2⟩ : TangentBundle (𝓡∂ 2) T)) (f, ⟨p, b⟩)) :
    DifferentiableAt ℝ (fun f => i f p b) f := by
  have h := (Bundle.contMDiffAt_totalSpace.1
    (hi.comp f (contMDiffAt_id.prodMk contMDiffAt_const))).2
  exact (h.contDiffAt.congr_of_eventuallyEq (.of_forall fun m =>
    (tangentCoordChange_self (mem_extChartAt_source p)).symm)).differentiableAt (by simp)

namespace Double

variable [BorderedRiemannSurface S] [BorderedRiemannSurface T] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {j : V → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  (hj : ContMDiff (𝓘(ℝ, V).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
    fun x : V × TangentBundle (𝓡∂ 2) S =>
      (⟨x.2.1, j x.1 x.2.1 x.2.2⟩ : TangentBundle (𝓡∂ 2) S))
  (hj' : ∀ m p b, j m p (j m p b) = -b)
  (hb : ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), ∀ m, j m p = turn) {Q : Set S} {m₀ : V}
  {θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T} (hθ : Straightens (j m₀) θ)
include hj hj' hθ

/-- The structures on another surface. -/
private theorem isSurfaceFamily_comp : IsSurfaceFamily fun m t => (surfaceDeriv θ (θ.symm t)).comp
    ((j (m₀ + m) (θ.symm t)).comp (surfaceDeriv θ.symm t)) := by
  refine ⟨fun t => ContinuousLinearMap.ext fun b => ?_, univ, univ_mem, fun m _ t b => ?_, ?_⟩
  · rw [add_zero]
    exact (hθ (θ.symm t) _).trans (congrArg turn (surfaceDeriv_apply_symm θ t b))
  · have h := surfaceDeriv_symm_apply θ (θ.symm t)
    simp only [θ.apply_symm_apply] at h
    simp only [ContinuousLinearMap.comp_apply, h, hj', map_neg, surfaceDeriv_apply_symm]
  · have h3 := (θ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp (hj.comp
      (((contMDiff_const (c := m₀)).add contMDiff_fst).prodMk
        ((θ.symm.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp contMDiff_snd)))
    refine (h3.congr fun x => ?_).contMDiffOn
    exact (congrArg (fun t : T => (⟨t, surfaceDeriv θ (θ.symm x.2.1) (j (m₀ + x.1) (θ.symm x.2.1)
      (surfaceDeriv θ.symm x.2.1 x.2.2))⟩ : TangentBundle (𝓡∂ 2) T))
        (θ.apply_symm_apply x.2.1)).symm

variable (hE : IsExactAt (fun _ => {e : ℂ | e.im = 0}) (fun q _ => upperStructure (j q.2))
  (fun q : V × V => j q.1) Q (m₀, m₀) upper)
include hb hE

/-- The linearised equation for vector fields, on all surfaces with the structure. -/
theorem existsUnique_field (β : T → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hβ : ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ (fun b : TangentBundle (𝓡∂ 2) T =>
      (⟨b.1, β b.1 b.2⟩ : TangentBundle (𝓡∂ 2) T)))
    (hβ' : ∀ q b, β q (turn b) = -turn (β q b)) :
      ∃! x : V × (T → EuclideanSpace ℝ (Fin 2)),
        ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
          (fun q => (⟨q, x.2 q⟩ : TangentBundle (𝓡∂ 2) T)) ∧
        (∀ q ∈ (𝓡∂ 2).boundary T, x.2 q 0 = 0) ∧ (∀ p ∈ Q, x.2 (θ p) = 0) ∧
        ∀ p b, let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
            mfderiv (𝓡∂ 2) (𝓡∂ 2) θ p
          fieldEquation x.2 (θ p) (d b) + turn (d (fderiv ℝ (fun m => j m p b) m₀ x.1)) =
            β (θ p) (d b) := by
  have h1 := isExactAt_iff (m₀ := 0) (q := (m₀, m₀)) (i := fun q : V × V => j q.1) (Q := Q) hj hj'
    hb (fun _ => rfl) (fun p b => (differentiableAt_apply (hj _)).comp _ differentiableAt_fst)
    (zero_add m₀) θ hθ θ hθ
  rw [show θ ⁻¹' (θ '' Q) = Q from preimage_image_eq Q θ.injective] at h1
  refine h1.1 ?_ β hβ hβ'
  simpa only [zero_add, θ.symm_apply_apply] using hE

/-- The linearised equation for the maps of another surface. -/
theorem isExactAt_symm {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {i : P → T → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hi : IsSurfaceFamily i) :
    IsExactAt (fun _ => {e : ℂ | e.im = 0}) (fun q _ => upperStructure (j (m₀ + q.2)))
      (fun q : P × V => i q.1) (θ '' Q) 0 (fun p => upper (θ.symm p)) := by
  obtain ⟨O, hO, -, h⟩ := hi.exists_nhds
  have h1 (p : T) (b : EuclideanSpace ℝ (Fin 2)) :
      DifferentiableAt ℝ (fun q : P × V => i q.1 p b) 0 :=
    DifferentiableAt.comp (g := fun f => i f p b) 0 (differentiableAt_apply (h.contMDiffAt
      (prod_mem_nhds hO univ_mem))) differentiableAt_fst
  have h2 : Straightens (i 0) (Diffeomorph.refl (𝓡∂ 2) T ∞) := fun p b => by
    have h3 (b : EuclideanSpace ℝ (Fin 2)) :
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (Diffeomorph.refl (𝓡∂ 2) T ∞) p b = b := by
      simp only [Diffeomorph.coe_refl, mfderiv_id]
      rfl
    rw [hi.apply_zero, h3, h3]
  exact (isExactAt_iff (q := (0 : P × V)) (i := fun q : P × V => i q.1) (Q := Q) hj hj' hb
    (fun _ => rfl) h1 (add_zero m₀) θ hθ (Diffeomorph.refl (𝓡∂ 2) T ∞) h2).2
      (existsUnique_field hj hj' hb hθ hE)

variable [CompactSpace S] [FiniteDimensional ℝ V] (hQ : Q.Finite) (hQ' : Q ⊆ (𝓡∂ 2).interior S)
  {O : Set V} (hO : O ∈ 𝓝 m₀) {D : Set (S × S)} (hD : D ∈ 𝓝ˢ (diagonal S))
include hQ hQ' hO hD

/-- The structures near one of the family are isomorphic to near ones by maps with given values
on `Q`. -/
private theorem exists_moved : ∃ O' ∈ 𝓝 m₀, ∃ D' ∈ 𝓝ˢ (diagonal S), ∀ m' ∈ O', ∀ t : S → S,
    (∀ q ∈ Q, (q, t q) ∈ D') → ∃ m ∈ O, ∃ g : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S,
      (∀ p b, mfderiv (𝓡∂ 2) (𝓡∂ 2) g p (j m p b) = j m' (g p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) g p b)) ∧
      (∀ q ∈ Q, g q = t q) ∧ ∀ p, (p, g p) ∈ D := by
  have hi := isSurfaceFamily_comp hj hj' hθ
  obtain ⟨O', hO', D', hD', h⟩ := exists_isomorphism hj hj' hb hQ hQ' θ hθ hi
    (isExactAt_symm hj hj' hb hθ hE hi) hO hD
  refine ⟨(m₀ + ·) '' O', ?_, D', hD', ?_⟩
  · simpa using (Homeomorph.addLeft m₀).isOpenMap.image_mem_nhds hO'
  rintro _ ⟨f, hf, rfl⟩ t ht
  obtain ⟨m, hm, e, he, heq, heD⟩ := h f hf (θ ∘ t) fun q hq => by
    rw [comp_apply, θ.symm_apply_apply]
    exact ht q hq
  refine ⟨m, hm, e.trans θ.symm, fun p b => ?_, fun q hq => ?_, heD⟩
  · have h1 := mfderiv_comp p (θ.symm.mdifferentiable (by simp) (e p))
      (e.mdifferentiable (by simp) p)
    have h2 := surfaceDeriv_symm_apply θ (θ.symm (e p))
    rw [θ.apply_symm_apply] at h2
    rw [Diffeomorph.coe_trans, h1]
    exact (congrArg (surfaceDeriv θ.symm (e p)) (he p b)).trans (h2 _)
  · rw [Diffeomorph.coe_trans, comp_apply, heq q hq, comp_apply, θ.symm_apply_apply]

/-- **Near surfaces are in the slice**: a surface `T'` that is `T` off a small neighbourhood of a
finite set `A` is isomorphic to a structure of the family, by a map with given values on `Q`. -/
theorem exists_near_isomorphism (A : Finset T) : ∃ W : Set T, IsOpen W ∧ ↑A ⊆ W ∧
    ∃ D' ∈ 𝓝ˢ (diagonal S), ∀ {T' : Type} [TopologicalSpace T']
      [ChartedSpace (EuclideanHalfSpace 2) T'] [BorderedRiemannSurface T']
      (ψ : T ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T') (s : S → T'),
        (∃ N : Opens T, Wᶜ ⊆ N ∧ IsHolomorphic fun p : N => ψ p) →
        (∀ q ∈ Q, (q, θ.symm (ψ.symm (s q))) ∈ D') →
          ∃ m ∈ O, ∃ e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T', Straightens (j m) e ∧ (∀ q ∈ Q, e q = s q) ∧
            ∀ p, (p, θ.symm (ψ.symm (e p))) ∈ D := by
  have : CompactSpace T := θ.toHomeomorph.compactSpace
  obtain ⟨D₁, hD₁, hs₁, ht₁⟩ := exists_triple hD
  obtain ⟨O', hO', D', hD', h1⟩ := exists_moved hj hj' hb hθ hE hQ hQ' hO hD₁
  obtain ⟨D₂, hD₂, hs₂, ht₂⟩ := exists_triple hD'
  have hN : {x : T × T | (θ.symm x.1, θ.symm x.2) ∈ D₁ ∩ D₂} ∈ 𝓝ˢ (diagonal T) :=
    Continuous.tendsto_nhdsSet (f := fun x : T × T => (θ.symm x.1, θ.symm x.2))
      ((θ.symm.continuous.comp continuous_fst).prodMk (θ.symm.continuous.comp continuous_snd))
      (fun x hx => congrArg θ.symm hx) (inter_mem hD₁ hD₂)
  obtain ⟨ρ, ⟨i, hi, hiψ⟩, hC, hh⟩ := ((exists_straightens A).and
    (nhdsWithin_le_nhds (eventually_mem_of_eqOn_discs A hN))).exists
  obtain ⟨O'', hO'', D'', hD'', h2⟩ := exists_isomorphism hj hj' hb hQ hQ' θ hθ hi
    (isExactAt_symm hj hj' hb hθ hE hi) hO' (inter_mem hD₁ hD₂)
  obtain ⟨r, hr, hr0⟩ := ((hiψ O'' hO'').and self_mem_nhdsWithin).exists
  refine ⟨⋃ p ∈ A, chartDisc p r, isOpen_biUnion fun p _ => isOpen_chartDisc p r, fun p hp =>
    mem_iUnion₂.2 ⟨p, hp, mem_chartDisc p hr0⟩, D₁ ∩ D₂, inter_mem hD₁ hD₂,
      fun {T'} _ _ _ ψ s ⟨N, hN, hψ⟩ hs => ?_⟩
  have : CompactSpace T' := ψ.toHomeomorph.compactSpace
  obtain ⟨f, hf, θ', hθ', hθf⟩ := hr ψ ⟨⟨N, hN, ψ.toHomeomorph.isOpenEmbedding.comp
    N.isOpenEmbedding', hψ⟩, fun C hC' hne => by
      obtain ⟨x, hx, hx'⟩ := hC (ψ ⁻¹' C) (hC'.preimage ψ.continuous) (hne.preimage ψ.surjective)
      exact ⟨x, hx', hx⟩, (eulerCharacteristic_eq_of_homeomorph ψ.toHomeomorph).le⟩
  obtain ⟨m', hm', e₁, he₁, -, he₁D⟩ := h2 f hf θ fun q _ => by
    rw [θ.symm_apply_apply]
    exact subset_of_mem_nhdsSet hD'' (mem_diagonal q)
  have h3 := hh (ψ.symm ∘ θ') (ψ.symm.continuous.comp θ'.continuous)
    (ψ.symm.injective.comp θ'.injective) fun x hx => by
      rw [comp_apply, hθ' hx, ψ.symm_apply_apply, id]
  obtain ⟨m, hm, g, hg, hgq, hgD⟩ := h1 m' hm' (fun q => e₁.symm (θ'.symm (s q))) fun q hq => by
    have h4 := (h3 (θ'.symm (s q))).2.2
    have h5 := (he₁D (e₁.symm (θ'.symm (s q)))).2
    rw [e₁.apply_symm_apply] at h5
    simp only [comp_apply, θ'.apply_symm_apply] at h4
    exact ht₂ _ _ _ _ (hs q hq).2 h4 (hs₂ _ _ h5)
  refine ⟨m, hm, g.trans (e₁.trans θ'), (hθf.comp e₁ he₁).comp g hg, fun q hq => ?_, fun p =>
    ht₁ _ _ _ _ (hgD p) (he₁D (g p)).1 (h3 (e₁ (g p))).1.1⟩
  rw [Diffeomorph.coe_trans, Diffeomorph.coe_trans, comp_apply, comp_apply, hgq q hq,
    e₁.apply_symm_apply, θ'.apply_symm_apply]

end Double

end BareCurves
