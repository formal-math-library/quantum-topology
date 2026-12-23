import Canon.CobordismLow.DimensionTwo.Proofs.Sites.PatchExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse

/-!
# Coordinates by given functions and at the parameters nearby

Functions smooth along fibres which at one parameter are the coordinates themselves are, around a
compact set of that fibre, coordinates on the fibres nearby.

## Main results

* `CobordismGeneral.Generation.exists_timeCoordinates`: some coordinates are given functions.
* `CobordismGeneral.Generation.exists_coordinates_near`.
-/

open Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Sites (exists_injOn_nhds)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {N : ℕ} {P : Type} [MetricSpace P]

/-- Functions given in some coordinates, completed by those of a linear isomorphism with their
differentials there, are coordinates with this differential at zero. -/
theorem exists_timeCoordinates {M : ℕ} {D : Set (Fin M → ℝ)} (hD : IsOpen D) (h0D : 0 ∈ D)
    {t : (Fin M → ℝ) → Fin M → ℝ} (ht : ContDiffOn ℝ ∞ t D)
    (e : (Fin M → ℝ) ≃L[ℝ] Fin M → ℝ) {S : Fin M → Prop} (idx : ∀ i, S i → Fin M)
    (he : ∀ i (h : S i) u, fderiv ℝ t 0 u (idx i h) = e u i) :
    ∃ χ : (Fin M → ℝ) → Fin M → ℝ, ContDiffOn ℝ ∞ χ D ∧
      fderiv ℝ χ 0 = (e : (Fin M → ℝ) →L[ℝ] Fin M → ℝ) ∧
      ∀ ξ i (h : S i), χ ξ i = t ξ (idx i h) := by
  classical
  let χ : (Fin M → ℝ) → Fin M → ℝ := fun ξ i ↦ if h : S i then t ξ (idx i h) else e ξ i
  refine ⟨χ, contDiffOn_pi.2 fun i ↦ ?_, (hasFDerivAt_pi'.2 fun i ↦ ?_).fderiv,
    fun ξ i h ↦ dif_pos h⟩ <;> by_cases h : S i
  · simp only [χ, dif_pos h]
    exact (contDiff_apply ℝ ℝ _).comp_contDiffOn ht
  · simp only [χ, dif_neg h]
    exact ((contDiff_apply ℝ ℝ i).comp e.contDiff).contDiffOn
  · simp only [χ, dif_pos h]
    refine ((hasFDerivAt_pi'.1 ((ht.contDiffAt (hD.mem_nhds h0D)).differentiableAt
      (by simp)).hasFDerivAt) _).congr_fderiv (ContinuousLinearMap.ext fun u ↦ he i h u)
  · simp only [χ, dif_neg h]
    exact ((ContinuousLinearMap.proj i).comp
      (e : (Fin M → ℝ) →L[ℝ] Fin M → ℝ)).hasFDerivAt

/-- **Coordinates nearby.** Where functions are the coordinates at one parameter they have, near
a compact set of that fibre, an inverse smooth along fibres, which is the identity there. -/
theorem exists_coordinates_near {U : Set ((Fin N → ℝ) × P)} (hU : IsOpen U)
    {g : (Fin N → ℝ) × P → Fin N → ℝ} (hg : IsSmoothAlongFibres g U) {x : P}
    (hgx : ∀ e, (e, x) ∈ U → g (e, x) = e) {C : Set (Fin N → ℝ)} (hC : IsCompact C)
    (hCU : ∀ e ∈ C, (e, x) ∈ U) :
    ∃ (ξ : (Fin N → ℝ) × P → Fin N → ℝ) (T S : Set ((Fin N → ℝ) × P)),
      IsOpen T ∧ IsOpen S ∧ S ⊆ U ∧ (∀ e ∈ C, (e, x) ∈ T) ∧ IsSmoothAlongFibres ξ T ∧
      BijOn (fun q ↦ (ξ q, q.2)) T S ∧ (∀ q ∈ T, g (ξ q, q.2) = q.1) ∧
      ∀ e, (e, x) ∈ T → ξ (e, x) = e := by
  set U₁ := U ∩ fibreDeriv g ⁻¹' {A | Injective A}
  have hU₁ : IsOpen U₁ :=
    (hg.fibreDeriv hU).continuousOn.isOpen_inter_preimage hU ContinuousLinearMap.isOpen_injective
  have hC₁ : ∀ e ∈ C, (e, x) ∈ U₁ := fun e he ↦ by
    refine ⟨hCU e he, ?_⟩
    change Injective (fderiv ℝ (fun e ↦ g (e, x)) e)
    rw [Filter.EventuallyEq.fderiv_eq (f := id) (eventually_of_mem
      ((hU.preimage (Continuous.prodMk_left x)).mem_nhds (hCU e he)) fun e' he' ↦ hgx e' he'),
      fderiv_id]
    exact injective_id
  obtain ⟨O, hO, hCO, hOinj⟩ := Set.InjOn.exists_isOpen_superset
    (f := fun q ↦ (g q, q.2)) (s := C ×ˢ {x}) (fun p hp q hq hpq ↦ by
      obtain ⟨u, s⟩ := p
      obtain ⟨v, t⟩ := q
      obtain ⟨hu, hs⟩ := hp
      obtain ⟨hv, ht⟩ := hq
      obtain rfl : s = x := hs
      obtain rfl : t = s := ht
      have he : g (u, t) = g (v, t) := (Prod.ext_iff.1 hpq).1
      rw [hgx u (hCU u hu), hgx v (hCU v hv)] at he
      rw [he])
    (hC.prod isCompact_singleton)
    (fun q hq ↦ by
      obtain ⟨u, s⟩ := q
      obtain ⟨hu, rfl⟩ := hq
      exact (hg.continuousOn.continuousAt (hU.mem_nhds (hCU u hu))).prodMk continuousAt_snd)
    fun q hq ↦ by
      obtain ⟨u, s⟩ := q
      obtain ⟨hu, rfl⟩ := hq
      exact exists_injOn_nhds hU hg (hCU u hu) (hC₁ u hu).2
  have : Nonempty ((Fin N → ℝ) × P) := ⟨(0, x)⟩
  obtain ⟨G, hGs, hGf, hG⟩ :=
    (hg.mono (V := U₁ ∩ O) fun q hq ↦ hq.1.1).exists_openPartialHomeomorph_of_injOn
      (hU₁.inter hO) (fun q hq ↦ ⟨(LinearEquiv.ofBijective (fibreDeriv g q).toLinearMap
        ⟨hq.1.2, LinearMap.injective_iff_surjective.1 hq.1.2⟩).toContinuousLinearEquiv,
          ContinuousLinearMap.ext fun v ↦ rfl⟩) (hOinj.mono inter_subset_right)
  have hinv : ∀ q ∈ G.target, ((G.symm q).1, q.2) = G.symm q ∧
      g ((G.symm q).1, q.2) = q.1 := fun q hq ↦ by
    have h' := (hGf (G.symm q)).symm.trans (G.right_inv hq)
    have e : ((G.symm q).1, q.2) = G.symm q := Prod.ext rfl (congrArg Prod.snd h').symm
    rw [e]
    exact ⟨rfl, congrArg Prod.fst h'⟩
  refine ⟨fun q ↦ (G.symm q).1, G.target, G.source, G.open_target, G.open_source,
    fun q hq ↦ (hGs ▸ hq).1.1, fun e he ↦ ?_, hG, ?_, fun q hq ↦ (hinv q hq).2, fun e he ↦ ?_⟩
  · have := G.map_source (show (e, x) ∈ G.source from hGs ▸ ⟨hC₁ e he, hCO ⟨he, rfl⟩⟩)
    rwa [hGf, hgx e (hCU e he)] at this
  · exact (G.symm.bijOn).congr fun q hq ↦ ((hinv q hq).1).symm
  · obtain ⟨e₁, e₂⟩ := hinv _ he
    have hm : ((G.symm (e, x)).1, x) ∈ U := by
      rw [e₁]
      exact (hGs ▸ G.map_target he).1.1
    exact (hgx _ hm).symm.trans e₂

end CobordismGeneral.Generation
