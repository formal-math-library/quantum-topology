/-
The index of an immersed holomorphic curve is the index of its normal operator.
-/
import Canon.Lemmas.EmbeddedContact.Index.ChernExists
import Canon.Lemmas.EmbeddedContact.Index.FrameChange
import Canon.Lemmas.EmbeddedContact.Index.NormalisedSection
import Canon.Lemmas.EmbeddedContact.Index.OrbitIndex
import Canon.Lemmas.FloerApplications.Taubes.Frames.IndexFormula
import Canon.Lemmas.FloerApplications.Taubes.Surface.FieldTurns

/-!
# The index of a curve and its normal operator

The index of a holomorphic curve is defined by a section of the contact planes along the curve. For
immersed curves it is the index of the normal operator.

## Main result

* `EmbeddedContact.HasCurveIndex.eq_sub`
-/

open EmbeddedContact Filter Manifold3 Set Topology FarFloer.Taubes
open SingularInstanton (Border)
open scoped ContDiff Manifold

noncomputable section

universe u

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}

/-- **The index of an immersed curve** is the index of its normal operator: the difference of the
numbers of evaluations and vectors of a framing. -/
theorem HasCurveIndex.eq_sub (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J)
    (hi : ∀ z ∈ v.interior, Function.Injective (curveDeriv v z)) {n : ℤ}
    (h : HasCurveIndex α J v n)
    {f : Border (SectionAlong fun _ : Unit => v) (FormAlong fun _ : Unit => v)}
    (hf : f.IsFraming (normalOperator α J (fun _ : Unit => v) 0)
      (normalSections α J fun _ : Unit => v) (normalTargets α J fun _ : Unit => v)
      (normalForms fun _ : Unit => v)) : n = f.n - f.m := by
  classical
  obtain ⟨ψ, σ, C, a, l, i, X, c, hψ, hψα, hC, hX, hc, rfl⟩ := h
  have := hv.1
  have := hv.2.1
  have := hv.2.2.2.1
  have hK : IsCompact (⋃ p ∈ v.punctures, C p) := v.punctures.isCompact_biUnion fun p hp =>
    isCompact_of_mem_reebOrbits hα (hC p hp).1.mem_reebOrbits
  have hCψ (p) (hp : p ∈ v.punctures) : IsFrameOn α ψ (C p) := (hC p hp).2.2.1
  obtain ⟨ψ', hψ', hψα', h0, h1, hT⟩ := exists_normalised_section hα hJ hψ hψα hK
    fun y hy => by
      simp only [mem_iUnion] at hy
      obtain ⟨p, hp, hy⟩ := hy
      exact (hCψ p hp y hy).2
  have hCψ' (p) (hp : p ∈ v.punctures) : IsFrameOn α ψ' (C p) := fun y hy =>
    ⟨hψα' y, fun h => (hCψ p hp y hy).2 ((h0 y).1 h)⟩
  have hT' (p) (hp : p ∈ v.punctures) : HasTurns α J ψ ψ' (C p) 0 :=
    hT _ (hC p hp).1.mem_reebOrbits (hCψ p hp)
  -- the index in the new frame
  have hi' (p) (hp : p ∈ v.punctures) : HasOrbitIndex α J ψ' (C p) (a p) (i p) := by
    obtain ⟨n, h2⟩ := exists_hasOrbitIndex hα hn hJ hψ' (hC p hp).1.mem_reebOrbits (hCψ' p hp)
      (hC p hp).2.1
    have h3 := (hC p hp).2.eq_sub hα hJ h2 (hT' p hp)
    rw [mul_zero, sub_zero] at h3
    exact h3 ▸ h2
  have hc' : HasRelativeChernNumber α ψ' v c := by
    obtain ⟨c', h2⟩ := exists_hasRelativeChernNumber hα hψ' hψα' (u := v)
      ⟨hv.2.2.2.1, hv.1, hv.2.1, hv.2.2.2.2.1, fun p hp =>
        ⟨σ p, C p, a p, (hC p hp).1, hCψ' p hp, fun y _ => hψ'.continuous.continuousAt⟩⟩
    have h3 := hc.eq_add hα hJ h2 ⟨σ, C, a, fun p hp => (hC p hp).1, rfl, rfl⟩ (d := 0)
      fun D hD => ?_
    · simpa [h3] using h2
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ v.punctures, C p = D := by
        by_contra! h
        simp +contextual [h] at hD
      exact hT' p hp
  have h5 (p) (hp : p ∈ v.punctures) : ∀ᶠ z in 𝓝[≠] p, ψ' (v.map z).2 ≠ 0 := by
    have h5 : {y | ψ' y ≠ 0} ∈ 𝓝ˢ (C p) := mem_nhdsSet_iff_forall.2 fun y hy =>
      eventually_ne_zero hψ'.continuous.continuousAt (hCψ' p hp y hy).2
    exact ((hC p hp).1.tendsToEnd hα).near h5 |>.mono fun z hz => hz 0 (by simp)
  obtain ⟨n, hN⟩ := exists_hasLineDegree hα hJ hv (isLineField_normalPart hα hJ hv hi) hψ'
    fun p hp => by
      filter_upwards [eventually_normalPart_ne_zero hα hJ hn hv hp, h5 p hp] with z hz h0
      exact hz _ ((contactCovector_apply _ _).trans (hψα' _)) h0
  have hP := punctures_nonempty hα hJ hv
  obtain ⟨k, e, he, hk⟩ :=
    hN.exists_isLineFrame hα hJ hv hP (isLineField_normalPart hα hJ hv hi) σ
  obtain ⟨k', e', he', hk'⟩ := (hasLineDegree_contactPart hα hJ hc').exists_isLineFrame hα hJ hv hP
    (isLineField_contactPart hα hJ) σ
  obtain ⟨X', hX'⟩ := exists_isSurfaceField hα hn hJ hv hi
    (fun p hp => ⟨(hC p hp).1, hCψ' p hp⟩) hψ' hψα' he he'
  have h2 := hX.sum_eq hX'
  have h3 := index_normalOperator hα hn hJ hv hi hψ' hψα' (fun p hp => ⟨(hC p hp).1, fun y hy =>
    h1 y (mem_biUnion (t := C) hp hy)⟩) hc' hN hi' hf
  rw [h3, hk]
  simp only [mul_add, Finset.sum_add_distrib, h2, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  linarith

end EmbeddedContact
