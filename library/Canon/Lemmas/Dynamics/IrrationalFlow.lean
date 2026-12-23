/-
Sets invariant under an irrational time of a periodic flow.
-/
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Sets invariant under an irrational time of a periodic flow

Let the circle act on a measure space by maps that keep the null sets, and let the time `θ` be
constant on orbits and irrational almost everywhere.  A set that `x ↦ φ (θ x) x` leaves invariant
up to a null set is left invariant up to a null set by every time: almost every orbit meets it in
a set invariant under an ergodic rotation.

A set invariant up to null sets under every time agrees up to a null set with an invariant one,
so it is also invariant under times that vary with the point.

## Main results

* `AddCircle.flow_preimage_ae_eq_of_irrational_time`
* `AddCircle.preimage_ae_eq_of_forall_preimage_ae_eq`
-/

open MeasureTheory Set Filter

namespace AddCircle

variable {p : ℝ} [Fact (0 < p)] {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- **An irrational time generates the flow up to null sets.** -/
theorem flow_preimage_ae_eq_of_irrational_time {φ : AddCircle p → X → X}
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x)) (hzero : ∀ x, φ 0 x = x)
    (hmeas : Measurable fun q : AddCircle p × X => φ q.1 q.2)
    (hqmp : ∀ s, Measure.QuasiMeasurePreserving (φ s) μ μ) {θ : X → AddCircle p}
    (hθm : Measurable θ) (hθinv : ∀ s x, θ (φ s x) = θ x)
    (hθ : ∀ᵐ x ∂μ, addOrderOf (θ x) = 0) {A : Set X} (hA : MeasurableSet A)
    (hAinv : (fun x => φ (θ x) x) ⁻¹' A =ᵐ[μ] A) (t : AddCircle p) :
    φ t ⁻¹' A =ᵐ[μ] A := by
  set S : Set (AddCircle p × X) := {q | φ q.1 q.2 ∈ A}
  have hS : MeasurableSet S := hmeas hA
  -- on almost every orbit the set is invariant under the rotation by the time
  have hrot : ∀ᵐ x ∂μ, (fun s => θ x + s) ⁻¹' {s | φ s x ∈ A} =ᵐ[volume] {s | φ s x ∈ A} := by
    have hpair : Measurable fun q : AddCircle p × X => (θ q.2 + q.1, q.2) :=
      ((hθm.comp measurable_snd).add measurable_fst).prodMk measurable_snd
    have hT : MeasurableSet {q : AddCircle p × X | φ (θ q.2 + q.1) q.2 ∈ A ↔ φ q.1 q.2 ∈ A} :=
      MeasurableSet.iff (hpair hS) hS
    have hnull : ∀ᵐ q ∂(volume : Measure (AddCircle p)).prod μ,
        φ (θ q.2 + q.1) q.2 ∈ A ↔ φ q.1 q.2 ∈ A := by
      refine (Measure.ae_prod_iff_ae_ae hT).2 (Eventually.of_forall fun s => ?_)
      filter_upwards [(hqmp s).ae (eventuallyEq_set.1 hAinv)] with x hx
      simpa only [mem_preimage, hθinv, ← hadd] using hx
    refine ((Measure.measurePreserving_swap (μ := μ) (ν := volume)).quasiMeasurePreserving.ae
      hnull |> Measure.ae_ae_of_ae_prod).mono fun x hx => eventuallyEq_set.2 hx
  -- hence under every rotation
  have hall : ∀ᵐ q ∂μ.prod (volume : Measure (AddCircle p)),
      φ (t + q.2) q.1 ∈ A ↔ φ q.2 q.1 ∈ A := by
    have hm : Measurable fun q : X × AddCircle p => (q.2, q.1) := measurable_swap
    have hT : MeasurableSet {q : X × AddCircle p | φ (t + q.2) q.1 ∈ A ↔ φ q.2 q.1 ∈ A} :=
      MeasurableSet.iff (((measurable_const.add measurable_snd).prodMk measurable_fst) hS) (hm hS)
    refine (Measure.ae_prod_iff_ae_ae hT).2 ?_
    filter_upwards [hrot, hθ] with x hx hirr
    have hSx : MeasurableSet {s | φ s x ∈ A} := (measurable_id.prodMk measurable_const) hS
    rcases (ergodic_add_left.2 hirr).quasiErgodic.ae_empty_or_univ₀ hSx.nullMeasurableSet hx
      with h | h <;>
    · have h' := (measurePreserving_add_left volume t).quasiMeasurePreserving.preimage_ae_eq h
      simp only [preimage_empty, preimage_univ] at h'
      exact eventuallyEq_set.1 (h'.trans h.symm)
  obtain ⟨s, hs⟩ := (Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := volume) (ν := μ)).quasiMeasurePreserving.ae hall)).exists
  refine eventuallyEq_set.2 ?_
  filter_upwards [(hqmp (-s)).ae hs] with x hx
  simpa only [Prod.fst_swap, Prod.snd_swap, mem_preimage, ← hadd, add_assoc, add_neg_cancel,
    add_zero, hzero] using hx

/-- **Times varying with the point.**  If every time of a flow leaves a set invariant up to a
null set, so does every map that keeps the null sets and moves each point along its orbit. -/
theorem preimage_ae_eq_of_forall_preimage_ae_eq {φ : AddCircle p → X → X}
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hmeas : Measurable fun q : AddCircle p × X => φ q.1 q.2) {A : Set X} (hA : MeasurableSet A)
    (hAinv : ∀ s, φ s ⁻¹' A =ᵐ[μ] A) {G : X → X} (hG : Measure.QuasiMeasurePreserving G μ μ)
    (horbit : ∀ x, ∃ s, G x = φ s x) : G ⁻¹' A =ᵐ[μ] A := by
  set B : Set X := {x | volume {s | φ s x ∈ A} ≠ 0}
  have hB : G ⁻¹' B = B := by
    ext x
    obtain ⟨t, ht⟩ := horbit x
    show volume {s | φ s (G x) ∈ A} ≠ 0 ↔ _
    rw [ht, show {s | φ s (φ t x) ∈ A} = (fun s => s + t) ⁻¹' {s | φ s x ∈ A} by ext s; simp [hadd],
      measure_preimage_add_right]
    rfl
  have hT : MeasurableSet {q : AddCircle p × X | φ q.1 q.2 ∈ A ↔ q.2 ∈ A} :=
    MeasurableSet.iff (hmeas hA) (measurable_snd hA)
  have hAB : A =ᵐ[μ] B := by
    refine eventuallyEq_set.2 ?_
    filter_upwards [Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ) (ν := volume)).quasiMeasurePreserving.ae
        ((Measure.ae_prod_iff_ae_ae hT).2
          (Eventually.of_forall fun s => eventuallyEq_set.1 (hAinv s))))] with x hx
    show x ∈ A ↔ volume {s | φ s x ∈ A} ≠ 0
    rw [measure_congr (eventuallyEq_set.2 hx : {s | φ s x ∈ A} =ᵐ[volume] {_s | x ∈ A})]
    by_cases hxA : x ∈ A <;> simp [hxA, (Fact.out : 0 < p)]
  exact ((hG.preimage_ae_eq hAB).trans (EventuallyEq.of_eq hB)).trans hAB.symm

end AddCircle
