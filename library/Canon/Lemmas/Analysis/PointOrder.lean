/-
Smooth increasing functions of the line and of the circle through points in the same order.
-/
import Canon.Lemmas.Analysis.PeriodicReparam
import Canon.Lemmas.Analysis.PointPush
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.Finite

/-!
# Points in the same order

Two finite families of numbers are in the same order when a smaller number of the first family goes
with a smaller one of the second and equal numbers go with equal ones.  A change of parameter of the
line, and one of the circle, carries the first family to the second.

## Main results

* `SmoothReparam.exists_forall_apply_eq`: the change of parameter of the line.
* `SmoothReparam.exists_periodic_forall_apply_eq`: the change of parameter of the circle.
-/

open Filter Set
open scoped ContDiff Topology

namespace SmoothReparam

variable {ι : Type*} [Finite ι] {a b : ℝ} {p q : ι → ℝ}

/-- **Two families in the same order on the line.**  Some smooth function with positive derivative,
which is the identity outside an interval, carries a finite family in the interval to any other in
the same order. -/
theorem exists_forall_apply_eq (hlt : ∀ i j, p i < p j → q i < q j)
    (heq : ∀ i j, p i = p j → q i = q j) (hp : ∀ i, p i ∈ Ioo a b) (hq : ∀ i, q i ∈ Ioo a b) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, 0 < deriv θ x) ∧ (∀ x, x ≤ a → θ x = x) ∧
      (∀ x, b ≤ x → θ x = x) ∧ ∀ i, θ (p i) = q i := by
  classical
  have := Fintype.ofFinite ι
  set s := Finset.univ.image p
  have hr : ∀ n, ∃ i, p i = s.orderEmbOfFin rfl n := fun n =>
    let ⟨i, _, hi⟩ := Finset.mem_image.1 (s.orderEmbOfFin_mem rfl n)
    ⟨i, hi⟩
  choose r hr using hr
  obtain ⟨θ, h1, h2, h3, h4, h5⟩ := exists_contDiff_deriv_pos_apply_eq (p := s.orderEmbOfFin rfl)
    (q := fun n => q (r n)) (s.orderEmbOfFin rfl).strictMono
    (fun m n h => hlt _ _ (by rw [hr, hr]; exact (s.orderEmbOfFin rfl).strictMono h))
    (fun n => hr n ▸ (hp _).1) (fun n => hr n ▸ (hp _).2) (fun n => (hq _).1) fun n => (hq _).2
  refine ⟨θ, h1, h2, h3, h4, fun i => ?_⟩
  obtain ⟨n, hn⟩ : p i ∈ range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    simp [s]
  rw [← hn, h5]
  exact heq _ _ ((hr n).trans hn)

/-- A finite family of numbers between `0` and `1` stays away from `0` and `1`. -/
theorem eventually_forall_mem_Ioo (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, p i ∈ Ioo δ (1 - δ) :=
  eventually_all.2 fun i => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hp i).1),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.2 (hp i).2))] with δ h1 h2
    exact ⟨h1, by linarith⟩

/-- **Two families in the same order on the circle.**  Some smooth function with positive
derivative, which commutes with the translation by `1` and fixes `0`, carries a finite family
between `0` and `1` to any other in the same order. -/
theorem exists_periodic_forall_apply_eq (hlt : ∀ i j, p i < p j → q i < q j)
    (heq : ∀ i j, p i = p j → q i = q j) (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, 0 < deriv ψ x) ∧ (∀ x, ψ (x + 1) = ψ x + 1) ∧ ψ 0 = 0 ∧
      ∀ i, ψ (p i) = q i := by
  obtain ⟨δ, ⟨h1, h2⟩, hδ, hδ1⟩ := (((eventually_forall_mem_Ioo hp).and
    (eventually_forall_mem_Ioo hq)).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨θ, a1, a2, a3, a4, a5⟩ := exists_forall_apply_eq hlt heq h1 h2
  obtain ⟨ψ, b1, b2, b3, b4⟩ := exists_periodic_of_eq_id (c := 0) a1 a2 hδ (by linarith) a3 a4
  rw [zero_add] at b4
  refine ⟨ψ, b1, b2, b3, ?_, fun i => ?_⟩
  · rw [b4 0 ⟨le_rfl, zero_le_one⟩, a3 0 hδ.le]
  · rw [b4 _ (Ioo_subset_Icc_self (hp i)), a5]

end SmoothReparam
