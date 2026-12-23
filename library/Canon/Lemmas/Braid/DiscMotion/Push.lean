import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# Pushing points of the disc inside small discs

For a centre `a`, a radius `ε > 0` and a target `b` at distance less than `ε` from `a`, the
*push* `x ↦ x + max 0 (1 - |x - a| / ε) (b - a)` is a homeomorphism of the plane that moves `a`
to `b`, maps the open disc of radius `ε` about `a` to itself and fixes every other point.  When
that disc lies in the closed unit disc, the push restricts to a homeomorphism of the closed unit
disc that fixes the unit circle pointwise.

Pushes in disjoint discs are composed to move finitely many points at once
(`Braid.exists_multiPush`): this is the local form of the statement that a motion of finitely
many points of the disc extends to an isotopy of the disc.

## Main results

* `Braid.push_injective`, `Braid.push_surjective`: a push is a bijection of the plane.
* `Braid.exists_pushFamily`: a continuous family of pushes, as homeomorphisms of the disc.
* `Homeomorph.exists_comp_family`: the composite of finitely many continuous families of
  homeomorphisms.
* `Braid.exists_multiPush`: the family of homeomorphisms of the disc that moves the points
  `c t k` to the points `d t k`.
-/

open Metric

namespace Braid

/-- The push with centre `a`, radius `ε` and target `b`: the map
`x ↦ x + max 0 (1 - |x - a| / ε) (b - a)` of the plane. -/
noncomputable def push (a : ℂ) (ε : ℝ) (b x : ℂ) : ℂ :=
  x + ((max 0 (1 - ‖x - a‖ / ε) : ℝ) : ℂ) * (b - a)

/-- A push moves its centre to its target. -/
theorem push_centre (a : ℂ) (ε : ℝ) (b : ℂ) : push a ε b a = b := by
  simp [push]

/-- A push fixes the points at distance at least `ε` from its centre. -/
theorem push_of_le {a : ℂ} {ε : ℝ} (hε : 0 < ε) (b : ℂ) {x : ℂ} (h : ε ≤ ‖x - a‖) :
    push a ε b x = x := by
  have h1 : 1 - ‖x - a‖ / ε ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hε]
    linarith
  simp [push, max_eq_left h1]

/-- The push whose target is its centre is the identity. -/
theorem push_self (a : ℂ) (ε : ℝ) (x : ℂ) : push a ε a x = x := by
  simp [push]

/-- The weight of a push is a Lipschitz function of the point, with constant `1 / ε`. -/
theorem abs_pushWeight_sub_le (a : ℂ) {ε : ℝ} (hε : 0 < ε) (x y : ℂ) :
    |max 0 (1 - ‖x - a‖ / ε) - max 0 (1 - ‖y - a‖ / ε)| ≤ ‖x - y‖ / ε := by
  have h1 := abs_max_sub_max_le_max 0 (1 - ‖x - a‖ / ε) 0 (1 - ‖y - a‖ / ε)
  have h2 : |1 - ‖x - a‖ / ε - (1 - ‖y - a‖ / ε)| ≤ ‖x - y‖ / ε := by
    have h3 : 1 - ‖x - a‖ / ε - (1 - ‖y - a‖ / ε) = (‖y - a‖ - ‖x - a‖) / ε := by ring
    rw [h3, abs_div, abs_of_pos hε]
    apply div_le_div_of_nonneg_right _ hε.le
    have h4 := abs_norm_sub_norm_le (y - a) (x - a)
    rw [sub_sub_sub_cancel_right] at h4
    rwa [norm_sub_rev x y]
  have h5 : (0 : ℝ) ≤ ‖x - y‖ / ε := by positivity
  rw [sub_self, abs_zero] at h1
  exact h1.trans (max_le h5 h2)

/-- A push whose target is at distance less than `ε` from its centre maps the open disc of
radius `ε` about its centre to itself. -/
theorem norm_push_sub_lt {a : ℂ} {ε : ℝ} (hε : 0 < ε) {b : ℂ} (hb : ‖b - a‖ < ε) {x : ℂ}
    (hx : ‖x - a‖ < ε) : ‖push a ε b x - a‖ < ε := by
  have h1 : 0 < 1 - ‖x - a‖ / ε := by
    rw [sub_pos, div_lt_one hε]
    exact hx
  have h2 : push a ε b x - a = (x - a) + ((1 - ‖x - a‖ / ε : ℝ) : ℂ) * (b - a) := by
    rw [push, max_eq_right h1.le]
    ring
  have h3 : ‖((1 - ‖x - a‖ / ε : ℝ) : ℂ) * (b - a)‖ < (1 - ‖x - a‖ / ε) * ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
    exact mul_lt_mul_of_pos_left hb h1
  have h4 : (1 - ‖x - a‖ / ε) * ε = ε - ‖x - a‖ := by
    field_simp
  rw [h2]
  have h5 := norm_add_le (x - a) (((1 - ‖x - a‖ / ε : ℝ) : ℂ) * (b - a))
  linarith

/-- A push whose target is at distance less than `ε` from its centre is injective. -/
theorem push_injective {a : ℂ} {ε : ℝ} (hε : 0 < ε) {b : ℂ} (hb : ‖b - a‖ < ε) :
    Function.Injective (push a ε b) := by
  intro x y hxy
  by_contra hne
  have h0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h1 : x - y = ((max 0 (1 - ‖y - a‖ / ε) - max 0 (1 - ‖x - a‖ / ε) : ℝ) : ℂ) * (b - a) := by
    unfold push at hxy
    push_cast
    linear_combination hxy
  have h2 : ‖x - y‖ ≤ ‖x - y‖ / ε * ‖b - a‖ := by
    calc ‖x - y‖ = |max 0 (1 - ‖y - a‖ / ε) - max 0 (1 - ‖x - a‖ / ε)| * ‖b - a‖ := by
          rw [congrArg norm h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖x - y‖ / ε * ‖b - a‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          rw [abs_sub_comm]
          exact abs_pushWeight_sub_le a hε x y
  have h3 : ‖x - y‖ / ε * ‖b - a‖ < ‖x - y‖ / ε * ε :=
    mul_lt_mul_of_pos_left hb (div_pos h0 hε)
  have h4 : ‖x - y‖ / ε * ε = ‖x - y‖ := by field_simp
  linarith

/-- A push whose target is at distance less than `ε` from its centre is surjective. -/
theorem push_surjective {a : ℂ} {ε : ℝ} (hε : 0 < ε) {b : ℂ} (hb : ‖b - a‖ < ε) :
    Function.Surjective (push a ε b) := by
  intro y
  have hK0 : 0 ≤ ‖b - a‖ / ε := by positivity
  have hK1 : ‖b - a‖ / ε < 1 := by rwa [div_lt_one hε]
  have hT : ContractingWith (⟨‖b - a‖ / ε, hK0⟩ : NNReal)
      (fun x : ℂ => y - ((max 0 (1 - ‖x - a‖ / ε) : ℝ) : ℂ) * (b - a)) := by
    refine ⟨by exact_mod_cast hK1, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    show _ ≤ ‖b - a‖ / ε * ‖x - x'‖
    have h1 : y - ((max 0 (1 - ‖x - a‖ / ε) : ℝ) : ℂ) * (b - a) -
        (y - ((max 0 (1 - ‖x' - a‖ / ε) : ℝ) : ℂ) * (b - a)) =
        ((max 0 (1 - ‖x' - a‖ / ε) - max 0 (1 - ‖x - a‖ / ε) : ℝ) : ℂ) * (b - a) := by
      push_cast
      ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    calc |max 0 (1 - ‖x - a‖ / ε) - max 0 (1 - ‖x' - a‖ / ε)| * ‖b - a‖
        ≤ ‖x - x'‖ / ε * ‖b - a‖ :=
          mul_le_mul_of_nonneg_right (abs_pushWeight_sub_le a hε x x') (norm_nonneg _)
      _ = ‖b - a‖ / ε * ‖x - x'‖ := by ring
  refine ⟨ContractingWith.fixedPoint _ hT, ?_⟩
  have h := hT.fixedPoint_isFixedPt
  unfold Function.IsFixedPt at h
  unfold push
  linear_combination (-1 : ℂ) * h

/-- Pushes depend continuously on the centre, the target and the point together. -/
theorem continuous_push {T : Type*} [TopologicalSpace T] {a b x : T → ℂ} (ha : Continuous a)
    (hb : Continuous b) (hx : Continuous x) (ε : ℝ) :
    Continuous fun t => push (a t) ε (b t) (x t) := by
  unfold push
  have h1 : Continuous fun t => max 0 (1 - ‖x t - a t‖ / ε) :=
    continuous_const.max (continuous_const.sub ((hx.sub ha).norm.div_const ε))
  exact hx.add ((Complex.continuous_ofReal.comp h1).mul (hb.sub ha))

/-- A push whose disc of radius `ε` lies in the closed unit disc maps the closed unit disc to
itself. -/
theorem norm_push_le {a : ℂ} {ε : ℝ} (hε : 0 < ε) (ha : ‖a‖ + ε ≤ 1) {b : ℂ} (hb : ‖b - a‖ < ε)
    {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖push a ε b x‖ ≤ 1 := by
  by_cases h : ε ≤ ‖x - a‖
  · rwa [push_of_le hε b h]
  · have h1 := norm_push_sub_lt hε hb (not_le.1 h)
    have h2 : ‖push a ε b x‖ ≤ ‖push a ε b x - a‖ + ‖a‖ := by
      simpa using norm_add_le (push a ε b x - a) a
    linarith

/-- A push whose disc of radius `ε` lies in the closed unit disc fixes the unit circle
pointwise. -/
theorem push_of_norm_eq_one {a : ℂ} {ε : ℝ} (hε : 0 < ε) (ha : ‖a‖ + ε ≤ 1) (b : ℂ) {x : ℂ}
    (hx : ‖x‖ = 1) : push a ε b x = x := by
  apply push_of_le hε
  have h1 := norm_sub_norm_le x a
  linarith

/-- A continuous family of pushes, as homeomorphisms of the closed unit disc: the centres
`a t` and the targets `b t` depend continuously on the parameter `t`, the discs of radius `ε`
about the centres lie in the closed unit disc, and every target is at distance less than `ε`
from its centre. -/
theorem exists_pushFamily {T : Type*} [TopologicalSpace T] {a b : T → ℂ} (ha : Continuous a)
    (hb : Continuous b) {ε : ℝ} (hε : 0 < ε) (ha1 : ∀ t, ‖a t‖ + ε ≤ 1)
    (hab : ∀ t, ‖b t - a t‖ < ε) :
    ∃ Φ : T → closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (Continuous fun q : T × closedBall (0 : ℂ) 1 => Φ q.1 q.2) ∧
      ∀ t z, (Φ t z : ℂ) = push (a t) ε (b t) z := by
  have hle : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  let f : T → closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun t z =>
    ⟨push (a t) ε (b t) z, mem_closedBall_zero_iff.2 (norm_push_le hε (ha1 t) (hab t) (hle z))⟩
  have hfc : Continuous fun q : T × closedBall (0 : ℂ) 1 => f q.1 q.2 :=
    Continuous.subtype_mk (continuous_push (ha.comp continuous_fst) (hb.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd) ε) _
  have hbij : ∀ t, Function.Bijective (f t) := by
    intro t
    constructor
    · intro z w hzw
      exact Subtype.ext (push_injective hε (hab t) (congrArg Subtype.val hzw))
    · intro w
      obtain ⟨x, hx⟩ := push_surjective hε (hab t) (w : ℂ)
      have hx1 : ‖x‖ ≤ 1 := by
        by_contra hcon
        have h1 : ε ≤ ‖x - a t‖ := by
          have h2 := norm_sub_norm_le x (a t)
          linarith [ha1 t, not_le.1 hcon]
        rw [push_of_le hε _ h1] at hx
        rw [hx] at hcon
        exact hcon (hle w)
      exact ⟨⟨x, mem_closedBall_zero_iff.2 hx1⟩, Subtype.ext hx⟩
  have hc : ∀ t, Continuous (Equiv.ofBijective (f t) (hbij t)) := fun t =>
    hfc.comp (Continuous.prodMk_right t)
  exact ⟨fun t => (hc t).homeoOfEquivCompactToT2, hfc, fun t z => rfl⟩

end Braid

/-- Finitely many continuous families `Φ i t` of homeomorphisms of a space, with any space of
parameters `t`, have a composite family `Ψ t` with: a point that no `Φ i t` moves is not moved
by `Ψ t`; and a point that only `Φ i t` moves, to a point that the others do not move, is moved
by `Ψ t` as by `Φ i t`. -/
theorem Homeomorph.exists_comp_family {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    (N : ℕ) (Φ : Fin N → T → X ≃ₜ X) (hc : ∀ i, Continuous fun q : T × X => Φ i q.1 q.2) :
    ∃ Ψ : T → X ≃ₜ X, Continuous (fun q : T × X => Ψ q.1 q.2) ∧
      (∀ t x, (∀ i, Φ i t x = x) → Ψ t x = x) ∧
      ∀ (i : Fin N) (t : T) (x : X), (∀ j, j ≠ i → Φ j t x = x) →
        (∀ j, j ≠ i → Φ j t (Φ i t x) = Φ i t x) → Ψ t x = Φ i t x := by
  induction N with
  | zero =>
    exact ⟨fun _ => Homeomorph.refl X, continuous_snd, fun _ _ _ => rfl, fun i => i.elim0⟩
  | succ N ih =>
    obtain ⟨Ψ, hΨc, hΨfix, hΨone⟩ := ih (fun i => Φ i.castSucc) (fun i => hc i.castSucc)
    refine ⟨fun t => (Ψ t).trans (Φ (Fin.last N) t), ?_, fun t x hx => ?_,
      fun i t x hx hx' => ?_⟩
    · exact (hc (Fin.last N)).comp (continuous_fst.prodMk hΨc)
    · show Φ (Fin.last N) t (Ψ t x) = x
      rw [hΨfix t x fun i => hx i.castSucc]
      exact hx (Fin.last N)
    · show Φ (Fin.last N) t (Ψ t x) = Φ i t x
      induction i using Fin.lastCases with
      | last =>
        rw [hΨfix t x fun j => hx j.castSucc (Fin.castSucc_lt_last j).ne]
      | cast i =>
        have hne : ∀ j : Fin N, j ≠ i → j.castSucc ≠ i.castSucc := fun j hj h =>
          hj (Fin.castSucc_injective N h)
        rw [hΨone i t x (fun j hj => hx j.castSucc (hne j hj))
          (fun j hj => hx' j.castSucc (hne j hj))]
        exact hx' (Fin.last N) (Fin.castSucc_lt_last i).ne'

namespace Braid

/-- Moving finitely many points at once.  Let the centres `c t k` and the targets `d t k`,
`k < n`, depend continuously on a parameter `t`, the closed discs of radius `ε` about the
centres being disjoint and inside the closed unit disc, and every target being at distance less
than `ε` from its centre.  Then there is a continuous family `Ψ t` of homeomorphisms of the
closed unit disc that fix the unit circle pointwise, with `Ψ t (c t k) = d t k` for all `k`,
and `Ψ t` is the identity whenever the targets are the centres. -/
theorem exists_multiPush {T : Type*} [TopologicalSpace T] {n : ℕ} {c d : T → Fin n → ℂ}
    (hc : Continuous c) (hd : Continuous d) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ t j k, j ≠ k → 2 * ε ≤ ‖c t j - c t k‖) (hc1 : ∀ t k, ‖c t k‖ + ε ≤ 1)
    (hcd : ∀ t k, ‖d t k - c t k‖ < ε) :
    ∃ Ψ : T → closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (Continuous fun q : T × closedBall (0 : ℂ) 1 => Ψ q.1 q.2) ∧
      (∀ t (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → Ψ t z = z) ∧
      (∀ t k (z : closedBall (0 : ℂ) 1), (z : ℂ) = c t k → (Ψ t z : ℂ) = d t k) ∧
      ∀ t, d t = c t → ∀ z, Ψ t z = z := by
  have hck : ∀ k, Continuous fun t => c t k := fun k => (continuous_apply k).comp hc
  have hdk : ∀ k, Continuous fun t => d t k := fun k => (continuous_apply k).comp hd
  choose Φ hΦc hΦ using fun k : Fin n =>
    exists_pushFamily (hck k) (hdk k) hε (fun t => hc1 t k) (fun t => hcd t k)
  obtain ⟨Ψ, hΨc, hΨfix, hΨone⟩ := Homeomorph.exists_comp_family n Φ hΦc
  refine ⟨Ψ, hΨc, fun t z hz => ?_, fun t k z hz => ?_, fun t hdc z => ?_⟩
  · refine hΨfix t z fun i => Subtype.ext ?_
    rw [hΦ, push_of_norm_eq_one hε (hc1 t i) _ hz]
  · have hfix : ∀ j, j ≠ k → ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ) - c t k‖ < ε →
        Φ j t w = w := by
      intro j hj w hw
      refine Subtype.ext ?_
      rw [hΦ]
      apply push_of_le hε
      have h1 := hsep t j k hj
      have h2 : ‖c t j - c t k‖ ≤ ‖(w : ℂ) - c t k‖ + ‖(w : ℂ) - c t j‖ := by
        have h3 := norm_sub_le ((w : ℂ) - c t k) ((w : ℂ) - c t j)
        rwa [sub_sub_sub_cancel_left] at h3
      linarith
    have hz' : ‖(z : ℂ) - c t k‖ < ε := by
      rw [hz, sub_self, norm_zero]
      exact hε
    have hk : (Φ k t z : ℂ) = d t k := by
      rw [hΦ, hz, push_centre]
    rw [hΨone k t z (fun j hj => hfix j hj z hz')
      (fun j hj => hfix j hj _ (by rw [hk]; exact hcd t k)), hk]
  · refine hΨfix t z fun i => Subtype.ext ?_
    rw [hΦ, hdc, push_self]

end Braid
