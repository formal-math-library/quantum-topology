/-
Calculus with small maps that have a small modulus of continuity.
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Small maps

A map is called small here if a constant `κ` bounds its norm, and `κ` times a fixed function of two
points bounds its differences.  Sums and products of small maps are small, and so are the inverses
of maps near the identity, up to this.

## Main results

* `IsSmallOn.bilin`: products.
* `IsSmallOn.inverse`: inverses.
-/

open Metric Set

noncomputable section

variable {X : Type*} {F G E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the set `S` the number `κ` bounds the map `a`, and `κ * ω` bounds its differences. -/
def IsSmallOn (S : Set X) (ω : X → X → ℝ) (κ : ℝ) (a : X → F) : Prop :=
  ∀ x ∈ S, ‖a x‖ ≤ κ ∧ ∀ y ∈ S, ‖a x - a y‖ ≤ κ * ω x y

namespace IsSmallOn

variable {S : Set X} {ω : X → X → ℝ} {κ κ' : ℝ} {a : X → F} {b : X → G}

omit [NormedSpace ℝ F] in
theorem congr {b : X → F} (h : IsSmallOn S ω κ a) (h' : ∀ x ∈ S, b x = a x) : IsSmallOn S ω κ b :=
  fun x hx => ⟨h' x hx ▸ (h x hx).1, fun y hy => h' x hx ▸ h' y hy ▸ (h x hx).2 y hy⟩

omit [NormedSpace ℝ F] in
theorem mono (h : IsSmallOn S ω κ a) (hω : ∀ x y, 0 ≤ ω x y) (hκ : κ ≤ κ') :
    IsSmallOn S ω κ' a :=
  fun x hx => ⟨(h x hx).1.trans hκ, fun y hy => ((h x hx).2 y hy).trans
    (mul_le_mul_of_nonneg_right hκ (hω x y))⟩

omit [NormedSpace ℝ F] in
theorem add {b : X → F} (h : IsSmallOn S ω κ a) (h' : IsSmallOn S ω κ' b) :
    IsSmallOn S ω (κ + κ') fun x => a x + b x := fun x hx => by
  refine ⟨(norm_add_le _ _).trans (add_le_add (h x hx).1 (h' x hx).1), fun y hy => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((h x hx).2 y hy) ((h' x hx).2 y hy))

omit [NormedSpace ℝ F] in
theorem neg (h : IsSmallOn S ω κ a) : IsSmallOn S ω κ fun x => -a x := fun x hx => by
  refine ⟨(norm_neg _).trans_le (h x hx).1, fun y hy => ?_⟩
  rw [← neg_sub', norm_neg]
  exact (h x hx).2 y hy

/-- The image of a small map. -/
theorem clm (h : IsSmallOn S ω κ a) {L : F →L[ℝ] G} (hL : ‖L‖ ≤ 1) :
    IsSmallOn S ω κ fun x => L (a x) := fun x hx => by
  refine ⟨(L.le_of_opNorm_le hL _).trans (by rw [one_mul]; exact (h x hx).1), fun y hy => ?_⟩
  rw [← map_sub]
  exact (L.le_of_opNorm_le hL _).trans (by rw [one_mul]; exact (h x hx).2 y hy)

/-- The product of small maps. -/
theorem bilin (h : IsSmallOn S ω κ a) (h' : IsSmallOn S ω κ' b) {L : F →L[ℝ] G →L[ℝ] E}
    (hL : ‖L‖ ≤ 1) (hω : ∀ x y, 0 ≤ ω x y) :
    IsSmallOn S ω (2 * κ * κ') fun x => L (a x) (b x) := fun x hx => by
  have h1 (u : F) (v : G) : ‖L u v‖ ≤ ‖u‖ * ‖v‖ := by
    simpa using L.le_of_opNorm₂_le_of_le hL le_rfl le_rfl (x := u) (y := v)
  have hκ : 0 ≤ κ := (norm_nonneg _).trans (h x hx).1
  have hκ' : 0 ≤ κ' := (norm_nonneg _).trans (h' x hx).1
  refine ⟨(h1 _ _).trans ((mul_le_mul (h x hx).1 (h' x hx).1 (norm_nonneg _) hκ).trans ?_),
    fun y hy => ?_⟩
  · linarith [mul_nonneg hκ hκ']
  · have h2 : L (a x) (b x) - L (a y) (b y) = L (a x - a y) (b x) + L (a y) (b x - b y) := by
      rw [map_sub, map_sub, sub_apply]
      abel
    rw [h2]
    refine (norm_add_le _ _).trans ((add_le_add (h1 _ _) (h1 _ _)).trans ?_)
    have h3 := mul_le_mul ((h x hx).2 y hy) (h' x hx).1 (norm_nonneg _)
      (mul_nonneg hκ (hω x y))
    have h4 := mul_le_mul (h y hy).1 ((h' x hx).2 y hy) (norm_nonneg _) hκ
    linarith

/-- The product of small maps with values in an algebra. -/
theorem mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {a b : X → A} (h : IsSmallOn S ω κ a)
    (h' : IsSmallOn S ω κ' b) (hω : ∀ x y, 0 ≤ ω x y) :
    IsSmallOn S ω (2 * κ * κ') fun x => a x * b x :=
  h.bilin h' (ContinuousLinearMap.opNorm_mul_le ℝ A) hω

/-- The inverses of elements near one. -/
theorem inverse {A : Type*} [NormedRing A] [NormOneClass A] [CompleteSpace A] {a : X → A}
    (h : IsSmallOn S ω κ a) (hκ : κ ≤ 1 / 2) (hω : ∀ x y, 0 ≤ ω x y) :
    (∀ x ∈ S, IsUnit (1 + a x)) ∧ IsSmallOn S ω (4 * κ) fun x => Ring.inverse (1 + a x) - 1 := by
  have h1 (x : X) (hx : x ∈ S) : IsUnit (1 + a x) ∧ ‖Ring.inverse (1 + a x)‖ ≤ 2 := by
    have h2 : ‖-a x‖ ≤ 1 / 2 := (norm_neg _).trans_le ((h x hx).1.trans hκ)
    have h3 : 1 + a x = 1 - -a x := by rw [sub_neg_eq_add]
    refine ⟨h3 ▸ isUnit_one_sub_of_norm_lt_one (h2.trans_lt (by norm_num)), ?_⟩
    rw [h3, NormedRing.inverse_one_sub _ (h2.trans_lt (by norm_num))]
    refine (tsum_geometric_le_of_norm_lt_one _ (h2.trans_lt (by norm_num))).trans ?_
    rw [norm_one, sub_self, zero_add, inv_le_comm₀ (by linarith) two_pos]
    linarith
  refine ⟨fun x hx => (h1 x hx).1, fun x hx => ?_⟩
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (h x hx).1
  constructor
  · have h2 : Ring.inverse (1 + a x) - 1 = -(Ring.inverse (1 + a x) * a x) := by
      have h3 := Ring.inverse_mul_cancel _ (h1 x hx).1
      rw [mul_add, mul_one] at h3
      exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, h3, sub_self])
    show ‖Ring.inverse (1 + a x) - 1‖ ≤ _
    rw [h2, norm_neg]
    refine (norm_mul_le _ _).trans ((mul_le_mul (h1 x hx).2 (h x hx).1 (norm_nonneg _)
      zero_le_two).trans ?_)
    linarith
  · intro y hy
    have h2 : Ring.inverse (1 + a x) - 1 - (Ring.inverse (1 + a y) - 1) =
        -(Ring.inverse (1 + a x) * (a x - a y) * Ring.inverse (1 + a y)) := by
      have h3 : a x - a y = (1 + a x) - (1 + a y) := by abel
      rw [h3, mul_sub, Ring.inverse_mul_cancel _ (h1 x hx).1, sub_mul, one_mul, mul_assoc,
        Ring.mul_inverse_cancel _ (h1 y hy).1, mul_one]
      abel
    show ‖Ring.inverse (1 + a x) - 1 - (Ring.inverse (1 + a y) - 1)‖ ≤ _
    rw [h2, norm_neg]
    refine (norm_mul_le _ _).trans ?_
    have h3 := (norm_mul_le (Ring.inverse (1 + a x)) (a x - a y)).trans
      (mul_le_mul (h1 x hx).2 ((h x hx).2 y hy) (norm_nonneg _) zero_le_two)
    have h4 := mul_le_mul h3 (h1 y hy).2 (norm_nonneg _)
      (mul_nonneg zero_le_two (mul_nonneg hκ0 (hω x y)))
    linarith

omit [NormedSpace ℝ F] in
theorem const {c : F} (hc : ‖c‖ ≤ κ) (hω : ∀ x y, 0 ≤ ω x y) : IsSmallOn S ω κ fun _ => c :=
  fun x _ => ⟨hc, fun y _ => by
    rw [sub_self, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans hc) (hω x y)⟩

omit [NormedSpace ℝ F] in
/-- The composition of a small map and another map. -/
theorem comp {Y : Type*} {T : Set Y} {ω' : Y → Y → ℝ} (h : IsSmallOn S ω κ a) {f : Y → X}
    (hf : MapsTo f T S) (hω : ∀ x ∈ T, ∀ y ∈ T, ω (f x) (f y) ≤ ω' x y) :
    IsSmallOn T ω' κ fun x => a (f x) := fun x hx =>
  ⟨(h _ (hf hx)).1, fun y hy => ((h _ (hf hx)).2 _ (hf hy)).trans (mul_le_mul_of_nonneg_left
    (hω x hx y hy) ((norm_nonneg _).trans (h _ (hf hx)).1))⟩

/-- The conjugates of elements near `i` by elements near one. -/
theorem conj {A : Type*} [NormedRing A] [NormOneClass A] [CompleteSpace A] [NormedAlgebra ℝ A]
    {i : A} (hi : ‖i‖ ≤ 1) {a b : X → A} (h : IsSmallOn S ω κ a) (h' : IsSmallOn S ω κ b)
    (hκ : κ ≤ 1 / 2) (hω : ∀ x y, 0 ≤ ω x y) :
    IsSmallOn S ω (28 * κ) fun x => Ring.inverse (1 + a x) * (i + b x) * (1 + a x) - i := by
  intro x hx
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (h x hx).1
  have hi' : IsSmallOn S ω 1 fun _ => i := const hi hω
  have h1 := (h.inverse hκ hω).2
  have h2 := ((h1.mul hi' hω).add h').add (h1.mul h' hω)
  have h3 := (h2.add (h2.mul h hω)).add (hi'.mul h hω)
  refine ((h3.congr (b := fun x => Ring.inverse (1 + a x) * (i + b x) * (1 + a x) - i)
    fun x _ => ?_).mono hω ?_) x hx
  · noncomm_ring
  · nlinarith [mul_nonneg hκ0 hκ0, mul_nonneg hκ0 (mul_nonneg hκ0 hκ0)]

end IsSmallOn
