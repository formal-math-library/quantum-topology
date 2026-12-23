import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Horizontal elements for a coordinate

Let `f : B → C` be a map of rings and `x` an element of `C` such that every element of `C` is
uniquely of the form `f b + x c`, as for polynomials, restricted power series or power series in
`x`. For an ideal `J` of `B`, put `I = (J, x)`. An element of `C` whose derivative lies in `Iⁿ` is
congruent to an element of `B` modulo `Iⁿ⁺¹`, as soon as the positive integers are units of `B`.
-/

namespace ComplementaryLemmas.PeriodRing

variable {B C : Type*} [CommRing B] [CommRing C]

/-- `x` is a coordinate of `C` over `B`: every element of `C` is `f b + x c` for exactly one `b` in
`B` and one `c` in `C`. -/
structure IsCoordinate (f : B →+* C) (x : C) : Prop where
  /-- Every element is of the form `f b + x c`. -/
  exists_eq (c : C) : ∃ (b : B) (c' : C), c = f b + x * c'
  /-- The expression is unique. -/
  eq_zero {b : B} {c : C} : f b + x * c = 0 → b = 0 ∧ c = 0

/-- The elements `∑ bₖ xᵏ` with `bₖ` in `Jⁿ⁻ᵏ` for `k < n`, by recursion on `n`. -/
def coordinatePow (f : B →+* C) (J : Ideal B) (x : C) : ℕ → Set C
  | 0 => Set.univ
  | n + 1 => {c | ∃ b ∈ J ^ (n + 1), ∃ c' ∈ coordinatePow f J x n, c = f b + x * c'}

namespace IsCoordinate

variable {f : B →+* C} {x : C} (hx : IsCoordinate f x) (J : Ideal B)

include hx in
/-- The two parts of an element `f b + x c` are determined by it. -/
theorem eq_and_eq {b b' : B} {c c' : C} (h : f b + x * c = f b' + x * c') : b = b' ∧ c = c' := by
  have h0 : f (b - b') + x * (c - c') = 0 := by
    rw [map_sub, mul_sub]
    linear_combination h
  obtain ⟨h1, h2⟩ := hx.eq_zero h0
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

/-- Zero lies in every step. -/
theorem zero_mem_coordinatePow (n : ℕ) : (0 : C) ∈ coordinatePow f J x n := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨0, zero_mem _, 0, ih, by simp⟩

/-- The steps are closed under addition. -/
theorem add_mem_coordinatePow {n : ℕ} {c d : C} (hc : c ∈ coordinatePow f J x n)
    (hd : d ∈ coordinatePow f J x n) : c + d ∈ coordinatePow f J x n := by
  induction n generalizing c d with
  | zero => trivial
  | succ n ih =>
    obtain ⟨b, hb, c', hc', rfl⟩ := hc
    obtain ⟨a, ha, d', hd', rfl⟩ := hd
    exact ⟨b + a, add_mem hb ha, c' + d', ih hc' hd', by rw [map_add]; ring⟩

/-- The steps decrease. -/
theorem coordinatePow_succ_subset (n : ℕ) :
    coordinatePow f J x (n + 1) ⊆ coordinatePow f J x n := by
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    rintro _ ⟨b, hb, c', hc', rfl⟩
    exact ⟨b, Ideal.pow_le_pow_right (Nat.le_succ _) hb, c', ih hc', rfl⟩

include hx in
/-- The steps are ideals. -/
theorem mul_mem_coordinatePow {n : ℕ} (d : C) {c : C} (hc : c ∈ coordinatePow f J x n) :
    d * c ∈ coordinatePow f J x n := by
  induction n generalizing c d with
  | zero => trivial
  | succ n ih =>
    have hc0 := coordinatePow_succ_subset J n hc
    obtain ⟨b, hb, c', hc', rfl⟩ := hc
    obtain ⟨a, d', rfl⟩ := hx.exists_eq d
    exact ⟨a * b, Ideal.mul_mem_left _ _ hb, f a * c' + d' * (f b + x * c'),
      add_mem_coordinatePow J (ih _ hc') (ih _ hc0), by rw [map_mul]; ring⟩

include hx in
/-- Multiplying by an element of `J` raises the step by one. -/
theorem map_mul_mem_coordinatePow {n : ℕ} {j : B} (hj : j ∈ J) {c : C}
    (hc : c ∈ coordinatePow f J x n) : f j * c ∈ coordinatePow f J x (n + 1) := by
  induction n generalizing c with
  | zero =>
    obtain ⟨b, c', rfl⟩ := hx.exists_eq c
    exact ⟨j * b, by simpa using Ideal.mul_mem_right _ _ hj, f j * c', trivial,
      by rw [map_mul]; ring⟩
  | succ n ih =>
    obtain ⟨b, hb, c', hc', rfl⟩ := hc
    refine ⟨j * b, ?_, f j * c', ih hc', by rw [map_mul]; ring⟩
    rw [pow_succ']
    exact Ideal.mul_mem_mul hj hb

/-- Multiplying by `x` raises the step by one. -/
theorem mul_self_mem_coordinatePow {n : ℕ} {c : C} (hc : c ∈ coordinatePow f J x n) :
    x * c ∈ coordinatePow f J x (n + 1) :=
  ⟨0, zero_mem _, c, hc, by simp⟩

include hx in
/-- The powers of `I = (J, x)` are the steps: `c = ∑ bₖ xᵏ` lies in `Iⁿ` exactly when `bₖ` lies in
`Jⁿ⁻ᵏ` for `k < n`. -/
theorem mem_pow_iff (n : ℕ) (c : C) :
    c ∈ (J.map f ⊔ Ideal.span {x}) ^ n ↔ c ∈ coordinatePow f J x n := by
  induction n generalizing c with
  | zero => simp [coordinatePow]
  | succ n ih =>
    constructor
    · intro hc
      rw [pow_succ'] at hc
      refine Submodule.mul_induction_on hc (fun i hi q hq => ?_)
        fun _ _ h h' => add_mem_coordinatePow J h h'
      rw [ih] at hq
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hi
      rw [add_mul]
      refine add_mem_coordinatePow J ?_ ?_
      · refine Submodule.span_induction (p := fun y _ => y * q ∈ coordinatePow f J x (n + 1))
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨j, hj, rfl⟩
          exact hx.map_mul_mem_coordinatePow J hj hq
        · simpa using zero_mem_coordinatePow J (n + 1)
        · intro _ _ _ _ h h'
          rw [add_mul]
          exact add_mem_coordinatePow J h h'
        · intro a y _ h
          rw [smul_eq_mul, mul_assoc]
          exact hx.mul_mem_coordinatePow J a h
      · obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hz
        rw [mul_assoc]
        exact mul_self_mem_coordinatePow J (hx.mul_mem_coordinatePow J a hq)
    · rintro ⟨b, hb, c', hc', rfl⟩
      refine add_mem ?_ ?_
      · refine Ideal.pow_right_mono le_sup_left (n + 1) ?_
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hb
      · rw [pow_succ']
        exact Ideal.mul_mem_mul (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
          ((ih c').mpr hc')

variable {k M : Type*} [CommRing k] [Algebra k C] [AddCommGroup M] [Module C M] [Module k M]

include hx in
/-- For a derivation `D` of `C` with values in a free module of rank one with basis `D x`, zero on
`B`, and a positive integer `m`: if `m c + x c'` lies in `Iⁿ` for `D c = c' D x`, then `c` lies in
`Iⁿ`. -/
theorem mem_of_natCast_mul_add_mem (D : Derivation k C M) (hf : ∀ b, D (f b) = 0)
    (hD : Function.Bijective fun c : C => c • D x) (hB : ∀ m : ℕ, m ≠ 0 → IsUnit (m : B))
    (n : ℕ) (m : ℕ) (hm : m ≠ 0) (c c' : C) (hc' : D c = c' • D x)
    (h : (m : C) * c + x * c' ∈ coordinatePow f J x n) : c ∈ coordinatePow f J x n := by
  induction n generalizing m c c' with
  | zero => trivial
  | succ n ih =>
    obtain ⟨b, d, rfl⟩ := hx.exists_eq c
    obtain ⟨d', hd'⟩ := hD.2 (D d)
    dsimp only at hd'
    have hcd : c' = d + x * d' := by
      refine hD.1 ?_
      dsimp only
      rw [← hc', map_add D, hf, zero_add, Derivation.leibniz, ← hd', smul_smul, add_smul, add_comm]
    obtain ⟨a, ha, e, he, hae⟩ := h
    have key : f (m * b) + x * (((m + 1 : ℕ) : C) * d + x * d') = f a + x * e := by
      rw [← hae, hcd, map_mul, map_natCast]
      push_cast
      ring
    obtain ⟨h1, h2⟩ := hx.eq_and_eq key
    refine ⟨b, ?_, d, ih (m + 1) (Nat.succ_ne_zero m) d d' hd'.symm (h2 ▸ he), rfl⟩
    obtain ⟨u, hu⟩ := hB m hm
    have : b = ((u⁻¹ : Bˣ) : B) * a := by rw [← h1, ← hu, Units.inv_mul_cancel_left]
    rw [this]
    exact Ideal.mul_mem_left _ _ ha

include hx in
/-- An element whose derivative lies in `Iⁿ`, `I = (J, x)`, is congruent to an element of `B`
modulo `Iⁿ⁺¹`. -/
theorem exists_sub_mem_of_derivation_mem (D : Derivation k C M) (hf : ∀ b, D (f b) = 0)
    (hD : Function.Bijective fun c : C => c • D x) (hB : ∀ m : ℕ, m ≠ 0 → IsUnit (m : B))
    (n : ℕ) (c : C)
    (h : D c ∈ ((J.map f ⊔ Ideal.span {x}) ^ n • ⊤ : Submodule C M)) :
    ∃ b : B, c - f b ∈ (J.map f ⊔ Ideal.span {x}) ^ (n + 1) := by
  obtain ⟨b, d, rfl⟩ := hx.exists_eq c
  refine ⟨b, ?_⟩
  obtain ⟨d', hd'⟩ := hD.2 (D d)
  dsimp only at hd'
  have h1 : D (f b + x * d) = (d + x * d') • D x := by
    rw [map_add D, hf, zero_add, Derivation.leibniz, ← hd', smul_smul, add_smul, add_comm]
  have h2 : d + x * d' ∈ (J.map f ⊔ Ideal.span {x}) ^ n := by
    rw [h1] at h
    have h3 : ∀ y ∈ ((J.map f ⊔ Ideal.span {x}) ^ n • ⊤ : Submodule C M),
        ∃ i ∈ (J.map f ⊔ Ideal.span {x}) ^ n, y = i • D x := by
      intro y hy
      refine Submodule.smul_induction_on hy (fun i hi y _ => ?_) ?_
      · obtain ⟨e, rfl⟩ := hD.2 y
        exact ⟨i * e, Ideal.mul_mem_right _ _ hi, by rw [mul_smul]⟩
      · rintro _ _ ⟨i, hi, rfl⟩ ⟨i', hi', rfl⟩
        exact ⟨i + i', add_mem hi hi', by rw [add_smul]⟩
    obtain ⟨i, hi, hxi⟩ := h3 _ h
    rwa [hD.1 hxi]
  rw [add_sub_cancel_left, hx.mem_pow_iff]
  refine mul_self_mem_coordinatePow J
    (hx.mem_of_natCast_mul_add_mem J D hf hD hB n 1 one_ne_zero d d' hd'.symm ?_)
  rwa [Nat.cast_one, one_mul, ← hx.mem_pow_iff]

include hx in
/-- `B / Jⁿ → C / Iⁿ` is injective: an element of `B` in `Iⁿ` lies in `Jⁿ`. -/
theorem mem_pow_of_map_mem (n : ℕ) (b : B) (h : f b ∈ (J.map f ⊔ Ideal.span {x}) ^ n) :
    b ∈ J ^ n := by
  rw [hx.mem_pow_iff] at h
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨a, ha, d, -, had⟩ := h
    have := (hx.eq_and_eq (b := b) (c := 0) (b' := a) (c' := d) (by simpa using had)).1
    rwa [this]

end IsCoordinate

end ComplementaryLemmas.PeriodRing
