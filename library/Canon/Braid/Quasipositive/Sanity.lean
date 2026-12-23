import Canon.Braid.Quasipositive
import Canon.Braid.Positive
import Canon.Braid.Perm
import Canon.Lemmas.Braid.BandInvariants
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.PositiveSubmonoid

/-!
# Tests for quasipositive braids
-/

namespace Braid

namespace QuasipositiveSanity

open BraidGroup

variable {n : ℕ}

/-- The identity braid is quasipositive. -/
theorem isQuasipositive_one : IsQuasipositive (1 : BraidGroup n) :=
  ⟨[], by simp⟩

/-- An Artin generator is quasipositive. -/
theorem isQuasipositive_σ (i : Fin (n - 1)) : IsQuasipositive (σ i) :=
  ⟨[(1, i)], by simp⟩

/-- Every conjugate of a generator is quasipositive. -/
theorem isQuasipositive_conj_σ (w : BraidGroup n) (i : Fin (n - 1)) :
    IsQuasipositive (w * σ i * w⁻¹) :=
  ⟨[(w, i)], by simp⟩

/-- Quasipositive braids multiply to quasipositive braids. -/
theorem isQuasipositive_mul {a b : BraidGroup n} (ha : IsQuasipositive a)
    (hb : IsQuasipositive b) : IsQuasipositive (a * b) := by
  obtain ⟨l, rfl⟩ := ha
  obtain ⟨l', rfl⟩ := hb
  exact ⟨l ++ l', by simp⟩

/-- Quasipositivity is a property of conjugacy classes. -/
theorem isQuasipositive_conj {a : BraidGroup n} (ha : IsQuasipositive a) (c : BraidGroup n) :
    IsQuasipositive (c * a * c⁻¹) := by
  obtain ⟨l, rfl⟩ := ha
  refine ⟨l.map fun p => (c * p.1, p.2), ?_⟩
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons] at ih ⊢
    rw [← ih]
    group

/-- A braid is quasipositive exactly when it lies in the submonoid spanned by the conjugates of
the generators. -/
theorem isQuasipositive_iff_mem_closure (β : BraidGroup n) :
    IsQuasipositive β ↔
      β ∈ Submonoid.closure {x | ∃ i : Fin (n - 1), IsConj (σ i) x} := by
  constructor
  · rintro ⟨l, rfl⟩
    refine Submonoid.list_prod_mem _ fun x hx => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact Submonoid.subset_closure ⟨p.2, isConj_iff.2 ⟨p.1, rfl⟩⟩
  · intro h
    induction h using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨c, rfl⟩ := isConj_iff.1 hi
      exact isQuasipositive_conj_σ c i
    | one => exact isQuasipositive_one
    | mul a b _ _ ha hb => exact isQuasipositive_mul ha hb

/-- Every positive braid is quasipositive. -/
theorem isQuasipositive_of_mem_positiveSubmonoid {β : BraidGroup n}
    (h : β ∈ positiveSubmonoid n) : IsQuasipositive β := by
  obtain ⟨l, rfl⟩ := mem_positiveSubmonoid_iff_exists_list.1 h
  exact ⟨l.map fun i => (1, i), by simp [Function.comp_def]⟩

/-- Every band generator is quasipositive. -/
theorem isQuasipositive_band {t s : Fin n} (h : s < t) : IsQuasipositive (band t s) := by
  rw [band_eq_conj h]
  exact isQuasipositive_conj_σ _ _

/-- The exponent sum of a quasipositive braid is the number of its factors. -/
theorem toAdd_exponentSum_prod (l : List (BraidGroup n × Fin (n - 1))) :
    Multiplicative.toAdd
      (exponentSum n (l.map fun p => p.1 * σ p.2 * p.1⁻¹).prod) = l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, toAdd_exponentSum_mul, ih, exponentSum_conj,
      toAdd_exponentSum_σ, List.length_cons]
    push_cast
    ring

/-- The exponent sum of a quasipositive braid is not negative. -/
theorem exponentSum_nonneg {β : BraidGroup n} (h : IsQuasipositive β) :
    0 ≤ Multiplicative.toAdd (exponentSum n β) := by
  obtain ⟨l, rfl⟩ := h
  rw [toAdd_exponentSum_prod]
  positivity

/-- The inverse of a generator is not quasipositive. -/
theorem not_isQuasipositive_σ_inv (i : Fin (n - 1)) : ¬ IsQuasipositive (σ i)⁻¹ := fun h => by
  have := exponentSum_nonneg h
  rw [toAdd_exponentSum_σ_inv] at this
  omega

/-- The only quasipositive braid with exponent sum zero is the identity. -/
theorem eq_one_of_exponentSum_eq_zero {β : BraidGroup n} (h : IsQuasipositive β)
    (h0 : Multiplicative.toAdd (exponentSum n β) = 0) : β = 1 := by
  obtain ⟨l, rfl⟩ := h
  rw [toAdd_exponentSum_prod] at h0
  have : l.length = 0 := by exact_mod_cast h0
  rw [List.length_eq_zero_iff.1 this]
  simp

/-- On three strands the commutator of the two generators has exponent sum zero and is not
quasipositive. -/
theorem not_isQuasipositive_commutator :
    ¬ IsQuasipositive ((σ 0 * σ 1 * (σ 0)⁻¹ * (σ 1)⁻¹ : BraidGroup 3)) := fun h => by
  have h1 := congrArg (toPerm 3) (eq_one_of_exponentSum_eq_zero h (by
    simp only [toAdd_exponentSum_mul, toAdd_exponentSum_inv, toAdd_exponentSum_σ]; ring))
  simp only [map_mul, map_inv, map_one, toPerm_σ_eq_swap] at h1
  revert h1
  decide

/-- On three points the transposition of `0` and `2` is no transposition of neighbours. -/
theorem swap_conj_ne : ∀ a : Fin (3 - 1), Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 *
    (Equiv.swap (0 : Fin 3) 1)⁻¹ ≠ Equiv.swap ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ := by
  decide

/-- On three strands the conjugate `σ₀ σ₁ σ₀⁻¹` is quasipositive and is not positive: the class
is larger than that of positive braids. -/
theorem isQuasipositive_not_positive :
    IsQuasipositive ((σ 0 * σ 1 * (σ 0)⁻¹ : BraidGroup 3)) ∧
      (σ 0 * σ 1 * (σ 0)⁻¹ : BraidGroup 3) ∉ positiveSubmonoid 3 := by
  refine ⟨isQuasipositive_conj_σ _ _, fun h => ?_⟩
  obtain ⟨l, hl⟩ := mem_positiveSubmonoid_iff_exists_list.1 h
  have hlen : l.length = 1 := by
    have hs : ∀ m : List (Fin (3 - 1)),
        Multiplicative.toAdd (exponentSum 3 (m.map σ).prod) = m.length := by
      intro m
      induction m with
      | nil => simp
      | cons a m ih => simp [ih]; ring
    have := congrArg (fun x => Multiplicative.toAdd (exponentSum 3 x)) hl
    simp only [hs, exponentSum_conj, toAdd_exponentSum_σ] at this
    exact_mod_cast this.symm
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
  have h1 := congrArg (toPerm 3) hl
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
    map_inv, toPerm_σ_eq_swap] at h1
  exact swap_conj_ne a h1

/-- On at most one strand every braid is quasipositive, being the identity. -/
theorem isQuasipositive_of_le_one (h : n ≤ 1) (β : BraidGroup n) : IsQuasipositive β := by
  induction β using BraidGroup.induction_on with
  | h w =>
    have : IsEmpty (Fin (n - 1)) := ⟨fun i => by have := i.isLt; omega⟩
    rw [Subsingleton.elim w 1, map_one]
    exact isQuasipositive_one

/-- A product that uses conjugates by different braids is quasipositive: `σ₀² ⋅ (σ₁ σ₀ σ₁⁻¹)`. -/
theorem isQuasipositive_sq_mul_conj :
    IsQuasipositive ((σ 0 * σ 0 * (σ 1 * σ 0 * (σ 1)⁻¹) : BraidGroup 3)) :=
  isQuasipositive_mul (isQuasipositive_mul (isQuasipositive_σ 0) (isQuasipositive_σ 0))
    (isQuasipositive_conj_σ _ _)

end QuasipositiveSanity

end Braid
