/-
Tests for pointed fusion theories.
-/
import Canon.LatticeConjectures.Pointed
import Canon.Lemmas.FusionTheory.Pointed
import Canon.Lemmas.FusionTheory.Duality
import Canon.Lemmas.LatticeConjectures.PointedCategory
import Mathlib.Data.Fintype.Perm

/-!
# Tests for pointed fusion theories

A fusion theory is pointed exactly when all its quantum dimensions are one, and then any two
labels fuse to a single label. The theory of a finite group, commutative or not, and the semions
are pointed; the Fibonacci and the Ising theories are not, and the fermion of the Ising theory
shows that one invertible label besides the vacuum is not enough. A theory is pointed exactly
when its category is pointed in the sense of `TensorCat.IsPointed`.
-/

namespace LatticeConjectures

open FusionTheory

variable {M : Type*} [Fintype M] [DecidableEq M]

namespace IsPointedTest


variable (T : FusionTheory M)

/-- The vacuum has quantum dimension one. -/
theorem qdim_vacuum : T.qdim T.one = 1 := by
  have h := T.sum_card_V_mul_qdim T.one T.one
  rw [Finset.sum_eq_single T.one (fun c _ hc => by
      rw [Fintype.card_eq_zero_iff.2 ⟨fun x => hc (T.vacuum_right _ _ x).symm⟩]; simp)
    (fun h' => absurd (Finset.mem_univ _) h'),
    Fintype.card_eq_one_iff.2 ⟨T.unitL _, T.unitL_unique _⟩, Nat.cast_one, one_mul] at h
  nlinarith [T.qdim_pos T.one]

/-- A quantum dimension is never below one. -/
theorem one_le_qdim (a : M) : 1 ≤ T.qdim a := by
  have h := T.sum_card_V_mul_qdim a (T.dual a)
  have h1 : (Fintype.card (T.V a (T.dual a) T.one) : ℝ) * T.qdim T.one ≤
      T.qdim a * T.qdim (T.dual a) :=
    h ▸ Finset.single_le_sum (f := fun c => (Fintype.card (T.V a (T.dual a) c) : ℝ) * T.qdim c)
      (fun c _ => mul_nonneg (Nat.cast_nonneg _) (T.qdim_pos c).le) (Finset.mem_univ _)
  have h2 : (1 : ℝ) ≤ (Fintype.card (T.V a (T.dual a) T.one) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨T.cup a⟩
  rw [qdim_vacuum, mul_one, T.qdim_dual] at h1
  nlinarith [T.qdim_pos a]

/-- A fusion theory is pointed exactly when all its quantum dimensions are one. -/
theorem isPointed_iff_qdim : IsPointed T ↔ ∀ a, T.qdim a = 1 := by
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := h a
    have h1 := T.sum_card_V_mul_qdim a b
    simp only [fun c => (hb c).1, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, qdim_vacuum] at h1
    nlinarith [one_le_qdim T a, one_le_qdim T b]
  · intro h a
    have key : ∀ x y, Nonempty (T.V x y T.one) → ∀ c,
        Fintype.card (T.V x y c) = if c = T.one then 1 else 0 := by
      intro x y hxy c
      have h1 : ∑ e, Fintype.card (T.V x y e) = 1 := by
        have := T.sum_card_V_mul_qdim x y
        simp only [h, mul_one] at this
        exact_mod_cast this
      have h2 : Fintype.card (T.V x y T.one) = 1 :=
        le_antisymm ((Finset.single_le_sum (f := fun e => Fintype.card (T.V x y e))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans h1.le) (Fintype.card_pos_iff.2 hxy)
      split_ifs with hc
      · rw [hc, h2]
      · have := Finset.add_sum_erase Finset.univ (fun e => Fintype.card (T.V x y e))
          (Finset.mem_univ T.one)
        simp only [h1, h2, add_eq_left, Finset.sum_eq_zero_iff, Finset.mem_erase] at this
        exact this c ⟨hc, Finset.mem_univ _⟩
    exact ⟨T.dual a, fun c => ⟨key _ _ ⟨T.cup a⟩ c, key _ _ ⟨T.cupRev a⟩ c⟩⟩

/-- In a pointed theory two labels fuse to exactly one label, with multiplicity one. -/
theorem sum_card_V (h : IsPointed T) (a b : M) : ∑ c, Fintype.card (T.V a b c) = 1 := by
  have := T.sum_card_V_mul_qdim a b
  simp only [(isPointed_iff_qdim T).1 h, mul_one] at this
  exact_mod_cast this

/-- The semion theory is pointed. -/
theorem isPointed_semion : IsPointed semion :=
  (isPointed_iff_qdim semion).2 qdim_semion

/-- The pointed theory of a finite group, commutative or not, is pointed. -/
theorem isPointed_pointed (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    IsPointed (pointed G) := fun a => ⟨a⁻¹, fun c => ⟨by
    rw [card_V_pointed, mul_inv_cancel, one_pointed]; simp [eq_comm], by
    rw [card_V_pointed, inv_mul_cancel, one_pointed]; simp [eq_comm]⟩⟩

/-- The group of permutations of three letters gives a pointed theory with a noncommutative
fusion, so no commutativity is asked. -/
theorem isPointed_perm_three : IsPointed (pointed (Equiv.Perm (Fin 3))) ∧
    ∃ a b c, Fintype.card ((pointed (Equiv.Perm (Fin 3))).V a b c) = 1 ∧
      Fintype.card ((pointed (Equiv.Perm (Fin 3))).V b a c) = 0 := by
  refine ⟨isPointed_pointed _, Equiv.swap 0 1, Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 2, ?_, ?_⟩ <;> rw [card_V_pointed]
  · rw [if_pos rfl]
  · rw [if_neg (by decide)]

/-- A pointed theory can have labels that are not their own inverses. -/
theorem isPointed_zmod_three : IsPointed (pointed (Multiplicative (ZMod 3))) ∧
    (pointed (Multiplicative (ZMod 3))).dual (Multiplicative.ofAdd 1) ≠
      Multiplicative.ofAdd (1 : ZMod 3) :=
  ⟨isPointed_pointed _, by rw [dual_pointed]; decide⟩

/-- The Fibonacci theory is not pointed. -/
theorem not_isPointed_fibonacci : ¬ IsPointed fibonacci := fun h => by
  have h1 := (isPointed_iff_qdim fibonacci).1 h true
  rw [qdim_fibonacci, if_pos rfl] at h1
  exact Real.one_lt_goldenRatio.ne' h1

/-- The Ising theory is not pointed, although its fermion is invertible: every label is asked to
be invertible. -/
theorem not_isPointed_ising : ¬ IsPointed ising ∧ ising.qdim Anyon.Ising.ε = 1 :=
  ⟨fun h => by
    have h1 := (isPointed_iff_qdim ising).1 h Anyon.Ising.σ
    rw [qdim_ising, if_pos rfl] at h1
    exact Real.one_lt_sqrt_two.ne' h1, by rw [qdim_ising, if_neg (by decide)]⟩

/-- Every label of a pointed theory has exactly one inverse, its antiparticle. -/
theorem inverse_eq_dual (a b : M) (h : Fintype.card (T.V a b T.one) = 1) : b = T.dual a := by
  obtain ⟨x⟩ : Nonempty (T.V a b T.one) := by rw [← Fintype.card_pos_iff, h]; exact one_pos
  exact T.eq_dual_of_V_one x

/-- In the Ising theory the fermion is invertible and the vortex is not. -/
theorem isInvertibleLabel_ising : IsInvertibleLabel ising Anyon.Ising.ε ∧
    ¬ IsInvertibleLabel ising Anyon.Ising.σ := by
  refine ⟨⟨Anyon.Ising.ε, fun c => ?_⟩, fun h => ?_⟩
  · suffices Fintype.card (ising.V Anyon.Ising.ε Anyon.Ising.ε c) =
        if c = ising.one then 1 else 0 from ⟨this, this⟩
    change Fintype.card (PLift (Anyon.Ising.fusion Anyon.Ising.ε Anyon.Ising.ε c)) =
      if c = Anyon.Ising.one then 1 else 0
    cases c <;> simp [Anyon.Ising.fusion]
  · obtain ⟨b, hb⟩ := h
    have h1 := ising.sum_card_V_mul_qdim Anyon.Ising.σ b
    simp only [fun c => (hb c).1, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, qdim_vacuum] at h1
    have h2 : ising.qdim Anyon.Ising.σ = √2 := by rw [qdim_ising, if_pos rfl]
    nlinarith [one_le_qdim ising b, Real.one_lt_sqrt_two]

universe u

/-- A fusion theory is pointed exactly when the category it describes is pointed: every simple
object is invertible for the tensor product. -/
theorem isPointed_iff_tensorCat {N : Type u} [Fintype N] [DecidableEq N] (U : FusionTheory N) :
    IsPointed U ↔ TensorCat.IsPointed U.Obj :=
  isPointed_iff_isPointed_obj U

/-- The category of the semions is pointed and that of the Fibonacci theory is not. -/
theorem isPointed_obj_semion :
    TensorCat.IsPointed semion.Obj ∧ ¬ TensorCat.IsPointed fibonacci.Obj :=
  ⟨(isPointed_iff_tensorCat semion).1 isPointed_semion,
    fun h => not_isPointed_fibonacci ((isPointed_iff_tensorCat fibonacci).2 h)⟩

end IsPointedTest

end LatticeConjectures
