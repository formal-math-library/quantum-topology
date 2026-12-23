/-
Tests for the signed crossing count of two colours.
-/
import Canon.Braid.ExponentSum
import Canon.Export.FiniteType.CrossingCount
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.ReshetikhinTuraev.LinkingMatrix

/-!
# Tests for crossing counts

Every word of a braid gives the count; values on generators, inverses and products; colours follow
the strands; one colour gives the exponent sum; two components of the Hopf link have twice their
linking number.
-/

namespace Export.CrossingCountSanity

open Braid Braid.BraidGroup

variable {n : ℕ} {κ : Type*}

/-- The count is read off any word of the braid. -/
theorem crossingCount_mk [DecidableEq κ] (w : List (Fin (n - 1) × Bool)) (f : Fin n → κ)
    (z : Sym2 κ) : crossingCount (mk n (FreeGroup.mk w)) f z =
      weightedExponent (fun x y => if s(x, y) = z then 1 else 0) w f := by
  unfold crossingCount
  rw [weightedExponent_congr _ (w' := w) (by
    rw [FreeGroup.mk_toWord]; exact (mk_surjective n _).choose_spec) f]
  congr 1
  funext x y
  split_ifs <;> rfl

/-- The trivial braid has no crossings. -/
theorem crossingCount_one (f : Fin n → κ) (z : Sym2 κ) : crossingCount 1 f z = 0 := by
  classical
  rw [show (1 : BraidGroup n) = mk n (FreeGroup.mk []) from (map_one (mk n)).symm,
    crossingCount_mk, weightedExponent_nil]

/-- A generator counts one for the colours of its two strands and nothing for other pairs. -/
theorem crossingCount_σ [DecidableEq κ] (i : Fin (n - 1)) (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount (σ i) f z =
      if s(f ⟨i.val, by omega⟩, f ⟨i.val + 1, by omega⟩) = z then 1 else 0 := by
  rw [show σ i = mk n (FreeGroup.mk [(i, true)]) from (mk_of i).symm, crossingCount_mk,
    weightedExponent_cons, weightedExponent_nil]
  simp

/-- The inverse of a generator counts minus one. -/
theorem crossingCount_σ_inv [DecidableEq κ] (i : Fin (n - 1)) (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount (σ i)⁻¹ f z =
      if s(f ⟨i.val, by omega⟩, f ⟨i.val + 1, by omega⟩) = z then -1 else 0 := by
  rw [show (σ i)⁻¹ = mk n (FreeGroup.mk [(i, false)]) by rw [← mk_of, ← map_inv]; rfl,
    crossingCount_mk, weightedExponent_cons, weightedExponent_nil, Sym2.eq_swap]
  split_ifs <;> simp_all

/-- In a product the second factor sees the colours carried through the first. -/
theorem crossingCount_mul (a b : BraidGroup n) (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount (a * b) f z = crossingCount a f z + crossingCount b (f ∘ toPerm n a) z := by
  classical
  obtain ⟨x, rfl⟩ := mk_surjective n a
  obtain ⟨y, rfl⟩ := mk_surjective n b
  rw [← map_mul, ← FreeGroup.mk_toWord (x := x), ← FreeGroup.mk_toWord (x := y),
    FreeGroup.mul_mk, crossingCount_mk, crossingCount_mk, crossingCount_mk,
    weightedExponent_append, strandPerm_eq_toPerm_inv, inv_inv]

/-- Value: two strands that make a positive full twist have count `2`. -/
theorem crossingCount_fullTwist :
    crossingCount (mk 2 (FreeGroup.mk [(0, true), (0, true)])) (id : Fin 2 → Fin 2) s(0, 1) = 2 := by
  rw [crossingCount_mk]
  decide

/-- Value: a negative full twist has count `-2`. -/
theorem crossingCount_fullTwist_inv :
    crossingCount (mk 2 (FreeGroup.mk [(0, false), (0, false)])) (id : Fin 2 → Fin 2) s(0, 1) =
      -2 := by
  rw [crossingCount_mk]
  decide

/-- The colours follow the strands: in `σ₀ σ₁` the first strand crosses both others and these two
do not meet. -/
theorem crossingCount_follows_strands :
    crossingCount (mk 3 (FreeGroup.mk [(0, true), (1, true)])) (id : Fin 3 → Fin 3) s(0, 2) = 1 ∧
      crossingCount (mk 3 (FreeGroup.mk [(0, true), (1, true)])) (id : Fin 3 → Fin 3) s(1, 2) =
        0 := by
  rw [crossingCount_mk, crossingCount_mk]
  decide

/-- In the positive half twist of three strands every pair of strands crosses once. -/
theorem crossingCount_halfTwist :
    crossingCount (mk 3 (FreeGroup.mk [(0, true), (1, true), (0, true)])) (id : Fin 3 → Fin 3)
        s(0, 1) = 1 ∧
      crossingCount (mk 3 (FreeGroup.mk [(0, true), (1, true), (0, true)])) (id : Fin 3 → Fin 3)
        s(0, 2) = 1 ∧
      crossingCount (mk 3 (FreeGroup.mk [(0, true), (1, true), (0, true)])) (id : Fin 3 → Fin 3)
        s(1, 2) = 1 := by
  rw [crossingCount_mk, crossingCount_mk, crossingCount_mk]
  decide

/-- A crossing of two strands of one colour does not count for a pair of two colours. -/
theorem crossingCount_same_colour :
    crossingCount (mk 2 (FreeGroup.mk [(0, true)])) (fun _ => 0 : Fin 2 → Fin 2) s(0, 1) = 0 := by
  rw [crossingCount_mk]
  decide

/-- With a single colour the count is the exponent sum. -/
theorem crossingCount_const (β : BraidGroup n) (x : κ) :
    crossingCount β (fun _ => x) s(x, x) = (exponentSum n β).toAdd := by
  classical
  obtain ⟨w, rfl⟩ := mk_surjective n β
  have hσ : ∀ i : Fin (n - 1), exponentSum n (σ i) = Multiplicative.ofAdd 1 := fun i =>
    lift_σ _ _ _ i
  induction w using FreeGroup.induction_on with
  | C1 => simp [crossingCount_one]
  | of i => rw [mk_of, crossingCount_σ, if_pos rfl, hσ, toAdd_ofAdd]
  | inv_of i _ =>
    rw [map_inv, mk_of, crossingCount_σ_inv, if_pos rfl, map_inv, toAdd_inv, hσ, toAdd_ofAdd]
  | mul a b ha hb =>
    rw [map_mul, crossingCount_mul, show (fun _ : Fin n => x) ∘ toPerm n (mk n a) = fun _ => x
      from rfl, ha, hb, map_mul, toAdd_mul]

/-- Two components of the closed positive full twist have as count twice their linking number. -/
theorem crossingCount_hopf :
    crossingCount (mk 2 (FreeGroup.mk [(0, true), (0, true)])) (id : Fin 2 → Fin 2) s(0, 1) =
      2 * ReshetikhinTuraev.linkingMatrix ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
        (ReshetikhinTuraev.Component.mk _ 0) (ReshetikhinTuraev.Component.mk _ 1) := by
  rw [crossingCount_mk]
  decide

end Export.CrossingCountSanity
