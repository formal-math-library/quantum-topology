/-
A relation that is reflexive at zero, changes sign and adds is the graph of a relative grading.
-/
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.Archimedean
import Mathlib.Tactic.Ring

/-!
# Relative gradings from their laws

A relation `deg x y m` on pairs of generators and integers that contains zero on the diagonal,
changes sign when the pair is exchanged and adds is the graph of a relative grading: on each part
of generators it is the difference of one integer function modulo one number.

## Main results

* `FloerAnalysis.exists_grading_of_laws`: the function, the parts and the moduli.
-/

namespace FloerAnalysis

/-- A relation with the three laws of a relative degree is given by parts, a modulus constant on
each part and an integer function, congruences being taken modulo the modulus. -/
theorem exists_grading_of_laws {G : Type*} {deg : G → G → ℤ → Prop} (hself : ∀ x, deg x x 0)
    (hsymm : ∀ x y m, deg x y m → deg y x (-m))
    (hadd : ∀ x y z m n, deg x y m → deg y z n → deg x z (m + n)) :
    ∃ (part : Setoid G) (δ : G → ℕ) (gr : G → ℤ),
      (∀ x y, part x y → δ x = δ y) ∧
        ∀ x y m, deg x y m ↔ part x y ∧ m ≡ gr x - gr y [ZMOD δ x] := by
  classical
  let part : Setoid G :=
    ⟨fun x y => ∃ m, deg x y m, fun x => ⟨0, hself x⟩,
      fun {x y} ⟨m, h⟩ => ⟨-m, hsymm x y m h⟩,
      fun {x y z} ⟨m, h⟩ ⟨n, h'⟩ => ⟨m + n, hadd x y z m n h h'⟩⟩
  let rep : Quotient part → G := Quotient.out
  have hrep : ∀ x, part x (rep ⟦x⟧) := fun x => part.symm (Quotient.mk_out x)
  -- the integers that are degrees of a representative over itself
  let period : G → AddSubgroup ℤ := fun r =>
    { carrier := {m | deg r r m}
      zero_mem' := hself r
      add_mem' := fun h h' => hadd r r r _ _ h h'
      neg_mem' := fun h => hsymm r r _ h }
  choose a ha using fun r => Int.subgroup_cyclic (period r)
  choose gr hgr using hrep
  have hsame : ∀ x y, part x y → rep ⟦x⟧ = rep ⟦y⟧ := fun x y h => by rw [Quotient.sound h]
  refine ⟨part, fun x => (a (rep ⟦x⟧)).natAbs, gr, fun x y h => by simp only [hsame x y h],
    fun x y m => ?_⟩
  have hmem : ∀ k : ℤ, deg (rep ⟦x⟧) (rep ⟦x⟧) k ↔ a (rep ⟦x⟧) ∣ k := fun k => by
    rw [← Int.mem_zmultiples_iff, AddSubgroup.zmultiples_eq_closure, ← ha]
    rfl
  constructor
  · refine fun h => ⟨⟨m, h⟩, ?_⟩
    have h2 := hgr y
    rw [← hsame x y ⟨m, h⟩] at h2
    have h3 := hadd _ _ _ _ _ (hadd _ _ _ _ _ (hsymm _ _ _ (hgr x)) h) h2
    rw [Int.modEq_comm, Int.modEq_iff_dvd, Int.natAbs_dvd]
    rw [show m - (gr x - gr y) = -gr x + m + gr y by ring]
    exact (hmem _).1 h3
  · rintro ⟨hxy, hm⟩
    have h2 := hsymm _ _ _ (hgr y)
    rw [← hsame x y hxy] at h2
    rw [Int.modEq_comm, Int.modEq_iff_dvd, Int.natAbs_dvd] at hm
    have h3 := hadd _ _ _ _ _ (hadd _ _ _ _ _ (hgr x) ((hmem _).2 hm)) h2
    rwa [show gr x + (m - (gr x - gr y)) + -gr y = m by ring] at h3

end FloerAnalysis
