import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Defs

/-!
# The chain of stages

When at every codimension the bordisms with one more straight wall are a deformation of those
with straight walls below it, the straight bordisms are a deformation of all.

## Main results

* `CobordismSingularities.Extend.isWeakEquivalence_straightSub_ι`
-/

open CategoryTheory Simplicial HigherBord HigherCat

namespace CobordismSingularities.Extend

variable {n k : ℕ} (X : SingularityShape n k) (m : SegalGamma)
  (K : (Fin n → SimplexCategory)ᵒᵖ)

/-- Straight walls below a larger codimension are straight below a smaller one. -/
theorem straightSub_le {a b : ℕ} (h : a ≤ b) : straightSub X m K b ≤ straightSub X m K a :=
  fun _ _ hp i j β hi => hp i j β (hi.trans_le h)

/-- The bordisms with straight walls below `a + 1` are those with one more straight wall among
those with straight walls below `a`. -/
noncomputable def nextIso (a : ℕ) :
    (straightSub X m K (a + 1) : SSet.{0}) ≅ (nextSub X m K a : SSet.{0}) where
  hom := SSet.Subcomplex.lift (SSet.Subcomplex.homOfLE (straightSub_le X m K a.le_succ)) (by
    rintro L _ ⟨p, rfl⟩
    exact p.2)
  inv := SSet.Subcomplex.lift ((nextSub X m K a).ι ≫ (straightSub X m K a).ι) (by
    rintro L _ ⟨p, rfl⟩
    exact p.2)

/-- The chain of the first `a` stages. -/
theorem isWeakEquivalence_straightSub_ι
    (h : ∀ i : Fin k, IsWeakEquivalence (nextSub X m K i).ι) {a : ℕ} (ha : a ≤ k) :
    IsWeakEquivalence (straightSub X m K a).ι := by
  induction a with
  | zero =>
    rw [straightSub_zero, ← SSet.Subcomplex.topIso_hom]
    exact isWeakEquivalence_of_isIso _
  | succ a ih =>
    rw [show (straightSub X m K (a + 1)).ι =
      (nextIso X m K a).hom ≫ (nextSub X m K a).ι ≫ (straightSub X m K a).ι from rfl]
    exact (isWeakEquivalence_of_isIso _).comp
      ((h ⟨a, ha⟩).comp (ih (Nat.le_of_succ_le ha)))

end CobordismSingularities.Extend
