/-
The classes of the units of two cables of the great circle.
-/
import Canon.Lemmas.Lasagna.ConstantTheory
import Canon.Lemmas.Lasagna.DottedAnnulus
import Canon.FurtherNotions.CableColimit

/-!
# The units of the cables of the great circle

In the rank-one theory an annulus that is born along the great circle takes the unit of no parallels
to that of a pair of opposite ones.

## Main results

* `AdditionalLemmas.CableClass.exists_pair_constantTheory`: these two units have one class.
-/

noncomputable section

open scoped Manifold ContDiff DirectSum
open Metric Lasagna ConstantTheory FurtherNotions.cableColimit

namespace AdditionalLemmas.CableClass

/-- The unit of the unknot is a dot. -/
theorem isDot_scalar_one : (constantTheory ℚ).IsDot
    (scalar ℚ _ 1 : (constantTheory ℚ).space roundUnknot (0, ((1 : ℕ) : ℤ) - 1)) := by
  intro E _ Z _
  refine (of_scalar_prod (degree_one E.surface _) fun _ : Unit => scalar ℚ _ 1).trans (Eq.trans ?_
    (of_scalar_prod (degree_one Z.surface _) fun e : Empty => e.elim).symm)
  rw [Fintype.prod_unique, Fintype.prod_empty]
  exact congrArg _ (congrArg _ (coefficient_scalar ℚ 1))

/-- In the colimit of the cables of the great circle, in the rank-one theory, the unit of no
parallels and that of a pair of opposite parallels have one class. -/
theorem exists_pair_constantTheory : ∃ k k' : Index ∅ (0 : Fin 1 → ℤ),
    k.1 = DottedAnnulus.noCopy ∧ k'.1 = DottedAnnulus.onePair ∧
      (Submodule.Quotient.mk (of (constantTheory ℚ) DottedAnnulus.T k 0 (scalar ℚ 0 1)) :
        _ ⧸ Submodule.span ℚ (relators (constantTheory ℚ) DottedAnnulus.T ∅ 0)) =
      Submodule.Quotient.mk (of (constantTheory ℚ) DottedAnnulus.T k' 0 (scalar ℚ 0 1)) := by
  let A := constantTheory ℚ
  let T := DottedAnnulus.T
  let k : Index ∅ (0 : Fin 1 → ℤ) := ⟨DottedAnnulus.noCopy, by simp, by simp⟩
  have hi : (0 : Fin 1) ∉ (∅ : Finset (Fin 1)) := Finset.notMem_empty 0
  refine ⟨k, k.addPair hi, rfl, rfl, ?_⟩
  obtain ⟨E, hE, -⟩ := DottedAnnulus.exists_isDottedAnnulus
  have hr := (Submodule.Quotient.eq (Submodule.span ℚ (relators A T ∅ 0))).2
    (Submodule.subset_span
      (Or.inr ⟨k, 0, hi, E, 0, scalar ℚ 0 1, hE, Or.inl ⟨_, isDot_scalar_one, rfl⟩⟩))
  refine hr.trans (congrArg Submodule.Quotient.mk ?_)
  have key : ∀ (q : ℤ × ℤ) (r : ℚ), q = 0 → r = 1 →
      of A T (k.addPair hi) q (scalar ℚ q r) = of A T (k.addPair hi) 0 (scalar ℚ 0 1) := by
    rintro q r rfl rfl
    rfl
  let w : ∀ b : Option Unit, Line ℚ (b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => 0) := fun b =>
    match b with
    | none => scalar ℚ _ 1
    | some () => scalar ℚ 0 1
  refine key _ (∏ b, coefficient ℚ _ (w b))
    ((degree_one E.surface _).trans (by simp [Fintype.sum_option])) ?_
  rw [Fintype.prod_option, Fintype.prod_unique]
  exact (congrArg₂ (· * ·) (coefficient_scalar ℚ 1) (coefficient_scalar ℚ 1)).trans (one_mul _)

end AdditionalLemmas.CableClass

end
