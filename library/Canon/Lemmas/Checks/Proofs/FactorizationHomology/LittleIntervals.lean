/-
Algebras on the line and algebras over the little intervals, up to equivalence.
-/
import Canon.Lemmas.FurtherNotions.LineAlgebras.Extension
import Canon.Lemmas.FurtherNotions.LineAlgebras.Models.AssociativeAlgebras

/-!
# `E₁`-algebras and the little intervals

A locally constant algebra on the disks of the line and an algebra over the ∞-operad of little
intervals both have values on the families of bounded intervals.  Comparing these values gives a
bijection between the equivalence classes of the two kinds of algebras.

## Main results

* `Checks.LineAlgebras.exists_equiv_littleIntervals`: the bijection.
-/

universe u

open CategoryTheory SSet Simplicial Set InfinityCat FactorizationHomology
open CatTransfer FurtherNotions.LineAlgebras

namespace Checks.LineAlgebras

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- **`E₁`-algebras are algebras over the little intervals.**  In a symmetric monoidal ∞-category
the equivalence classes of `E₁`-algebras are in bijection with the equivalence classes of algebras
over the ∞-operad of little intervals.  The classes of `B` and of `A` correspond exactly when `B`
and `A` have equivalent values on the families of bounded intervals. -/
theorem exists_equiv_littleIntervals (hq : IsSymmetricMonoidal q) :
    ∃ e : Quot (fun B B' : {B : (IntervalOp.{u} univ).1 ⟶ V // IsE1Algebra q B} =>
          AreNaturallyEquivalentOver q B.1 B'.1) ≃
        Quot (fun A A' : {A // IsOperadMap (LittleCubesOperad.liftProj.{u + 1} 1) q A} =>
          AreNaturallyEquivalentOver q A.1 A'.1),
      ∀ B A, e (Quot.mk _ B) = Quot.mk _ A ↔
        AreNaturallyEquivalentOver q (boxes ≫ B.1) (boxTupleToCubes 1 ≫ A.1) := by
  have hq' := hq.isCoCartesianFibration
  have := hq'.1
  choose f hf h using fun B : {B : (IntervalOp.{u} univ).1 ⟶ V // IsE1Algebra q B} =>
    exists_littleIntervalsAlgebra B.2
  have hA : Equivalence fun A A' : {A // IsOperadMap (LittleCubesOperad.liftProj.{u + 1} 1) q A} =>
      AreNaturallyEquivalentOver q A.1 A'.1 :=
    ⟨fun A => areNaturallyEquivalentOver_rfl A.1, fun h => areNaturallyEquivalentOver_symm hq' h,
      fun h h' => areNaturallyEquivalentOver_trans hq' h h'⟩
  have key : ∀ B (A : {A // IsOperadMap (LittleCubesOperad.liftProj.{u + 1} 1) q A}),
      Quot.mk _ ⟨f B, hf B⟩ = Quot.mk (fun A A' => AreNaturallyEquivalentOver q A.1 A'.1) A ↔
        AreNaturallyEquivalentOver q (boxes ≫ B.1) (boxTupleToCubes 1 ≫ A.1) := fun B A =>
    (hA.quot_mk_eq_iff _ _).trans
      ⟨fun e => areNaturallyEquivalentOver_trans hq' (areNaturallyEquivalentOver_symm hq' (h B))
        (areNaturallyEquivalentOver_comp_left _ e),
      fun e => areNaturallyEquivalentOver_of_boxTupleToCubes hq' (hf B) A.2
        (areNaturallyEquivalentOver_trans hq' (h B) e)⟩
  refine ⟨.ofBijective (Quot.lift (fun B => Quot.mk _ ⟨f B, hf B⟩) fun B B' e => (key B _).2
    (areNaturallyEquivalentOver_trans hq' (areNaturallyEquivalentOver_comp_left _ e)
      (areNaturallyEquivalentOver_symm hq' (h B')))) ⟨?_, ?_⟩, key⟩
  · rintro ⟨B⟩ ⟨B'⟩ e
    exact Quot.sound (areNaturallyEquivalentOver_of_boxes B.2 B'.2
      (areNaturallyEquivalentOver_trans hq' ((key B _).1 e) (h B')))
  · rintro ⟨A⟩
    obtain ⟨B, hB, e⟩ := exists_isE1Algebra hq A.2
    exact ⟨Quot.mk _ ⟨B, hB⟩, (key ⟨B, hB⟩ A).2 e⟩

end Checks.LineAlgebras
