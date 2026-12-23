/-
The duals of bimodules over a pair of commutative algebras.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Dual

/-!
# Duals of bimodules over a pair

In a braided category with right duals every bimodule over two commutative Δ-separable Frobenius
algebras has a right dual for the product over both algebras: the dual object, acted on so that
the evaluation is balanced.

* `DefectTQFT.BimodulesOverPair.rightRigidCategory`: these duals.
-/

universe v u

namespace DefectTQFT.BimodulesOverPair

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] [RightRigidCategory E] {A B : E} [FrobeniusObj A] [FrobeniusObj B]
  [IsCommMonObj A] [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)

/-- The right duals of bimodules over a pair: the dual object, on which `A` passes over and `B`
under to act on the bimodule, with the coevaluation that sends the product of the units to that of
`E` and the evaluation whose composite with the counits is that of `E`. -/
noncomputable instance rightRigidCategory : RightRigidCategory (BimodulesOverPair hA hB) where
  rightDual X :=
    { rightDual := pairDual ((bimod hA hB).obj X)
      exact := dualPairing hA hB ((bimod hA hB).obj X) }

end DefectTQFT.BimodulesOverPair
