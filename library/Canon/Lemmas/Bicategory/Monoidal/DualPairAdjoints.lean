import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.Lemmas.Bicategory.Monoidal.CuspExchange
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Reversing a dual pair by adjoints

If the evaluation and the coevaluation of a dual pair `(L, R)` have left adjoints, these form a
dual pair `(R, L)`: each zigzag of the adjoints is left adjoint to a zigzag of the pair, so is
isomorphic to the identity. A right dual is then a left dual as well.

## Main results

* `CategoryTheory.Bicategory.MonoidalBicategory.DualPair.reverse`: the reversed pair.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace MonoidalBicategory

variable {M : MonoidalBicategory B}

/-- The left unitor is left adjoint to its inverse. -/
def lAdjunction (X : B) : M.tensorUnit.lApp X ⊣ M.lInv X :=
  Equivalence.appAdjunction M.tensorUnit.leftUnitor X

/-- The right unitor is left adjoint to its inverse. -/
def rAdjunction (X : B) : M.tensorUnit.rApp X ⊣ M.rInv X :=
  Equivalence.appAdjunction M.tensorUnit.rightUnitor X

/-- The inverse left unitor is left adjoint to the left unitor. -/
def lInvAdjunction (X : B) : M.lInv X ⊣ M.tensorUnit.lApp X :=
  Equivalence.appAdjunction M.tensorUnit.leftUnitor.symm X

/-- The inverse right unitor is left adjoint to the right unitor. -/
def rInvAdjunction (X : B) : M.rInv X ⊣ M.tensorUnit.rApp X :=
  Equivalence.appAdjunction M.tensorUnit.rightUnitor.symm X

/-- **The reversed pair**, of left adjoints of the evaluation and the coevaluation. -/
def DualPair.reverse (P : M.DualPair) {e : M.tensorUnit.unit ⟶ M.tensorObj P.left P.right}
    (he : e ⊣ P.ev) {c : M.tensorObj P.right P.left ⟶ M.tensorUnit.unit} (hc : c ⊣ P.coev) :
    M.DualPair where
  left := P.right
  right := P.left
  ev := c
  coev := e
  cuspLeft := (conjugateIsoEquiv (Adjunction.id _) ((rInvAdjunction P.right).comp <|
      (M.tensorAdjunction (Adjunction.id _) he).comp <|
      (M.assocInvAdjunction P.right P.left P.right).comp <|
      (M.tensorAdjunction hc (Adjunction.id _)).comp (lAdjunction P.right))).symm
      (P.cuspRight.symm ≪≫ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm)
  cuspRight := (conjugateIsoEquiv (Adjunction.id _) ((lInvAdjunction P.left).comp <|
      (M.tensorAdjunction he (Adjunction.id _)).comp <|
      (M.assocAdjunction P.left P.right P.left).comp <|
      (M.tensorAdjunction (Adjunction.id _) hc).comp (rAdjunction P.left))).symm
      (P.cuspLeft.symm ≪≫ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm)

/-- When all 1-morphisms have adjoints, every object with a right dual has it as a left dual
also. -/
theorem DualPair.exists_reverse_of_hasAdjoints (P : M.DualPair)
    (h : ∀ {a b : B} (f : a ⟶ b), HasAdjoints f) :
    ∃ Q : M.DualPair, Q.left = P.right ∧ Q.right = P.left := by
  obtain ⟨⟨c, ⟨hc⟩⟩, -⟩ := And.symm (h P.coev)
  obtain ⟨⟨e, ⟨he⟩⟩, -⟩ := And.symm (h P.ev)
  exact ⟨P.reverse he hc, rfl, rfl⟩

end MonoidalBicategory

end CategoryTheory.Bicategory

end
