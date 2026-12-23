/-
Framed field theories of finite conformal nets: statement.
-/
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFun
import Canon.StatementNotions.MonoidalPseudofunctor
import Canon.StatementNotions.Triequivalence
import Canon.StatementNotions.Trifunctor.HomotopyPseudofunctor
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory

/-!
# Framed field theories of finite conformal nets

A finite conformal net is the value at the point of a framed local field theory in dimension
three, once the 3-category of conformal nets is given by a symmetric monoidal complete 3-fold Segal
space.

* `FieldTheoryResults.ConformalNets.exists_framedFieldTheory`: the statement.
-/

namespace FieldTheoryResults.ConformalNets

open CategoryTheory Simplicial Opposite HigherCat HigherBord StatementNotions

/-- **Framed field theories of finite conformal nets** (Bartels, Douglas and Henriques). Let `C` be
the symmetric monoidal 3-category of finite conformal nets, defects, sectors and intertwiners with
the spatial tensor product, a dicategory object in symmetric monoidal categories. Suppose that the
framed cobordism hypothesis applies to it. That is, `C` is given by a symmetric monoidal complete
3-fold Segal space `T`: there is an equivalence `E` from the tricategory of `T` to that of `C` which
is monoidal on homotopy 2-categories, so that it respects the unit and the products of nets and of
defects. Let `A` be a finite conformal net, a finite direct sum of irreducible conformal nets of
finite μ-index. Then some symmetric monoidal functor from the 3-framed bordisms to `T` has at the
positively framed point a value that is equivalent to `A` under `E`, and any two such functors are
equivalent: they lie in one path component of the space of these functors.

Catalogue: qt-thm-w-conformal-nets-of-finite-index-give-framed-fully

First proved or stated (we believe): Bartels, Douglas, Henriques (2019), Conformal nets V: dualizability.
See more: bdh-conformal-nets-v p.34
See more: bdh-conformal-nets-v p.10
Convention: `C` is any version of CN (one exists: `exists_symmetricMonoidalDicategory`), `T` any small symmetric monoidal model as in footnote 1; bordisms of Calaque and Scheimbauer, uncompleted; theories: coherent symmetric monoidal maps; the zero net is allowed. -/
theorem exists_framedFieldTheory {S : SpatialTensor} {O : Operations}
    {C : Dicategory ConcreteTwoCategory.smc.{1, 0}} (hS : HasNetTensorCells S C.toCells)
    (hO : IsNetsDicategory O C.toTransformations)
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hT : IsSymmetricMonoidalComplete T)
    {hV : ∀ m, IsNFoldSegal (T.obj m)}
    {E : Trifunctor (homotopyTricategory (hV (1 : ℕ))) C.tricategory} (hE : E.IsTriequivalence)
    (hM : IsMonoidalPseudofunctor (homotopyWeakMonoid hT.1) (HomotopyTwoCategory.delooping C)
      E.homotopyPseudofunctor)
    (A : FiniteNet) (a : C.tricategory.Obj) (ha : HEq a A) :
    (∃ Z : (symmMonoidalFun (PBordFrGamma 3 3) T).Obj,
        AreEquivalent (E.obj ((PBordFrGamma.evalPoint 3 T).app (op ⦋0⦌) Z)) a) ∧
      ∀ Z Z' : (symmMonoidalFun (PBordFrGamma 3 3) T).Obj,
        AreEquivalent (E.obj ((PBordFrGamma.evalPoint 3 T).app (op ⦋0⦌) Z)) a →
          AreEquivalent (E.obj ((PBordFrGamma.evalPoint 3 T).app (op ⦋0⦌) Z')) a →
            SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma 3 3) T).core) Z =
              SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma 3 3) T).core) Z' :=
  sorry

end FieldTheoryResults.ConformalNets
