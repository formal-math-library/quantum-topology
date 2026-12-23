import Canon.Lemmas.ComplementaryLemmas.AlgebraCoproducts.AlgebraFibre
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.Operators.ColourSquares

/-!
# Evaluation of algebras in the pointwise tensor product

Evaluation at `⟨1⟩` is a symmetric monoidal functor from the commutative algebras with their
pointwise tensor product to the given symmetric monoidal infinity-category. On a commutative algebra
it gives the underlying object.

## Main definitions and results

* `ComplementaryLemmas.AlgebraCoproducts.evalOne`
* `ComplementaryLemmas.AlgebraCoproducts.isSymmetricMonoidalFunctor_evalOne`
* `ComplementaryLemmas.AlgebraCoproducts.algebraFibre_evalOne`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FieldTheoryResults.DefectTriple
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.AlgebraCoproducts

variable (C : SymmetricMonoidalInfinityCategory.{u})

theorem lift_one_smash {X : SSet.{u}} (p : X ⟶ NFin.{u}) :
    lift (SSet.const (NFin.pt.{u} 1)) p ≫ smash = p := by
  have h := congrArg (lift (stdSimplex.isTerminalObj₀.from X) (𝟙 X) ≫ ·) (smashProj_pointOne p)
  refine Eq.trans ?_ (h.trans (by simp))
  simp [smashProj]

/-- Evaluation at `⟨1⟩`, that is, the underlying objects of commutative algebras. -/
def evalOne : (algebraCategory C).total ⟶ C.total :=
  lift (SSet.const (NFin.pt 1)) (markedPowers C.proj smash inertEdges).ι ≫
    powers.eval C.proj smash

theorem evalOne_comp : evalOne C ≫ C.proj = (algebraCategory C).proj := by
  have h : (lift (SSet.const (NFin.pt 1)) (markedPowers C.proj smash inertEdges).ι ≫
      powers.eval C.proj smash) ≫ C.proj = markedPowers.proj C.proj smash inertEdges := by
    rw [Category.assoc, powers.eval_comp, lift_whiskerLeft_assoc, lift_one_smash]
    rfl
  exact h

theorem isSymmetricMonoidalFunctor_evalOne :
    SymmetricMonoidalInfinityCategory.IsSymmetricMonoidalFunctor (algebraCategory C) C
      (evalOne C) := by
  refine ⟨evalOne_comp C, fun e he => ?_⟩
  have h := (isCoCartesianEdge_markedPowers_iff C.isSymmetricMonoidal.isCoCartesianFibration e).1 he
    (NFin.pt 1)
  refine Eq.mp (congrArg (fun y => IsCoCartesianEdge C.proj
    ((powers.eval C.proj smash).app (op ⦋1⦌) (y, e.1))) ?_) h
  exact (const_app_one (A := (algebraCategory C).total) (NFin.pt.{u} 1) e).symm

theorem commutativeAlgebraForget_ι :
    commutativeAlgebraForget C.proj ≫ (underlying C.proj).ι =
      lift (SSet.const (NFin.pt 1)) (𝟙 _) ≫ value C := by
  have h : commutativeAlgebraForget C.proj ≫ (underlying C.proj).ι =
      (operadAlgebras (𝟙 NFin.{u}) C.proj).ι ≫ evalVertex C.total (NFin.pt 1) :=
    Subcomplex.lift_ι _ _
  refine h.trans ?_
  rw [value, uncurry_eq, lift_whiskerLeft_assoc, evalVertex, comp_lift_assoc, comp_const]
  rfl

theorem algebraFibre_evalOne :
    algebraFibre C ≫ underlyingMap (evalOne C) (evalOne_comp C) =
      commutativeAlgebraForget C.proj := by
  rw [← cancel_mono (underlying C.proj).ι, Category.assoc, underlyingMap_ι,
    reassoc_of% algebraFibre_ι C, commutativeAlgebraForget_ι]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun A => ?_
  refine (eval_algebraFamily C _ ((A, (SSet.const (NFin.pt.{u} 1) :
      (commutativeAlgebras C.proj : SSet.{u}) ⟶ NFin.{u}).app d A) :
    ((commutativeAlgebras C.proj : SSet.{u}) ⊗ NFin.{u}).obj d)).trans ?_
  exact congrArg (fun y => (value C).app d (y, A)) (smash_app_const_one C _ A)

end ComplementaryLemmas.AlgebraCoproducts
