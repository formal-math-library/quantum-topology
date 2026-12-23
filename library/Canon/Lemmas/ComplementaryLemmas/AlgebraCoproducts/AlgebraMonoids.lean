import Canon.Lemmas.ComplementaryLemmas.AlgebraCoproducts.AlgebraFamily
import Canon.Lemmas.InfinityCat.Operators.Retract
import Canon.Lemmas.InfinityCat.PresentableAlgebras.Quasicategories
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic

/-!
# The multiplication of a commutative algebra as a map of commutative algebras

In the homotopy category of commutative algebras every object is a commutative monoid for the
pointwise tensor product, naturally. The multiplication of the unit algebra is invertible.

## Main definitions and results

* `ComplementaryLemmas.AlgebraCoproducts.algebraMonoids`
* `ComplementaryLemmas.AlgebraCoproducts.isIso_mul_of_isCoCartesianEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FieldTheoryResults.DefectTriple
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.AlgebraCoproducts

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The homotopy category of commutative algebras. -/
abbrev HoAlgebras : Type u :=
  ((truncation 2).obj (commutativeAlgebras C.proj : SSet.{u})).HomotopyCategory

/-- The edge of an algebra and a map of pointed finite sets. -/
def pairEdge (A : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌) {a b : FinPtd.{u}} (φ : a ⟶ b) :
    Edge (X := (commutativeAlgebras C.proj : SSet.{u}) ⊗ NFin.{u})
      (A, (nerveEquiv (C := FinPtd.{u})).symm a) (A, (nerveEquiv (C := FinPtd.{u})).symm b) :=
  Edge.mk ((commutativeAlgebras C.proj : SSet.{u}).σ 0 A, ComposableArrows.mk₁ φ)
    (Prod.ext (Edge.id A).src_eq (nerve.edgeMk φ).src_eq)
    (Prod.ext (Edge.id A).tgt_eq (nerve.edgeMk φ).tgt_eq)

theorem pairEdge_comp (A : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌) {a b : FinPtd.{u}}
    (φ : a ⟶ b) :
    (algebraCategory C).proj.app _ ((pairEdge C A φ).map (algebraFamily C)).edge =
      ComposableArrows.mk₁ φ :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (algebraFamily_comp C) (op ⦋1⦌))
    (((commutativeAlgebras C.proj : SSet.{u}).σ 0 A, ComposableArrows.mk₁ φ) :
      ((commutativeAlgebras C.proj : SSet.{u}) ⊗ NFin.{u}) _⦋1⦌) :)

instance quasicategory_commutativeAlgebras_proj :
    Quasicategory (commutativeAlgebras C.proj : SSet.{u}) :=
  have : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  quasicategory_commutativeAlgebras

theorem isHomLift_hoFamily_map {A B : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌} (e : Edge A B)
    (a : FinPtd.{u}) :
    (homotopyIndex (algebraCategory C).proj).IsHomLift (𝟙 a)
      (((hoFamily C).map (HomotopyCategory.homMk e.toTruncated)).app a) := by
  let E : Edge (X := (commutativeAlgebras C.proj : SSet.{u}) ⊗ NFin.{u})
      (A, (nerveEquiv (C := FinPtd.{u})).symm a) (B, (nerveEquiv (C := FinPtd.{u})).symm a) :=
    Edge.mk (e.edge, NFin.{u}.σ 0 (nerveEquiv.symm a))
      (Prod.ext e.src_eq (Edge.id (X := NFin.{u}) (nerveEquiv.symm a)).src_eq)
      (Prod.ext e.tgt_eq (Edge.id (X := NFin.{u}) (nerveEquiv.symm a)).tgt_eq)
  refine isHomLift_homMk (Operators.projNerve (algebraCategory C)) (E.map (algebraFamily C)) (𝟙 a)
    ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (algebraFamily_comp C) (op ⦋1⦌))
    ((e.edge, NFin.{u}.σ 0 (nerveEquiv.symm a)) :
      ((commutativeAlgebras C.proj : SSet.{u}) ⊗ NFin.{u}) _⦋1⦌) :).trans ?_
  exact nerve.σ₀_mk₀_eq a

/-- A map of pointed finite sets gives a universal arrow if its smash products do. -/
theorem isStronglyCocartesian_hoFamily_obj_map (A : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌)
    {a b : FinPtd.{u}} (φ : a ⟶ b) (h : ∀ x : NFin.{u} _⦋0⦌, IsCoCartesianEdge C.proj
      ((algebraSection C.proj A).app _
        (smash.app _ (NFin.{u}.σ 0 x, ComposableArrows.mk₁ φ)))) :
    (homotopyIndex (algebraCategory C).proj).IsStronglyCocartesian φ
      (((hoFamily C).obj (HomotopyCategory.mk A)).map φ) :=
  IsCoCartesianEdge.isStronglyCocartesian_homMk (p := Operators.projNerve (algebraCategory C))
    (e := (pairEdge C A φ).map (algebraFamily C))
    (isCoCartesianEdge_algebraFamily C A (ComposableArrows.mk₁ φ) h) φ (pairEdge_comp C A φ)

/-- The multiplications of commutative algebras. -/
def algebraMonoids : MonoidFamily (HoAlgebras C) (homotopyIndex (algebraCategory C).proj) where
  functor := hoFamily C
  isHomLift Z {a b} φ := by
    obtain ⟨A, rfl⟩ := HomotopyCategory.mk_surjective Z
    exact isHomLift_homMk (Operators.projNerve (algebraCategory C))
      ((pairEdge C A φ).map (algebraFamily C)) φ (pairEdge_comp C A φ)
  isHomLift_app {Z W} f a := by
    obtain ⟨A, rfl⟩ := HomotopyCategory.mk_surjective Z
    obtain ⟨B, rfl⟩ := HomotopyCategory.mk_surjective W
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
    exact isHomLift_hoFamily_map C e a
  isStronglyCocartesian Z n i := by
    obtain ⟨A, rfl⟩ := HomotopyCategory.mk_surjective Z
    refine isStronglyCocartesian_hoFamily_obj_map C A _ fun x =>
      ((isOperadMap_algebraSection C.proj A).2 _ ⟨?_, isCoCartesianEdge_id _⟩).2
    exact isInertEdge_smashProj _ _ _ _ (isInertEdge_σ x) (NFin.isInertEdge_rho n i)

/-- The functor of the objects of the monoids of commutative algebras. -/
abbrev algebraColour : HoAlgebras C ⥤
    Operators.Colours (Operators.isOperatorCategory_homotopyIndex (algebraCategory C)) :=
  (algebraMonoids C).colour (Operators.isOperatorCategory_homotopyIndex (algebraCategory C))

/-- The multiplication of an algebra all whose structure maps are coCartesian is invertible. -/
theorem isIso_mul_of_isCoCartesianEdge (A : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌)
    (hA : ∀ e, IsCoCartesianEdge C.proj ((algebraSection C.proj A).app _ e)) :
    IsIso (((algebraMonoids C).naturalMonoids
      (Operators.isOperatorCategory_homotopyIndex (algebraCategory C))).mul
        (HomotopyCategory.mk A)) :=
  (algebraMonoids C).isIso_mul _ _ (Operators.isUniversalArrow_of_isStronglyCocartesian
    (isStronglyCocartesian_hoFamily_obj_map C A _ fun _ => hA _))

end ComplementaryLemmas.AlgebraCoproducts
