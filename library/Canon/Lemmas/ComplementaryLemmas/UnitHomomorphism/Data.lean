/-
The cells of a homomorphism from the loops at the unit of a monoidal bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism.Comparison

/-!
# The cells of the homomorphism of loops at the unit

The loops at the unit of a monoidal bicategory, with the unitor as comparison of tensor products,
have cells for the associativity and the units.
-/

universe w v u

open CategoryTheory Bicategory DiscDeloop StatementNotions
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace ComplementaryLemmas.UnitHomomorphism

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- The unitor of the unit, used in both ways from a triple tensor product to the unit. -/
def assocCell : M.tensorHom (M.tensorUnit.lApp M.tensorUnit.unit) (𝟙 M.tensorUnit.unit) ≫
    M.tensorUnit.lApp M.tensorUnit.unit ≫ 𝟙 M.tensorUnit.unit ≅
    M.assocApp M.tensorUnit.unit M.tensorUnit.unit M.tensorUnit.unit ≫
      M.tensorHom (𝟙 M.tensorUnit.unit) (M.tensorUnit.lApp M.tensorUnit.unit) ≫
      M.tensorUnit.lApp M.tensorUnit.unit :=
  whiskerLeftIso _ (ρ_ _) ≪≫
    whiskerRightIso (M.tensorHomIso M.twoUnitors.unitorsIso (Iso.refl _) ≪≫
      M.twoUnitors.mu M.tensorUnit.unit M.tensorUnit.unit) _ ≪≫ α_ _ _ _

/-- The homomorphism of loops sends squares to trivial squares. -/
theorem mapSquare_loopFunctor {x : B} {p q r s : DiscDeloop PUnit.{1} (Loops x)} {f : p ⟶ q}
    {g : r ⟶ s} {k : p ⟶ r} {l : q ⟶ s} (n : f ≫ l ≅ k ≫ g)
    (hn : val (Loops x) n.hom = (0 : Loops x)) :
    (loopFunctor x).mapSquare n =
      StatementNotions.unitSquare (Iso.refl (𝟙 x)) (Iso.refl (𝟙 x)) (𝟙 x) := by
  ext
  have h : (loopFunctor x).map₂ n.hom = 𝟙 (𝟙 x) := congrArg Iso.hom hn
  have h' : ((loopFunctor x).mapSquare n).hom = (λ_ (𝟙 x)).hom ≫ 𝟙 (𝟙 x) ≫ (λ_ (𝟙 x)).inv :=
    congrArg (fun t => (λ_ (𝟙 x)).hom ≫ t ≫ (λ_ (𝟙 x)).inv) h
  rw [h']
  simp [unitSquare_hom, unitors_inv_equal]
  rfl

/-- The square of an identity at two identities consists of unitors. -/
theorem unitors_eq_unitSquare {x : B} :
    λ_ (𝟙 x) ≪≫ (ρ_ (𝟙 x)).symm ≪≫ whiskerLeftIso (𝟙 x) (Iso.refl (𝟙 x)) =
      StatementNotions.unitSquare (Iso.refl (𝟙 x)) (Iso.refl (𝟙 x)) (𝟙 x) := by
  ext
  simp [unitSquare_hom]

/-- The cells of the homomorphism of loops at the unit. -/
def loopData :
    MonoidalHomomorphismData (DiscDeloop.tensorUnit PUnit.{1} (Loops M.tensorUnit.unit))
      M.tensorUnit where
  toPseudofunctor := loopFunctor M.tensorUnit.unit
  χ := comparison M
  ι := Bicategory.Equivalence.id M.tensorUnit.unit
  ω _ _ _ := assocCell M
  ω_naturality := by
    intro _ _ _ _ _ _ f g h
    rw [mapSquare_loopFunctor _ rfl]
    exact assocCell_comparisonSquare (Iso.refl (𝟙 M.tensorUnit.unit))
      (Iso.refl (𝟙 M.tensorUnit.unit)) (Iso.refl (𝟙 M.tensorUnit.unit))
      (Iso.refl (𝟙 M.tensorUnit.unit)) (Iso.refl (𝟙 M.tensorUnit.unit))
      (Iso.refl (𝟙 M.tensorUnit.unit)) (Iso.refl (𝟙 M.tensorUnit.unit)) (assocCell M)
  γ _ := (λ_ _).symm ≪≫
    whiskerRightIso (M.tensorIdIso M.tensorUnit.unit M.tensorUnit.unit).symm _ ≪≫
    whiskerLeftIso _ (ρ_ _).symm
  γ_naturality := by
    intro _ _ f
    rw [mapSquare_loopFunctor _ rfl]
    refine Eq.trans ?_ (leftUnitCell_comparisonSquare (Iso.refl (𝟙 M.tensorUnit.unit))
      (Iso.refl (𝟙 M.tensorUnit.unit)) (Iso.refl (𝟙 M.tensorUnit.unit))
      (ι := 𝟙 M.tensorUnit.unit) (χ := M.tensorUnit.lApp M.tensorUnit.unit)
      (l := 𝟙 M.tensorUnit.unit) _)
    rw [← unitors_eq_unitSquare]
    rfl
  δ _ := whiskerRightIso (M.tensorIdIso M.tensorUnit.unit M.tensorUnit.unit) _ ≪≫ λ_ _ ≪≫ ρ_ _ ≪≫
    M.twoUnitors.unitorsIso
  δ_naturality := by
    intro _ _ f
    rw [mapSquare_loopFunctor _ rfl]
    refine (rightUnitCell_comparisonSquare (Iso.refl (𝟙 M.tensorUnit.unit))
      (Iso.refl (𝟙 M.tensorUnit.unit)) (Iso.refl (𝟙 M.tensorUnit.unit))
      (ι := 𝟙 M.tensorUnit.unit) (χ := M.tensorUnit.lApp M.tensorUnit.unit)
      (l := 𝟙 M.tensorUnit.unit) _).trans ?_
    rw [← unitors_eq_unitSquare]
    rfl

end ComplementaryLemmas.UnitHomomorphism
