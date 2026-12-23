/-
The braiding cell of the homomorphism of loops at the unit of a braided monoidal bicategory.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism.Data
import Canon.Lemmas.Supplements.SymmetricBicategory.CocycleStructures
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.UnitBraiding

/-!
# The braiding cell at the unit

The braiding of the unit with itself is an identity up to isomorphism, and any such isomorphism is a
natural braiding cell for the homomorphism of loops at the unit.
-/

universe w v u

open CategoryTheory Bicategory DiscDeloop StatementNotions
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace ComplementaryLemmas.UnitHomomorphism

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}

/-- The naturality square of a braiding at two identities. -/
theorem bNat_eq_unitSquare (β : Braiding M.toTensorAssociator) {x y : B} {p : x ⟶ x} {q : y ⟶ y}
    (e : p ≅ 𝟙 x) (e' : q ≅ 𝟙 y) : β.bNat p q =
      StatementNotions.unitSquare (M.tensorHomIso e e' ≪≫ M.tensorIdIso x y)
        (M.tensorHomIso e' e ≪≫ M.tensorIdIso y x) (β.bApp x y) := by
  let s : (p ×ₘ q) ≅ 𝟙 (x, y) := Iso.prod e e'
  refine (naturality_eq_unitSquare s β.hom).trans
    (congrArg (fun t => StatementNotions.unitSquare _ t _) (Iso.ext ?_))
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (M.tensor.map₂_id _)).trans (Category.id_comp _))

/-- Every braiding cell at two identities is natural. -/
theorem braidCell_comparisonSquare (β : Braiding M.toTensorAssociator) {x y z z' : B} {p : x ⟶ x}
    {q : y ⟶ y} {r : z ⟶ z} {r' : z' ⟶ z'} (e : p ≅ 𝟙 x) (e' : q ≅ 𝟙 y) (e₁ : r ≅ 𝟙 z)
    (e₁' : r' ≅ 𝟙 z') {χ : M.tensorObj x y ⟶ z} {χ' : M.tensorObj y x ⟶ z'} {b : z ⟶ z'}
    (u : β.bApp x y ≫ χ' ≅ χ ≫ b) :
    M.tensorHom p q ◁ u.hom ≫ (pasteNat (comparisonSquare e e' e₁ χ)
        (StatementNotions.unitSquare e₁ e₁' b)).hom =
      (pasteNat (β.bNat p q) (comparisonSquare e' e e₁' χ')).hom ≫ u.hom ▷ r' := by
  simp only [comparisonSquare]
  rw [bNat_eq_unitSquare β e e', pasteNat_unitSquare', pasteNat_unitSquare', whiskerLeft_unitSquare]

variable (Br' : BraidedMonoidalBicategory M.toTensorAssociator M.pentagonator M.associahedron
  M.tensorUnit M.twoUnitors)

/-- The braiding of the unit with itself, followed by the unitor, is the unitor. -/
theorem nonempty_braidCell : Nonempty
    (Br'.braiding.bApp M.tensorUnit.unit M.tensorUnit.unit ≫ M.tensorUnit.lApp M.tensorUnit.unit ≅
      M.tensorUnit.lApp M.tensorUnit.unit ≫ 𝟙 M.tensorUnit.unit) := by
  obtain ⟨e⟩ := FurtherProofs.EmergentFermions.nonempty_bApp_rApp_iso Br' M.tensorUnit.unit
  exact ⟨whiskerLeftIso _ M.twoUnitors.unitorsIso ≪≫ e ≪≫ (ρ_ _).symm⟩

end ComplementaryLemmas.UnitHomomorphism
