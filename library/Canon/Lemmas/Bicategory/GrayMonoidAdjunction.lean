import Canon.Lemmas.Bicategory.GrayMonoidAxioms
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Tensoring an adjunction with an object in a Gray monoid

In a Gray monoid the pseudofunctors `A ⊗ -` and `- ⊗ A` take an adjunction to one whose unit and
counit are those of the adjunction tensored with `A`: their unit and composition cells are
transports.

## Main results

* `CategoryTheory.Bicategory.GrayTensorLaws.mapAdjunction_sectR_unit` and
  `CategoryTheory.Bicategory.GrayTensorLaws.mapAdjunction_sectR_counit`: the unit and the counit
  of `A ⊗ -` of an adjunction.
* `CategoryTheory.Bicategory.GrayTensorLaws.mapAdjunction_sectL_unit` and
  `CategoryTheory.Bicategory.GrayTensorLaws.mapAdjunction_sectL_counit`: those of `- ⊗ A` of an
  adjunction.
-/

universe w v u

open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory.GrayTensorLaws

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {S : TensorAssociator M}
  {U : TensorUnit S} (h : GrayTensorLaws S U)
include h

/-- The composition cells of the pseudofunctor `A ⊗ -` are transports. -/
theorem mapComp_sectR (A : M) {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃ e, (((Prod.sectR A M).toPseudofunctor.comp S.tensor).mapComp f g).hom = eqToHom e :=
  exists_comp_eqToHom (exists_map₂_eqToHom S.tensor
    (exists_prod_eqToHom ⟨(Strict.id_comp (𝟙 A)).symm,
      congrArg Iso.inv (Strict.rightUnitor_eqToIso (𝟙 A))⟩ ⟨rfl, rfl⟩))
    (h.mapComp_isId_left (𝟙 A) f g)

/-- The composition cells of the pseudofunctor `- ⊗ A` are transports. -/
theorem mapComp_sectL (A : M) {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃ e, (((Prod.sectL M A).toPseudofunctor.comp S.tensor).mapComp f g).hom = eqToHom e :=
  exists_comp_eqToHom (exists_map₂_eqToHom S.tensor
    (exists_prod_eqToHom ⟨rfl, rfl⟩ ⟨(Strict.id_comp (𝟙 A)).symm,
      congrArg Iso.inv (Strict.leftUnitor_eqToIso (𝟙 A))⟩))
    (h.mapComp_isId_right f g (𝟙 A))

/-- The unit of `A ⊗ -` of an adjunction is `A` tensored with the unit. -/
theorem mapAdjunction_sectR_unit (A : M) {X Y : M} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) :
    (((Prod.sectR A M).toPseudofunctor.comp S.tensor).mapAdjunction adj).unit =
      eqToHom (h.tensorHom_id A X).symm ≫ S.cell (𝟙 (𝟙 A)) adj.unit ≫
        eqToHom (h.leftFunctor_comp A f g) := by
  refine eq_conj ?_ _ _
  rw [Pseudofunctor.mapAdjunction_unit]
  exact (SameCell.isId_comp (exists_inv_eqToHom (exists_comp_eqToHom
    (exists_map₂_eqToHom S.tensor ⟨rfl, rfl⟩) (h.mapId_isId A X)))).trans
    (SameCell.comp_isId (h.mapComp_sectR A f g))

/-- The counit of `A ⊗ -` of an adjunction is `A` tensored with the counit. -/
theorem mapAdjunction_sectR_counit (A : M) {X Y : M} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) :
    (((Prod.sectR A M).toPseudofunctor.comp S.tensor).mapAdjunction adj).counit =
      eqToHom (h.leftFunctor_comp A g f).symm ≫ S.cell (𝟙 (𝟙 A)) adj.counit ≫
        eqToHom (h.tensorHom_id A Y) := by
  refine eq_conj ?_ _ _
  rw [Pseudofunctor.mapAdjunction_counit]
  exact (SameCell.isId_comp (exists_inv_eqToHom (h.mapComp_sectR A g f))).trans
    (SameCell.comp_isId (exists_comp_eqToHom
      (exists_map₂_eqToHom S.tensor ⟨rfl, rfl⟩) (h.mapId_isId A Y)))

/-- The unit of `- ⊗ A` of an adjunction is the unit tensored with `A`. -/
theorem mapAdjunction_sectL_unit (A : M) {X Y : M} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) :
    (((Prod.sectL M A).toPseudofunctor.comp S.tensor).mapAdjunction adj).unit =
      eqToHom (h.tensorHom_id X A).symm ≫ S.cell adj.unit (𝟙 (𝟙 A)) ≫
        eqToHom (h.rightFunctor_comp A f g) := by
  refine eq_conj ?_ _ _
  rw [Pseudofunctor.mapAdjunction_unit]
  exact (SameCell.isId_comp (exists_inv_eqToHom (exists_comp_eqToHom
    (exists_map₂_eqToHom S.tensor ⟨rfl, rfl⟩) (h.mapId_isId X A)))).trans
    (SameCell.comp_isId (h.mapComp_sectL A f g))

/-- The counit of `- ⊗ A` of an adjunction is the counit tensored with `A`. -/
theorem mapAdjunction_sectL_counit (A : M) {X Y : M} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) :
    (((Prod.sectL M A).toPseudofunctor.comp S.tensor).mapAdjunction adj).counit =
      eqToHom (h.rightFunctor_comp A g f).symm ≫ S.cell adj.counit (𝟙 (𝟙 A)) ≫
        eqToHom (h.tensorHom_id Y A) := by
  refine eq_conj ?_ _ _
  rw [Pseudofunctor.mapAdjunction_counit]
  exact (SameCell.isId_comp (exists_inv_eqToHom (h.mapComp_sectL A g f))).trans
    (SameCell.comp_isId (exists_comp_eqToHom
      (exists_map₂_eqToHom S.tensor ⟨rfl, rfl⟩) (h.mapId_isId Y A)))

end CategoryTheory.Bicategory.GrayTensorLaws
