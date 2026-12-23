/-
Composites of the transformations of diagrams of values.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ValueTransformations
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelComposites

/-!
# Composites of the transformations of diagrams of values

Let `Φ` be a normal pseudofunctor of two variables.  The transformation of diagrams of values of a
composite of 1-cells of the first variable is isomorphic to the composite of their transformations,
and the transformation of an identity is the identity.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.valueTransComp`: the isomorphism of composites.
* `ComparisonTheorems.TCPresentation.valueTrans_id`: the transformation of an identity.
-/

universe u w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

variable {K : SSet.{u}} {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u} [Category.{0} C]
  {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D) (P : K ⟶ nerve C) {x y z : B}

/-- The transformation of a composite is the composite of the transformations. -/
def valueTransComp {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (e : f ≫ g ≅ h) :
    (valueTrans Φ P x y).obj f ≫ (valueTrans Φ P y z).obj g ≅ (valueTrans Φ P x z).obj h :=
  Diagrams.isoMk (fun _ => valueComp Φ e (Category.comp_id (𝟙 _))) fun E =>
    square_comp_of_faces
      (valueComp_assoc Φ (c₂ := e) (by simp) (Category.comp_id _) (Category.comp_id _) _ _)
      (valueComp_assoc Φ (c₄ := e) (by simp) _ _ (Category.comp_id _) (Category.id_comp _))
      (valueComp_assoc Φ (by simp) _ (Category.id_comp _) _ _)

section Identity

/-- The comparison of a composite with an identity on the right. -/
theorem map_rightUnitor_hom {E : Type*} [Bicategory E] (F : StrictlyUnitaryPseudofunctor E D)
    {a b : E} (f : a ⟶ b) : (F.mapComp f (𝟙 b)).inv ≫ F.map₂ (ρ_ f).hom =
      eqToHom (congrArg (F.map f ≫ ·) (F.map_id b)) ≫ (ρ_ (F.map f)).hom := by
  rw [Iso.inv_comp_eq, F.map₂_right_unitor, F.mapId_eq_eqToIso, eqToIso.hom, whiskerLeft_eqToHom]

/-- The comparison of a composite with an identity on the left. -/
theorem map_leftUnitor_hom {E : Type*} [Bicategory E] (F : StrictlyUnitaryPseudofunctor E D)
    {a b : E} (f : a ⟶ b) : (F.mapComp (𝟙 a) f).inv ≫ F.map₂ (λ_ f).hom =
      eqToHom (congrArg (· ≫ F.map f) (F.map_id a)) ≫ (λ_ (F.map f)).hom := by
  rw [Iso.inv_comp_eq, F.map₂_left_unitor, F.mapId_eq_eqToIso, eqToIso.hom, eqToHom_whiskerRight]

variable (x) in
/-- The transformation of an identity is the identity. -/
theorem valueTrans_id : (valueTrans Φ P x x).obj (𝟙 x) = 𝟙 (valuesAt Φ P x) := by
  refine Diagrams.eq_id_of_app (fun s => Φ.map_id _) fun {s t} E => ?_
  let u := nerve.homEquiv (E.map P)
  have h : (valueComp Φ (λ_ (𝟙 x)) (Category.comp_id u)).hom =
      eqToHom (congrArg ((valueMap Φ x x u).obj (𝟙 x) ≫ ·) (Φ.map_id _)) ≫ (ρ_ _).hom :=
    Eq.trans (congrArg (fun t => _ ≫ Φ.map₂ t) (Prod.ext unitors_equal (Subsingleton.elim _ _)))
      (map_rightUnitor_hom Φ (a := (x, ⟨_⟩)) (b := (x, ⟨_⟩)) (𝟙 x, ⟨u⟩))
  have h' : valueComp Φ (ρ_ (𝟙 x)) (Category.id_comp u) =
      eqToIso (congrArg (· ≫ (valueMap Φ x x u).obj (𝟙 x)) (Φ.map_id _)) ≪≫ λ_ _ :=
    Iso.ext (Eq.trans (congrArg (fun t => _ ≫ Φ.map₂ t)
      (Prod.ext unitors_equal.symm (Subsingleton.elim _ _)))
        (map_leftUnitor_hom Φ (a := (x, ⟨_⟩)) (b := (x, ⟨_⟩)) (𝟙 x, ⟨u⟩)))
  exact (congrArg₂ (· ≫ ·) h (congrArg Iso.inv h')).trans (Category.assoc _ _ _)

end Identity

end ComparisonTheorems.TCPresentation
