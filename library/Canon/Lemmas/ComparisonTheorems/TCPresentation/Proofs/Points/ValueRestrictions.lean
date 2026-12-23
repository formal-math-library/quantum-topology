/-
Restrictions of diagrams of values and of their transformations.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Relative
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelRestriction
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.ValueComposites

/-!
# Restrictions of diagrams of values

Let `Φ` be a normal pseudofunctor of two variables.  The diagrams of its values and the
transformations between them are compatible with the restriction to a part of the shape and with
base change.

## Main results

* `ComparisonTheorems.TCPresentation.restrictObj_valuesAt`,
  `ComparisonTheorems.TCPresentation.valueTrans_comp_restrictFunctor_heq`: restriction to a part of the
  shape.
* `ComparisonTheorems.TCPresentation.IsBaseChange.valuesAt_eq`,
  `ComparisonTheorems.TCPresentation.IsBaseChange.mapFunctor_comp_valueTrans_heq`: base change.
* `ComparisonTheorems.TCPresentation.IsBaseChange.restrictObj_valuesAt`,
  `ComparisonTheorems.TCPresentation.IsBaseChange.exists_restrictFunctor_eq`: both together.
-/

universe u w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

open Diagrams (restrictObj restrictFunctor)
open Points (functor_heq_of_app functor_map_heq square_heq)

variable {K K' : SSet.{u}} {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u} [Category.{0} C]
  {D : Type u₂} [Bicategory.{w₂, v₂} D]

section Shape

variable (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D) (P : K ⟶ nerve C)
  (g : K' ⟶ K)

/-- The restriction of a diagram of values to a part of the shape. -/
theorem restrictObj_valuesAt (x : B) :
    restrictObj g (valuesAt Φ P x) = valuesAt Φ (g ≫ P) x :=
  congrArg Diagrams.mk (Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl) fun _ => HEq.rfl)

/-- The restriction of the transformations of diagrams of values to a part of the shape. -/
theorem valueTrans_comp_restrictFunctor_heq (x y : B) :
    valueTrans Φ P x y ⋙ restrictFunctor g (valuesAt Φ P x) (valuesAt Φ P y) ≍
      valueTrans Φ (g ≫ P) x y :=
  functor_heq_of_app (restrictObj_valuesAt Φ P g x) (restrictObj_valuesAt Φ P g y)
    (fun _ => Diagrams.trans_heq (restrictObj_valuesAt Φ P g x) (restrictObj_valuesAt Φ P g y)
      (fun _ => HEq.rfl) fun _ => HEq.rfl) fun _ _ => HEq.rfl

end Shape

section Unitors

/-- Isomorphisms from equal objects. -/
theorem iso_heq {E : Type*} [Category E] {X X' Y : E} (h : X = X') {α : X ≅ Y} {β : X' ≅ Y}
    (H : α.hom = eqToHom h ≫ β.hom) : α ≍ β := by
  subst h
  exact heq_of_eq (Iso.ext (H.trans (Category.id_comp _)))

variable {B' : Type u₃} [Bicategory.{w₃, v₃} B'] (ρ : StrictlyUnitaryPseudofunctor B B')
  {x y : B} (f : x ⟶ y)

/-- The image of a left unitor is a left unitor. -/
theorem map_leftUnitor_heq :
    (ρ.mapComp (𝟙 x) f).symm ≪≫ ρ.map₂Iso (λ_ f) ≍ λ_ (ρ.map f) :=
  iso_heq (congrArg (· ≫ ρ.map f) (ρ.map_id x)) (map_leftUnitor_hom ρ f)

/-- The image of a right unitor is a right unitor. -/
theorem map_rightUnitor_heq :
    (ρ.mapComp f (𝟙 y)).symm ≪≫ ρ.map₂Iso (ρ_ f) ≍ ρ_ (ρ.map f) :=
  iso_heq (congrArg (ρ.map f ≫ ·) (ρ.map_id y)) (map_rightUnitor_hom ρ f)

end Unitors

namespace IsBaseChange

variable {B' : Type u₃} [Bicategory.{w₃, v₃} B'] {C' : Type u} [Category.{0} C']
  {Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D}
  {Φ' : StrictlyUnitaryPseudofunctor (B' × LocallyDiscrete C') D}
  {ρ : StrictlyUnitaryPseudofunctor B B'} {β : C' ⥤ C} (H : IsBaseChange Φ Φ' ρ β)

section Cells

variable {x y z : B} {p q r : C'} {u : p ⟶ q} {v : q ⟶ r} {w : p ⟶ r} {u' : β.obj p ⟶ β.obj q}
  {v' : β.obj q ⟶ β.obj r} {w' : β.obj p ⟶ β.obj r} (hu : u' = β.map u) (hv : v' = β.map v)
  (hw : w' = β.map w)

include H

/-- The 1-cells of values are compatible with base change. -/
theorem map_obj_heq' {f : x ⟶ y} {i : ρ.obj x ⟶ ρ.obj y} (hi : i = ρ.map f) (hu : u' = β.map u) :
    (valueMap Φ' (ρ.obj x) (ρ.obj y) u).obj i ≍ (valueMap Φ x y u').obj f := by
  subst hi hu
  exact H.map_obj_heq f u

/-- The 2-cells of values of composites are compatible with base change. -/
theorem valueComp_heq {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (c : f ≫ g ≅ h) {i : ρ.obj x ⟶ ρ.obj y}
    {j : ρ.obj y ⟶ ρ.obj z} {l : ρ.obj x ⟶ ρ.obj z} (hi : i = ρ.map f) (hj : j = ρ.map g)
    (hl : l = ρ.map h) {c' : i ≫ j ≅ l} (hc : (ρ.mapComp f g).symm ≪≫ ρ.map₂Iso c ≍ c')
    (hu : u' = β.map u) (hv : v' = β.map v) (hw : w' = β.map w) (e : u ≫ v = w)
    (e' : u' ≫ v' = w') : valueComp Φ' c' e ≍ valueComp Φ c e' := by
  subst hi hj hl hc
  exact H.comp_heq' c e hu hv hw e'

end Cells

/-- The morphism of an edge of a nerve is compatible with functors. -/
theorem homEquiv_map_comp (β : C' ⥤ C) (P : K ⟶ nerve C') {s t : K _⦋0⦌} (e : Edge s t) :
    nerve.homEquiv (e.map (P ≫ nerveMap β)) = β.map (nerve.homEquiv (e.map P)) :=
  InfinityCat.homEquiv_map_nerveMap β (e.map P)

include H

/-- Diagrams of values are compatible with base change. -/
theorem valuesAt_eq (P : K ⟶ nerve C') (x : B) :
    valuesAt Φ' P (ρ.obj x) = valuesAt Φ (P ≫ nerveMap β) x := by
  have hi := (ρ.map_id x).symm
  refine congrArg Diagrams.mk (Diagram.ext_heq (fun s => H.obj_eq x _)
    (fun e => H.map_obj_heq' hi (homEquiv_map_comp β P e)) fun {s t r e f g} T => ?_)
  exact H.valueComp_heq (λ_ (𝟙 x)) hi hi hi
    ((map_leftUnitor_heq ρ (𝟙 x)).trans (congr_arg_heq (fun i => λ_ i) (ρ.map_id x)))
    (homEquiv_map_comp β P e) (homEquiv_map_comp β P f) (homEquiv_map_comp β P g)
    (nerve.homEquiv_comp (T.map P)) (nerve.homEquiv_comp (T.map (P ≫ nerveMap β)))

/-- The 2-cells of the transformations between diagrams of values are compatible with base change.
-/
theorem valueSquare_heq {x y : B} (f : x ⟶ y) {p q : C'} {u : p ⟶ q} {u' : β.obj p ⟶ β.obj q}
    (hu : u' = β.map u) : valueSquare Φ' (ρ.map f) u ≍ valueSquare Φ f u' := by
  have hx := (ρ.map_id x).symm
  have hy := (ρ.map_id y).symm
  have hp := (β.map_id p).symm
  have hq := (β.map_id q).symm
  refine square_heq (H.obj_eq x p) (H.obj_eq x q) (H.obj_eq y q) (H.obj_eq y p)
    (H.map_obj_heq' hx hu) (H.map_obj_heq' rfl hq) (H.map_obj_heq' rfl hp) (H.map_obj_heq' hy hu)
    (H.map_obj_heq' rfl hu) ?_ ?_
  · exact H.valueComp_heq (λ_ f) hx rfl rfl (map_leftUnitor_heq ρ f) hu hq hu _ _
  · exact H.valueComp_heq (ρ_ f) rfl hy rfl (map_rightUnitor_heq ρ f) hp hu hu _ _

/-- The transformations between diagrams of values are compatible with base change. -/
theorem mapFunctor_comp_valueTrans_heq (P : K ⟶ nerve C') (x y : B) :
    ρ.mapFunctor x y ⋙ valueTrans Φ' P (ρ.obj x) (ρ.obj y) ≍
      valueTrans Φ (P ≫ nerveMap β) x y := by
  refine functor_heq_of_app (H.valuesAt_eq P x) (H.valuesAt_eq P y) (fun f => ?_)
    fun {f g} η s => ?_
  · exact Diagrams.trans_heq (H.valuesAt_eq P x) (H.valuesAt_eq P y)
      (fun s => H.map_obj_heq' rfl (β.map_id _).symm)
      fun e => H.valueSquare_heq f (homEquiv_map_comp β P e)
  · have key {p : C'} {u' : β.obj p ⟶ β.obj p} (hu : u' = β.map (𝟙 p)) :
        (valueMap Φ' (ρ.obj x) (ρ.obj y) (𝟙 p)).map (ρ.map₂ η) ≍ (valueMap Φ x y u').map η := by
      subst hu
      exact functor_map_heq (H.obj_eq x p) (H.obj_eq y p) (H.map_heq x y (𝟙 p)) η
    exact key (β.map_id _).symm

section Restriction

variable {P : K ⟶ nerve C} {P' : K' ⟶ nerve C'} {g : K' ⟶ K} (hP : g ≫ P = P' ≫ nerveMap β)

include hP

/-- The restriction of a diagram of values to the places of another one. -/
theorem restrictObj_valuesAt (x : B) :
    restrictObj g (valuesAt Φ P x) = valuesAt Φ' P' (ρ.obj x) :=
  (TCPresentation.restrictObj_valuesAt Φ P g x).trans
    ((congrArg (fun P => valuesAt Φ P x) hP).trans (H.valuesAt_eq P' x).symm)

/-- The restriction of the transformation of a 1-cell is the transformation of its image. -/
theorem exists_restrictFunctor_eq (x y : B) :
    ∃ F : (ρ.obj x ⟶ ρ.obj y) ⥤
        (restrictObj g (valuesAt Φ P x) ⟶ restrictObj g (valuesAt Φ P y)),
      F ≍ valueTrans Φ' P' (ρ.obj x) (ρ.obj y) ∧
        valueTrans Φ P x y ⋙ restrictFunctor g _ _ = ρ.mapFunctor x y ⋙ F := by
  have key {X Y X' Y' : Diagrams K' D} (hX : X' = X) (hY : Y' = Y)
      (G : (ρ.obj x ⟶ ρ.obj y) ⥤ (X ⟶ Y)) {G' : (x ⟶ y) ⥤ (X' ⟶ Y')}
      (h : G' ≍ ρ.mapFunctor x y ⋙ G) :
      ∃ F : (ρ.obj x ⟶ ρ.obj y) ⥤ (X' ⟶ Y'), F ≍ G ∧ G' = ρ.mapFunctor x y ⋙ F := by
    subst hX hY
    exact ⟨G, HEq.rfl, eq_of_heq h⟩
  refine key (H.restrictObj_valuesAt hP x) (H.restrictObj_valuesAt hP y) _
    ((valueTrans_comp_restrictFunctor_heq Φ P g x y).trans ?_)
  exact (congr_arg_heq (fun P => valueTrans Φ P x y) hP).trans
    (H.mapFunctor_comp_valueTrans_heq P' x y).symm

end Restriction

end IsBaseChange

end ComparisonTheorems.TCPresentation
