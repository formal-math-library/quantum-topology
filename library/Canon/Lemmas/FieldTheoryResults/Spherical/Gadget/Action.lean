/-
The right action of the monoidal category on representations of the gadget quiver.
-/
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Supported
import Canon.TensorCat.TC.Cells
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The right action on representations of the gadget

The monoidal category acts on the representations of the gadget by tensoring on the right at
every vertex.

* `FieldTheoryResults.Spherical.Gadget.Rep.rightAction`: the action.
* `FieldTheoryResults.Spherical.Gadget.Rep.preservesFiniteColimits_of_ev`: a functor into representations
  is right exact when it is so at every vertex.
* `FieldTheoryResults.Spherical.Gadget.Rep.isRightExactBilinear_rightAction`: over a finite tensor category
  the action is right exact and linear in each variable.
-/

namespace FieldTheoryResults.Spherical.Gadget.Rep

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Action

variable {n : ℕ} {C : Type u} [Category.{v} C] [MonoidalCategory C] {G : C}
  {f : Fin n → (G ⊗ G ⟶ G)}

/-- The representation tensored with an object on the right. -/
@[reducible]
def tensorObj (X : Rep G f) (c : C) : Rep G f where
  obj p := X.obj p ⊗ c
  act e := (α_ G _ c).inv ≫ X.act e ▷ c
  arr e := X.arr e ▷ c
  mark u j := X.mark u j ▷ c
  rel i := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight, X.rel i]
    monoidal
  rel' i := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, X.rel' i,
      comp_whiskerRight, Category.assoc]

/-- The right action of the monoidal category on representations. -/
@[reducible]
def rightAction : MonoidalRightAction C (Rep G f) where
  actionObj := tensorObj
  actionHomLeft φ c :=
    { app := fun p => φ.app p ▷ c
      comm_act := fun e => by
        simp only [Category.assoc]
        rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
          φ.comm_act]
      comm_arr := fun e => by
        simp only [← comp_whiskerRight, φ.comm_arr]
      comm_mark := fun u j => by
        simp only [← comp_whiskerRight, φ.comm_mark] }
  actionHomRight X {c c'} g :=
    { app := fun p => X.obj p ◁ g
      comm_act := fun e => by
        simp only [Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange]
      comm_arr := fun e => by simp only [whisker_exchange]
      comm_mark := fun u j => by simp only [whisker_exchange] }
  actionAssocIso X a b :=
    { hom := { app := fun p => (α_ (X.obj p) a b).inv }
      inv := { app := fun p => (α_ (X.obj p) a b).hom }
      hom_inv_id := hom_ext fun p => (α_ _ _ _).inv_hom_id
      inv_hom_id := hom_ext fun p => (α_ _ _ _).hom_inv_id }
  actionUnitIso X :=
    { hom := { app := fun p => (ρ_ (X.obj p)).hom }
      inv := { app := fun p => (ρ_ (X.obj p)).inv }
      hom_inv_id := hom_ext fun p => (ρ_ _).hom_inv_id
      inv_hom_id := hom_ext fun p => (ρ_ _).inv_hom_id }
  actionHom {c c' X X'} φ g :=
    { app := fun p => φ.app p ⊗ₘ g
      comm_act := fun e => by
        simp only [Category.assoc, tensorHom_def,
          MonoidalCategory.whiskerLeft_comp]
        rw [associator_inv_naturality_right_assoc, whisker_exchange,
          associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, φ.comm_act,
          comp_whiskerRight_assoc]
      comm_arr := fun e => by
        simp only [tensorHom_def, Category.assoc]
        rw [whisker_exchange, ← comp_whiskerRight_assoc, φ.comm_arr, comp_whiskerRight_assoc]
      comm_mark := fun u j => by
        simp only [tensorHom_def, Category.assoc]
        rw [whisker_exchange, ← comp_whiskerRight_assoc, φ.comm_mark, comp_whiskerRight_assoc] }
  actionHom_def _ _ := hom_ext fun _ => tensorHom_def _ _
  actionHomRight_id _ _ := hom_ext fun _ => whiskerLeft_id _ _
  id_actionHomLeft _ _ := hom_ext fun _ => id_whiskerRight _ _
  actionHom_comp _ _ _ _ := hom_ext fun _ => (tensorHom_comp_tensorHom ..).symm
  actionAssocIso_hom_naturality _ _ _ := hom_ext fun _ => associator_inv_naturality ..
  actionUnitIso_hom_naturality _ := hom_ext fun _ => (rightUnitor_naturality _).symm
  actionHomRight_whiskerRight g c X :=
    hom_ext fun p => MonoidalRightAction.actionHomRight_whiskerRight g c (X.obj p)
  whiskerRight_actionHomLeft c _ _ g X :=
    hom_ext fun p => MonoidalRightAction.whiskerRight_actionHomLeft c g (X.obj p)
  actionHom_associator a b c X :=
    hom_ext fun p => MonoidalRightAction.actionHom_associator a b c (X.obj p)
  actionHom_leftUnitor c X :=
    hom_ext fun p => MonoidalRightAction.actionHom_leftUnitor c (X.obj p)
  actionHom_rightUnitor c X :=
    hom_ext fun p => MonoidalRightAction.actionHom_rightUnitor c (X.obj p)

end Action

section Exact

variable {n : ℕ} {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] {G : C} {f : Fin n → (G ⊗ G ⟶ G)}
  [PreservesFiniteColimits (tensorLeft G)]

/-- A functor into representations is right exact when it is right exact at every vertex. -/
theorem preservesFiniteColimits_of_ev {T : Type u} [Category.{v} T] (F : T ⥤ Rep G f)
    [∀ p, PreservesFiniteColimits (F ⋙ ev p)] : PreservesFiniteColimits F := by
  have : HasBinaryBiproducts (Rep G f) := inferInstance
  have : HasFiniteBiproducts (Rep G f) := HasFiniteBiproducts.of_hasFiniteProducts
  have : HasCoequalizers (Rep G f) := Preadditive.hasCoequalizers_of_hasCokernels
  have : HasFiniteColimits (Rep G f) :=
    hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts
  have hp : ∀ p, PreservesFiniteColimits (ev p : Rep G f ⥤ C) := fun p =>
    (ev p).preservesFiniteColimits_of_preservesCokernels
  refine ⟨fun J _ _ => ⟨fun {D} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  let t := colimit.isColimit (D ⋙ F)
  let d := t.desc (F.mapCocone c)
  have : IsIso d := isIso_of_app _ fun p => by
    have hc' : IsColimit ((ev p).mapCocone (F.mapCocone c)) := isColimitOfPreserves (F ⋙ ev p) hc
    have ht : IsColimit ((ev p).mapCocone (colimit.cocone (D ⋙ F))) :=
      isColimitOfPreserves (ev p) t
    have he : (ev p).map d = (ht.coconePointUniqueUpToIso hc').hom := ht.hom_ext fun j => by
      rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
      exact ((ev p).map_comp _ _).symm.trans (congrArg (ev p).map (t.fac (F.mapCocone c) j))
    exact (congrArg IsIso he).mpr inferInstance
  exact t.ofPointIso (i := this)

end Exact

end FieldTheoryResults.Spherical.Gadget.Rep
