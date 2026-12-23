import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Nerve
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.InfinityCat.SpacesPoint

/-!
# Discrete spaces are coproducts of points

In the homotopy category of spaces a set, seen as a discrete space, is the coproduct of its points.

## Main definitions and results

* `ComplementaryLemmas.AlgebraCoproducts.hoDiscrete`: sets as discrete spaces.
* `ComplementaryLemmas.AlgebraCoproducts.nonempty_isColimit_points`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat DerivedGeometry
open SSet.Truncated (HomotopyCategory)
open SpacesProduct (edgeOfHom exists_edgeOfHom_eq homotopyHom_edgeOfHom_comp exists_vertexOf_eq)

noncomputable section

namespace ComplementaryLemmas.AlgebraCoproducts

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- Sets as discrete spaces, in the homotopy category of spaces. -/
abbrev hoDiscrete : Type u ⥤ ((truncation 2).obj infinityCategoryOfSpaces.{u}).HomotopyCategory :=
  nerveToHomotopyCategory _ ⋙ (hoFunctor.map discreteMap.{u}).toFunctor

theorem hoDiscrete_map {S T : Type u} (f : S ⟶ T) :
    hoDiscrete.map f = homotopyHom (edgeOfHom (discreteKanComplex.map f)) := by
  let e : SSet.Edge (CoherentNerve.vertexOf (discreteKanComplex.obj S))
      (CoherentNerve.vertexOf (discreteKanComplex.obj T)) := (nerve.edgeMk f).map discreteMap
  refine congrArg (fun e => homotopyHom e) (show e = _ from SSet.Edge.ext ?_)
  exact congrArg ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app _)
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

theorem nonempty_isColimit_points (T : Type u) : Nonempty (IsColimit (Cofan.mk (hoDiscrete.obj T)
    fun t : T => hoDiscrete.map (↾fun _ : PUnit.{u + 1} => t))) := by
  have key (z : ((truncation 2).obj infinityCategoryOfSpaces.{u}).HomotopyCategory) :
      Function.Bijective fun (f : hoDiscrete.obj T ⟶ z) (t : T) =>
        hoDiscrete.map (↾fun _ : PUnit.{u + 1} => t) ≫ f := by
    obtain ⟨w, rfl⟩ : ∃ w : infinityCategoryOfSpaces.{u} _⦋0⦌, HomotopyCategory.mk w = z :=
      HomotopyCategory.mk_surjective z
    obtain ⟨W, rfl⟩ := exists_vertexOf_eq w
    refine ⟨fun v v' hv => ?_, fun m => ?_⟩
    · obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq
        (x := CoherentNerve.vertexOf (discreteKanComplex.obj T)) v
      obtain ⟨v', rfl⟩ := TwoCells.exists_homMk_eq
        (x := CoherentNerve.vertexOf (discreteKanComplex.obj T)) v'
      obtain ⟨f, rfl⟩ := exists_edgeOfHom_eq v
      obtain ⟨f', rfl⟩ := exists_edgeOfHom_eq v'
      have H (t : T) : Nonempty (SSet.Homotopy
          (discreteKanComplex.map (↾fun _ : PUnit.{u + 1} => t) ≫ f).hom
          (discreteKanComplex.map (↾fun _ : PUnit.{u + 1} => t) ≫ f').hom) := by
        refine (DerivedGeometry.homotopyHom_edgeOfHom_eq_iff _ _).1 ?_
        refine (homotopyHom_edgeOfHom_comp _ f).symm.trans
          (Eq.trans ?_ (homotopyHom_edgeOfHom_comp _ f'))
        exact (congrArg (· ≫ homotopyHom (edgeOfHom f)) (hoDiscrete_map _)).symm.trans
          ((congrFun hv t).trans (congrArg (· ≫ homotopyHom (edgeOfHom f')) (hoDiscrete_map _)))
      refine (DerivedGeometry.homotopyHom_edgeOfHom_eq_iff f f').2 ⟨{
        h :=
          { app n := ↾fun p => (H p.1).some.h.app n (PUnit.unit, p.2)
            naturality n m φ := by
              ext p
              exact (ConcreteCategory.congr_hom ((H p.1).some.h.naturality φ) ((PUnit.unit, p.2) :
                ((discreteKanComplex.obj PUnit.{u + 1}).obj ⊗ Δ[1]).obj n) :) }
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }⟩
      · ext n t
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (H t).some.h₀ n) PUnit.unit :)
      · ext n t
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (H t).some.h₁ n) PUnit.unit :)
      · ext ⟨⟨n⟩⟩ ⟨⟨x, hx⟩, _⟩
        exact hx.elim
    · choose e he using fun t => TwoCells.exists_homMk_eq
        (x := CoherentNerve.vertexOf (discreteKanComplex.obj PUnit.{u + 1})) (m t)
      choose g hg using fun t => exists_edgeOfHom_eq (e t)
      let f : discreteKanComplex.obj T ⟶ W := ObjectProperty.homMk
        { app n := ↾fun t => (g t).hom.app n PUnit.unit
          naturality n m φ := by
            ext t
            exact NatTrans.naturality_apply (g t).hom φ PUnit.unit }
      refine ⟨homotopyHom (edgeOfHom f), funext fun t => ?_⟩
      refine (congrArg (· ≫ homotopyHom (edgeOfHom f)) (hoDiscrete_map _)).trans
        ((homotopyHom_edgeOfHom_comp _ f).trans (Eq.trans ?_ (he t)))
      rw [← hg]
      refine congrArg (fun q => homotopyHom (edgeOfHom q)) (ObjectProperty.hom_ext _ ?_)
      ext n x
      rfl
  choose l hl using fun s : Cofan fun _ : T => hoDiscrete.obj PUnit.{u + 1} => (key s.pt).2 s.inj
  exact ⟨Cofan.IsColimit.mk _ l (fun s t => congrFun (hl s) t) fun s m hm =>
    (key s.pt).1 ((funext hm).trans (hl s).symm)⟩

/-- A discrete space with one point is the point. -/
theorem nonempty_iso_point : Nonempty
    (hoDiscrete.{u}.obj PUnit.{u + 1} ≅ homotopyObj kanComplexNerve.point.{u}) := by
  obtain ⟨h⟩ := SpacesProduct.nonempty_isTerminal_point.{u}
  have e : CoherentNerve.vertexOf SpacesProduct.pointKan.{u} = kanComplexNerve.point :=
    SpacesPoint.vertex_ext _ _ rfl
  have key (z : ((truncation 2).obj infinityCategoryOfSpaces.{u}).HomotopyCategory) :
      ∃! l : z ⟶ hoDiscrete.{u}.obj PUnit.{u + 1}, True := by
    obtain ⟨w, rfl⟩ : ∃ w : infinityCategoryOfSpaces.{u} _⦋0⦌, HomotopyCategory.mk w = z :=
      HomotopyCategory.mk_surjective z
    obtain ⟨W, rfl⟩ := exists_vertexOf_eq w
    let f : W ⟶ discreteKanComplex.obj PUnit.{u + 1} :=
      ObjectProperty.homMk { app n := ↾fun _ => PUnit.unit }
    refine ⟨homotopyHom (edgeOfHom f), trivial, fun l _ => ?_⟩
    obtain ⟨l, rfl⟩ := TwoCells.exists_homMk_eq
      (y := CoherentNerve.vertexOf (discreteKanComplex.obj PUnit.{u + 1})) l
    obtain ⟨l, rfl⟩ := exists_edgeOfHom_eq l
    refine congrArg (fun f => homotopyHom (edgeOfHom f)) (ObjectProperty.hom_ext _ ?_)
    ext n x
    rfl
  have h' : IsTerminal (hoDiscrete.{u}.obj PUnit.{u + 1}) :=
    IsTerminal.ofUniqueHom (fun Z => (key Z).choose)
      fun Z l => (key Z).choose_spec.2 l trivial
  exact ⟨h'.uniqueUpToIso h ≪≫ eqToIso (congrArg homotopyObj e)⟩

end ComplementaryLemmas.AlgebraCoproducts
