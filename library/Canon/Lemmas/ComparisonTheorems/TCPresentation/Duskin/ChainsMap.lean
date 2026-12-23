import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.NormalFunctor
import Canon.TensorCat.TC.Presentation.ChainRows

/-!
# Normal pseudofunctors and chains of 2-cells

A normal pseudofunctor sends chains of 2-cells to chains of 2-cells, so that it gives a normal
pseudofunctor between the bicategories of chains.

## Main definitions

* `ComparisonTheorems.TCPresentation.Chains.mapFunctor`: the normal pseudofunctor between the bicategories
  of chains.
* `ComparisonTheorems.TCPresentation.Chains.reindex_mapDiagram`: it commutes with the restriction of
  chains.
-/

universe w v u w' v' u' u₀

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation.Chains

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]
  (F : StrictlyUnitaryPseudofunctor B C)

/-- The components of an equality of chains. -/
theorem eqToHom_app_chain {l : SimplexCategory} {x y : Chains B l} {X Y : x ⟶ y} (h : X = Y)
    (i : Fin (l.len + 1)) :
    NatTrans.app (eqToHom h) i = eqToHom (congrArg (fun Z => Functor.obj Z i) h) := by
  subst h
  rfl

/-- The normal pseudofunctor between the bicategories of chains that a normal pseudofunctor
gives. -/
def mapFunctor (l : SimplexCategory) : StrictlyUnitaryPseudofunctor (Chains B l) (Chains C l) :=
  StrictlyUnitaryPseudofunctor.mk'
    { obj := F.obj
      map := fun {x y} X => X ⋙ F.mapFunctor x.as y.as
      map_id := fun x => CategoryTheory.Functor.hext (fun _ => F.map_id x.as) fun _ _ _ =>
        (heq_of_eq (F.map₂_id _)).trans (congr_arg_heq (fun f => 𝟙 f) (F.map_id x.as))
      map₂ := fun {x y _ _} η => Functor.whiskerRight η (F.mapFunctor x.as y.as)
      map₂_id := fun _ => Functor.whiskerRight_id' _
      map₂_comp := fun _ _ => Functor.whiskerRight_comp _ _ _
      mapComp := fun X Y => NatIso.ofComponents (fun i => F.mapComp (X.obj i) (Y.obj i))
        fun {i j} u => by
          change F.map₂ (_ ≫ _) ≫ (F.mapComp _ _).hom = (F.mapComp _ _).hom ≫ _ ≫ _
          simp
          rfl
      map₂_whisker_left := fun X _ _ η => NatTrans.ext (funext fun i =>
        F.map₂_whisker_left (X.obj i) (η.app i))
      map₂_whisker_right := fun η X => NatTrans.ext (funext fun i =>
        F.map₂_whisker_right (η.app i) (X.obj i))
      map₂_left_unitor := fun X => NatTrans.ext (funext fun i => by
        refine (F.map₂_left_unitor (X.obj i)).trans (congrArg (fun t => _ ≫ t ≫ _) ?_)
        rw [F.mapId_eq_eqToIso, eqToIso.hom, eqToHom_whiskerRight]
        symm
        apply eqToHom_app_chain)
      map₂_right_unitor := fun X => NatTrans.ext (funext fun i => by
        refine (F.map₂_right_unitor (X.obj i)).trans (congrArg (fun t => _ ≫ t ≫ _) ?_)
        rw [F.mapId_eq_eqToIso, eqToIso.hom, whiskerLeft_eqToHom]
        symm
        apply eqToHom_app_chain)
      map₂_associator := fun X Y Z => NatTrans.ext (funext fun i =>
        F.map₂_associator (X.obj i) (Y.obj i) (Z.obj i)) }

variable {K : SSet.{u₀}}

/-- The images of diagrams of chains are compatible with the restriction of chains. -/
theorem reindex_mapDiagram {l m : SimplexCategory} (f : m ⟶ l) (X : Diagram K (Chains B l)) :
    reindex f (mapDiagram (mapFunctor F l) X) = mapDiagram (mapFunctor F m) (reindex f X) :=
  rfl

/-- The image of the restriction of a diagram. -/
theorem mapDiagram_comap {L : SSet.{u₀}} (g : L ⟶ K) (X : Diagram K B) :
    mapDiagram F (X.comap g) = (mapDiagram F X).comap g :=
  rfl

end ComparisonTheorems.TCPresentation.Chains
