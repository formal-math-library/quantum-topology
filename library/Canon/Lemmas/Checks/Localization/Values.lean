import Canon.Lemmas.Checks.Localization.Evaluation
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.CoherentEvalEdge
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# The values of the morphisms of a localisation

Let the morphisms `a ⟶ b` of the localisation of a category of diagrams of simplicial sets be the
path components of the simplicial sets of homotopy coherent natural transformations.  Evaluation of
such a transformation at a vertex `x` of the level `d` of `a` then gives the image of the path
component of `x` under the morphism: the functor of path components of the levels `d` extends to the
localisation.

## Main results

* `Checks.DiagramLocalization.mapπ₀_evalAt_eq`
-/

universe u v

open CategoryTheory Simplicial Opposite HigherCat
open FurtherTheory.FusionLoops.HigherCat (mapπ₀_eq_of_homotopyClass_mk_eq)

namespace Checks.DiagramLocalization

variable {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{u}} (d : D)

/-- The map of path components of the levels `d` that a class of coherent transformations gives. -/
def value (z : SSet.π₀ (coherentNat F G)) : SSet.π₀ (F.obj d) → SSet.π₀ (G.obj d) :=
  SSet.π₀.lift (fun x => SSet.mapπ₀ (coherentNat.evalAt d x) z) fun x y e => by
    have h := congrFun (mapπ₀_eq_of_homotopyClass_mk_eq
      (HomotopyClass.mk_eq_of_homotopy (coherentNat.evalAtHomotopy G d e.edge))) z
    rwa [show (F.obj d).map (SimplexCategory.δ 1).op e.edge = x from e.src_eq,
      show (F.obj d).map (SimplexCategory.δ 0).op e.edge = y from e.tgt_eq] at h

/-- The values after composition with a natural transformation in front. -/
theorem value_precomp (β : F' ⟶ F) (z : SSet.π₀ (coherentNat F G)) (c : SSet.π₀ (F'.obj d)) :
    value d (SSet.mapπ₀ (coherentNat.precomp β G) z) c = value d z (SSet.mapπ₀ (β.app d) c) := by
  obtain ⟨x, rfl⟩ := c.mk_surjective
  exact (SSet.mapπ₀_comp_apply _ _ z).symm.trans
    (congrArg (fun f => SSet.mapπ₀ f z) (coherentNat.precomp_evalAt β d x))

/-- **Evaluation is the value of a morphism of the localisation.** -/
theorem mapπ₀_evalAt_eq {C C' : Type*} [Category* C] [Category.{v} C'] {U : C ⥤ D ⥤ SSet.{u}}
    (L : C ⥤ C') (W : MorphismProperty C) [L.IsLocalization W] {b : C}
    (e : ∀ a, (L.obj a ⟶ L.obj b) → SSet.π₀ (coherentNat (U.obj a) (U.obj b)))
    (he : e b (𝟙 _) = SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 _)))
    (he' : ∀ {a a' : C} (g : a ⟶ a') (m : L.obj a' ⟶ L.obj b),
      e a (L.map g ≫ m) = SSet.mapπ₀ (coherentNat.precomp (U.map g) (U.obj b)) (e a' m))
    {Q : C' ⥤ Type u} (q : L ⋙ Q ≅ U ⋙ (evaluation D SSet.{u}).obj d ⋙ SSet.π₀Functor) {a : C}
    (m : L.obj a ⟶ L.obj b) (x : (U.obj a).obj d _⦋0⦌) :
    SSet.mapπ₀ (coherentNat.evalAt d x) (e a m) =
      q.hom.app b (Q.map m (q.inv.app a (SSet.π₀.mk x))) := by
  let φ (a : C) (m : ULift.{u} (L.obj a ⟶ L.obj b)) :
      ULift.{v} (Q.obj (L.obj a) ⟶ Q.obj (L.obj b)) :=
    ⟨↾fun t => q.inv.app b (value d (e a m.down) (q.hom.app a t))⟩
  have hφ {a a' : C} (f : a ⟶ a') (m : L.obj a' ⟶ L.obj b) :
      φ a ⟨L.map f ≫ m⟩ = ⟨Q.map (L.map f) ≫ (φ a' ⟨m⟩).down⟩ := by
    refine ULift.ext _ _ ?_
    ext t
    exact congrArg (q.inv.app b) (((congrArg (value d · _) (he' f m)).trans
      (value_precomp d (U.map f) _ _)).trans (congrArg (value d (e a' m))
        (NatTrans.naturality_apply q.hom f t).symm))
  have h : φ a ⟨m⟩ = ⟨Q.map m ≫ (φ b ⟨𝟙 _⟩).down⟩ :=
    (congrArg (φ a ⟨·⟩) (Category.comp_id m).symm).trans
      (LocalizedHom.app_map_eq L W (F := yoneda.obj (L.obj b) ⋙ uliftFunctor.{u})
        (G := (Q.op ⋙ yoneda.obj (Q.obj (L.obj b))) ⋙ uliftFunctor.{v}) φ
        (fun f x => hφ f x.down) m ⟨𝟙 _⟩)
  have hq (c : C) (t : SSet.π₀ ((U.obj c).obj d)) : q.hom.app c (q.inv.app c t) = t :=
    q.inv_hom_id_app_apply c t
  have h₁ (t : SSet.π₀ ((U.obj b).obj d)) : value d (e b (𝟙 _)) t = t := by
    obtain ⟨y, rfl⟩ := t.mk_surjective
    exact (congrArg (SSet.mapπ₀ (coherentNat.evalAt d y)) he).trans
      (congrArg SSet.π₀.mk (coherentNat.evalAt_ofNatTrans _ d y))
  exact ((hq b _).trans (congrArg (value d (e a m)) (hq a (SSet.π₀.mk x)))).symm.trans
    ((congrArg (fun t => q.hom.app b (t.down (q.inv.app a (SSet.π₀.mk x)))) h).trans
      ((hq b _).trans (h₁ _)))

end Checks.DiagramLocalization
