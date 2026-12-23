import Canon.Lemmas.DerivedGeometry.BaseChange.FlatPushout
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.InfinityCat.NerveStrictSquare

/-!
# Extensions by cells are pushouts of commutative dg algebras

The pushout of two extensions of a semifree algebra by cells is a pushout in the infinity-category
of commutative dg algebras.

## Main results

* `DerivedGeometry.isPushoutSquare_semifreePushout`
-/

universe u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite CoherentNerve InfinityCat
  HomotopicalAlgebra SSet.modelCategoryQuillen CommDGAlgCat FoundationalLemmas.SigmaInfinity

noncomputable section

namespace DerivedGeometry

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [CommRing k] [Algebra ℚ k]

open CellExtension

section squares

variable {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {A B A' B' : C} {top : A ⟶ B}
  {left : A ⟶ A'} {right : B ⟶ B'} {bot : A' ⟶ B'} (w : left ≫ bot = top ≫ right)

/-- The image of a commutative square under a functor. -/
theorem squareOfMaps_comp : squareOfMaps top left right bot w ⋙ G =
    squareOfMaps (G.map top) (G.map left) (G.map right) (G.map bot)
      (by rw [← G.map_comp, ← G.map_comp, w]) := by
  refine functor_ext_square (fun c => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) fun h => ?_
  · obtain ⟨a, b⟩ := c
    fin_cases a <;> fin_cases b <;> rfl
  · exact ((congrArg G.map (squareOfMaps_top _ _ _ _ w h)).trans
      (squareOfMaps_top _ _ _ _ _ h).symm).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ((congrArg G.map (squareOfMaps_left _ _ _ _ w h)).trans
      (squareOfMaps_left _ _ _ _ _ h).symm).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ((congrArg G.map (squareOfMaps_right _ _ _ _ w h)).trans
      (squareOfMaps_right _ _ _ _ _ h).symm).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ((congrArg G.map (squareOfMaps_bottom _ _ _ _ w h)).trans
      (squareOfMaps_bottom _ _ _ _ _ h).symm).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm

end squares

section cells

variable {R : (semifreeAlgebras k).Obj} (E F : CellExtension R.1)

/-- The square of the pushout of two extensions commutes. -/
theorem semifreePushout_w :
    homOfMap (X := R) (Y := semifreeTotal F) F.incl ≫
        homOfMap (X := semifreeTotal F) (Y := semifreePushout E F) (F.pushHom E.incl) =
      homOfMap (X := R) (Y := semifreeTotal E) E.incl ≫
        homOfMap (X := semifreeTotal E) (Y := semifreePushout E F) (F.push E.incl).incl :=
  (homOfMap_comp _ _).symm.trans
    ((congrArg homOfMap (F.incl_pushHom E.incl)).trans (homOfMap_comp _ _))

/-- The square of the pushout of two extensions. -/
abbrev semifreePushoutSquare : Fin 2 × Fin 2 ⥤ (semifreeAlgebras k).Obj :=
  squareOfMaps _ _ _ _ (semifreePushout_w E F)

/-- **The pushout of two extensions by cells is a pushout of commutative dg algebras.** -/
theorem isPushoutSquare_semifreePushout :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (strictSquare (semifreePushoutSquare E F)))
      ((unitSquareTriangle 1 0).map (strictSquare (semifreePushoutSquare E F))) := by
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have hfib : ∀ (G : CellExtension R.1) (Z : (semifreeAlgebras k).Obj),
      Fibration (sPrecomp (homOfMap (X := R) (Y := semifreeTotal G) G.incl) Z) := fun G Z => by
    rw [sPrecomp_homOfMap]
    exact G.fibration_mapsPrecomp_incl (eq_zero_of_isSemifree_of_neg R.2) Z.1
  let S := semifreePushoutSquare E F
  have hl : cornerMap S (0, 0) (0, 1) = homOfMap (X := R) (Y := semifreeTotal F) F.incl :=
    squareOfMaps_left _ _ _ _ (semifreePushout_w E F) _
  have ht : cornerMap S (0, 0) (1, 0) = homOfMap (X := R) (Y := semifreeTotal E) E.incl :=
    squareOfMaps_top _ _ _ _ (semifreePushout_w E F) _
  have : ∀ y, Fibration (sPrecomp (cornerMap S (0, 0) (0, 1)) y) := fun y => hl ▸ hfib F y
  have : ∀ y, Fibration (sPrecomp (cornerMap S (0, 0) (1, 0)) y) := fun y => ht ▸ hfib E y
  have hr : cornerMap S (1, 0) (1, 1) =
      homOfMap (X := semifreeTotal E) (Y := semifreePushout E F) (F.push E.incl).incl :=
    squareOfMaps_right _ _ _ _ (semifreePushout_w E F) _
  have hb : cornerMap S (0, 1) (1, 1) =
      homOfMap (X := semifreeTotal F) (Y := semifreePushout E F) (F.pushHom E.incl) :=
    squareOfMaps_bottom _ _ _ _ (semifreePushout_w E F) _
  refine isPushoutSquare_strictSquare_of_strictPushout S fun T d x y hxy => ?_
  have key := existsUnique_sHom_semifreePushout E F T d y x
    ((congrArg (fun f => sComp (constSimplex f d) y) ht.symm).trans
      (hxy.symm.trans (congrArg (fun f => sComp (constSimplex f d) x) hl)))
  obtain ⟨z, ⟨h₁, h₂⟩, hz⟩ := key
  refine ⟨z, ⟨(congrArg (fun f => sComp (constSimplex f d) z) hb).trans h₂,
    (congrArg (fun f => sComp (constSimplex f d) z) hr).trans h₁⟩, fun z' hz' => hz z' ⟨?_, ?_⟩⟩
  · exact (congrArg (fun f => sComp (constSimplex f d) z') hr.symm).trans hz'.2
  · exact (congrArg (fun f => sComp (constSimplex f d) z') hb.symm).trans hz'.1

end cells

end DerivedGeometry
