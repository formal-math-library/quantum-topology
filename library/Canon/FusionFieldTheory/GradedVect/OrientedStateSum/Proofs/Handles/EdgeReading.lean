/-
Morphisms of pinned arrows given by edges, and their images in the loops.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PinnedLoops

/-!
# Edges of pinned arrows

An edge of the space of arrows between two objects gives a morphism of its homotopy category; a
morphism of pinned edges whose arrow is the image of that edge is the image of this morphism.  A
reading of the arrows in the target of the loops then sends it to the class of the image of the
edge, along isomorphisms natural in all morphisms of arrows.

## Main results

* `FusionFieldTheory.Handles.exists_edge_arrFunctor`: **morphisms given by edges of arrows.**
* `FusionFieldTheory.Handles.exists_looped_edge`: **and their images in the loops.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (pt isMarked_cells edgeFunctor arrFunctor pairPins levelsMap
  arrow_zeroFunctor_map_homMk)

noncomputable section

namespace FusionFieldTheory.Handles

/-- The functor of a map takes the class of an edge to that of its image, at every dimension. -/
theorem exists_map_homOfEdge_levels {n : ℕ} {Y Y' : NUpleSimplicialSpace.{0} (n + 1)}
    (f : Y ⟶ Y') {a b : Y.Obj} (d : (Y.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource Y.zeroSlice d = Y.objZero a) (ht : edgeTarget Y.zeroSlice d = Y.objZero b) :
    ∃ (hs' : edgeSource Y'.zeroSlice (((levelsMap f).app (op ⦋1⦌)).app (op ⦋0⦌) d) =
        Y'.objZero (objMap f a))
      (ht' : edgeTarget Y'.zeroSlice (((levelsMap f).app (op ⦋1⦌)).app (op ⦋0⦌) d) =
        Y'.objZero (objMap f b)),
      (hoCat.map f).map (hoCat.homOfEdge d hs ht) =
        hoCat.homOfEdge (((levelsMap f).app (op ⦋1⦌)).app (op ⦋0⦌) d) hs' ht' := by
  have hf : ∀ z, ((levelsMap f).app (op ⦋0⦌)).app (op ⦋0⦌) (Y.objZero z) =
      Y'.objZero (objMap f z) := fun z =>
    congrArg (fun g => g.app (op ⦋0⦌) z)
      (f.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)
  refine ⟨(edgeSource_map (levelsMap f) d).trans ((congrArg _ hs).trans (hf a)),
    (edgeTarget_map (levelsMap f) d).trans ((congrArg _ ht).trans (hf b)), ?_⟩
  refine (hoCat.map_map_homMk f _).trans
    (congrArg (fun z => hoCat.homMk (x := objMap f a) (y := objMap f b) z) ?_)
  dsimp only [objMap, homSpaceMap, hoPullbackFunctor.map]
  exact congrArg SSet.yonedaEquiv ((hoPullback.lift_map _ _ _ _ _ _).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _)))

section Arrows

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {x y : X.Obj}

/-- The arrow of the morphism of an edge of arrows is the edge of its pinned cell. -/
theorem arrow_edgeFunctor_map_homOfEdge {a b : (X.homSpace x y).Obj}
    (s : ((X.homSpace x y).zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource _ s = (X.homSpace x y).objZero a)
    (ht : edgeTarget _ s = (X.homSpace x y).objZero b) :
    HoPoint.arrow ((edgeFunctor hX x y).map (hoCat.homOfEdge s hs ht)) =
      HoArrow.ofEdge (((pairPins X x y).app (op ⦋1⦌)).app (op ⦋0⦌) s) := by
  refine (HoPoint.arrow_map (pairPins X x y) _).trans ?_
  rw [hoCat.homOfEdge_eq_homMk, arrow_zeroFunctor_map_homMk]
  exact (congrArg (HoArrow.map (pairPins X x y)) (HoArrow.mk_point_eq_ofEdge s hs ht)).trans
    (HoArrow.map_ofEdge _ _)

/-- **A morphism of pinned edges whose arrow is the cell of an edge of arrows is the morphism of
that edge.** -/
theorem exists_edge_arrFunctor {a b : (X.homSpace x y).Obj}
    (s : ((X.homSpace x y).zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource _ s = (X.homSpace x y).objZero a)
    (ht : edgeTarget _ s = (X.homSpace x y).objZero b) {f f₂ : pt hX x ⟶ pt hX y} (η : f ⟶ f₂)
    (hη : HoPoint.arrow (hZ := (isMarked_cells hX).isPinned.segal 1) η =
      HoArrow.ofEdge (((pairPins X x y).app (op ⦋1⦌)).app (op ⦋0⦌) s)) :
    ∃ (ha : f = (arrFunctor hX x y).obj (hoCat.mk a))
      (hb : f₂ = (arrFunctor hX x y).obj (hoCat.mk b)),
      η ≫ eqToHom hb = eqToHom ha ≫ (arrFunctor hX x y).map (hoCat.homOfEdge s hs ht) := by
  have k := (arrow_edgeFunctor_map_homOfEdge hX s hs ht).trans hη.symm
  have ha : f = (arrFunctor hX x y).obj (hoCat.mk a) :=
    MarkedArr.ext' (congrArg (fun w : HoArrow _ => w.src) k).symm
  have hb : f₂ = (arrFunctor hX x y).obj (hoCat.mk b) :=
    MarkedArr.ext' (congrArg (fun w : HoArrow _ => w.tgt) k).symm
  subst ha hb
  refine ⟨rfl, rfl, ?_⟩
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (HoPoint.arrow_injective k).symm

end Arrows

section Loops

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {x y : X.Obj} {Z : NUpleSimplicialSpace.{0} (n + 1)} {C : Type*} [Category C]
  (L : C ⥤ hoCat Z) [L.IsEquivalence] (T : X.homSpace x y ⟶ Z)
  {E : (pt hX x ⟶ pt hX y) ⥤ C}

/-- **Morphisms given by edges of arrows are read in the loops as the classes of the images of
the edges**, along isomorphisms natural in all morphisms of arrows. -/
theorem exists_looped_edge (hE : arrFunctor hX x y ⋙ E ⋙ L ≅ hoCat.map T) :
    ∃ i : ∀ a : (X.homSpace x y).Obj, E.obj ((arrFunctor hX x y).obj (hoCat.mk a)) ≅
        L.inv.obj (hoCat.mk (objMap T a)),
      (∀ (a b : (X.homSpace x y).Obj) (g : hoCat.mk a ⟶ hoCat.mk b),
        E.map ((arrFunctor hX x y).map g) ≫ (i b).hom =
          (i a).hom ≫ L.inv.map ((hoCat.map T).map g)) ∧
      ∀ (a b : (X.homSpace x y).Obj) (s : ((X.homSpace x y).zeroSlice _⦋1⦌) _⦋0⦌),
        edgeSource _ s = (X.homSpace x y).objZero a →
        edgeTarget _ s = (X.homSpace x y).objZero b →
        ∀ {f f₂ : pt hX x ⟶ pt hX y} (η : f ⟶ f₂),
          HoPoint.arrow (hZ := (isMarked_cells hX).isPinned.segal 1) η =
              HoArrow.ofEdge (((pairPins X x y).app (op ⦋1⦌)).app (op ⦋0⦌) s) →
            ∃ (ha : f = (arrFunctor hX x y).obj (hoCat.mk a))
              (hb : f₂ = (arrFunctor hX x y).obj (hoCat.mk b))
              (hs' : edgeSource Z.zeroSlice (((levelsMap T).app (op ⦋1⦌)).app (op ⦋0⦌) s) =
                Z.objZero (objMap T a))
              (ht' : edgeTarget Z.zeroSlice (((levelsMap T).app (op ⦋1⦌)).app (op ⦋0⦌) s) =
                Z.objZero (objMap T b)),
              E.map η ≫ E.map (eqToHom hb) ≫ (i b).hom =
                E.map (eqToHom ha) ≫ (i a).hom ≫ L.inv.map (hoCat.homOfEdge
                  (((levelsMap T).app (op ⦋1⦌)).app (op ⦋0⦌) s) hs' ht') := by
  let N : arrFunctor hX x y ⋙ E ≅ hoCat.map T ⋙ L.inv :=
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ L.asEquivalence.unitIso ≪≫
      Functor.isoWhiskerRight hE L.inv
  refine ⟨fun a => N.app (hoCat.mk a), fun a b g => N.hom.naturality g,
    fun a b s hs ht f f₂ η hη => ?_⟩
  obtain ⟨ha, hb, h⟩ := exists_edge_arrFunctor hX s hs ht η hη
  obtain ⟨hs', ht', hT⟩ := exists_map_homOfEdge_levels T s hs ht
  refine ⟨ha, hb, hs', ht', ?_⟩
  rw [← Category.assoc, ← E.map_comp, h, E.map_comp, Category.assoc]
  exact congrArg _ ((N.hom.naturality (hoCat.homOfEdge s hs ht)).trans
    (congrArg (fun t => (N.app (hoCat.mk a)).hom ≫ L.inv.map t) hT))

end Loops

end FusionFieldTheory.Handles
