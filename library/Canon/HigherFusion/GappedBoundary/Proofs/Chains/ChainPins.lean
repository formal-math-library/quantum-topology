/-
Chains of endomorphisms as pinned simplices of the cells of degree one.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PinnedComposition
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.ChainSegal

/-!
# Chains of endomorphisms as pinned simplices

A chain of endomorphisms of an object `y` is a simplex of the cells of degree one with all its
vertices pinned at `y`, naturally in the length. So the homotopy category of chains of any length
maps to the points of the pinned simplices, and the edges of a chain go to their 1-morphisms.

* `HigherFusion.chainPins`: the maps.
* `HigherFusion.endChainsMap_comp_chainPins`: naturality in the length.
* `HigherFusion.chainPoints`: the functors, with `chainPoints_map` for the faces.
* `HigherFusion.endArr`: arrows as endomorphisms of a mark of `y`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.Reading (pointFunctor)

noncomputable section

namespace HigherFusion

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2))

/-- A family of levels of objects as the vertices of a simplex of the cells. -/
def verticesInv (a : SimplexCategory) :
    (onePlace n).op ⋙ (∏ᶜ fun _ : Fin (a.len + 1) => X.curry.obj (op ⦋0⦌)) ⟶
      (vertexRows ((X.cells 1) _⦋0⦌)).obj (op a) where
  app b := vertexPower.lift (op a) fun v =>
    (Pi.π (fun _ : Fin (a.len + 1) => X.curry.obj (op ⦋0⦌)) v).app ((onePlace n).op.obj b) ≫
      (placeInv X (op ⦋0⦌)).app b
  naturality _ _ β := vertexPower.hom_ext fun v =>
    (Functor.whiskerLeft (onePlace n).op
      (Pi.π (fun _ : Fin (a.len + 1) => X.curry.obj (op ⦋0⦌)) v) ≫ placeInv X (op ⦋0⦌)).naturality β

/-- The marks of a chain at `y`. -/
def chainMark (y : X.Obj) (a : SimplexCategory) :
    (Functor.const SimplexCategoryᵒᵖ).obj Δ[0] ⟶ marksRow (X.cells 1) (op a) :=
  (Functor.const _).map (SSet.const (X := Δ[0])
    (Y := discrete.obj (Fin (a.len + 1) → levelPoint (X.cells 1) 0)) fun _ => objMark X y)

/-- The vertices of the levels of chains as vertices of cells. -/
theorem chainVertices_comp_verticesInv (a : SimplexCategory) :
    Functor.whiskerLeft (onePlace n).op (chainVertices X a) ≫ verticesInv X a =
      placeInv X (op a) ≫ (vertexLeg (X.cells 1)).app (op a) :=
  NatTrans.ext (funext fun b => vertexPower.hom_ext fun v => by
    refine Eq.trans ?_ (congrArg (fun t => t.app b)
      (curryMap_comp_placeInv X (SimplexCategory.const ⦋0⦌ a v).op))
    exact congrArg (fun t => t.app ((onePlace n).op.obj b) ≫ (placeInv X (op ⦋0⦌)).app b)
      (Pi.lift_π (fun i => X.curry.map (SimplexCategory.const ⦋0⦌ a i).op) v))

/-- The constant family at `y` as marks. -/
theorem objPoints_comp_verticesInv (y : X.Obj) (a : SimplexCategory) :
    Functor.whiskerLeft (onePlace n).op (Pi.lift fun _ : Fin (a.len + 1) => X.objPoint y) ≫
        verticesInv X a =
      chainMark X y a ≫ (markLeg (X.cells 1)).app (op a) :=
  NatTrans.ext (funext fun b => vertexPower.hom_ext fun v => by
    refine Eq.trans ?_ ((objPoint_comp_placeInv X y b).trans (SSet.const_comp _ _).symm)
    exact congrArg (fun t => t.app ((onePlace n).op.obj b) ≫ (placeInv X (op ⦋0⦌)).app b)
      (Pi.lift_π (fun _ : Fin (a.len + 1) => X.objPoint y) v))

/-- **Chains of endomorphisms as pinned simplices.** -/
def chainPins (y : X.Obj) (a : SimplexCategory) :
    (endChainSpace X y a).zeroSlice ⟶ (pinned (X.cells 1)).obj (op a) :=
  hoPullbackFunctor.map
    (f := Functor.whiskerLeft (onePlace n).op (chainVertices X a))
    (g := Functor.whiskerLeft (onePlace n).op (Pi.lift fun _ : Fin (a.len + 1) => X.objPoint y))
    (placeInv X (op a)) (chainMark X y a) (verticesInv X a) (chainVertices_comp_verticesInv X a)
    (objPoints_comp_verticesInv X y a)

/-- The marks of a chain are `y`. -/
theorem marksLeg_chainPins (y : X.Obj) (a : SimplexCategory) (b : SimplexCategoryᵒᵖ)
    (t : ((endChainSpace X y a).zeroSlice.obj b) _⦋0⦌) :
    (((marksLeg (X.cells 1)).app (op a)).app b).app (op ⦋0⦌)
      (((chainPins X y a).app b).app (op ⦋0⦌) t) = fun _ => objMark X y :=
  congrArg (fun k => k.app (op ⦋0⦌) t) (hoPullback.map_snd _ _ _
    (congrArg (fun t => t.app b) (chainVertices_comp_verticesInv X a))
    (congrArg (fun t => t.app b) (objPoints_comp_verticesInv X y a)))

variable {X}

/-- **The pins of chains are natural in the length.** -/
theorem endChainsMap_comp_chainPins (y : X.Obj) {a a' : SimplexCategory} (θ : a' ⟶ a)
    (b : SimplexCategoryᵒᵖ) :
    (endChainsMap y θ).app ((onePlace n).op.obj b) ≫ (chainPins X y a').app b =
      (chainPins X y a).app b ≫ ((pinned (X.cells 1)).map θ.op).app b := by
  have h₁ : chainVertices X a ≫ Pi.lift (fun i => Pi.π _ (θ.toOrderHom i)) =
      X.curry.map θ.op ≫ chainVertices X a' := (map_comp_chainVertices θ).symm
  have h₂ : (Pi.lift fun _ : Fin (a.len + 1) => X.objPoint y) ≫
      Pi.lift (fun i => Pi.π _ (θ.toOrderHom i)) =
        𝟙 _ ≫ Pi.lift fun _ : Fin (a'.len + 1) => X.objPoint y :=
    Pi.hom_ext _ _ fun i => by simp
  refine (hoPullback.map_comp _ _ _ (congr_app h₁ ((onePlace n).op.obj b))
    (congr_app h₂ ((onePlace n).op.obj b)) _ _ _
    (congrArg (fun t => t.app b) (chainVertices_comp_verticesInv X a'))
    (congrArg (fun t => t.app b) (objPoints_comp_verticesInv X y a'))).trans (Eq.trans ?_
    (hoPullback.map_comp _ _ _
      (congrArg (fun t => t.app b) (chainVertices_comp_verticesInv X a))
      (congrArg (fun t => t.app b) (objPoints_comp_verticesInv X y a))
      (((X.cells 1).map θ.op).app b)
      (((vertexRows (discreteSpace (levelPoint (X.cells 1) 0))).map θ.op).app b)
      (((vertexRows ((X.cells 1) _⦋0⦌)).map θ.op).app b)
      (congrArg (fun t => t.app b) ((vertexLeg (X.cells 1)).naturality θ.op).symm)
      (congrArg (fun t => t.app b) ((markLeg (X.cells 1)).naturality θ.op).symm)).symm)
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact congrArg (fun t => t.app b) (curryMap_comp_placeInv X θ.op)
  · refine (Category.id_comp ((chainMark X y a').app b)).trans ?_
    exact (SSet.const_comp (fun _ => objMark X y)
      (((vertexRows (discreteSpace (levelPoint (X.cells 1) 0))).map θ.op).app b)).symm
  · refine vertexPower.hom_ext fun v => ?_
    exact congrArg (fun t => t.app ((onePlace n).op.obj b) ≫ (placeInv X (op ⦋0⦌)).app b)
      (Pi.lift_π (fun i => Pi.π (fun _ : Fin (a.len + 1) => X.curry.obj (op ⦋0⦌))
        (θ.toOrderHom i)) v)

/-- A chain of length one is the pinned edge of its arrow. -/
theorem endChainsOneToHom_comp_pairPins (y : X.Obj) (b : SimplexCategoryᵒᵖ) :
    (endChainsOneToHom (Y := X) y).app ((onePlace n).op.obj b) ≫ (pairPins X y y).app b =
      (chainPins X y ⦋1⦌).app b := by
  have h₁ : chainVertices X ⦋1⦌ ≫
      lift (Pi.π (fun _ : Fin 2 => X.curry.obj (op ⦋0⦌)) 0) (Pi.π _ 1) =
        𝟙 _ ≫ lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    ext : 1 <;> simp [chainVertices]
  have h₂ : (Pi.lift fun _ : Fin 2 => X.objPoint y) ≫
      lift (Pi.π (fun _ : Fin 2 => X.curry.obj (op ⦋0⦌)) 0) (Pi.π _ 1) =
        𝟙 _ ≫ lift (X.objPoint y) (X.objPoint y) := by
    ext : 1 <;> simp
  refine (hoPullback.map_comp _ _ _ (congr_app h₁ ((onePlace n).op.obj b))
    (congr_app h₂ ((onePlace n).op.obj b)) _ _ _
    (congrArg (fun t => t.app b) (ends_comp_endsInv X))
    (congrArg (fun t => t.app b) (objPoints_comp_endsInv X y y))).trans ?_
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact Category.id_comp _
  · refine (Category.id_comp _).trans ?_
    exact congrArg SSet.const (funext fun v : Fin 2 => by fin_cases v <;> rfl)
  · refine vertexPower.hom_ext fun v : Fin 2 => ?_
    fin_cases v <;> rfl

variable (hX : IsCompleteNFoldSegal X) (y : X.Obj)

/-- The homotopy category of chains in the points of pinned simplices. -/
def chainPoints (a : ℕ) :
    hoCat (endChainSpace X y ⦋a⦌) ⥤ HoPoint ((isMarked_cells hX).isPinned.segal a) :=
  zeroFunctor (isCompleteNFoldSegal_endChainSpace hX y a) ⋙ HoPoint.map (chainPins X y ⦋a⦌)

/-- An arrow as an endomorphism of a mark equal to that of `y`. -/
def endArr (m : MarkedBicat (isMarked_cells hX)) (hm : m.mark = objMark X y) :
    hoCat (X.homSpace y y) ⥤ MarkedArr (isMarked_cells hX) m m where
  obj p :=
    { edge := ((arrFunctor hX y y).obj p).edge
      start_eq := ((arrFunctor hX y y).obj p).start_eq.trans hm.symm
      end_eq := ((arrFunctor hX y y).obj p).end_eq.trans hm.symm }
  map f := (arrFunctor hX y y).map f
  map_id _ := (arrFunctor hX y y).map_id _
  map_comp _ _ := (arrFunctor hX y y).map_comp _ _

instance (m : MarkedBicat (isMarked_cells hX)) (hm : m.mark = objMark X y) :
    (endArr hX y m hm).IsEquivalence := by
  obtain ⟨mk⟩ := m
  obtain rfl : mk = objMark X y := hm
  exact inferInstanceAs (arrFunctor hX y y).IsEquivalence

/-- The marks of the simplex of a chain. -/
theorem markAt_chainPoints (a : ℕ) (T : hoCat (endChainSpace X y ⦋a⦌)) (v : Fin (a + 1)) :
    markAt (pinnedMark (X.cells 1)) ((chainPoints hX y a).obj T).point v = objMark X y :=
  (marksOf_levelMap (W := X.cells 1) (SimplexCategory.const ⦋0⦌ ⦋a⦌ v)
    ((chainPoints hX y a).obj T).point 0).trans
    (congrFun (marksLeg_chainPins X y ⦋a⦌ (op ⦋0⦌)
      ((zeroFunctor (isCompleteNFoldSegal_endChainSpace hX y a)).obj T).point) v)

/-- **The faces of the simplices of chains are the simplices of the faces.** -/
theorem chainPoints_map {a b : ℕ} (θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋a⦌) :
    hoCat.map (endChainsMap y θ) ⋙ chainPoints hX y b =
      chainPoints hX y a ⋙ HoPoint.map ((pinned (X.cells 1)).map θ.op) := by
  have hn : hoCat.map (endChainsMap y θ) ⋙ zeroFunctor (isCompleteNFoldSegal_endChainSpace hX y b) =
      zeroFunctor (isCompleteNFoldSegal_endChainSpace hX y a) ⋙
        HoPoint.map (levelsMap (endChainsMap y θ)) :=
    BraidedDualizability.toPoints_naturality (isCompleteNFoldSegal_endChainSpace hX y a)
      (isCompleteNFoldSegal_endChainSpace hX y b) (endChainsMap y θ)
  have hc : levelsMap (endChainsMap y θ) ≫ chainPins X y ⦋b⦌ =
      chainPins X y ⦋a⦌ ≫ (pinned (X.cells 1)).map θ.op :=
    NatTrans.ext (funext fun c => endChainsMap_comp_chainPins y θ c)
  rw [chainPoints, ← Functor.assoc, hn, Functor.assoc, ← HoPoint.map_comp, hc, HoPoint.map_comp]
  rfl

/-- The arrow of a chain of length one, on points, is the pinned edge of the chain. -/
theorem map_endChainsOneToHom_endArr (m : MarkedBicat (isMarked_cells hX))
    (hm : m.mark = objMark X y) :
    hoCat.map (endChainsOneToHom y) ⋙ endArr hX y m hm ⋙ pointFunctor m m =
      chainPoints hX y 1 := by
  have hn : hoCat.map (endChainsOneToHom (Y := X) y) ⋙
        zeroFunctor (isCompleteNFoldSegal_homSpace hX y y) =
      zeroFunctor (isCompleteNFoldSegal_endChainSpace hX y 1) ⋙
        HoPoint.map (levelsMap (endChainsOneToHom y)) :=
    BraidedDualizability.toPoints_naturality (isCompleteNFoldSegal_endChainSpace hX y 1)
      (isCompleteNFoldSegal_homSpace hX y y) (endChainsOneToHom y)
  have hc : levelsMap (endChainsOneToHom (Y := X) y) ≫ pairPins X y y = chainPins X y ⦋1⦌ :=
    NatTrans.ext (funext fun c => endChainsOneToHom_comp_pairPins y c)
  change hoCat.map (endChainsOneToHom (Y := X) y) ⋙
    zeroFunctor (isCompleteNFoldSegal_homSpace hX y y) ⋙ HoPoint.map (pairPins X y y) = _
  rw [← Functor.assoc, hn, Functor.assoc, ← HoPoint.map_comp, hc]
  rfl

/-- **An edge of a chain, as an endomorphism, is that edge of its simplex.** -/
theorem edge_endArr (m : MarkedBicat (isMarked_cells hX)) (hm : m.mark = objMark X y) {a : ℕ}
    (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌) :
    chainPoints hX y a ⋙ HoPoint.map ((pinned (X.cells 1)).map θ.op) =
      (hoCat.map (chainEdge y θ) ⋙ endArr hX y m hm) ⋙ pointFunctor m m := by
  rw [← chainPoints_map, ← map_endChainsOneToHom_endArr hX y m hm, chainEdge, hoCat.map_comp]
  rfl

end HigherFusion
