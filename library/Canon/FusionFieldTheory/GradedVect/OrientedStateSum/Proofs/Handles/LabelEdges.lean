/-
The edges over an edge of adjoint labels.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.AdjointEdges
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowTranspose
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ModelSquares
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.LevelTwo

/-!
# The edges over an edge of adjoint labels

A square of a 3-fold target is an edge of the last two directions over an edge of the first, read
in the fibrant model. The squares of adjoint bimodule functors between semisimple bimodule
categories over separable tensor categories are in the components of adjoint edges, since the
space of arrows between two objects maps to these edges.

## Main definitions and results

* `FusionFieldTheory.Handles.squareEdge`: squares as edges over an edge in the model.
* `FusionFieldTheory.Handles.labelSquare`: the square of a bimodule functor.
* `FusionFieldTheory.Handles.exists_adjunction_labelSquare`: **adjoint labels give adjoint edges.**
* `FusionFieldTheory.Handles.π₀_mk_squareEdge_injective`: the model does not change components.
* `FusionFieldTheory.Handles.π₀_mk_squareEdge_of_squareReading`: edges from their squares.
* `FusionFieldTheory.Handles.modelEdges_squareEdge`: maps of targets commute with the reading.
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open HigherCat.Bridge (mapPoint pinnedι pinned cellPlaceInv levelPoint onePlace)
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values
open CobordismGeneral.Slices (appendLast)
open FusionFieldTheory.Dualizable (arr pt)
open TensorCat.TCPresentation (doubleArrowMap homSpaceArrow)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

/-- The square of the plane of a bimodule functor. -/
def labelSquare {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation k A) {C D : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C D}
    (f : M ⟶ N) :
    ((A.obj (1 : ℕ)).obj (op ((appendZeroFunctor 2 1).obj (cellIndex 1 1)))) _⦋0⦌ :=
  ((A.obj (1 : ℕ)).map (eqToHom (funext fun i => by fin_cases i <;> rfl :
      (appendZeroFunctor 2 1).obj (cellIndex 1 1) =
        (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).op).app (op ⦋0⦌)
    (objMap (doubleArrowMap (A.obj (1 : ℕ)) (P.one M) (P.one N)) (P.two f))

/-- The first leg of a map of levelwise homotopy fibre products. -/
theorem hoPullbackMap_fst {J : Type*} [Category J] {F G H F' G' H' : J ⥤ SSet.{0}} {f : F ⟶ H}
    {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'} (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H')
    (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g') :
    hoPullbackFunctor.map a b c h₁ h₂ ≫ hoPullbackFunctor.fst f' g' =
      hoPullbackFunctor.fst f g ≫ a :=
  NatTrans.ext (funext fun K => hoPullback.map_fst _ _ _ (congrArg (fun t => t.app K) h₁)
    (congrArg (fun t => t.app K) h₂))

/-- The index of the cells of the first degree at level zero. -/
theorem squareIndex_eq : (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌) =
    (consFunctor 1).obj (⦋1⦌, zeroIndex 1) :=
  funext fun i => by fin_cases i <;> rfl

/-- An identification of indices, at a place. -/
theorem eqToHom_pi_apply {k k' : Fin 2 → SimplexCategory} (h : k = k') (i : Fin 2) :
    eqToHom h i = eqToHom (congrFun h i) := by
  subst h
  rfl

/-- The place of the cells of the first degree at level zero. -/
theorem squarePlace_eq :
    cellPlaceInv ⦋1⦌ ⦋0⦌ ≫ (consFunctor 1).map (Prod.mkHom (𝟙 ⦋1⦌) (toZero ((onePlace 0).obj ⦋0⦌)))
      = eqToHom squareIndex_eq := by
  funext i
  fin_cases i
  · rw [eqToHom_pi_apply squareIndex_eq]
    ext a
    rfl
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

section Image

variable {X V : NUpleSimplicialSpace.{0} 2}

/-- The image of an arrow lies over the image of its point of the arrows. -/
theorem mapPoint_arr_image (hV : IsCompleteNFoldSegal V) (ψ : X ⟶ V) {u v : X.Obj}
    (d : (X.homSpace u v).Obj) :
    mapPoint (pinnedι (V.cells 1))
        (arr (n := 0) hV (objMap (homSpaceMapOfEq ψ rfl rfl) d)).edge =
      (V.map (eqToHom squareIndex_eq).op).app (op ⦋0⦌)
        ((ψ.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌)
          (objMap (homSpaceArrow X u v) d)) := by
  let d' := objMap (homSpaceMapOfEq ψ (x := u) (y := v) rfl rfl) d
  have hfst : homSpaceMapOfEq ψ rfl rfl ≫ homSpaceArrow V (objMap ψ u) (objMap ψ v) =
      homSpaceArrow X u v ≫ (curryMap ψ).app (op ⦋1⦌) :=
    hoPullbackMap_fst _ _ _ _ _
  refine (Dualizable.mapPoint_pinnedι_arrFunctor hV _ _ d').trans ?_
  rw [← squarePlace_eq, op_comp, V.map_comp]
  refine congrArg ((V.map (cellPlaceInv (n := 0) ⦋1⦌ ⦋0⦌).op).app (op ⦋0⦌)) ?_
  refine (congrArg (fun t => t.app (op ⦋0⦌) d') ((homSpaceArrow V _ _).naturality
    (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)).trans ?_
  exact congrArg ((V.map ((consFunctor 1).map (Prod.mkHom (𝟙 ⦋1⦌)
      (toZero ((onePlace 0).obj ⦋0⦌)))).op).app (op ⦋0⦌))
    (congrArg (fun t => (t.app (op (zeroIndex 1))).app (op ⦋0⦌) d) hfst)

/-- **Adjoint arrows give adjoint edges** over the images of their points. -/
theorem exists_adjunction_image (hX : IsCompleteNFoldSegal X)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
    (ψ : X ⟶ C.obj oneLabel) {u v : X.Obj} {d : (X.homSpace u v).Obj}
    {e : (X.homSpace v u).Obj}
    (adj : Bicategory.Adjunction (arr (n := 0) hX d) (arr (n := 0) hX e)) :
    ∃ (a b : LabelBicat hC oneLabel) (f : a ⟶ b) (g : b ⟶ a), Nonempty (f ⊣ g) ∧
      mapPoint (pinnedι _) f.edge = ((C.obj oneLabel).map (eqToHom squareIndex_eq).op).app (op ⦋0⦌)
        ((ψ.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌)
          (objMap (homSpaceArrow X u v) d)) ∧
      mapPoint (pinnedι _) g.edge = ((C.obj oneLabel).map (eqToHom squareIndex_eq).op).app (op ⦋0⦌)
        ((ψ.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌)
          (objMap (homSpaceArrow X v u) e)) := by
  obtain ⟨a₁⟩ := Dualizable.nonempty_adjunction_arr_objMap (n := 0) hX adj ψ (hC.2 oneLabel)
  exact ⟨_, _, _, _, ⟨a₁⟩, mapPoint_arr_image _ ψ d, mapPoint_arr_image _ ψ e⟩

end Image

section Cast

/-- A natural map of diagrams commutes with identifications of indices. -/
theorem natural_map_eqToHom {J : Type} [Category J] {G F : J ⥤ SSet.{0}} (α : G ⟶ F) {c c' e : J}
    (h : c = c') (p : c' = e) (f : c ⟶ e) (hf : f = eqToHom (h.trans p)) (w : (G.obj c) _⦋0⦌) :
    (F.map f).app (op ⦋0⦌) ((α.app c).app (op ⦋0⦌) w) =
      (F.map (eqToHom p)).app (op ⦋0⦌)
        ((α.app c').app (op ⦋0⦌) ((G.map (eqToHom h)).app (op ⦋0⦌) w)) := by
  subst hf h p
  simp

end Cast

variable {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- A square of the plane as an edge of the last two directions over an edge of the first, in the
fibrant model. -/
def squareEdge (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
    (w : ((A.obj (1 : ℕ)).obj (op ((appendZeroFunctor 2 1).obj (cellIndex 1 1)))) _⦋0⦌) :
    levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model A)) 1 :=
  ((Local.model A).map (eqToHom planeEdgeIndex.symm)).app (op ⦋0⦌)
    (((Canon.InjectiveReplacement.unit (Functor.uncurry.obj A)).app
      ((appendLast 2).obj (Local.Index.mk 1 (cellIndex 1 1)))).app (op ⦋0⦌) w)

/-- The edges over an edge of the models of two targets. -/
abbrev modelEdges (ι : D ⟶ A) :
    Functor.curry.obj (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model D) ⟶
      Functor.curry.obj (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model A) :=
  Functor.curry.map (Functor.whiskerLeft (fixIndex (.mk 1) 2) (Functor.whiskerLeft (lastThree 0)
    (Canon.InjectiveReplacement.map (Functor.uncurry.map ι))))

/-- Identifications of indices cancel on points. -/
theorem map_eqToHom_app_cancel {J : Type} [Category J] (F : J ⥤ SSet.{0}) {c c' : J} (h : c = c')
    (h' : c' = c) (x : (F.obj c) _⦋0⦌) :
    (F.map (eqToHom h')).app (op ⦋0⦌) ((F.map (eqToHom h)).app (op ⦋0⦌) x) = x := by
  subst h
  simp

/-- The replacement does not change components. -/
theorem π₀_mk_squareEdge_injective
    {w w' : ((A.obj (1 : ℕ)).obj (op ((appendZeroFunctor 2 1).obj (cellIndex 1 1)))) _⦋0⦌}
    (h : SSet.π₀.mk (squareEdge A w) = SSet.π₀.mk (squareEdge A w')) :
    SSet.π₀.mk w = SSet.π₀.mk w' := by
  have hb := ((Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit (Functor.uncurry.obj A)
      ((appendLast 2).obj (Local.Index.mk 1 (cellIndex 1 1))))).bijective_mapπ₀.1
  refine hb ((SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm))
  have h' := (SSet.mapπ₀_mk ((Local.model A).map (eqToHom planeEdgeIndex)) _).symm.trans
    ((congrArg _ h).trans (SSet.mapπ₀_mk _ _))
  exact (congrArg SSet.π₀.mk (map_eqToHom_app_cancel (Local.model A) planeEdgeIndex.symm
    planeEdgeIndex _)).symm.trans (h'.trans (congrArg SSet.π₀.mk
      (map_eqToHom_app_cancel (Local.model A) planeEdgeIndex.symm planeEdgeIndex _)))

/-- An edge whose square, read in the truncation, is in the component of a square of the target is
in the component of that square as an edge. -/
theorem π₀_mk_squareEdge_of_squareReading
    (e : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model A)) 1)
    (w : ((A.obj (1 : ℕ)).obj (op ((appendZeroFunctor 2 1).obj (cellIndex 1 1)))) _⦋0⦌)
    (h : SSet.π₀.mk ((Extension.squareReading A).app (op ⦋0⦌) (planeEdge e)) =
      SSet.π₀.mk (((Canon.InjectiveReplacement.unit (Functor.uncurry.obj
        (A ⋙ truncation 2 1))).app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) w)) :
    SSet.π₀.mk e = SSet.π₀.mk (squareEdge A w) := by
  let c : Local.Index 2 := Local.Index.mk 1 (cellIndex 1 1)
  have hu := congrArg (fun t => (t.app c).app (op ⦋0⦌) w)
    (Canon.InjectiveReplacement.whiskerLeft_unit_reindex (appendLast 2) (Functor.uncurry.obj A))
  have hb := ((Bridge.isWeakEquivalence_iff _).1
    (Bridge.isLevelwiseWeakEquivalence_reindex (appendLast 2) (Functor.uncurry.obj A)
      c)).bijective_mapπ₀.1
  have hp : SSet.π₀.mk (planeEdge e) = SSet.π₀.mk
      (((Canon.InjectiveReplacement.unit (Functor.uncurry.obj A)).app
        ((appendLast 2).obj c)).app (op ⦋0⦌) w) :=
    hb ((SSet.mapπ₀_mk _ _).trans ((h.trans (congrArg SSet.π₀.mk hu.symm)).trans
      (SSet.mapπ₀_mk _ _).symm))
  have h' := (SSet.mapπ₀_mk ((Local.model A).map (eqToHom planeEdgeIndex.symm)) _).symm.trans
    ((congrArg _ hp).trans (SSet.mapπ₀_mk _ _))
  exact (congrArg SSet.π₀.mk (map_eqToHom_app_cancel (Local.model A) planeEdgeIndex
    planeEdgeIndex.symm e)).symm.trans h'

/-- Maps of targets commute with the reading of squares as edges. -/
theorem modelEdges_squareEdge (ι : D ⟶ A)
    (w : ((D.obj (1 : ℕ)).obj (op ((appendZeroFunctor 2 1).obj (cellIndex 1 1)))) _⦋0⦌) :
    mapPoint (Bridge.cellsMap 1 ((modelEdges ι).app oneLabel)) (squareEdge D w) =
      squareEdge A (((ι.app (1 : ℕ)).app
        (op ((appendZeroFunctor 2 1).obj (cellIndex 1 1)))).app (op ⦋0⦌) w) := by
  let M := Canon.InjectiveReplacement.map (Functor.uncurry.map ι)
  let d := (appendLast 2).obj (Local.Index.mk 1 (cellIndex 1 1))
  refine (congrArg (fun t => t.app (op ⦋0⦌) (((Canon.InjectiveReplacement.unit
    (Functor.uncurry.obj D)).app d).app (op ⦋0⦌) w))
      (M.naturality (eqToHom planeEdgeIndex.symm))).trans ?_
  exact congrArg (((Local.model A).map (eqToHom planeEdgeIndex.symm)).app (op ⦋0⦌))
    (congrArg (fun t => (t.app d).app (op ⦋0⦌) w)
      (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map ι)))

/-- The edges over an edge of the model, from the arrows of the first direction. -/
abbrev arrowsUnit (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    (A.obj (1 : ℕ)).curry.obj (op ⦋1⦌) ⟶
      (Functor.curry.obj (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model A)).obj oneLabel :=
  Functor.whiskerLeft (consIndex (.mk 1) 2).op ((Extension.spaceUnit A).app (1 : ℕ))

variable {k : Type} [Field k] [CharZero k] (P : TCPresentation k A)

/-- The arrows between two objects read as edges over an edge in the model. -/
abbrev arrowEdges (C E : FinTensorCat.{0, 0, 1} k) : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj E) ⟶
    (Functor.curry.obj (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model A)).obj oneLabel :=
  homSpaceArrow (A.obj (1 : ℕ)) (P.obj C) (P.obj E) ≫ arrowsUnit A

/-- A diagram on pairs at an identification of second indices. -/
theorem map_pair_eqToHom {J K L : Type*} [Category J] [Category K] [Category L] (F : J × K ⥤ L)
    (a : J) {b b' : K} (h : b = b') (h' : F.obj (a, b) = F.obj (a, b')) :
    F.map (Prod.mkHom (𝟙 a) (eqToHom h) : (a, b) ⟶ (a, b')) = eqToHom h' := by
  subst h
  exact F.map_id (a, b)

/-- An uncurried diagram at an identification of second indices. -/
theorem uncurry_map_eqToHom_snd {J K L : Type*} [Category J] [Category K] [Category L]
    (F : J ⥤ K ⥤ L)
    (a : J) {b b' : K} (h : b = b') (h' : (a, b) = (a, b')) :
    (Functor.uncurry.obj F).map (eqToHom h') = (F.obj a).map (eqToHom h) := by
  subst h
  simp

/-- The square of a bimodule functor, read as an edge. -/
theorem map_arrowEdges_labelSquare {C E : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C E}
    (f : M ⟶ N) :
    (((Functor.curry.obj (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model A)).obj oneLabel).map
        (eqToHom squareIndex_eq).op).app (op ⦋0⦌)
      (((arrowEdges P C E).app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌)
        (objMap (homSpaceArrow (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj E)) (P.one M) (P.one N))
          (P.two f))) =
      squareEdge A (labelSquare P f) := by
  have h₁ : objMap (doubleArrowMap (A.obj (1 : ℕ)) (P.one M) (P.one N)) (P.two f) =
      ((homSpaceArrow (A.obj (1 : ℕ)) (P.obj C) (P.obj E)).app
        (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌)
          (objMap (homSpaceArrow (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj E)) (P.one M) (P.one N))
            (P.two f)) := rfl
  have h₂ : ∀ z, ((arrowsUnit A).app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) z =
      ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj A)).app (oneLabel,
        op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1))))).app (op ⦋0⦌) z :=
    fun z => rfl
  let c : Local.Index 3 :=
    (oneLabel, op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1))))
  have hsquare : (appendZeroFunctor 2 1).obj (cellIndex 1 1) =
      (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) :=
    funext fun i => by fin_cases i <;> rfl
  have hc : c = (appendLast 2).obj (Local.Index.mk 1 (cellIndex 1 1)) :=
    Prod.ext rfl (congrArg op hsquare.symm)
  let F₁ := fixIndex (.mk 1) 2 ⋙ lastThree 0
  let g : c ⟶ F₁.obj (Local.Index.mk 1 (cellIndex 1 0)) :=
    F₁.map (Prod.mkHom (𝟙 oneLabel) (eqToHom squareIndex_eq).op)
  have hg : g = eqToHom (hc.trans planeEdgeIndex.symm) :=
    (congrArg (fun t => F₁.map (Prod.mkHom (𝟙 oneLabel) t)) (eqToHom_op squareIndex_eq)).trans
      (map_pair_eqToHom F₁ _ _ _)
  refine (congrArg (((Local.model A).map g).app (op ⦋0⦌))
    ((h₂ _).trans (congrArg (((Canon.InjectiveReplacement.unit (Functor.uncurry.obj A)).app
      c).app (op ⦋0⦌)) h₁.symm))).trans ?_
  refine (natural_map_eqToHom (Canon.InjectiveReplacement.unit (Functor.uncurry.obj A)) hc
    planeEdgeIndex.symm g hg _).trans ?_
  let d : Local.Index 3 := (appendLast 2).obj (Local.Index.mk 1 (cellIndex 1 1))
  let z := objMap (doubleArrowMap (A.obj (1 : ℕ)) (P.one M) (P.one N)) (P.two f)
  refine congrArg (fun t : (Functor.uncurry.obj A).obj c ⟶ (Functor.uncurry.obj A).obj d =>
    ((Local.model A).map (eqToHom planeEdgeIndex.symm)).app (op ⦋0⦌)
      (((Canon.InjectiveReplacement.unit (Functor.uncurry.obj A)).app d).app (op ⦋0⦌)
        (t.app (op ⦋0⦌) z))) ?_
  exact (uncurry_map_eqToHom_snd A oneLabel (congrArg op hsquare.symm) hc).trans
    (congrArg (A.obj (1 : ℕ)).map (eqToHom_op hsquare).symm)

/-- **Adjoint labels give adjoint edges.** -/
theorem exists_adjunction_labelSquare (hA : IsSymmetricMonoidalComplete A)
    {C E : FinTensorCat.{0, 0, 1} k} (hC : IsSeparable k C.carrier)
    (hE : IsSeparable k E.carrier) {M N : FinBimodCat k C E} [IsSemisimple M.carrier]
    [IsSemisimple N.carrier] {s : M ⟶ N} {t : N ⟶ M} (adj : Bicategory.Adjunction s t) :
    ∃ (a b : LabelBicat (isSymmetricMonoidalComplete_edge_model hA) oneLabel) (f : a ⟶ b)
      (g : b ⟶ a), Nonempty (f ⊣ g) ∧
      SSet.π₀.mk (mapPoint (pinnedι _) f.edge) = SSet.π₀.mk (squareEdge A (labelSquare P s)) ∧
      SSet.π₀.mk (mapPoint (pinnedι _) g.edge) = SSet.π₀.mk (squareEdge A (labelSquare P t)) := by
  obtain ⟨a₀⟩ := Dualizable.nonempty_adjunction_twoLabel P hC hE adj
  obtain ⟨a, b, f, g, h, hf, hg⟩ := exists_adjunction_image
    (X := oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj E))
    (isCompleteNFoldSegal_oneHom P C E) (isSymmetricMonoidalComplete_edge_model hA)
    (arrowEdges P C E) (u := P.one M) (v := P.one N) (d := P.two s) (e := P.two t) a₀
  exact ⟨a, b, f, g, h, congrArg SSet.π₀.mk (hf.trans (map_arrowEdges_labelSquare P s)),
    congrArg SSet.π₀.mk (hg.trans (map_arrowEdges_labelSquare P t))⟩

end FusionFieldTheory.Handles
