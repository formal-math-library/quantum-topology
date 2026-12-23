/-
The lower side of an oriented theory at selected loops is left adjoint to the upper side.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedEdgeAdjoint
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedSquaresFamily
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SideSelections
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SideRows
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SidePins
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.LabelImages
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.TwistedCyclic
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.EmptyCollapse
import Canon.FusionFieldTheory.Proofs.Extension.NoLabelBoundary
import Canon.FusionFieldTheory.Proofs.Extension.PartAdjointArrows
import Canon.FusionFieldTheory.Proofs.Extension.RelationTranspose

/-!
# The sides at selected loops

Let a part on classes of semisimple bimodule categories carry an oriented theory of surfaces
which cuts to a theory of curves, is the point on the bordisms without points and has at its
minimum a square with the columns and the arrow of a selected one. For a family of loops at
which two different arrows pass across the selected square, they pass across both sides, so the
middle values select the edges of the sides. When selected right adjoints have one class, the
lower edge is left adjoint to the upper edge.

## Main results

* `FusionFieldTheory.Extension.hasRightAdjointArr_of_selection`: selection at a given right
  adjoint.
* `FusionFieldTheory.Extension.hasRightAdjointArr_sides_of_selectedLoops`: **the arrows of the
  sides.**
* `FusionFieldTheory.Extension.nonempty_adjunction_sides_of_selectedLoops`: **the sides.**
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HigherBord
  Canon.Bordism TensorCat
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Values
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex joinRight lineIndex)
open FusionFieldTheory.CircleValue (curves pointLines emptyLines toPointLines arcCurve collapse
  collapsedCurves unitVertices headRestrict tailRestrict pointFrom cellMap)
open FusionFieldTheory.Dualizable (arr pt HasEdgesIn EdgeClasses separableEdges)
open FusionFieldTheory.TwoDim
open FusionFieldTheory.Powers
open scoped Bicategory
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

section Reading

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- A pinned square over the box of the minimum of a theory lies over its value at the minimum. -/
theorem imageAt_eq_value_minimumMember
    {W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
    {k : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : imageAt (pinnedι _) k = cornerBox (oldCorner (oldPart (minimumConfiguration W)))) :
    imageAt (pinnedι _) k = ((strictHom W).app _).app (op ⦋0⦌) minimumMember := by
  refine hk.trans (Eq.trans ?_ (cornerBox_minimumMember (strictHom W)))
  simp only [minimumConfiguration, framedReading, ← ofHom_strictHom, mapSpace.precomp_ofHom,
    Category.assoc]

/-- An oriented theory cutting to a theory of curves does so strictly in any diagram. -/
theorem levelInclusion_strictHom_comp {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj C)) _⦋0⦌}
    {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
    (hcut : (mapSpace.precomp levelInclusion (model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (Functor.whiskerLeft forgetLast orientedSlice) (model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u))
    {Z : Local.Diagram 2} (ψ : model C ⟶ Z) :
    levelInclusion ≫ strictHom W ≫ ψ =
      Functor.whiskerLeft forgetLast orientedSlice ≫ strictHom u ≫ ψ := by
  rw [← ofHom_strictHom, ← ofHom_strictHom, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom] at hcut
  rw [← Category.assoc, mapSpace.ofHom_injective hcut, Category.assoc]

/-- Reading constant families of the truncation in the power of its model is reading constants. -/
theorem toModel_comp_constPower (K : SSet.{0}) (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    (toModel (D ⋙ truncation 2 1)).app oneLabel ≫
        (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) K)).app oneLabel =
      truncImage (constantFamilies K D) ≫ (truncationPowerUnit K D).app oneLabel :=
  NatTrans.ext (funext fun _ ↦ CobordismLow.DimensionOne.constantFamilyMaps_naturality K _)

/-- The constant pins of labels: a label arrow read by constant families in the power of the
model is that of its constant family. -/
theorem labelArrow_map_constPower (K : SSet.{0}) {x y : (D.obj oneLabel).Obj}
    {u v : ((D.obj oneLabel).homSpace x y).Obj}
    (d : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj) :
    ((labelArrow D (appendObj ⦋0⦌ _ d)).map (modelLabels D)).map
        ((pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) K))).app (op ⦋1⦌)) =
      (labelArrow ((powerTarget K).obj D) (appendObj ⦋0⦌ _
        (objMap (homSpaceMapOfEq (homSpaceMap ((constantFamilies K D).app oneLabel) x y) rfl rfl)
          d))).map ((pinnedMap (Bridge.cellsMap 1 ((truncationPowerUnit K D).app oneLabel))).app
            (op ⦋1⦌)) := by
  rw [labelArrow_objMap, HoArrow.map_map, HoArrow.map_map]
  exact congrArg (fun t ↦ (labelArrow D (appendObj ⦋0⦌ _ d)).map t)
    (map_pinnedMap_cellsMap_eq (toModel_comp_constPower K D))

end Reading

/-- Cells between 1-morphisms over the images of conjugate arrows are conjugate along one pair of
isomorphisms. -/
theorem exists_iso_conj_of_arrows {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hC : IsSymmetricMonoidalComplete C} {m : SegalGamma} {a b : LabelBicat hC m}
    {Y : SimplicialObject SSet.{0}} {hY : IsSegalSpace Y}
    (φ : Y ⟶ (pinned ((C.obj m).cells 1)).obj (op ⦋1⦌)) {U V U' V' : HoPoint hY}
    (iu : U ≅ U') (iv : V ≅ V') {F' G' F G : a ⟶ b}
    (hU' : F'.edge = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) U'.point)
    (hV' : G'.edge = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) V'.point)
    (hU : F.edge = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) U.point)
    (hV : G.edge = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) V.point) :
    ∃ (i : F' ≅ F) (j : G' ≅ G),
      (∀ (x : U' ⟶ V') (Q : F' ⟶ G') (K : F ⟶ G),
        cellArrowOf hC Q = (HoPoint.arrow x).map φ →
        cellArrowOf hC K = (HoPoint.arrow (iu.hom ≫ x ≫ iv.inv)).map φ →
          i.inv ≫ Q ≫ j.hom = K) ∧
      ∀ (x : V' ⟶ U') (Q : G' ⟶ F') (K : G ⟶ F),
        cellArrowOf hC Q = (HoPoint.arrow x).map φ →
        cellArrowOf hC K = (HoPoint.arrow (iv.hom ≫ x ≫ iu.inv)).map φ →
          j.inv ≫ Q ≫ i.hom = K := by
  obtain ⟨e₁, _, _⟩ := F'
  obtain ⟨e₂, _, _⟩ := G'
  obtain ⟨e₃, _, _⟩ := F
  obtain ⟨e₄, _, _⟩ := G
  dsimp only at hU' hV' hU hV
  subst hU' hV' hU hV
  let Φ := HoPoint.map (hZ := hY) (hZ' := (isMarked_label hC m).isPinned.segal 1) φ
  refine ⟨isoOfCell (Φ.mapIso iu.symm), isoOfCell (Φ.mapIso iv.symm),
    fun x Q K hQ hK ↦ ?_, fun x Q K hQ hK ↦ ?_⟩
  · obtain rfl := HoPoint.arrow_injective (hQ.trans (HoPoint.arrow_map φ x).symm)
    obtain rfl := HoPoint.arrow_injective (hK.trans (HoPoint.arrow_map φ _).symm)
    exact (congrArg (fun t ↦ Φ.map iu.hom ≫ t) (Φ.map_comp x iv.inv).symm).trans
      (Φ.map_comp _ _).symm
  · obtain rfl := HoPoint.arrow_injective (hQ.trans (HoPoint.arrow_map φ x).symm)
    obtain rfl := HoPoint.arrow_injective (hK.trans (HoPoint.arrow_map φ _).symm)
    exact (congrArg (fun t ↦ Φ.map iv.hom ≫ t) (Φ.map_comp x iu.inv).symm).trans
      (Φ.map_comp _ _).symm

/-- The arrow of `g` is right adjoint to that of `d`. -/
abbrev HasRightAdjointArr {X : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
    {u v : X.Obj} (d : (X.homSpace u v).Obj) (g : (X.homSpace v u).Obj) : Prop :=
  Nonempty (Bicategory.Adjunction (arr (n := 0) hX d) (arr (n := 0) hX g))

section Image

variable {X X' : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
  (hX' : IsCompleteNFoldSegal X') (ψ : X ⟶ X') {u v : X.Obj}
  {d : (X.homSpace u v).Obj} {e g : (X.homSpace v u).Obj}
  {H : Type*} [Category H] (Ψ : hoCat X' ⥤ H) [Ψ.Full]
  (rel : ∀ {f g : H}, (f ⟶ g) → (f ⟶ g) → Prop)
  (hiso : ∀ {f g f' g' : H} (i : f ≅ f') (j : g ≅ g') (s t : f ⟶ g),
    rel (i.inv ≫ s ≫ j.hom) (i.inv ≫ t ≫ j.hom) ↔ rel s t)
  (hrel : ∀ s t : (X'.homSpace (objMap ψ u) (objMap ψ u)).Obj,
    rel (Ψ.map (hoCat.homMk s)) (Ψ.map (hoCat.homMk t)) ↔
      Nontrivial (hoCat.mk s ⟶ hoCat.mk t))
  (hrel' : ∀ s t : (X'.homSpace (objMap ψ v) (objMap ψ u)).Obj,
    rel (Ψ.map (hoCat.homMk s)) (Ψ.map (hoCat.homMk t)) ↔
      Nontrivial (hoCat.mk s ⟶ hoCat.mk t))
  {F G : H} (i : Ψ.obj (hoCat.mk (objMap ψ u)) ≅ F) (j : Ψ.obj (hoCat.mk (objMap ψ v)) ≅ G)

include hX' hiso hrel hrel' in
-- The arrows of adjunctions of a part are compared at concrete numbers of directions.
set_option maxHeartbeats 400000 in
/-- **The selected right adjoint.** Let the image of `d` followed by each morphism of a family be
selected from the identity. If the class of the right adjoint `g` of `d` is that of `e` as soon as
the image of `g` selects the family, then `e` is right adjoint to `d`. -/
theorem hasRightAdjointArr_of_selection (hadj : HasRightAdjointArr hX d g)
    {I : Type*} (V : I → (G ⟶ F))
    (hd : ∀ g, rel (𝟙 F)
      ((i.inv ≫ Ψ.map (hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) d)) ≫ j.hom) ≫ V g))
    (huniq : (∀ g₀, rel (j.inv ≫ Ψ.map (hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) g)) ≫
      i.hom) (V g₀)) → hoCat.homMk g = hoCat.homMk e) :
    HasRightAdjointArr hX d e := by
  obtain ⟨adj⟩ := hadj
  obtain ⟨adj'⟩ := Dualizable.nonempty_adjunction_arr_objMap (n := 0) hX adj ψ hX'
  obtain ⟨m⟩ := Dualizable.nonempty_arr_iso (n := 0) hX (huniq fun g₀ ↦
    (relation_id_comp_iff hX' Ψ rel hiso hrel hrel' i j adj' (V g₀)).1 (hd g₀))
  exact ⟨adj.ofIsoRight m⟩

end Image

section Points

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Curves without points have the value at the point, read in any diagram. -/
theorem curveCells_of_mem_emptyPart
    {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
    {π : pointDiagram ⟶ model C}
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)
    {Z : Local.Diagram 2} (ψ : model C ⟶ Z) {m a b : ℕ} (x : (curves.obj (lineIndex m ⦋a⦌)) _⦋0⦌)
    (hx : (Rotation.emptyPart (frameType 1 1)).Mem x) :
    (curveCells (strictHom u ≫ ψ) m a b).app (op ⦋0⦌) x =
      ((π ≫ ψ).app (Local.Index.mk m (cellIndex a b))).app (op ⦋0⦌) HigherCat.pointVertex := by
  let y := (curves.map (lineCell m a b)).app (op ⦋0⦌) x
  have hy : emptyCurves.Mem (d := Local.Index.mk m (cellIndex a b)) y :=
    (Rotation.emptyPart (frameType 1 1)).mem_app (lineCell m a b) hx
  refine congrArg ((ψ.app (Local.Index.mk m (cellIndex a b))).app (op ⦋0⦌))
    (?_ : ((strictHom u).app (Local.Index.mk m (cellIndex a b))).app (op ⦋0⦌) y =
      (π.app (Local.Index.mk m (cellIndex a b))).app (op ⦋0⦌) HigherCat.pointVertex)
  have hp : ∀ z : (Δ[0] : SSet.{0}) _⦋0⦌, z = HigherCat.pointVertex := fun _ ↦
    SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hu
    (Local.Index.mk m (cellIndex a b))) (op ⦋0⦌))
      (⟨y, hy⟩ : (emptyCurves.toDiagram.obj (Local.Index.mk m (cellIndex a b))) _⦋0⦌)
  refine e.trans ?_
  exact congrArg ((π.app (Local.Index.mk m (cellIndex a b))).app (op ⦋0⦌)) (hp _)

variable (K : SSet.{0}) (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
  (p : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)

/-- The head at the unit over a set of labels, read by constant families. -/
abbrev unitHead (m : ℕ) :
    𝟙_ SSet.{0} ⟶ (model (D ⋙ truncation 2 1) ⋙ ihom K).obj
      (Local.Index.mk m (DimensionTwo.DualPart.cellIndex 0 0)) :=
  (unitVertices (D ⋙ truncation 2 1) p ≫
      constPower (onLevels colLevels ⋙ model (D ⋙ truncation 2 1)) K).app
        (Local.Index.mk m (DimensionTwo.DualPart.cellIndex 0 0)) ≫
    (model (D ⋙ truncation 2 1) ⋙ ihom K).map (CircleValue.headCell m 0 0)

end Points

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hD : IsSymmetricMonoidalComplete D)
  (hd : HasDuals (D ⋙ truncation 2 1))
  {Fc : Set (EdgeClasses A)} (hFc : Fc ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn Fc m K z)
  {hM : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom circle))}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {p : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}

omit hd in
include P hD hFc hι in
/-- Every arrow of a part has a right adjoint, whose arrow is a label. -/
theorem exists_hasRightAdjointArr_part {o : (D.obj oneLabel).Obj} {X : NUpleSimplicialSpace.{0} 2}
    (hXD : (D.obj oneLabel).homSpace o o = X) (hX : IsCompleteNFoldSegal X) {u' v' : X.Obj}
    (d : (X.homSpace u' v').Obj) : ∃ g, HasRightAdjointArr hX d g :=
  exists_adjunction_arr_part P hD hFc hι hXD hX d

-- One long assembly over the power of the model by the circle.
set_option maxHeartbeats 400000 in
include P hD hd hFc hι in
/-- **The arrows of the sides at selected loops.** Arrows of the part over the lower and the
upper side are adjoint. -/
theorem hasRightAdjointArr_sides_of_selectedLoops
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)
    {I : Type*}
    {W₀ : I → (joinIndex ⋙ collapsedCurves ⟶
      onLevels shiftLevels ⋙ (model (D ⋙ truncation 2 1) ⋙ ihom circle))}
    (hh : ∀ g, (Functor.whiskerLeft joinIndex collapse ≫ W₀ g) ≫
        headRestrict (model (D ⋙ truncation 2 1) ⋙ ihom circle) =
      pointFrom _ ≫ unitVertices (D ⋙ truncation 2 1) p ≫
        constPower (onLevels colLevels ⋙ model (D ⋙ truncation 2 1)) circle)
    (ht : ∀ g, (Functor.whiskerLeft joinIndex collapse ≫ W₀ g) ≫
        tailRestrict (model (D ⋙ truncation 2 1) ⋙ ihom circle) =
      Functor.whiskerRight joinRight curves ≫ strictHom u ≫
        constPower (model (D ⋙ truncation 2 1)) circle)
    {k₀ : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hkcol : (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
        (op ⦋0⦌) k₀ =
      (idleColumn (pinPoint (pointCell π 0 0)), idleColumn (pinPoint (pointCell π 0 0))))
    (hsel : ∀ (g : I)
      {u₁ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle))) 0}
      {e : LabelBicat hM oneLabel},
      imageAt (pinnedι _) u₁ = headValue (unitHead circle D p 1) 0 →
      markOf (pinnedMark _) u₁ = e.mark →
      ∃ (a : LabelBicat hM oneLabel) (f₀ g₀ : a ⟶ a)
        (hf : edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle)) _⦋1⦌)
          (imageAt (pinnedMap (diagramCellsMap
            (constPower (model (D ⋙ truncation 2 1)) circle))) k₀) = f₀.edge)
        (hg : edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle)) _⦋1⦌)
          (imageAt (pinnedMap (diagramCellsMap
            (constPower (model (D ⋙ truncation 2 1)) circle))) k₀) = g₀.edge)
        (hfx : f₀.edge = levelMap (SimplexCategory.σ (0 : Fin 1))
          (mapPoint (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle)))
            (pinPoint (pointCell π 0 0))))
        (Q : e ⟶ a) (V : Q ≫ g₀ ⟶ Q),
        IsRowValue (W₀ g) u₁
          ((arcCurve collapse).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))) V ∧
        HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
          (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
          (Bicategory.whiskerLeft Q (g := f₀) (h := 𝟙 a) (idleIso f₀ hfx).hom ≫
            (Bicategory.rightUnitor Q).hom)
          (Bicategory.whiskerLeft Q (g := f₀) (h := g₀)
            (HoPoint.edgeHom (p := f₀.point) (q := g₀.point)
              (imageAt (pinnedMap (diagramCellsMap
                (constPower (model (D ⋙ truncation 2 1)) circle))) k₀) hf hg : f₀ ⟶ g₀) ≫ V))
    {W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
    (hcut : (mapSpace.precomp levelInclusion (model _)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (Functor.whiskerLeft forgetLast orientedSlice)
        (model _)).app (op ⦋0⦌) ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u))
    (hempty : (mapSpace.precomp orientedEmpty.ι (model _)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (toPoint orientedEmpty.toDiagram) (model _)).app (op ⦋0⦌)
        (mapSpace.ofHom π))
    (huniq : ∀ {k' : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌},
      imageAt (pinnedι _) k' = cornerBox (oldCorner (oldPart (minimumConfiguration W))) →
      (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
          (op ⦋0⦌) k' =
        (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
          (op ⦋0⦌) k₀ →
      HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k' =
        HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k₀ →
      ∀ {o : (D.obj oneLabel).Obj} {u' v' : ((D.obj oneLabel).homSpace o o).Obj}
      (d : (((D.obj oneLabel).homSpace o o).homSpace u' v').Obj)
      (b g₁ : (((D.obj oneLabel).homSpace o o).homSpace v' u').Obj),
      HasRightAdjointArr (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) o o) d g₁ →
      ∀ {hC' : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
        {p₀ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0}
        {kl kb : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌},
      imageAt (pinnedι _) kl = ((strictHom W).app _).app (op ⦋0⦌) lowerMember →
      imageAt (pinnedι _) kb = ((strictHom W).app _).app (op ⦋0⦌) upperMember →
      imageAt (pinnedι _) p₀ = pointCell π 0 0 →
      markOf (pinnedMark _) p₀ = mapPoint (Bridge.cellsMap 1
        ((toModel (D ⋙ truncation 2 1)).app oneLabel)) (labelMark o) →
      (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
          (op ⦋0⦌) kl = (idleColumn p₀, idleColumn p₀) →
      (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
          (op ⦋0⦌) kb = (idleColumn p₀, idleColumn p₀) →
      ∀ {U V U' V' : HoPoint ((isMarked_label hC' oneLabel).isPinned.segal 1)}
        (iu : U ≅ U') (iv : V ≅ V') (x : U' ⟶ V') (y n : V' ⟶ U'),
      HoPoint.arrow x = (labelArrow D (appendObj ⦋0⦌ _ d)).map (modelLabels D) →
      HoPoint.arrow y = (labelArrow D (appendObj ⦋0⦌ _ b)).map (modelLabels D) →
      HoPoint.arrow n = (labelArrow D (appendObj ⦋0⦌ _ g₁)).map (modelLabels D) →
      HoPoint.arrow (iu.hom ≫ x ≫ iv.inv) = HoArrow.ofEdge kl →
      HoPoint.arrow (iv.hom ≫ y ≫ iu.inv) = HoArrow.ofEdge kb →
      ∀ {u₁ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle))) 0}
        {e a : LabelBicat hM oneLabel} {F G : a ⟶ a},
      imageAt (pinnedι _) u₁ = headValue (unitHead circle D p 1) 0 →
      markOf (pinnedMark _) u₁ = e.mark →
      ∀ (hfx : F.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) (mapPoint
          (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))) p₀))
        {Kd : F ⟶ G} {Kb Kn : G ⟶ F},
      cellArrowOf hM Kd = (HoPoint.arrow (iu.hom ≫ x ≫ iv.inv)).map ((pinnedMap
        (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))).app (op ⦋1⦌)) →
      cellArrowOf hM Kb = (HoPoint.arrow (iv.hom ≫ y ≫ iu.inv)).map ((pinnedMap
        (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))).app (op ⦋1⦌)) →
      cellArrowOf hM Kn = (HoPoint.arrow (iv.hom ≫ n ≫ iu.inv)).map ((pinnedMap
        (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))).app (op ⦋1⦌)) →
      ∀ (v : I → (G ⟶ F)),
      (∀ g, ∃ (Q : e ⟶ a) (V₁ : Q ≫ G ⟶ Q), IsInvertible Q ∧
        IsBoundary (W₀ g) u₁
          (((pushout.inr _ _ : pointLines ⟶ collapsedCurves).app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌)
            HigherCat.pointVertex)
          (mapPoint (pinnedMap (diagramCellsMap
            (constPower (model (D ⋙ truncation 2 1)) circle))) p₀) Q.edge ∧
        IsRowValue (W₀ g) u₁ ((collapse.app _).app (op ⦋0⦌) ((rowCurves 1 1).app (op ⦋0⦌)
          (((fieldBord (structureClassType 2 (Signs 2))).map
            (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).app (op ⦋0⦌) lowerMember))) V₁ ∧
        Bicategory.whiskerLeft Q (g := G) (h := 𝟙 a) (v g ≫ (idleIso F hfx).hom) ≫
          (Bicategory.rightUnitor Q).hom = V₁) →
      (∀ g, HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)) (𝟙 F) (Kd ≫ v g)) →
      (∀ g, HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)) (v g) Kb) →
      (∀ g, HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)) Kn (v g)) →
      hoCat.homMk g₁ = hoCat.homMk b)
    {k' : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk' : imageAt (pinnedι _) k' = cornerBox (oldCorner (oldPart (minimumConfiguration W))))
    (hcol : (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
        (op ⦋0⦌) k' =
      (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
        (op ⦋0⦌) k₀)
    (harr : HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k' =
      HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k₀)
    {o : (D.obj oneLabel).Obj} {u' v' : ((D.obj oneLabel).homSpace o o).Obj}
    (d : (((D.obj oneLabel).homSpace o o).homSpace u' v').Obj)
    (b : (((D.obj oneLabel).homSpace o o).homSpace v' u').Obj)
    {p₀ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0}
    {kl kb : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hkl : imageAt (pinnedι _) kl = ((strictHom W).app _).app (op ⦋0⦌) lowerMember)
    (hkb : imageAt (pinnedι _) kb = ((strictHom W).app _).app (op ⦋0⦌) upperMember)
    (hp₀ : imageAt (pinnedι _) p₀ = pointCell π 0 0)
    (hm₀ : markOf (pinnedMark _) p₀ = mapPoint (Bridge.cellsMap 1
      ((toModel (D ⋙ truncation 2 1)).app oneLabel)) (labelMark o))
    (hcl : (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
      (op ⦋0⦌) kl = (idleColumn p₀, idleColumn p₀))
    (hcb : (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
      (op ⦋0⦌) kb = (idleColumn p₀, idleColumn p₀))
    {hC' : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
    {U₁ V₁ U' V' : HoPoint ((isMarked_label hC' oneLabel).isPinned.segal 1)}
    (iu : U₁ ≅ U') (iv : V₁ ≅ V') (x : U' ⟶ V') (y : V' ⟶ U')
    (hx : HoPoint.arrow x = (labelArrow D (appendObj ⦋0⦌ _ d)).map (modelLabels D))
    (hy : HoPoint.arrow y = (labelArrow D (appendObj ⦋0⦌ _ b)).map (modelLabels D))
    (hkd : HoPoint.arrow (iu.hom ≫ x ≫ iv.inv) = HoArrow.ofEdge kl)
    (hku : HoPoint.arrow (iv.hom ≫ y ≫ iu.inv) = HoArrow.ofEdge kb) :
    HasRightAdjointArr (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) o o) d b := by
  have hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1) :=
    CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD
  have hF := CobordismLow.DimensionOne.isInjectivelyFibrant_power (L := circle)
    (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC))
  let ψ := constPower (model (D ⋙ truncation 2 1)) circle
  let Φ := pinnedMap (diagramCellsMap ψ)
  have hG₀ : orientedEmpty.ι ≫ strictHom W = toPoint orientedEmpty.toDiagram ≫ π := by
    have e := hempty
    rw [← ofHom_strictHom, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom] at e
    exact mapSpace.ofHom_injective e
  have hG : orientedEmpty.ι ≫ strictHom W ≫ ψ = toPoint orientedEmpty.toDiagram ≫ π ≫ ψ := by
    rw [← Category.assoc, hG₀, Category.assoc]
  let z₀ : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶
      onLevels colLevels ⋙ (model (D ⋙ truncation 2 1) ⋙ ihom circle) :=
    unitVertices (D ⋙ truncation 2 1) p ≫
      constPower (onLevels colLevels ⋙ model (D ⋙ truncation 2 1)) circle
  have hW : ∀ g m, IsStrictBoundary (strictHom u ≫ ψ)
      (Functor.whiskerLeft joinIndex collapse ≫ W₀ g) m (unitHead circle D p m) :=
    fun g m ↦ isStrictBoundary_of_eq _ _ z₀ (hh g) (ht g) m
  obtain ⟨U, uu, hU, huu, hue, huN⟩ := exists_headPins hM z₀
  have hs := modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D)
  have hi := modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)
  -- the adjoint in the part
  obtain ⟨g₁, hadj⟩ := exists_hasRightAdjointArr_part P hD hFc hι (o := o) rfl
    (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) o o) d
  obtain ⟨n, hn⟩ : ∃ n : V' ⟶ U',
      HoPoint.arrow n = (labelArrow D (appendObj ⦋0⦌ _ g₁)).map (modelLabels D) := by
    have hst : ∀ q : (((D.obj oneLabel).homSpace o o).homSpace v' u').Obj,
        (labelArrow D (appendObj ⦋0⦌ _ q)).src =
            ((labelHoPoint hD (hC := hC)).obj (hoCat.mk v')).point ∧
          (labelArrow D (appendObj ⦋0⦌ _ q)).tgt =
            ((labelHoPoint hD (hC := hC)).obj (hoCat.mk u')).point := fun q ↦
      ⟨(congrArg HoArrow.src (arrow_labelHoPoint hD (hC := hC) q)).symm,
        (congrArg HoArrow.tgt (arrow_labelHoPoint hD (hC := hC) q)).symm⟩
    refine HoPoint.exists_arrow_eq _ ?_ ?_
    · exact (congrArg (((modelLabels D).app (op ⦋0⦌)).app (op ⦋0⦌))
        ((hst g₁).1.trans (hst b).1.symm)).trans (congrArg HoArrow.src hy).symm
    · exact (congrArg (((modelLabels D).app (op ⦋0⦌)).app (op ⦋0⦌))
        ((hst g₁).2.trans (hst b).2.symm)).trans (congrArg HoArrow.tgt hy).symm
  -- pins in the power
  let pc := mapPoint Φ p₀
  let a : LabelBicat hM oneLabel := ⟨markOf (pinnedMark _) pc⟩
  have hpc : imageAt (pinnedι _) pc =
      ((π ≫ ψ).app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) HigherCat.pointVertex :=
    (imageAt_pinnedι_pinnedMap _ _).trans (congrArg (imageAt (diagramCellsMap ψ)) hp₀)
  have h := levelInclusion_strictHom_comp hcut ψ
  have hval : ∀ {k : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌} {μ},
      imageAt (pinnedι _) k = ((strictHom W).app _).app (op ⦋0⦌) μ →
      imageAt (pinnedι _) (imageAt Φ k) = ((strictHom W ≫ ψ).app _).app (op ⦋0⦌) μ := fun e ↦
    (imageAt_pinnedι_pinnedMap _ _).trans (congrArg (imageAt (diagramCellsMap ψ)) e)
  obtain ⟨zl, hzl, hzlm⟩ := (orientedMembers h 1).exists_pins (hval hkl)
  obtain ⟨zb, hzb, hzbm⟩ := (orientedMembers h 1).exists_pins (hval hkb)
  have hcolv : ∀ {k : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌},
      (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
        (op ⦋0⦌) k = (idleColumn p₀, idleColumn p₀) →
      ∀ v : Fin 2, columnAt v (imageAt Φ k) = idleColumn pc := fun e v ↦ by
    rw [columnAt_imageAt]
    refine Eq.trans (congrArg (imageAt Φ) (?_ : columnAt v _ = idleColumn p₀))
      (rowAt_imageAt Φ _ _).symm
    fin_cases v
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  have hcl' : ∀ v : Fin 2, columnAt v ((pullback.fst _ _ :
      (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) = idleColumn pc :=
    fun v ↦ hzl ▸ hcolv hcl v
  have hcb' : ∀ v : Fin 2, columnAt v ((pullback.fst _ _ :
      (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zb) = idleColumn pc :=
    fun v ↦ hzb ▸ hcolv hcb v
  -- the rows
  have hmk : ∀ {r : levelPoint (pinned (diagramCells
      (model (D ⋙ truncation 2 1) ⋙ ihom circle))) 1},
      startOf r = pc ∧ endOf r = pc → ∃ R : a ⟶ a, r = R.edge := fun {r} e ↦
    ⟨⟨r, congrArg (markOf _) e.1, congrArg (markOf _) e.2⟩, rfl⟩
  obtain ⟨F, hFe⟩ := hmk (startOf_rowAt_of_idleColumns h hcl' 0)
  obtain ⟨G, hGe⟩ := hmk (startOf_rowAt_of_idleColumns h hcl' 1)
  have hfx : F.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) pc :=
    hFe.symm.trans (rowAt_eq_idle_of_mem h hG hpc hcl' 0 (hzlm ▸ lowerRow_lowerMember_mem))
  have hG' : rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ((pullback.fst _ _ :
      (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zb) = G.edge :=
    (rowAt_eq_of_members h hcb' hcl' (by rw [hzbm, hzlm, upperRow_lowerMember])).trans hGe
  have hF' : rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ((pullback.fst _ _ :
      (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zb) = F.edge :=
    (rowAt_eq_idle_of_mem h hG hpc hcb' 1 (hzbm ▸ upperRow_upperMember_mem)).trans hfx.symm
  let Kd : F ⟶ G := HoPoint.edgeHom (p := F.point) (q := G.point)
    ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) hFe hGe
  let Kb : G ⟶ F := HoPoint.edgeHom (p := G.point) (q := F.point)
    ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zb) hG' hF'
  -- the selections
  have hsel' : ∀ g, ∃ v : G ⟶ F,
      (∃ (Q : U oneLabel ⟶ a) (V₂ : Q ≫ G ⟶ Q), IsInvertible Q ∧
        IsBoundary (W₀ g) (uu 1)
          (((pushout.inr _ _ : pointLines ⟶ collapsedCurves).app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌)
            HigherCat.pointVertex) pc Q.edge ∧
        IsRowValue (W₀ g) (uu 1) ((collapse.app _).app (op ⦋0⦌) ((rowCurves 1 1).app (op ⦋0⦌)
          (((fieldBord (structureClassType 2 (Signs 2))).map
            (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).app (op ⦋0⦌) lowerMember))) V₂ ∧
        Bicategory.whiskerLeft Q (g := G) (h := 𝟙 a) (v ≫ (idleIso F hfx).hom) ≫
          (Bicategory.rightUnitor Q).hom = V₂) ∧
      HasTwoCells hMA hs hi (𝟙 F) (Kd ≫ v) ∧ HasTwoCells hMA hs hi v Kb := by
    intro g
    obtain ⟨a₀, f₀, g₀, hf₀, hg₀, hfx₀, Q₀, V₀, hV₀, hsel₀⟩ := hsel g (huu 1) (hue 1)
    obtain ⟨hl, hb⟩ := hasSquareTwoCells_sides_of_constPower (hMA := hMA) hD hd hG₀ h
      (r := pushout.inr _ _) pushout.condition (hh g) (ht g) hU huu hue huN hF
      (fun x y ↦ Boundary.hasCyclicClassesAt_circle P hD hFc hι x y)
      (imageAt_eq_value_minimumMember hk') hcol harr hkcol hf₀ hg₀ hfx₀ hV₀ hsel₀ hzlm hzbm
    obtain ⟨κ⟩ : Nonempty ((emptyLines.obj (lineIndex 0 ⦋0⦌)) _⦋0⦌) :=
      ⟨(CircleValue.unitLines.app _).app (op ⦋0⦌) HigherCat.pointVertex⟩
    let g₀₁ : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ) := SegalGamma.unitHom oneLabel
    have hκ : (Rotation.emptyPart (frameType 1 1)).Mem (labelCut g₀₁ κ.1) :=
      (Rotation.emptyPart (frameType 1 1)).mem_app _ κ.2
    obtain ⟨Q, hQb, hQ⟩ := exists_isInvertible_boundary (hM := hM) g₀₁ (hW g 0) (hW g 1) (huu 0)
      (huu 1) (huN g₀₁) (hue 1) κ.1 (x := pc) (a := a)
      (hpc.trans (curveCells_of_mem_emptyPart hu ψ _ hκ).symm) rfl
    have hQb' := (isBoundary_whiskerLeft_iff collapse (W₀ g)).1 hQb
    rw [show imageCurve collapse (labelCut g₀₁ κ.1) =
        ((pushout.inr _ _ : pointLines ⟶ collapsedCurves).app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌)
          HigherCat.pointVertex by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (pushout.condition (f := (Rotation.emptyPart (frameType 1 1)).ι)
          (g := toPointLines emptyLines)) (lineIndex 1 ⦋0⦌)) (op ⦋0⦌))
        (⟨_, hκ⟩ : (emptyLines.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌)).trans ?_
      exact congrArg (((pushout.inr _ _ : pointLines ⟶ collapsedCurves).app
        (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌))
          (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))] at hQb'
    obtain ⟨V₂, v, hV₂, hv, hvd, hvb⟩ := exists_selection_of_sides (hA := hMA) hF h hG
      (r := pushout.inr _ _) pushout.condition (hW g 1) (huu 1) hpc hs hi (hue 1) hl hb hcl' hcb'
      hzlm hzbm hFe hGe hG' hF' hfx hQ hQb'
    refine ⟨v, ⟨Q, V₂, hQ, hQb', ?_, hv⟩, hvd, hvb⟩
    convert hV₂ using 2
    exact congrArg ((rowCurves 1 1).app (op ⦋0⦌))
      (((orientedMembers h 1).snd_pinMap_app _ _ zl).trans (congrArg _ hzlm)).symm
  choose v hvQ hvd hvb using hsel'
  have hKd : cellArrowOf hM Kd =
      (HoPoint.arrow (iu.hom ≫ x ≫ iv.inv)).map (Φ.app (op ⦋1⦌)) := by
    refine (HoPoint.arrow_edgeHom _ _ _).trans ?_
    rw [hkd, hzl]
    exact (HoArrow.map_ofEdge (Φ.app (op ⦋1⦌)) kl).symm
  have hKb : cellArrowOf hM Kb =
      (HoPoint.arrow (iv.hom ≫ y ≫ iu.inv)).map (Φ.app (op ⦋1⦌)) := by
    refine (HoPoint.arrow_edgeHom _ _ _).trans ?_
    rw [hku, hzb]
    exact (HoArrow.map_ofEdge (Φ.app (op ⦋1⦌)) kb).symm
  -- the functor of selections
  have hDK := isSymmetricMonoidalComplete_powerTarget circle hD
  have hP : IsSymmetricMonoidalComplete ((powerTarget circle).obj D ⋙ truncation 2 1) :=
    CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hDK
  let oc : (((powerTarget circle).obj D).obj oneLabel).Obj :=
    objMap ((constantFamilies circle D).app oneLabel) o
  let a₁ : LabelBicat hP oneLabel := ⟨labelMark (D := (powerTarget circle).obj D) oc⟩
  have ha : (targetMap hP hM (truncationPowerUnit circle D) oneLabel).obj a₁ = a := by
    refine congrArg MarkedBicat.mk (?_ : _ = markOf (pinnedMark _) pc)
    refine Eq.trans ?_ (((targetMarkMap hC' hM (Functor.curry.map ψ) oneLabel).markOf_mapPoint
      p₀).trans (congrArg (mapPoint (diagramCellsMap ψ)) hm₀)).symm
    exact (congrArg (mapPoint (Bridge.cellsMap 1 ((truncationPowerUnit circle D).app oneLabel)))
      (labelMark_objMap (constantFamilies circle D) o)).trans
      (mapPoint_cellsMap_eq (toModel_comp_constPower circle D) (labelMark o)).symm
  obtain ⟨Ψ, hΨf, -, hΨ⟩ := exists_selectionFunctor circle hD (hP := hP) (hM := hM) (hMA := hMA)
    (a := a₁) (b := a₁) (x := oc) (y := oc) rfl rfl ha ha
  let ψc := homSpaceMap ((constantFamilies circle D).app oneLabel) o o
  have hΨd : ∀ {s t : ((D.obj oneLabel).homSpace o o).Obj}
      (q : (((D.obj oneLabel).homSpace o o).homSpace s t).Obj) {S T : HoPoint
        ((isMarked_label hC' oneLabel).isPinned.segal 1)} (r : S ⟶ T),
      HoPoint.arrow r = (labelArrow D (appendObj ⦋0⦌ _ q)).map (modelLabels D) →
      cellArrowOf hM (Ψ.map (hoCat.homMk (objMap (homSpaceMapOfEq ψc rfl rfl) q))) =
        (HoPoint.arrow r).map (Φ.app (op ⦋1⦌)) := fun q _ _ r hr ↦ by
    rw [hr]
    exact (hΨ _ (objMap (homSpaceMapOfEq ψc rfl rfl) q)).1.trans
      (labelArrow_map_constPower circle q).symm
  obtain ⟨i, j, hij, hji⟩ := exists_iso_conj_of_arrows (Φ.app (op ⦋1⦌)) iu iv
    (F' := Ψ.obj (hoCat.mk (objMap ψc u'))) (G' := Ψ.obj (hoCat.mk (objMap ψc v')))
    (F := F) (G := G) (congrArg HoArrow.src (hΨd d x hx)) (congrArg HoArrow.tgt (hΨd d x hx))
    (congrArg HoArrow.src hKd) (congrArg HoArrow.tgt hKd)
  have hX := isCompleteNFoldSegal_homSpace (hD.2 oneLabel) o o
  have hX' := isCompleteNFoldSegal_homSpace (hDK.2 oneLabel) oc oc
  have hrel := hasTwoCells_iff_nontrivial_part (hMA := hMA) P hD hFc hι Ψ
    (fun s t ↦ (hΨ s t).2)
  have hhd := hij x _ Kd (hΨd d x hx) hKd
  refine hasRightAdjointArr_of_selection (X := (D.obj oneLabel).homSpace o o)
    (X' := (((powerTarget circle).obj D).obj oneLabel).homSpace oc oc) (u := u') (v := v') hX hX' ψc
    Ψ (fun {_ _} s t ↦ HasTwoCells hMA hs hi s t) (hasTwoCells_conj_iff hs hi)
    (fun s t ↦ (hrel u' u' s t).1) (fun s t ↦ (hrel v' u' s t).1) i j hadj v
    (fun g ↦ by rw [hhd]; exact hvd g) fun hg₀ ↦ ?_
  obtain ⟨Kn, hKn⟩ := HoPoint.exists_arrow_eq
    ((HoPoint.arrow (iv.hom ≫ n ≫ iu.inv)).map (Φ.app (op ⦋1⦌))) (p := G.point) (q := F.point)
    (congrArg HoArrow.src hKb).symm (congrArg HoArrow.tgt hKb).symm
  have hhn := hji n _ Kn (hΨd g₁ n hn) hKn
  refine huniq hk' hcol harr d b g₁ hadj (hC' := hC') hkl hkb hp₀ hm₀ hcl hcb iu iv x y n hx hy
    hn hkd
    hku (huu 1) (hue 1) hfx hKd hKb (Kn := Kn) hKn v hvQ hvd hvb fun g ↦ ?_
  rw [← hhn]
  exact hg₀ g

include P hD hd hFc hι in
/-- **The sides at selected loops.** -/
theorem nonempty_adjunction_sides_of_selectedLoops
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)
    {I : Type*}
    {W₀ : I → (joinIndex ⋙ collapsedCurves ⟶
      onLevels shiftLevels ⋙ (model (D ⋙ truncation 2 1) ⋙ ihom circle))}
    (hh : ∀ g, (Functor.whiskerLeft joinIndex collapse ≫ W₀ g) ≫
        headRestrict (model (D ⋙ truncation 2 1) ⋙ ihom circle) =
      pointFrom _ ≫ unitVertices (D ⋙ truncation 2 1) p ≫
        constPower (onLevels colLevels ⋙ model (D ⋙ truncation 2 1)) circle)
    (ht : ∀ g, (Functor.whiskerLeft joinIndex collapse ≫ W₀ g) ≫
        tailRestrict (model (D ⋙ truncation 2 1) ⋙ ihom circle) =
      Functor.whiskerRight joinRight curves ≫ strictHom u ≫
        constPower (model (D ⋙ truncation 2 1)) circle)
    {k₀ : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hkcol : (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
        (op ⦋0⦌) k₀ =
      (idleColumn (pinPoint (pointCell π 0 0)), idleColumn (pinPoint (pointCell π 0 0))))
    (hsel : ∀ (g : I)
      {u₁ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle))) 0}
      {e : LabelBicat hM oneLabel},
      imageAt (pinnedι _) u₁ = headValue (unitHead circle D p 1) 0 →
      markOf (pinnedMark _) u₁ = e.mark →
      ∃ (a : LabelBicat hM oneLabel) (f₀ g₀ : a ⟶ a)
        (hf : edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle)) _⦋1⦌)
          (imageAt (pinnedMap (diagramCellsMap
            (constPower (model (D ⋙ truncation 2 1)) circle))) k₀) = f₀.edge)
        (hg : edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle)) _⦋1⦌)
          (imageAt (pinnedMap (diagramCellsMap
            (constPower (model (D ⋙ truncation 2 1)) circle))) k₀) = g₀.edge)
        (hfx : f₀.edge = levelMap (SimplexCategory.σ (0 : Fin 1))
          (mapPoint (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle)))
            (pinPoint (pointCell π 0 0))))
        (Q : e ⟶ a) (V : Q ≫ g₀ ⟶ Q),
        IsRowValue (W₀ g) u₁
          ((arcCurve collapse).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))) V ∧
        HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
          (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
          (Bicategory.whiskerLeft Q (g := f₀) (h := 𝟙 a) (idleIso f₀ hfx).hom ≫
            (Bicategory.rightUnitor Q).hom)
          (Bicategory.whiskerLeft Q (g := f₀) (h := g₀)
            (HoPoint.edgeHom (p := f₀.point) (q := g₀.point)
              (imageAt (pinnedMap (diagramCellsMap
                (constPower (model (D ⋙ truncation 2 1)) circle))) k₀) hf hg : f₀ ⟶ g₀) ≫ V))
    {W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
    (hcut : (mapSpace.precomp levelInclusion (model _)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (Functor.whiskerLeft forgetLast orientedSlice)
        (model _)).app (op ⦋0⦌) ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u))
    (hempty : (mapSpace.precomp orientedEmpty.ι (model _)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (toPoint orientedEmpty.toDiagram) (model _)).app (op ⦋0⦌)
        (mapSpace.ofHom π))
    (huniq : ∀ {k' : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌},
      imageAt (pinnedι _) k' = cornerBox (oldCorner (oldPart (minimumConfiguration W))) →
      (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
          (op ⦋0⦌) k' =
        (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
          (op ⦋0⦌) k₀ →
      HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k' =
        HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k₀ →
      ∀ {o : (D.obj oneLabel).Obj} {u' v' : ((D.obj oneLabel).homSpace o o).Obj}
      (d : (((D.obj oneLabel).homSpace o o).homSpace u' v').Obj)
      (b g₁ : (((D.obj oneLabel).homSpace o o).homSpace v' u').Obj),
      HasRightAdjointArr (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) o o) d g₁ →
      ∀ {hC' : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
        {p₀ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0}
        {kl kb : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌},
      imageAt (pinnedι _) kl = ((strictHom W).app _).app (op ⦋0⦌) lowerMember →
      imageAt (pinnedι _) kb = ((strictHom W).app _).app (op ⦋0⦌) upperMember →
      imageAt (pinnedι _) p₀ = pointCell π 0 0 →
      markOf (pinnedMark _) p₀ = mapPoint (Bridge.cellsMap 1
        ((toModel (D ⋙ truncation 2 1)).app oneLabel)) (labelMark o) →
      (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
          (op ⦋0⦌) kl = (idleColumn p₀, idleColumn p₀) →
      (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
          (op ⦋0⦌) kb = (idleColumn p₀, idleColumn p₀) →
      ∀ {U V U' V' : HoPoint ((isMarked_label hC' oneLabel).isPinned.segal 1)}
        (iu : U ≅ U') (iv : V ≅ V') (x : U' ⟶ V') (y n : V' ⟶ U'),
      HoPoint.arrow x = (labelArrow D (appendObj ⦋0⦌ _ d)).map (modelLabels D) →
      HoPoint.arrow y = (labelArrow D (appendObj ⦋0⦌ _ b)).map (modelLabels D) →
      HoPoint.arrow n = (labelArrow D (appendObj ⦋0⦌ _ g₁)).map (modelLabels D) →
      HoPoint.arrow (iu.hom ≫ x ≫ iv.inv) = HoArrow.ofEdge kl →
      HoPoint.arrow (iv.hom ≫ y ≫ iu.inv) = HoArrow.ofEdge kb →
      ∀ {u₁ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle))) 0}
        {e a : LabelBicat hM oneLabel} {F G : a ⟶ a},
      imageAt (pinnedι _) u₁ = headValue (unitHead circle D p 1) 0 →
      markOf (pinnedMark _) u₁ = e.mark →
      ∀ (hfx : F.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) (mapPoint
          (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))) p₀))
        {Kd : F ⟶ G} {Kb Kn : G ⟶ F},
      cellArrowOf hM Kd = (HoPoint.arrow (iu.hom ≫ x ≫ iv.inv)).map ((pinnedMap
        (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))).app (op ⦋1⦌)) →
      cellArrowOf hM Kb = (HoPoint.arrow (iv.hom ≫ y ≫ iu.inv)).map ((pinnedMap
        (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))).app (op ⦋1⦌)) →
      cellArrowOf hM Kn = (HoPoint.arrow (iv.hom ≫ n ≫ iu.inv)).map ((pinnedMap
        (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))).app (op ⦋1⦌)) →
      ∀ (v : I → (G ⟶ F)),
      (∀ g, ∃ (Q : e ⟶ a) (V₁ : Q ≫ G ⟶ Q), IsInvertible Q ∧
        IsBoundary (W₀ g) u₁
          (((pushout.inr _ _ : pointLines ⟶ collapsedCurves).app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌)
            HigherCat.pointVertex)
          (mapPoint (pinnedMap (diagramCellsMap
            (constPower (model (D ⋙ truncation 2 1)) circle))) p₀) Q.edge ∧
        IsRowValue (W₀ g) u₁ ((collapse.app _).app (op ⦋0⦌) ((rowCurves 1 1).app (op ⦋0⦌)
          (((fieldBord (structureClassType 2 (Signs 2))).map
            (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).app (op ⦋0⦌) lowerMember))) V₁ ∧
        Bicategory.whiskerLeft Q (g := G) (h := 𝟙 a) (v g ≫ (idleIso F hfx).hom) ≫
          (Bicategory.rightUnitor Q).hom = V₁) →
      (∀ g, HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)) (𝟙 F) (Kd ≫ v g)) →
      (∀ g, HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)) (v g) Kb) →
      (∀ g, HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)) Kn (v g)) →
      hoCat.homMk g₁ = hoCat.homMk b)
    {k' : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk' : imageAt (pinnedι _) k' = cornerBox (oldCorner (oldPart (minimumConfiguration W))))
    (hcol : (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
        (op ⦋0⦌) k' =
      (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
        (op ⦋0⦌) k₀)
    (harr : HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k' =
      HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k₀)
    (hend : endOf (upperEdge (boundarySlices W)) = startOf (lowerEdge (boundarySlices W))) :
    Nonempty (valueArr (edgeRows (isSymmetricMonoidalComplete_edge_model hD))
        (edgeColumns (isSymmetricMonoidalComplete_edge_model hD))
        (lowerEdge (boundarySlices W)) rfl rfl ⊣
      valueArr (edgeRows (isSymmetricMonoidalComplete_edge_model hD))
        (edgeColumns (isSymmetricMonoidalComplete_edge_model hD))
        (upperEdge (boundarySlices W)) (startOf_upperEdge (boundarySlices W)) hend) := by
  have hC' := Local.isSymmetricMonoidalComplete_curry_model
    (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD)
  refine Exists.elim (exists_sidePins hD hC' W hempty
    hend) fun o ho ↦ ?_
  obtain ⟨u', v', d, b, eu, ev, p₀, kl, kb, ⟨ia⟩, ⟨ib⟩, hkl, hkb, hp₀, hm₀, hcl, hcb,
    U₁, V₁, U', V', iu, iv, x, y, kd, ku, hx, hy, hkd, hku, rfl, rfl⟩ := ho
  obtain ⟨adj⟩ := hasRightAdjointArr_sides_of_selectedLoops P hD hd hFc hι hu hh ht hkcol hsel hcut
    hempty huniq hk' hcol harr d b hkl hkb hp₀ hm₀ hcl hcb (hC' := hC') iu iv x y hx hy hkd hku
  exact nonempty_adjunction_of_arr (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) o o) _
    (isSymmetricMonoidalComplete_edge_model hD) eu ev adj ia ib

end FusionFieldTheory.Extension
