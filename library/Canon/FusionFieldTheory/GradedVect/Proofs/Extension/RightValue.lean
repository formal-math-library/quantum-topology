/-
The sides of the boundary of an oriented theory as values at squares of members.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapPoints
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.CapAdjoint
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.FixedBoundary
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MaximumValue

/-!
# The values of an oriented boundary on squares

A square with classes of signs gives, for an oriented theory of surfaces, a square of the plane of
the target. It depends on the component of the square only, and the right side of the boundary of
the theory is its value at the signs of the sheared upper hemisphere.

## Main definitions

* `FusionFieldTheory.Extension.boundarySlices`: the boundary as a map out of sliced bordisms.
* `FusionFieldTheory.Extension.memberSquare`: the value at a square with classes of signs.
* `FusionFieldTheory.Extension.memberSquares`: these values as a map of the squares.

## Main results

* `FusionFieldTheory.Extension.π₀_mk_memberSquare_eq`: it depends on the component only.
* `FusionFieldTheory.Extension.planeEdge_upperEdge_boundarySlices`: the right side.
* `FusionFieldTheory.Extension.π₀_mk_planeEdge_lowerEdge`: the left short edge is the value at
  every square with one minimum.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (elementMap elementMap_app_id)
open CobordismGeneral.Slices (forgetLast appendLast slicedType)
open CobordismGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

variable (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- An oriented theory of surfaces on the bordisms with classes of signs, read in three
directions. -/
def raisedTheory
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌) :
    (mapSpace (forgetLast 2 ⋙ fieldBord (structureClassType 2 (Signs 2))) (Local.model D)) _⦋0⦌ :=
  (Bridge.coherentNatIso _ (Functor.uncurry.obj D)).hom.app (op ⦋0⦌)
    ((raiseTheories D (fieldBord (structureClassType 2 (Signs 2)))).app (op ⦋0⦌) W)

variable {D} (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)

/-- The boundary of an oriented theory as a map out of the bordisms with sliced values. -/
abbrev boundarySlices :
    (mapSpace (forgetLast 2 ⋙ fieldBord (slicedType 2)) (Local.model D)) _⦋0⦌ :=
  (Bridge.coherentNatIso sliceSource (Functor.uncurry.obj D)).hom.app (op ⦋0⦌)
    ((orientedBoundary D).app (op ⦋0⦌) W)

/-- The boundary is the restriction of the theory along the signs. -/
theorem boundarySlices_eq :
    boundarySlices W = (mapSpace.precomp (Functor.whiskerLeft (forgetLast 2) (signMap 1))
      (Local.model D)).app (op ⦋0⦌) (raisedTheory D W) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (Bridge.precomp_coherentNatIso (Functor.whiskerLeft (forgetLast 2) (signMap 1))
      (Functor.uncurry.obj D)) (op ⦋0⦌))
    ((raiseTheories D (fieldBord (structureClassType 2 (Signs 2)))).app (op ⦋0⦌) W)
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
  unfold boundarySlices orientedBoundary raisedTheory
  rw [NatTrans.comp_app_apply]
  exact h

/-- The value of an oriented theory at a square with classes of signs, as a square of the plane. -/
def memberSquare (σ : ((fieldBord (structureClassType 2 (Signs 2))).obj (cubeCell 1)) _⦋0⦌) :
    ((diagramCells (appendLast 2 ⋙ Local.model D) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
  (planeValue D).hom.app (op ⦋0⦌) ((mapSpace.precomp
    (Functor.whiskerLeft (forgetLast 2) (elementMap σ)) (Local.model D)).app (op ⦋0⦌)
      (raisedTheory D W))

/-- Elements followed by a map are the maps of their images. -/
theorem elementMap_comp_app {F G : Local.Diagram 2} (φ : F ⟶ G) {c : Local.Index 2}
    (x : (F.obj c) _⦋0⦌) : elementMap x ≫ φ = elementMap ((φ.app c).app (op ⦋0⦌) x) :=
  Local.corep_hom_ext ((congrArg ((φ.app c).app (op ⦋0⦌)) (elementMap_app_id x)).trans
    (elementMap_app_id _).symm)

/-- The right side, among the sliced bordisms, is the sheared upper hemisphere at the square. -/
theorem rightSliced_eq :
    rightSliced 0 =
      Functor.whiskerLeft (forgetLast 2) (elementMap (shearedUpper 0).1) := by
  rw [show rightSliced 0 = rightSide (isUpperRight_shearedSides (j := 0)) ≫
      Functor.whiskerLeft (forgetLast 2) (halfSub 1 1).ι from (liftForget_ι _ _ _).symm,
    rightSide_shearedSides, ← Functor.whiskerLeft_comp, elementMap_comp_app]
  rfl

/-- **The right side of the boundary**: the value at the signs of the upper hemisphere. -/
theorem planeEdge_upperEdge_boundarySlices :
    planeEdge (upperEdge (boundarySlices W)) =
      memberSquare W (((signMap 1).app (cubeCell 1)).app (op ⦋0⦌) (shearedUpper 0).1) := by
  refine (planeValue_cubeEdgeFace _).symm.trans (congrArg ((planeValue D).hom.app (op ⦋0⦌)) ?_)
  refine (precomp_app_precomp_app _ _ _ _).trans ?_
  change (mapSpace.precomp (rightSliced 0) (Local.model D)).app (op ⦋0⦌) (boundarySlices W) = _
  rw [boundarySlices_eq, precomp_app_precomp_app, rightSliced_eq, ← Functor.whiskerLeft_comp,
    elementMap_comp_app]

variable {W}

/-- Restrictions along elements read in one direction more depend on components only. -/
theorem π₀_mk_precomp_whiskerLeft_elementMap {X : Local.Diagram 2} {c : Local.Index 2}
    {σ τ : (X.obj c) _⦋0⦌} (h : SSet.π₀.mk σ = SSet.π₀.mk τ) (Z : Local.Diagram 3)
    (y : (mapSpace (forgetLast 2 ⋙ X) Z) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.precomp (Functor.whiskerLeft (forgetLast 2) (elementMap σ)) Z).app
        (op ⦋0⦌) y) =
      SSet.π₀.mk ((mapSpace.precomp (Functor.whiskerLeft (forgetLast 2) (elementMap τ)) Z).app
        (op ⦋0⦌) y) := by
  let a := (CobordismGeneral.Slices.appendLastAdjunction 2).whiskerLeft SSet.{0}
  let i₁ := mapSpace.adjointIso a X Z
  let i₂ := mapSpace.adjointIso a (Local.corep c) Z
  let u := i₁.inv.app (op ⦋0⦌) y
  have hu : i₁.hom.app (op ⦋0⦌) u = y := by
    rw [← NatTrans.comp_app_apply, i₁.inv_hom_id]
    rfl
  have hkey : ∀ σ : (X.obj c) _⦋0⦌,
      mapSpace.precomp (elementMap σ) _ ≫ i₂.hom =
        i₁.hom ≫ mapSpace.precomp (Functor.whiskerLeft (forgetLast 2) (elementMap σ)) Z :=
    fun σ ↦ precomp_adjointIso_hom a (elementMap σ) Z
  have hh := (Slices.isHomotopic_precomp_elementMap h
    (((Functor.whiskeringLeft _ _ SSet.{0}).obj (appendLast 2)).obj Z)).π₀_mk_eq u
  have := congrArg (SSet.mapπ₀ i₂.hom) hh
  replace this := (SSet.mapπ₀_mk _ _).symm.trans (this.trans (SSet.mapπ₀_mk _ _))
  have key : ∀ σ : (X.obj c) _⦋0⦌,
      i₂.hom.app (op ⦋0⦌) ((mapSpace.precomp (elementMap σ) _).app (op ⦋0⦌) u) =
        (mapSpace.precomp (Functor.whiskerLeft (forgetLast 2) (elementMap σ)) Z).app (op ⦋0⦌) y :=
    fun σ ↦ ((ConcreteCategory.congr_hom (NatTrans.congr_app (hkey σ) (op ⦋0⦌)) u).trans
      (congrArg ((mapSpace.precomp (Functor.whiskerLeft (forgetLast 2) (elementMap σ)) Z).app
        (op ⦋0⦌)) hu) :)
  exact ((congrArg SSet.π₀.mk (key σ)).symm.trans this).trans (congrArg SSet.π₀.mk (key τ))

/-- **The value depends on the component of the square only.** -/
theorem π₀_mk_memberSquare_eq
    {σ τ : ((fieldBord (structureClassType 2 (Signs 2))).obj (cubeCell 1)) _⦋0⦌}
    (h : SSet.π₀.mk σ = SSet.π₀.mk τ) :
    SSet.π₀.mk (memberSquare W σ) = SSet.π₀.mk (memberSquare W τ) :=
  (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ (planeValue D).hom)
    (π₀_mk_precomp_whiskerLeft_elementMap h (Local.model D) (raisedTheory D W))).trans
      (SSet.mapπ₀_mk _ _))

/-- The square of a map out of the cube, read in one direction more, is its value at the cube. -/
theorem exists_planeValue_ofHom :
    ∃ e : cubeCell 1 = (forgetLast 2).obj
        ((appendLast 2).obj (Local.Index.mk 1 (cellIndex 1 1))),
      ∀ f : forgetLast 2 ⋙ Local.corep (cubeCell 1) ⟶ Local.model D,
        (planeValue D).hom.app (op ⦋0⦌) (mapSpace.ofHom f) =
          (f.app _).app (op ⦋0⦌) (eqToHom e) := by
  obtain ⟨e₁, he₁⟩ := squareFace_id_eq_eqToHom
  obtain ⟨e₂, he₂⟩ := CobordismGeneral.Values.appendLastAdjunction_unit_app
    (Local.Index.mk 1 (cellIndex 1 1))
  refine ⟨e₁.trans e₂, fun f ↦ ?_⟩
  have h : (mapSpace.adjointIso ((CobordismGeneral.Slices.appendLastAdjunction 2).whiskerLeft
        SSet.{0}) _ (Local.model D)).inv.app (op ⦋0⦌) (mapSpace.ofHom f) =
      mapSpace.ofHom (((CobordismGeneral.Slices.appendLastAdjunction 2).whiskerLeft
        SSet.{0}).homEquiv _ _ f) :=
    NatTrans.ext (funext fun _ ↦ rfl)
  simp only [planeValue, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app_apply]
  rw [h, ← eqToHom_trans e₁ e₂, ← he₁, ← he₂]
  rfl

/-- At a point the lift of a composite is the composite. -/
theorem coe_liftForget_comp_app {N : ℕ} {V W : Local.Diagram (N + 1)} {F : Local.Diagram N}
    (p : W ⟶ V) (g : V ⟶ forgetLast N ⋙ F) (s : Local.Sub F)
    (h : ∀ {d : Local.Index (N + 1)} {l : SimplexCategoryᵒᵖ} (z : (W.obj d).obj l),
      s.Mem (((p ≫ g).app d).app l z)) (d : Local.Index (N + 1)) (z : (W.obj d) _⦋0⦌) :
    (((liftForget (p ≫ g) s h).app d).app (op ⦋0⦌) z).1 =
      (g.app d).app (op ⦋0⦌) ((p.app d).app (op ⦋0⦌) z) :=
  rfl

variable (W)

/-- **The left short edge of the boundary**: the value at the signs of the lower hemisphere. -/
theorem planeEdge_lowerEdge_boundarySlices :
    planeEdge (lowerEdge (boundarySlices W)) =
      memberSquare W (((signMap 1).app (cubeCell 1)).app (op ⦋0⦌) (shearedLower 0).1) := by
  obtain ⟨f, hf⟩ := mapSpace.ofHom_surjective (raisedTheory D W)
  obtain ⟨e, he⟩ := exists_planeValue_ofHom (D := D)
  have hp : (lastTwo 1).obj (Local.Index.mk 1 (cellIndex 1 0)) =
      (appendLast 2).obj (Local.Index.mk 1 (cellIndex 1 1)) :=
    (sliceIndex (j := 0) _).trans planeEdgeIndex
  have hlow := congrArg Subtype.val (lowerSide_shearedSides_leftEdgePoint (j := 0) hp e)
  rw [lowerEdge, boundarySlices_eq, ← hf, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom,
    readSides_ofHom, cubeSide_lowerElement, memberSquare, ← hf, mapSpace.precomp_ofHom, he]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Local.model D).map_comp (eqToHom (sliceIndex (j := 0) _)) (eqToHom planeEdgeIndex))
      (op ⦋0⦌)) _).symm.trans ?_
  rw [eqToHom_trans]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (eqToHom hp)) (op ⦋0⦌))
    _).symm.trans (congrArg ((f.app _).app (op ⦋0⦌)) ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((Functor.whiskerLeft (forgetLast 2)
    (signMap 1)).naturality (eqToHom hp)) (op ⦋0⦌)) _).symm.trans ?_
  have hside := coe_liftForget_comp_app (sidesLeft 0) (shearedSides 0) (halfSub 1 (-1))
    (isLowerLeft_shearedSides (j := 0)) _ (leftEdgePoint 1)
  refine (congrArg (((signMap 1).app _).app (op ⦋0⦌))
    ((congrArg (((forgetLast 2 ⋙ fieldBord (slicedType 2)).map (eqToHom hp)).app (op ⦋0⦌))
      hside.symm).trans hlow)).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((signMap 1).naturality (eqToHom e))
    (op ⦋0⦌)) _).trans ?_
  refine congrArg (((fieldBord (structureClassType 2 (Signs 2))).map (eqToHom e)).app (op ⦋0⦌)) ?_
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  rfl

/-- **The left short edge is the value at every square with one minimum**, up to a path. -/
theorem π₀_mk_planeEdge_lowerEdge
    (x : (Sites.extremumPart 1 Set.univ (cubeCell 1) (0 : Fin 1) cubeSlots : SSet.{0}) _⦋0⦌) :
    SSet.π₀.mk (planeEdge (lowerEdge (boundarySlices W))) =
      SSet.π₀.mk (memberSquare W (((Framed.forgetLabels ≫
        frameAt (QuotientGroup.mk 1 : Signs 2)).app (cubeCell 1)).app (op ⦋0⦌) x.1)) :=
  (congrArg SSet.π₀.mk (planeEdge_lowerEdge_boundarySlices W)).trans
    (π₀_mk_memberSquare_eq (π₀_mk_signMap_shearedLower_minimum x))

/-- The index of the cube read in the last two directions. -/
theorem cubeCell_eq_forgetLast :
    cubeCell 1 = (forgetLast 2).obj ((appendLast 2).obj (Local.Index.mk 1 (cellIndex 1 1))) :=
  squareFace_id_eq_eqToHom.choose.trans
    (CobordismGeneral.Values.appendLastAdjunction_unit_app
      (Local.Index.mk 1 (cellIndex 1 1))).choose

/-- **The values of an oriented theory at squares with classes of signs**, as a map from the
space of these squares to that of the squares of the plane. -/
def memberSquares :
    (fieldBord (structureClassType 2 (Signs 2))).obj (cubeCell 1) ⟶
      (diagramCells (appendLast 2 ⋙ Local.model D) _⦋1⦌) _⦋1⦌ :=
  (fieldBord (structureClassType 2 (Signs 2))).map (eqToHom cubeCell_eq_forgetLast) ≫
    (mapSpace.ofHom_surjective (raisedTheory D W)).choose.app _

/-- At a vertex it is the value at that square. -/
theorem memberSquares_app_zero
    (σ : ((fieldBord (structureClassType 2 (Signs 2))).obj (cubeCell 1)) _⦋0⦌) :
    (memberSquares W).app (op ⦋0⦌) σ = memberSquare W σ := by
  obtain ⟨e, he⟩ := exists_planeValue_ofHom (D := D)
  unfold memberSquare
  rw [← (mapSpace.ofHom_surjective (raisedTheory D W)).choose_spec, mapSpace.precomp_ofHom, he]
  refine congrArg (((mapSpace.ofHom_surjective (raisedTheory D W)).choose.app _).app (op ⦋0⦌)) ?_
  change _ = ((fieldBord (structureClassType 2 (Signs 2))).map (eqToHom e)).app (op ⦋0⦌)
    (((fieldBord (structureClassType 2 (Signs 2))).obj (cubeCell 1)).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op σ)
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  rfl

end FusionFieldTheory.Extension
