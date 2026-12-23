import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareBoundary
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscRim
import Canon.FusionFieldTheory.Proofs.RotationSphere.StrictPairing

/-!
# The boundary values of discs, with pins

Read in the cobar construction of the target, the values of a theory without colours on the
boundaries of discs are natural on the nose.  So the sides in the second direction and the lower
one in the first are constant, being degenerate or empty curves, and the upper side is the value
on the circle, whose ends are those of the empty curves.  These boundaries depend only on the
circle without colours, and on these circles the deformation of the turned discs has both ends
constant.  So pins of the two corners pin all these boundary values.

## Main definitions

* `FusionFieldTheory.RotationSphere.circles`: the circles of discs without colours.
* `FusionFieldTheory.RotationSphere.circleTrack`: the deformation on the circles.
* `FusionFieldTheory.RotationSphere.circleBoundaries`: the family of boundaries of squares.
* `FusionFieldTheory.RotationSphere.circleArrow`: its upper side, the values on the circles.

## Main results

* `FusionFieldTheory.RotationSphere.circleBoundaries_columns`, `circleBoundaries_rows`.
* `FusionFieldTheory.RotationSphere.exists_discPins`: **the boundary values with pins.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Canon.Bordism
  CobordismLow
open HigherCat hiding cellIndex pinned
open HigherCat.Bridge (pinned pinnedι)
open CobordismLow.Local (unitIndex Index part corep boundary face model)
open CobordismLow.DimensionTwo.DualPart (cellIndex squareFace sideMap sideValue boundaryRows
  boundaryColumns squareBoundary unitValue valueAt diagramCells not_surjective_const squareColumns
  edgeVertices columnVertices isPullback_pinned_columns)
open CobordismLow.Opens (fieldBord fieldBord_map_apply)
open CobordismLow.Slices (Directions colouredFrameType colouredFields forgetLast)
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory.RotationSphere

set_option backward.isDefEq.respectTransparency false

/-- A commutative square at a vertex. -/
private theorem app_congr {A B B' Z : SSet.{0}} {f : A ⟶ B} {g : B ⟶ Z} {f' : A ⟶ B'}
    {g' : B' ⟶ Z} (e : f ≫ g = f' ≫ g') (x : A _⦋0⦌) :
    g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = g'.app (op ⦋0⦌) (f'.app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) x

/-- Equal values remain equal along a simplicial operator. -/
private theorem apply_map_congr {X Y : SSet.{0}} (g : X ⟶ Y) {L L' : SimplexCategoryᵒᵖ}
    (k : L ⟶ L') {x x' : X.obj L} (h : g.app L x = g.app L x') :
    g.app L' (X.map k x) = g.app L' (X.map k x') :=
  (NatTrans.naturality_apply g k x).trans
    ((congrArg (Y.map k) h).trans (NatTrans.naturality_apply g k x').symm)

/-- The ends of a degenerate side are its point. -/
private theorem map_const_degenerate (Y : SimplicialObject SSet.{0}) (j : Fin 2)
    (e : (Y _⦋0⦌) _⦋0⦌) :
    (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
      ((Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) e) = e := by
  have hk : SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
    Subsingleton.elim _ _
  exact congrArg (fun t ↦ t.app (op ⦋0⦌) e) ((Y.map_comp _ _).symm.trans
    ((congrArg (fun k ↦ Y.map k.op) hk).trans (Y.map_id _)))

/-- The corners of two degenerate sides are their points. -/
private theorem columnVertices_degenerate {T : SSet.{0}}
    (V : SimplicialObject (SimplicialObject SSet.{0}))
    (e e' : ((V _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    (SSet.const (((columnVertices V)).app (op ⦋0⦌)
      (((V _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) e,
        ((V _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) e')) :
      T ⟶ _) =
      lift (SSet.const ((e, e') : ((V _⦋0⦌) _⦋0⦌ ⊗ (V _⦋0⦌) _⦋0⦌) _⦋0⦌))
        (SSet.const ((e, e') : ((V _⦋0⦌) _⦋0⦌ ⊗ (V _⦋0⦌) _⦋0⦌) _⦋0⦌)) := by
  have h : (columnVertices V).app (op ⦋0⦌)
      (((V _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) e,
        ((V _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) e') =
      ((e, e'), (e, e')) :=
    Prod.ext (Prod.ext (map_const_degenerate _ 0 e) (map_const_degenerate _ 0 e'))
      (Prod.ext (map_const_degenerate _ 1 e) (map_const_degenerate _ 1 e'))
  exact (congrArg SSet.const h).trans (SSet.hom_ext fun _ ↦ rfl)

/-- The intervals of the circles do not move. -/
theorem intervals_boundaryCircle {L : SimplexCategoryᵒᵖ} (σ : discSimplices.obj L) :
    (show StructuredFamily (fieldStructure (colouredFrameType Directions)) 1
        (fun j : Fin 1 ↦ (unitIndex j.castSucc).len) L.unop from
      boundaryCircle.app L σ).family.intervals =
      fun j ↦ (topDiscs (a := L.unop) (.const _ standardDisc)).family.intervals j.castSucc := by
  have h : ∀ (τ : StructuredFamily (framingStructure 2) 1 (fun i ↦ (unitIndex i).len) L.unop)
      (hτ : Slices.IsRegular τ.family),
      τ = topDiscs ((TopCat.of Discs).toSSetObjEquiv L σ) →
        (Slices.slice τ hτ).family.intervals =
          fun j ↦ (topDiscs (a := L.unop) (.const _ standardDisc)).family.intervals j.castSucc := by
    rintro τ hτ rfl
    funext j
    ext t s <;> rfl
  exact h _ _ (topMap_app σ)

/-- The intervals of their faces do not move either. -/
theorem intervals_curveValue {d : Index 2} (f : discIndex ⟶ d) {L : SimplexCategoryᵒᵖ}
    (σ σ' : discSimplices.obj L) :
    (discRim.curveValue f σ).family.intervals = (discRim.curveValue f σ').family.intervals :=
  let g : ∀ i : Fin 1, Fin ((d.2.unop i.castSucc).len + 1) →o
      Fin ((unitIndex i.castSucc).len + 1) := fun i ↦ (f.2.unop i.castSucc).toOrderHom
  have h : ∀ τ : discSimplices.obj L, (discRim.curveValue f τ).family.intervals =
      (show StructuredFamily (fieldStructure (colouredFrameType Directions)) 1
        (fun j : Fin 1 ↦ (unitIndex j.castSucc).len) L.unop from
          boundaryCircle.app L τ).family.intervals.reindex g (𝟙 _) := fun τ ↦
    congrArg (fun x : StructuredFamily (fieldStructure (colouredFrameType Directions))
      (Bridge.toCanonGamma.obj d.1).card (fun i : Fin 1 ↦ (d.2.unop i.castSucc).len) L.unop ↦
        x.family.intervals) (fieldBord_map_apply (forgetLast.map f) (boundaryCircle.app L τ))
  (h σ).trans ((congrArg (fun I ↦ IntervalGrid.reindex I g (𝟙 _))
    ((intervals_boundaryCircle σ).trans (intervals_boundaryCircle σ').symm)).trans (h σ').symm)

/-- The empty curve at a face, without colours. -/
def emptyCurve {d : Index 2} (f : discIndex ⟶ d) :
    ((forgetLast ⋙ fieldBord (frameType 1 1)).obj d) _⦋0⦌ :=
  (forgetColour.app d).app (op ⦋0⦌) (Rotation.emptyFamily (colouredFrameType Directions)
    (discRim.curveValue f standardDiscVertex).family.intervals)

/-- The empty curves are natural in the index. -/
theorem emptyCurve_comp {d d' : Index 2} (f : discIndex ⟶ d) (v : d ⟶ d') :
    ((forgetLast ⋙ fieldBord (frameType 1 1)).map v).app (op ⦋0⦌) (emptyCurve f) =
      emptyCurve (f ≫ v) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (forgetColour.naturality v) (op ⦋0⦌))
    (Rotation.emptyFamily (colouredFrameType Directions)
      (discRim.curveValue f standardDiscVertex).family.intervals)).symm.trans ?_
  refine congrArg ((forgetColour.app d').app (op ⦋0⦌)) ?_
  refine (fieldBord_map_apply (forgetLast.map v) _).trans ?_
  refine (Rotation.reindex_emptyFamily _ _ _ _).trans ?_
  rw [RimData.curveValue_comp]
  rfl

/-- An empty curve only depends on the first direction of its face. -/
theorem emptyCurve_congr {d : Index 2} {f f' : discIndex ⟶ d}
    (h : forgetLast.map f = forgetLast.map f') : emptyCurve f = emptyCurve f' := by
  have e : (colouredFields Directions).map f = (colouredFields Directions).map f' :=
    congrArg (fieldBord (colouredFrameType Directions)).map h
  simp only [emptyCurve, RimData.curveValue, e]

/-- The curves of discs on a face of the boundary, without colours. -/
def faceCurves {d : Index 2} (x : ((part (boundary 1 unitIndex)).toDiagram.obj d) _⦋0⦌) :
    discSimplices ⟶ (forgetLast ⋙ fieldBord (frameType 1 1)).obj d :=
  lift (SSet.const x) (𝟙 _) ≫ discRim.boundaryCurves d ≫ forgetColour.app d

/-- **Off the top faces the curves of discs are empty and do not move.** -/
theorem faceCurves_not_top {d : Index 2}
    (x : ((part (boundary 1 unitIndex)).toDiagram.obj d) _⦋0⦌) (hx : ¬IsTopFace x.1) :
    faceCurves x = SSet.const (emptyCurve x.1) := by
  have h : lift (SSet.const x) (𝟙 discSimplices) ≫ discRim.boundaryCurves d =
      SSet.const (Rotation.emptyFamily (colouredFrameType Directions)
        (discRim.curveValue x.1 standardDiscVertex).family.intervals) := by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    let θ : op ⦋0⦌ ⟶ L := (SimplexCategory.const L.unop ⦋0⦌ 0).op
    refine (discRim.boundaryValue_not_top hx σ).trans (Eq.trans ?_
      (congrArg (((colouredFields Directions).obj d).map θ)
        (discRim.boundaryValue_not_top hx standardDiscVertex)))
    refine Eq.trans ?_ (discRim.boundaryValue_map x.1 θ standardDiscVertex)
    rw [discRim.boundaryValue_not_top hx, intervals_curveValue]
  rw [faceCurves, ← Category.assoc, h, SSet.const_comp]
  rfl

/-- The curves on faces are natural. -/
theorem faceCurves_comp {d d' : Index 2}
    (x : ((part (boundary 1 unitIndex)).toDiagram.obj d) _⦋0⦌) (v : d ⟶ d') :
    faceCurves x ≫ (forgetLast ⋙ fieldBord (frameType 1 1)).map v =
      faceCurves (((part (boundary 1 unitIndex)).toDiagram.map v).app (op ⦋0⦌) x) := by
  rw [faceCurves, faceCurves, Category.assoc, Category.assoc, ← forgetColour.naturality,
    ← Category.assoc (discRim.boundaryCurves d), ← discRim.boundaryCurves_natural,
    Category.assoc, lift_whiskerRight_assoc, SSet.const_comp]

/-- On a top face the curves of discs are the faces of the circles. -/
theorem faceCurves_top {d : Index 2} (x : ((part (boundary 1 unitIndex)).toDiagram.obj d) _⦋0⦌)
    (hx : IsTopFace x.1) :
    faceCurves x = boundaryCircle ≫ forgetColour.app discIndex ≫
      (forgetLast ⋙ fieldBord (frameType 1 1)).map x.1 := by
  have h : lift (SSet.const x) (𝟙 discSimplices) ≫ discRim.boundaryCurves d =
      boundaryCircle ≫ (colouredFields Directions).map x.1 := by
    ext L σ
    exact discRim.boundaryValue_top hx σ
  rw [faceCurves, ← Category.assoc, h, Category.assoc, forgetColour.naturality]

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
  (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)

/-- The values of the theory without colours on the boundaries of discs. -/
def discBoundaryFamily : discSimplices ⟶
    coherentNat (part (boundary 1 unitIndex)).toDiagram (Functor.uncurry.obj C) :=
  boundaryFamily ((forgetColourTheory C).app (op ⦋0⦌) u)
    (coherentNat.pair discRim.boundaryCurves discRim.boundaryCurves_natural _)

/-- Discs with the same circle without colours have the same boundary. -/
theorem discBoundaryFamily_congr (L : SimplexCategoryᵒᵖ) (σ σ' : discSimplices.obj L)
    (hσ : (boundaryCircle ≫ forgetColour.app discIndex).app L σ =
      (boundaryCircle ≫ forgetColour.app discIndex).app L σ') :
    (discBoundaryFamily C u).app L σ = (discBoundaryFamily C u).app L σ' := by
  refine ((HigherCat.Bridge.coherentNatIso _ _).app L).toEquiv.injective
    (NatTrans.ext (funext fun d ↦ ?_))
  have h := fun τ ↦ pairing_strictValue (G := Functor.uncurry.obj C) discRim.boundaryCurves
    discRim.boundaryCurves_natural ((forgetColourTheory C).app (op ⦋0⦌) u) L τ d
  refine (h _).trans (Eq.trans ?_ (h _).symm)
  rw [forgetColourTheory, strictValue_precomp]
  refine SSet.hom_ext fun c ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine congrArg ((strictValue u d).app c) ?_
  let k := (SSet.stdSimplex.objEquiv x.2).op
  have hk : ∀ τ : discSimplices.obj L,
      (SSet.yonedaEquiv.symm τ).app c x.2 = discSimplices.map k τ := fun τ ↦ rfl
  refine Eq.trans (congrArg (fun t ↦ (forgetColour.app d).app c
    ((discRim.boundaryCurves d).app c (x.1, t))) (hk σ)) (Eq.trans ?_ (congrArg
      (fun t ↦ (forgetColour.app d).app c ((discRim.boundaryCurves d).app c (x.1, t)))
      (hk σ')).symm)
  refine boundaryCurves_forgetColour_congr d ?_ x.1
  exact apply_map_congr (boundaryCircle ≫ forgetColour.app discIndex) k hσ

/-- A map factors through the image of another one when it does so at each simplex. -/
private theorem exists_desc {X Y Z : SSet.{0}} (g : X ⟶ Y) (h : X ⟶ Z)
    (hgh : ∀ L (x x' : X.obj L), g.app L x = g.app L x' → h.app L x = h.app L x') :
    ∃ h' : (SSet.Subcomplex.range g : SSet.{0}) ⟶ Z, SSet.Subcomplex.toRange g ≫ h' = h := by
  choose r hr using fun L (y : (SSet.Subcomplex.range g : SSet.{0}).obj L) ↦ y.2
  refine ⟨{ app L := TypeCat.ofHom fun y ↦ h.app L (r L y)
            naturality L L' k := ?_ }, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    refine (hgh L' _ (X.map k (r L y)) ?_).trans (NatTrans.naturality_apply h k _)
    exact (hr L' _).trans ((congrArg (Y.map k) (hr L y)).symm.trans
      (NatTrans.naturality_apply g k _).symm)
  · exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hgh L _ x (hr L _)

/-- The circles of discs without colours. -/
abbrev circles : SSet.{0} :=
  SSet.Subcomplex.range (boundaryCircle ≫ forgetColour.app discIndex)

/-- A disc to its circle without colours. -/
abbrev toCircles : discSimplices ⟶ circles :=
  SSet.Subcomplex.toRange (boundaryCircle ≫ forgetColour.app discIndex)

/-- The standard circle. -/
def standardCircle : circles _⦋0⦌ :=
  toCircles.app (op ⦋0⦌) standardDiscVertex

/-- The values of the theory without colours on the boundaries, as a family over the circles. -/
def circleBoundary : circles ⟶
    coherentNat (part (boundary 1 unitIndex)).toDiagram (Functor.uncurry.obj C) :=
  (exists_desc _ (discBoundaryFamily C u) (discBoundaryFamily_congr C u)).choose

/-- The boundary of a disc is that of its circle. -/
theorem toCircles_circleBoundary : toCircles ≫ circleBoundary C u = discBoundaryFamily C u :=
  (exists_desc _ (discBoundaryFamily C u) (discBoundaryFamily_congr C u)).choose_spec

/-- The boundary of the standard circle. -/
theorem circleBoundary_standardCircle : (circleBoundary C u).app (op ⦋0⦌) standardCircle =
    (discBoundaryFamily C u).app (op ⦋0⦌) standardDiscVertex := by
  rw [← toCircles_circleBoundary C u]
  rfl

/-- **The family of boundaries of squares**: the same, natural on the nose. -/
def circleBoundaries : circles ⟶
    Canon.mapSpace (part (boundary 1 unitIndex)).toDiagram (model C) :=
  circleBoundary C u ≫ (HigherCat.Bridge.coherentNatIso _ _).hom

/-- A side as a face of the boundary. -/
def sidePoint {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌)
    (h : ¬Function.Surjective α.toOrderHom ∨ ¬Function.Surjective β.toOrderHom) :
    ((part (boundary 1 unitIndex)).toDiagram.obj (Local.Index.mk 1 (cellIndex a b))) _⦋0⦌ :=
  ((sideMap α β h).app _).app (op ⦋0⦌) (𝟙 (Local.Index.mk 1 (cellIndex a b)))

/-- A side is the face with its vertices. -/
theorem sidePoint_val {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌)
    (h : ¬Function.Surjective α.toOrderHom ∨ ¬Function.Surjective β.toOrderHom) :
    (sidePoint α β h).1 = squareFace α β :=
  Category.comp_id (squareFace α β)

/-- **The sides of the boundaries are the strict values on the curves there.** -/
theorem circleBoundaries_sideValue {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌)
    (h : ¬Function.Surjective α.toOrderHom ∨ ¬Function.Surjective β.toOrderHom) :
    toCircles ≫ circleBoundaries C u ≫ sideValue (model C) α β h =
      faceCurves (sidePoint α β h) ≫ strictValue u (Local.Index.mk 1 (cellIndex a b)) := by
  have e := boundaryFamily_strictValue (Y := Functor.uncurry.obj C) discRim.boundaryCurves
    discRim.boundaryCurves_natural ((forgetColourTheory C).app (op ⦋0⦌) u) (sideMap α β h)
    (sidePoint α β h) rfl
  rw [circleBoundaries, ← Category.assoc, ← Category.assoc toCircles,
    toCircles_circleBoundary, discBoundaryFamily, Category.assoc]
  refine e.trans ?_
  rw [forgetColourTheory, strictValue_precomp, faceCurves, Category.assoc, Category.assoc]

/-- The corners: the values on the empty curves at the two ends of the first direction. -/
def endMark (i : Fin 2) : ((diagramCells (model C)) _⦋0⦌ _⦋0⦌) _⦋0⦌ :=
  (strictValue u (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌)
    (emptyCurve (squareFace (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)))

/-- Strict values of moved points are moved strict values. -/
theorem map_strictValue {J : Type} [SmallCategory J] {F G : J ⥤ SSet.{0}}
    (φ : coherentNat F G _⦋0⦌) {d d' : J} (v : d ⟶ d') (x : (F.obj d) _⦋0⦌) :
    (strictValue φ d').app (op ⦋0⦌) ((F.map v).app (op ⦋0⦌) x) =
      ((Canon.InjectiveReplacement.obj G).map v).app (op ⦋0⦌)
        ((strictValue φ d).app (op ⦋0⦌) x) :=
  app_congr (strictValue_naturality φ v) x

/-- The index map forgetting the vertices of the second direction. -/
abbrev collapseSecond : Local.Index.mk 1 (cellIndex 0 0) ⟶ Local.Index.mk 1 (cellIndex 0 1) :=
  Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
    ((𝟙 ⦋0⦌, SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :
      ((⦋0⦌, ⦋1⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)))

/-- The sides in the second direction are not over the upper end. -/
theorem not_isTopFace_column (i : Fin 2) :
    ¬IsTopFace (squareFace (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋1⦌)) :=
  fun h ↦ absurd (h (0 : Fin 2)) (show ¬((0 : Fin 2) = 1) by decide)

/-- **The sides in the second direction are constant degenerate values on empty curves.** -/
theorem circleBoundaries_sideValue_column (i : Fin 2) :
    circleBoundaries C u ≫ sideValue (model C) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋1⦌)
        (.inl (not_surjective_const i)) =
      SSet.const (((model C).map collapseSecond).app (op ⦋0⦌) (endMark C u i)) := by
  rw [← cancel_epi toCircles, SSet.comp_const, circleBoundaries_sideValue, faceCurves_not_top _
    (by rw [sidePoint_val]; exact not_isTopFace_column i), SSet.const_comp, endMark,
    ← map_strictValue, emptyCurve_comp]
  refine congrArg (fun x ↦ SSet.const ((strictValue u _).app (op ⦋0⦌) x)) (emptyCurve_congr ?_)
  rw [sidePoint_val]
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun r ↦ ?_))
  fin_cases r
  rfl

/-- The boundaries have constant sides in the second direction. -/
theorem circleBoundaries_columns :
    circleBoundaries C u ≫ boundaryColumns (model C) =
      lift (SSet.const (((model C).map collapseSecond).app (op ⦋0⦌) (endMark C u 0)))
        (SSet.const (((model C).map collapseSecond).app (op ⦋0⦌) (endMark C u 1))) := by
  rw [boundaryColumns, comp_lift, circleBoundaries_sideValue_column,
    circleBoundaries_sideValue_column]

/-- The lower side: the value on the empty curve. -/
def emptyArrow : ((diagramCells (model C)) _⦋1⦌ _⦋0⦌) _⦋0⦌ :=
  (strictValue u (Local.Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌)
    (emptyCurve (squareFace (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)))

/-- **The upper side: the values on the circles.** -/
def circleArrow : circles ⟶ (diagramCells (model C)) _⦋1⦌ _⦋0⦌ :=
  (SSet.Subcomplex.range (boundaryCircle ≫ forgetColour.app discIndex)).ι ≫
    (forgetLast ⋙ fieldBord (frameType 1 1)).map
      (squareFace (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ≫
    strictValue u (Local.Index.mk 1 (cellIndex 1 0))

/-- **The sides of the boundaries in the first direction**: the empty curve and the circles. -/
theorem circleBoundaries_rows :
    circleBoundaries C u ≫ boundaryRows (model C) =
      lift (SSet.const (emptyArrow C u)) (circleArrow C u) := by
  rw [← cancel_epi toCircles, boundaryRows, comp_lift, comp_lift, comp_lift, SSet.comp_const,
    circleBoundaries_sideValue, circleBoundaries_sideValue,
    faceCurves_not_top _ (by
      rw [sidePoint_val]; exact fun h ↦ absurd (h 0) (show ¬((0 : Fin 2) = 1) by decide)),
    faceCurves_top _ (by rw [sidePoint_val]; exact fun _ ↦ rfl), SSet.const_comp, sidePoint_val,
    sidePoint_val]
  simp only [Category.assoc]
  rfl

/-- The index map of an end of the first direction. -/
abbrev endVertex (i : Fin 2) :
    Local.Index.mk 1 (cellIndex 1 0) ⟶ Local.Index.mk 1 (cellIndex 0 0) :=
  Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
    ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 ⦋0⦌) :
      ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)))

/-- The ends of the empty curve are the corners. -/
theorem map_endVertex_emptyArrow (i : Fin 2) :
    ((model C).map (endVertex i)).app (op ⦋0⦌) (emptyArrow C u) = endMark C u i := by
  rw [emptyArrow, ← map_strictValue, emptyCurve_comp, endMark]
  exact congrArg (fun x ↦ (strictValue u _).app (op ⦋0⦌) (emptyCurve x))
    (DimensionTwo.DualPart.squareFace_cornerRow (i, 0))

/-- **The ends of the circles are the corners.** -/
theorem circleArrow_endVertex (i : Fin 2) :
    circleArrow C u ≫ (model C).map (endVertex i) = SSet.const (endMark C u i) := by
  have hcol : ¬Function.Surjective (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).toOrderHom :=
    not_surjective_const i
  let down : Local.Index.mk 1 (cellIndex 0 1) ⟶ Local.Index.mk 1 (cellIndex 0 0) :=
    Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((𝟙 ⦋0⦌, SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :
        ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋1⦌)))
  let x := sidePoint (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (.inr (not_surjective_const 1))
  let y := sidePoint (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋1⦌) (.inl hcol)
  have hx : IsTopFace x.1 := by rw [sidePoint_val]; exact fun _ ↦ rfl
  have hxy : ((part (boundary 1 unitIndex)).toDiagram.map (endVertex i)).app (op ⦋0⦌) x =
      ((part (boundary 1 unitIndex)).toDiagram.map down).app (op ⦋0⦌) y := by
    refine Subtype.ext ?_
    change x.1 ≫ endVertex i = y.1 ≫ down
    rw [sidePoint_val, sidePoint_val]
    exact (DimensionTwo.DualPart.squareFace_cornerRow (i, 1)).trans
      (DimensionTwo.DualPart.squareFace_cornerColumn (i, 1)).symm
  have e : toCircles ≫ circleArrow C u = faceCurves x ≫ strictValue u _ := by
    rw [faceCurves_top x hx, sidePoint_val, circleArrow, ← Category.assoc,
      SSet.Subcomplex.toRange_ι]
    simp only [Category.assoc]
  rw [← cancel_epi toCircles, SSet.comp_const, ← Category.assoc, e, Category.assoc,
    ← strictValue_naturality, ← Category.assoc, faceCurves_comp, hxy,
    ← faceCurves_comp, faceCurves_not_top y (by rw [sidePoint_val]; exact not_isTopFace_column i),
    SSet.const_comp, SSet.const_comp, emptyCurve_comp, endMark]
  refine congrArg (fun c ↦ SSet.const ((strictValue u _).app (op ⦋0⦌) c)) (emptyCurve_congr ?_)
  rw [sidePoint_val]
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun r ↦ ?_))
  fin_cases r
  rfl

/-- **The deformation of the turned discs on the circles.** -/
def circleTrack : planeRotations ⊗ Δ[1] ⟶ circles :=
  spinFamily ≫ toCircles

/-- The track starts at the standard circle. -/
theorem ι₀_circleTrack : SSet.ι₀ ≫ circleTrack = SSet.const standardCircle := by
  rw [← cancel_mono (SSet.Subcomplex.range (boundaryCircle ≫ forgetColour.app discIndex)).ι,
    circleTrack, Category.assoc, Category.assoc, SSet.Subcomplex.toRange_ι]
  exact ι₀_spinFamily_forgetColour.trans (SSet.const_comp _ _).symm

/-- The track ends at the standard circle. -/
theorem ι₁_circleTrack : SSet.ι₁ ≫ circleTrack = SSet.const standardCircle := by
  rw [← cancel_mono (SSet.Subcomplex.range (boundaryCircle ≫ forgetColour.app discIndex)).ι,
    circleTrack, Category.assoc, Category.assoc, SSet.Subcomplex.toRange_ι]
  exact ι₁_spinFamily_forgetColour.trans (SSet.const_comp _ _).symm

/-- **The values on the circles with pins.**  Pins `y` of the two corners give, by degeneracy,
pins of the sides in the second direction, a pinned lower side, and pinned upper sides on the
circles, all with the corners of the pins of the sides. -/
theorem exists_discPins (y : Fin 2 → ((pinned (diagramCells (model C)) _⦋0⦌) _⦋0⦌) _⦋0⦌)
    (hy : ∀ i, (((pinnedι (diagramCells (model C))).app (op ⦋0⦌)).app (op ⦋0⦌)).app _ (y i) =
      endMark C u i) :
    ∃ (a : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌) _⦋0⦌)
      (τ : circles ⟶ (pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌),
      let c : ((pinned (diagramCells (model C)) _⦋0⦌) _⦋1⦌ ⊗
          (pinned (diagramCells (model C)) _⦋0⦌) _⦋1⦌) _⦋0⦌ :=
        (((pinned (diagramCells (model C)) _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _
            (y 0),
          ((pinned (diagramCells (model C)) _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _
            (y 1))
      circleBoundaries C u ≫ boundaryColumns (model C) =
          SSet.const ((((pinnedι (diagramCells (model C))).app (op ⦋0⦌)).app (op ⦋1⦌) ⊗ₘ
            ((pinnedι (diagramCells (model C))).app (op ⦋0⦌)).app (op ⦋1⦌)).app _ c) ∧
        lift (SSet.const a) τ ≫
            (((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ
              ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌)) =
          circleBoundaries C u ≫ boundaryRows (model C) ∧
        lift (SSet.const a) τ ≫ edgeVertices (pinned (diagramCells (model C))) =
          SSet.const ((columnVertices (pinned (diagramCells (model C)))).app _ c) := by
  let W := diagramCells (model C)
  let ι₀ := ((pinnedι W).app (op ⦋0⦌)).app (op ⦋0⦌)
  let p : ((pinned W _⦋0⦌) _⦋0⦌ ⊗ (pinned W _⦋0⦌) _⦋0⦌) _⦋0⦌ := (y 0, y 1)
  have hp : (ι₀ ⊗ₘ ι₀).app _ p = (endMark C u 0, endMark C u 1) := Prod.ext (hy 0) (hy 1)
  have sC := isPullback_pinned_columns (Y := W) (op ⦋0⦌)
  have he : (SSet.const (emptyArrow C u) : Δ[0] ⟶ _) ≫ squareColumns W (op ⦋0⦌) =
      SSet.const p ≫ (ι₀ ⊗ₘ ι₀) := by
    rw [SSet.const_comp, SSet.const_comp, hp]
    exact congrArg SSet.const (Prod.ext (map_endVertex_emptyArrow C u 0)
      (map_endVertex_emptyArrow C u 1))
  have hτ : circleArrow C u ≫ squareColumns W (op ⦋0⦌) = SSet.const p ≫ (ι₀ ⊗ₘ ι₀) := by
    rw [SSet.const_comp, hp, comp_lift]
    refine Eq.trans ?_ (SSet.hom_ext fun _ ↦ rfl :
      lift (SSet.const (endMark C u 0)) (SSet.const (endMark C u 1)) = _)
    exact congrArg₂ lift (circleArrow_endVertex C u 0) (circleArrow_endVertex C u 1)
  let A := sC.lift (SSet.const (emptyArrow C u) : Δ[0] ⟶ _) (SSet.const p) he
  let a := SSet.yonedaEquiv A
  have ha : (SSet.const a : circles ⟶ _) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ A :=
    ((congrArg (_ ≫ ·) (eq_const_yonedaEquiv A)).trans (SSet.comp_const _ _)).symm
  refine ⟨a, sC.lift (circleArrow C u) (SSet.const p) hτ, ?_, ?_, ?_⟩
  · rw [circleBoundaries_columns, ← hy 0, ← hy 1]
    refine Eq.trans ?_ (SSet.hom_ext fun _ ↦ rfl :
      lift (SSet.const _) (SSet.const _) = _)
    exact congrArg₂ lift
      (congrArg SSet.const (app_congr (((pinnedι W).app (op ⦋0⦌)).naturality
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) (y 0)).symm)
      (congrArg SSet.const (app_congr (((pinnedι W).app (op ⦋0⦌)).naturality
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) (y 1)).symm)
  · rw [circleBoundaries_rows, ha]
    refine (lift_map _ _ _ _).trans (congrArg₂ lift ?_ ?_)
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (sC.lift_fst _ _ _)).trans (SSet.comp_const _ _))
    · exact sC.lift_fst _ _ _
  · rw [ha]
    refine ((lift_map _ _ _ _).trans (congrArg₂ lift ?_ ?_)).trans
      (columnVertices_degenerate (pinned W) (y 0) (y 1)).symm
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (sC.lift_snd _ _ _)).trans (SSet.comp_const _ _))
    · exact sC.lift_snd _ _ _

end FusionFieldTheory.RotationSphere
