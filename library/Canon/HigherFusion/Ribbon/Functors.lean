import Canon.HigherFusion.Ribbon.FixedPoint
import Canon.HigherFusion.Ribbon.OrientedTangle
import Canon.Lemmas.HigherFusion.Ribbon.ConeParam

/-!
# Objects and functors of ribbon categories, completions, and descriptions by tangles

## Main definitions

* `HigherFusion.RotatedPictureExtension.objects C`: the space of objects.
* `HigherFusion.RotatedPictureExtension.functors C D`: the space of ribbon functors.
* `HigherFusion.RotatedPictureExtension.evalFunctors C D a`: evaluation of ribbon functors at an
  object.
* `HigherFusion.RotatedPictureExtension.IsRibbonCompletion η`: the ribbon functor `η` exhibits
  a ribbon category as the completion of an extension to rotated pictures.
* `HigherFusion.RibbonCategory.IsFreeOn D a`: `D` is the ribbon category free on `a`.
* `HigherFusion.RotatedPictureExtension.IsFreeOn C a`: the completion of `C` is the ribbon
  category free on the image of `a`.
* `HigherFusion.RotatedPictureExtension.TangleModel C`: descriptions of `C` by oriented framed
  tangles, with their object of the positively oriented framed point.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat

noncomputable section

namespace AdditionalLemmas

open HigherFusion

/-- The pairs of a family of tangles with any intervals over the cone on the parameters of a cell
and a family of tangles in its boxes. -/
def tanglePairs : BoxCellᵒᵖ ⥤ SSet.{0} :=
  parameterDiagram coneParam (BoxCell.toIndex.op ⋙ OrientedTang) ⊗
    (BoxCell.toPicture.op ⋙ Picture.forget.op ⋙ OrientedTang.onCells)

end AdditionalLemmas

namespace Supplements

open AdditionalLemmas HigherBord HigherFusion

/-- The tangle `τ` is the tangle `σ` cut down to smaller intervals: those of `τ` lie in those of
`σ`, and over them the two have the same curves with the same trivialisations. -/
def IsCut {k : Fin 3 → ℕ} {l : ℕ} (σ τ : OrientedTangSimplex k l) : Prop :=
  (∀ i j s, (σ.I i).a j s ≤ (τ.I i).a j s ∧ (τ.I i).b j s ≤ (σ.I i).b j s) ∧
    τ.M = {x ∈ σ.M | x.2 ∈ boxFamily τ.I} ∧ ∀ x ∈ τ.M, τ.normal x = σ.normal x

/-- Along an operator of cells tangles and their cuts go to tangles and their cuts. -/
theorem IsCut.pullback {J K : Cell} (e : CellOperator J K) {p : ℕ}
    (θ : Fin (p + 1) →o Fin (J.dim + 1)) {σ τ : OrientedTangSimplex K.len p} (h : IsCut σ τ)
    (hτ : τ.I = fun i => (K.I i).spatial (e.tube.param.comp θ)) :
    IsCut (σ.reindex e.1.2) (OrientedTangSimplex.pullback e.tube θ τ hτ) := by
  have hI : ∀ i j s, (σ.I i).a (e.1.2 i j) s ≤ ((J.I i).spatial θ).a j s ∧
      ((J.I i).spatial θ).b j s ≤ (σ.I i).b (e.1.2 i j) s := by
    intro i j s
    have h1 := h.1 i (e.1.2 i j) s
    rw [hτ] at h1
    have h2 := e.2 i j (ExtSimplex.map θ s)
    rw [← ExtSimplex.map_comp] at h2
    exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  have himage : ∀ x, TubeMap.over θ x ∈ e.tube.U → TubeMap.imagePoint e.tube θ x = x :=
    fun x hx => Prod.ext (Subsingleton.elim _ _) (Prod.ext (Set.indicator_of_mem hx _) rfl)
  have hM : e.tube.preimage θ τ.M =
      {x ∈ (σ.reindex e.1.2).M | x.2 ∈ boxFamily fun i => (J.I i).spatial θ} := by
    ext x
    constructor
    · rintro ⟨hU, hx⟩
      rw [himage x hU, h.2.1] at hx
      exact ⟨⟨hx.1, fun i => ⟨((hI i 0 x.2.2).1).trans_lt (hU.1 i).1,
        (hU.1 i).2.trans_le (hI i _ x.2.2).2⟩⟩, hU.1⟩
    · rintro ⟨⟨hxM, -⟩, hxJ⟩
      have hx : x ∈ τ.M := by
        have := e.map_box (x.2.1, ExtSimplex.map θ x.2.2) hxJ
        rw [← ExtSimplex.map_comp] at this
        rw [h.2.1, hτ]
        exact ⟨hxM, this⟩
      have hU : TubeMap.over θ x ∈ e.tube.U := by
        have := TubeMap.mem_tubeSpace hτ hx
        rw [OrderHom.comp_coe, ExtSimplex.map_comp] at this
        exact ⟨hxJ, this⟩
      exact ⟨hU, by rwa [himage x hU]⟩
  refine ⟨hI, hM, fun x hx => ?_⟩
  have hx' := hx.2
  rw [himage x hx.1] at hx'
  have hJ : spaceJacobian e.tube.ψ (TubeMap.over θ x) = 1 :=
    TubeMap.spaceJacobian_indicator_fst e.tube.isOpen hx.1
  rw [OrientedTangSimplex.pullback_normal _ _ _ _ hx, himage x hx.1, hJ, Matrix.toLin'_one]
  exact (ContinuousLinearMap.comp_id _).trans ((h.2.2 x hx').trans
    (OrientedTangSimplex.reindex_normal _ _ ((Set.ext_iff.1 hM x).1 hx).1).symm)

variable {J K : BoxCellᵒᵖ} {L L' : SimplexCategoryᵒᵖ}

/-- The tangles in the boxes of a cell are the cuts of those over the base of the cone, which have
any intervals and move with the parameters of the cell, as its boxes do. -/
def IsCutFamily (x : (tanglePairs.obj J).obj L) : Prop :=
  ∀ p θ η, IsCut (x.1.1 p ((coneBase _).comp θ) η) (x.2.1 p θ η)

/-- Cuts restrict to cuts. -/
theorem IsCutFamily.restrict {x : (tanglePairs.obj J).obj L} (h : IsCutFamily x) (φ : L ⟶ L') :
    IsCutFamily ((tanglePairs.obj J).map φ x) := fun p θ η =>
  h p θ (φ.unop.toOrderHom.comp η)

/-- Along an operator of cells cuts go to cuts. -/
theorem IsCutFamily.pull {x : (tanglePairs.obj J).obj L} (h : IsCutFamily x) (e : J ⟶ K) :
    IsCutFamily ((tanglePairs.map e).app L x) := fun p θ η =>
  (h p (e.unop.1.1.comp θ) η).pullback e.unop θ (x.2.2.1 _ _ _)

/-- The tangles with their cuts to the boxes of cells.  The boxes of a cell move with its
parameters, perhaps off to infinity, so a tangle is moved along with them: it is the value at the
apex of a family of tangles with any intervals over the cone on the parameters, and the tangles of
this family over the base of the cone are paired with their cuts to the boxes. -/
def cutTangles : BoxCellᵒᵖ ⥤ SSet.{0} where
  obj J := SSet.Subcomplex.toSSet (X := tanglePairs.obj J)
    { obj := fun _ => {x | IsCutFamily x}
      map := fun φ _ h => IsCutFamily.restrict h φ }
  map e := SSet.Subcomplex.lift (SSet.Subcomplex.ι _ ≫ tanglePairs.map e) <| by
    rintro _ _ ⟨x, rfl⟩
    exact IsCutFamily.pull x.2 e
  map_id J := (cancel_mono (SSet.Subcomplex.ι _)).1
    (congrArg (SSet.Subcomplex.ι _ ≫ ·) (tanglePairs.map_id J))
  map_comp e e' := (cancel_mono (SSet.Subcomplex.ι _)).1
    (congrArg (SSet.Subcomplex.ι _ ≫ ·) (tanglePairs.map_comp e e'))

/-- The cuts. -/
def cutTangles.toCells :
    cutTangles ⟶ BoxCell.toPicture.op ⋙ Picture.forget.op ⋙ OrientedTang.onCells where
  app J := { app := fun L => TypeCat.ofHom fun x => x.1.2 }

/-- The tangles, at the apexes of the cones. -/
def cutTangles.toLevels : cutTangles ⟶ BoxCell.toIndex.op ⋙ OrientedTang where
  app J :=
    { app := fun L => TypeCat.ofHom fun x =>
        x.1.1.1 L.unop.len (OrderHom.const _ 0) OrderHom.id
      naturality := fun L L' φ => by
        ext x : 3
        exact (x.1.1.2 L.unop.len L'.unop.len φ.unop.toOrderHom (OrderHom.const _ 0)
          OrderHom.id).symm }

end Supplements

namespace HigherFusion.RotatedPictureExtension

/-- The space of objects: the values on the cell of one point, which the comparison identifies
with the level `(1, 1, 0)` of the underlying delooping, its space of objects.  For a flagged
category this space is the flag, part of the data; for a ribbon category, whose underlying
category is complete, it is the core of that category.  For a ribbon category its components are the
isomorphism classes of the truncation:
`HigherFusion.RotatedPictureExtension.IsFixedPoint.exists_objectClasses_equiv`.

See more: lurie-classification-tft-cobordism-hypothesis p.110
See more: ayala-francis-cobordism-hypothesis p.22
Convention: objects are read on the cell with one gap in the two delooping directions, where rotations act on them: the flag of a flagged category, whose components may be finer than isomorphism classes, and the core of a complete one. -/
def objects (C : RotatedPictureExtension) : SSet.{0} :=
  C.G.obj (op (PictureCell.mk pointCell))

/-- The space of ribbon functors between ribbon categories: the homotopy coherent natural
transformations of their diagrams on pictures.  It is weakly equivalent to the mapping space between
the homotopy fixed points of `SO(3)` that the two ribbon categories are, in the (∞,1)-category of
these fixed points (`HigherFusion.RibbonCategory.exists_isWeakEquivalence_functors_mapSpace`): a
complete Segal space (`Supplements.isCompleteSegalSpace_fixedPointSpace`), formed from that of
rigid braided monoidal (∞,1)-categories and all braided functors
(`Supplements.exists_isWeakEquivalence_coherentNat_braidedSpace`).  Each ribbon functor carries an
underlying functor, as both diagrams restrict to the categories on the operators of cells.

See more: lurie-classification-tft-cobordism-hypothesis p.110
Convention: maps of fixed points are coherent transformations of the presheaves on pictures, which carry the underlying braided functors through the comparisons; measured in complete targets. -/
def functors (C D : RotatedPictureExtension) : SSet.{0} :=
  coherentNat C.G D.G

/-- Evaluation of the ribbon functors from `C` to `D` at an object `a` of `C`.  A strict ribbon
functor `F` has the value `F a`, and evaluation respects composition with strict functors:
`HigherFusion.RotatedPictureExtension.evalFunctors_value`.

See more: lurie-classification-tft-cobordism-hypothesis p.110
Convention: the generator is any given object, a vertex of the space of objects; evaluation is the component at the cell of one point. -/
def evalFunctors (C D : RotatedPictureExtension) (a : C.objects _⦋0⦌) :
    C.functors D ⟶ D.objects :=
  coherentNat.evalAt (F := C.G) (G := D.G) _ a

/-- A strict ribbon functor `η` from an extension to rotated pictures `C` to a ribbon category
`D` exhibits `D` as the completion of `C`, and so `C` as a presentation of the ribbon category
`D`.  Up to an equivalence of `D` it does so exactly when `D` is the value at `C` of the left
adjoint to the inclusion of the ribbon categories, which are complete, into the extensions, which
are flagged: `HigherFusion.RotatedPictureExtension.exists_isRibbonCompletion_iff`.  Every `C` has a
completion.

It is asked that `η` lies over a completion of the underlying category: some Dwyer–Kan equivalence
`c` from the double delooping of `C` to that of `D`, which is complete, agrees with `η` through the
two comparisons, the resulting coherent transformations from the values of `C` on cells to those
of `D` lying in one component.

See more: ayala-francis-cobordism-hypothesis p.22
See more: ayala-francis-cobordism-hypothesis p.23
Convention: univalent completion is recognised by its underlying map, a Dwyer–Kan equivalence to a complete double delooping (completed in the last direction, the point kept), not chosen as the value of a left adjoint; η is strict on pictures and agrees with it up to homotopy. -/
def IsRibbonCompletion {C : RotatedPictureExtension} {D : RibbonCategory} (η : C.G ⟶ D.G) :
    Prop :=
  ∃ c : C.Y ⟶ D.Y, IsDwyerKanEquivalence c ∧
    SSet.π₀.mk ((coherentNat.precomp (Functor.whiskerLeft BoxCell.toPicture.op η)
        (BoxCell.toIndex.op ⋙ D.Y)).app (op ⦋0⦌) D.comparison) =
      SSet.π₀.mk ((coherentNat.postcomp (BoxCell.toPicture.op ⋙ C.G)
        (Functor.whiskerLeft BoxCell.toIndex.op c)).app (op ⦋0⦌) C.comparison)

/-- A ribbon (∞,1)-category `D` is free on its object `a`, a single generating object, when for
every ribbon (∞,1)-category `E` evaluation at `a` is a weak homotopy equivalence from the space
of ribbon functors from `D` to `E` to the space of objects of `E`. Such a category is unique:
another one is free on an object exactly when an equivalence carries the one object to the other
(`HigherFusion.RibbonCategory.isFreeOn_iff_exists_equivalence`).

See more: lurie-classification-tft-cobordism-hypothesis p.110
See more: ayala-francis-cobordism-hypothesis p.22
Convention: free is read as the universal property with the whole space of functors, not only their classes; the generator is any given object; `D` and the targets are ribbon (∞,1)-categories, so complete, and a flagged presentation, as Ayala–Francis' tangles are, enters through its completion. -/
def _root_.HigherFusion.RibbonCategory.IsFreeOn (D : RibbonCategory) (a : D.objects _⦋0⦌) : Prop :=
  ∀ E : RibbonCategory, IsWeakEquivalence (D.evalFunctors E.toRotatedPictureExtension a)

/-- An extension to rotated pictures `C` presents the ribbon (∞,1)-category free on its object
`a`, a single generating object, when its completion is that category: a strict ribbon functor
`η` exhibits a ribbon (∞,1)-category `D` as the completion of `C`, and `D` is free on the image
of `a` under `η`.  This is so exactly when, for every ribbon (∞,1)-category `E`, evaluation at `a`
is a weak homotopy equivalence from the ribbon functors from `C` to `E` to the objects of `E`:
`HigherFusion.RotatedPictureExtension.isFreeOn_iff_forall_isWeakEquivalence`.  If `C` is a ribbon
(∞,1)-category itself, this says that `C` is free on `a`.

See more: lurie-classification-tft-cobordism-hypothesis p.110
See more: ayala-francis-cobordism-hypothesis p.23
Convention: C may be flagged, as the tangles of Ayala–Francis are, and is not itself asked to be a ribbon category: the free ribbon (∞,1)-category is its completion D, here asserted to exist and to be one; free is the universal property with whole spaces of functors, as for a ribbon category. -/
def IsFreeOn (C : RotatedPictureExtension) (a : C.objects _⦋0⦌) : Prop :=
  ∃ (D : RibbonCategory) (η : C.G ⟶ D.G), IsRibbonCompletion η ∧
    D.IsFreeOn ((η.app _).app (op ⦋0⦌) a)

/-- The maps `j` and `i` describe `C` by a diagram `T` on pictures and a triple simplicial space `O`
whose values on cells correspond along `t` and `o`: they are weak equivalences at every cell and at
every level and agree through the comparison of `C`, the two coherent transformations from the
correspondence to the values of `C` on cells lying in one component. -/
def IsDescription (C : RotatedPictureExtension) {T : PictureCellᵒᵖ ⥤ SSet.{0}}
    {O : NUpleSimplicialSpace.{0} 3} {A : BoxCellᵒᵖ ⥤ SSet.{0}}
    (t : A ⟶ BoxCell.toPicture.op ⋙ T) (o : A ⟶ BoxCell.toIndex.op ⋙ O)
    (j : T ⟶ C.G) (i : O ⟶ C.Y) : Prop :=
  (∀ J, IsWeakEquivalence (j.app J)) ∧ (∀ K, IsWeakEquivalence (i.app K)) ∧
    SSet.π₀.mk ((coherentNat.precomp (t ≫ Functor.whiskerLeft BoxCell.toPicture.op j)
        (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) C.comparison) =
      SSet.π₀.mk (coherentNat.ofNatTrans (o ≫ Functor.whiskerLeft BoxCell.toIndex.op i))

/-- The flagged (∞,1)-category of oriented framed tangles in space with its ribbon structure, given
up to equivalence, as `C`.  Every such `C` is free on the positively oriented framed point:
`HigherFusion.RotatedPictureExtension.TangleModel.isWeakEquivalence_evalFunctors_point`.  Any two
are equivalent, point to point:
`HigherFusion.RotatedPictureExtension.TangleModel.exists_equivalence`.

Its objects are configurations of framed points, its morphisms are tangles and composition is
stacking; pictures act by preimages of tangles.  The equivalence consists of weak equivalences at
every level to the diagram of `C` on pictures, from the tangles in the boxes of cells, and to the
underlying delooping of `C`, from the triple simplicial space of tangles.  They agree through the
comparison of `C`: a tangle and its part in the boxes of a cell go to the same value, up to a
homotopy that is coherent for all operators of cells and is not chosen.  The boxes take the place of
`ℝ² × [0, 1]`; normal trivialisations are positive.

See more: lurie-classification-tft-cobordism-hypothesis p.110
See more: lurie-classification-tft-cobordism-hypothesis p.105
Convention: the (∞,1)-category of framed tangles up to equivalence: C with equivalences from tangles in boxes (for ℝ² × [0,1]), where pictures act, and from their triple simplicial space, agreeing up to a coherent homotopy, not chosen; positive normal trivialisations orient; free and ribbon is the theorem. -/
structure TangleModel (C : RotatedPictureExtension) where
  /-- The map of the diagrams on pictures, with the geometric structure. -/
  toDiagram : Picture.forget.op ⋙ OrientedTang.onCells ⟶ C.G
  /-- The map of the triple simplicial spaces. -/
  toUnderlying : OrientedTang ⟶ C.Y
  /-- They are weak equivalences at every cell and level and agree on tangles and their cuts. -/
  isDescription : C.IsDescription Supplements.cutTangles.toCells
    Supplements.cutTangles.toLevels toDiagram toUnderlying

/-- The value of the positively oriented framed point under a map `j` from the tangles to a
diagram on pictures. -/
def diagramPoint {G : PictureCellᵒᵖ ⥤ SSet.{0}} (j : Picture.forget.op ⋙ OrientedTang.onCells ⟶ G) :
    (G.obj (op (PictureCell.mk pointCell))) _⦋0⦌ :=
  (j.app (op (PictureCell.mk pointCell))).app (op ⦋0⦌) OrientedTang.onCells.point

/-- The object of the positively oriented framed point in a description by tangles. Ribbon functors
out of `C` are their values at it:
`HigherFusion.RotatedPictureExtension.TangleModel.isWeakEquivalence_evalFunctors_point`. It does not
depend on the description, up to an equivalence of the categories:
`HigherFusion.RotatedPictureExtension.TangleModel.exists_equivalence`.

See more: lurie-classification-tft-cobordism-hypothesis p.110
Convention: the single generator is the positively oriented framed point. -/
def TangleModel.point {C : RotatedPictureExtension} (e : C.TangleModel) : C.objects _⦋0⦌ :=
  diagramPoint e.toDiagram

end HigherFusion.RotatedPictureExtension

end
