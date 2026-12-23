import Canon.HigherCat.Adjoints
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.KMonoidal
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.HigherFusion.Ribbon.Picture

/-!
# Extensions of rigid braided categories to rotated pictures

Lurie defines a ribbon (∞,1)-category as a fixed point for the action of `SO(3)` on rigid braided
monoidal (∞,1)-categories, the action being given by the tangle hypothesis.  The geometric form
of this is used here.  A rigid braided monoidal (∞,1)-category is a triple Segal space, delooped
twice, and as such it gives values on cells that are functorial in their operators.  These extend
to framed pictures, the graphical calculus.  The rotation group acts on the framings, and a fixed
point is an extension of the values from the framed pictures to their semidirect product with the
rotation group, the category of all pictures.

## Main definitions

* `HigherFusion.BoxCell`: the cells with their operators, and their functors to framed pictures
  and to multi-indices.
* `HigherFusion.RotatedPictureExtension`: extensions to all pictures of the values on cells of
  delooped rigid braided categories that need not be complete; the ribbon (∞,1)-categories are in
  `Canon.HigherFusion.Ribbon.FixedPoint`.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

/-- A cell as an object of the category of cells and operators. -/
def BoxCell : Type :=
  Cell

/-- The cell of an object of the category `BoxCell`. -/
abbrev BoxCell.cell (J : BoxCell) : Cell := J

/-- The operators from a cell `J` to a cell `K`: an operator on parameters and, in each direction,
a monotone map of the indices of intervals, so that every interval of `J` lies in the interval of
`K` of its image.  The map need not be injective: several intervals in one give a degeneracy. -/
def CellOperator (J K : Cell) : Type :=
  {e : (Fin (J.dim + 1) →o Fin (K.dim + 1)) × (∀ i, Fin (J.len i + 1) →o Fin (K.len i + 1)) //
    ∀ i j s, (K.I i).a (e.2 i j) (ExtSimplex.map e.1 s) ≤ (J.I i).a j s ∧
      (J.I i).b j s ≤ (K.I i).b (e.2 i j) (ExtSimplex.map e.1 s)}

/-- The category of cells and operators. -/
instance BoxCell.category : SmallCategory BoxCell where
  Hom J K := CellOperator J.cell K.cell
  id J := ⟨(OrderHom.id, fun _ => OrderHom.id), fun i j s => by
    change (J.cell.I i).a j (ExtSimplex.map id s) ≤ _ ∧ _ ≤ (J.cell.I i).b j (ExtSimplex.map id s)
    rw [ExtSimplex.map_id]
    exact ⟨le_rfl, le_rfl⟩⟩
  comp {J K N} e e' := ⟨(e'.1.1.comp e.1.1, fun i => (e'.1.2 i).comp (e.1.2 i)), fun i j s => by
    change (N.cell.I i).a (e'.1.2 i (e.1.2 i j)) (ExtSimplex.map (e'.1.1 ∘ e.1.1) s) ≤ _ ∧
      _ ≤ (N.cell.I i).b (e'.1.2 i (e.1.2 i j)) (ExtSimplex.map (e'.1.1 ∘ e.1.1) s)
    rw [ExtSimplex.map_comp]
    exact ⟨(e'.2 i _ _).1.trans (e.2 i j s).1, (e.2 i j s).2.trans (e'.2 i _ _).2⟩⟩

namespace CellOperator

variable {J K : Cell} (e : CellOperator J K)

/-- An operator carries the box of the source into that of the target. -/
theorem map_box (x : SpacePoint J.dim) (hx : x ∈ boxFamily J.I) :
    ((x.1, ExtSimplex.map e.1.1 x.2) : SpacePoint K.dim) ∈ boxFamily K.I := fun i =>
  ⟨(((K.I i).a_mono _ _ (Fin.zero_le _) _).trans (e.2 i 0 x.2).1).trans_lt (hx i).1,
    (hx i).2.trans_le ((e.2 i _ x.2).2.trans ((K.I i).b_mono _ _ (Fin.le_last _) _))⟩

/-- An operator carries intervals to intervals. -/
theorem map_inSlab (i : Fin 3) (x : SpacePoint J.dim) (hx : J.InSlab i x) :
    K.InSlab i (x.1, ExtSimplex.map e.1.1 x.2) := by
  obtain ⟨j, hj⟩ := hx
  exact ⟨e.1.2 i j, (e.2 i j x.2).1.trans hj.1, hj.2.trans (e.2 i j x.2).2⟩

/-- The tube of an operator: the inclusion. -/
abbrev tube : TubeMap J K :=
  TubeMap.inclusion J K e.1.1 e.map_box e.map_inSlab

/-- The constant frame `1` frames the tube of an operator for the rotation `1`. -/
theorem isFraming_tube : IsFraming e.tube 1 (e.tube.U.indicator 1) := by
  dsimp only [IsFraming]
  refine ⟨fun x hx t => ?_, ?_, fun x hx => ?_, fun x hx t _ => ?_, fun x hx => ?_⟩
  · rw [Set.indicator_of_notMem hx]
    rfl
  · exact (continuousOn_const (c := (1 : Matrix (Fin 3) (Fin 3) ℝ))).congr fun p hp =>
      congrFun (Set.indicator_of_mem hp.1 _) p.2
  · rw [Set.indicator_of_mem hx]
    exact (TubeMap.spaceJacobian_indicator_fst e.tube.isOpen hx).symm
  · rw [Set.indicator_of_mem hx]
    simp
  · rw [Set.indicator_of_mem hx]
    rfl

/-- The framed picture of an operator: the inclusion with the constant frame. -/
def picture : Picture J K :=
  ⟨(e.tube, 1, e.tube.U.indicator 1), e.isFraming_tube⟩

/-- The tube of a composite operator is the composite tube. -/
theorem tube_comp {J K N : BoxCell} (e : J ⟶ K) (e' : K ⟶ N) :
    CellOperator.tube (J := J.cell) (K := N.cell) (e ≫ e') =
      (CellOperator.tube (J := J.cell) (K := K.cell) e).comp
        (CellOperator.tube (J := K.cell) (K := N.cell) e') := by
  have hU : (CellOperator.tube (J := J.cell) (K := N.cell) (e ≫ e')).U =
      TubeMap.compSet (CellOperator.tube e) (CellOperator.tube e') := by
    ext x
    simp only [TubeMap.compSet, TubeMap.toTarget, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hbox, hmem⟩
      change ((x.1, ExtSimplex.map (e'.1.1.comp e.1.1) x.2) : SpacePoint N.cell.dim) ∈ _ at hmem
      rw [OrderHom.comp_coe, ExtSimplex.map_comp] at hmem
      have hK : x ∈ (CellOperator.tube e).U :=
        ⟨hbox, CellOperator.map_box e x hbox,
          fun h => hmem.2.1 (CellOperator.map_inSlab e' 0 _ h),
          fun h => hmem.2.2 (CellOperator.map_inSlab e' 1 _ h)⟩
      refine ⟨hK, ?_⟩
      rw [show (CellOperator.tube e).ψ x = x.1 from Set.indicator_of_mem hK _]
      exact ⟨CellOperator.map_box e x hbox, hmem⟩
    · rintro ⟨hK, h⟩
      rw [show (CellOperator.tube e).ψ x = x.1 from Set.indicator_of_mem hK _] at h
      refine ⟨hK.1, ?_⟩
      change ((x.1, ExtSimplex.map (e'.1.1.comp e.1.1) x.2) : SpacePoint N.cell.dim) ∈ _
      rw [OrderHom.comp_coe, ExtSimplex.map_comp]
      exact h.2
  refine TubeMap.ext rfl hU (funext fun x => ?_)
  by_cases hx : x ∈ (CellOperator.tube (J := J.cell) (K := N.cell) (e ≫ e')).U
  · have hx' := (Set.ext_iff.1 hU x).1 hx
    refine (Set.indicator_of_mem hx _).trans ?_
    refine (((TubeMap.compMap_of_mem _ _ hx').trans (Set.indicator_of_mem hx'.2 _)).trans ?_).symm
    exact Set.indicator_of_mem hx'.1 _
  · exact (Set.indicator_of_notMem hx _).trans
      (TubeMap.eq_zero _ x fun h => hx ((Set.ext_iff.1 hU x).2 h)).symm

/-- The picture of an identity operator is the identity picture. -/
theorem picture_id (J : BoxCell) :
    CellOperator.picture (J := J.cell) (K := J.cell) (𝟙 J) = Picture.id J.cell := by
  have hU : (CellOperator.tube (𝟙 J : J ⟶ J)).U = J.cell.tubeSpace := TubeMap.id_U J.cell
  refine Picture.ext rfl rfl ?_
  change (CellOperator.tube (𝟙 J : J ⟶ J)).U.indicator _ = J.cell.tubeSpace.indicator _
  rw [hU]

/-- The picture of a composite operator is the composite picture. -/
theorem picture_comp {J K N : BoxCell} (e : J ⟶ K) (e' : K ⟶ N) :
    CellOperator.picture (J := J.cell) (K := N.cell) (e ≫ e') =
      (CellOperator.picture (J := J.cell) (K := K.cell) e).comp
        (CellOperator.picture (J := K.cell) (K := N.cell) e') := by
  refine Picture.ext (CellOperator.tube_comp e e') ?_ ?_
  · exact ContinuousMap.ext fun _ => (one_mul 1).symm
  · refine funext fun x => funext fun t => ?_
    change (CellOperator.tube (J := J.cell) (K := N.cell) (e ≫ e')).U.indicator
        (1 : SpacePoint J.cell.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) x t =
      Picture.compFrame (CellOperator.picture e) (CellOperator.picture e') x t
    rw [CellOperator.tube_comp e e']
    by_cases hx : x ∈ TubeMap.compSet (CellOperator.tube e) (CellOperator.tube e')
    · rw [Picture.compFrame_of_mem _ _ hx]
      exact (congrFun (Set.indicator_of_mem hx _) t).trans ((mul_one _).symm.trans
        (congrArg₂ (· * ·) (congrFun (Set.indicator_of_mem hx.2
            (1 : SpacePoint K.cell.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)) t).symm
          (congrFun (Set.indicator_of_mem hx.1
            (1 : SpacePoint J.cell.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)) t).symm))
    · exact (congrFun (Set.indicator_of_notMem hx _) t).trans
        (congrFun (Set.indicator_of_notMem hx _) t).symm

end CellOperator

/-- The inclusions of cells as framed pictures. -/
def BoxCell.toFramed : BoxCell ⥤ FramedPictureCell where
  obj J := FramedPictureCell.mk J.cell
  map e := ⟨CellOperator.picture e, rfl⟩
  map_id J := Subtype.ext (CellOperator.picture_id J)
  map_comp e e' := Subtype.ext (CellOperator.picture_comp e e')

/-- The multi-indices of the numbers of intervals. -/
def BoxCell.toIndex : BoxCell ⥤ (Fin 3 → SimplexCategory) where
  obj J i := ⦋J.cell.len i⦌
  map e i := SimplexCategory.Hom.mk (e.1.2 i)

/-- The operators as pictures, through the framed pictures: an operator of cells goes to the
inclusion of the boxes, with rotation `1` and constant frame.  A picture comes from an operator, and
then from exactly one, just when it keeps every point and every frame and the intervals of its
source lie in those of its target: `HigherFusion.BoxCell.existsUnique_toPicture_map_eq_iff`.  The
functor stands for the composite of the cells of a higher category into vari-framed manifolds and of
these into solidly framed ones, along which a functor on solidly framed manifolds restricts to a
category.

See more: ayala-francis-cobordism-hypothesis p.17
Convention: the composite of Θ into vari-framed and on into solidly framed manifolds, with Θ replaced by the multisimplicial indexing by boxes of ℝ³ with intervals over simplices, as for n-fold Segal spaces; an operator goes to the inclusion of the boxes with the constant frame and rotation 1. -/
abbrev BoxCell.toPicture : BoxCell ⥤ PictureCell :=
  BoxCell.toFramed ⋙ FramedPictureCell.incl

/-- An extension to pictures with rotated frames of a delooped rigid braided monoidal
(∞,1)-category that need not be complete.  It consists of

* a triple Segal space `Y`, connected in the first two directions, that is Dwyer–Kan equivalent
  to a 2-monoidal complete Segal space with adjoints, so a double delooping presenting a rigid
  braided monoidal (∞,1)-category;
* a diagram `G` of Kan complexes on cells and all pictures, whatever their rotations;
* a homotopy coherent natural weak equivalence from the restriction of `G` along the operators of
  cells to the values of `Y`: it is these values that `G` extends.

The flagged category of tangles carries such an extension by preimages of tangles.  A ribbon
(∞,1)-category, `HigherFusion.RibbonCategory`, is one whose `Y` is complete and whose restriction
to framed pictures is right Kan extended from cells.  Every extension has a completion to one, left
adjoint to the inclusion of the ribbon categories:
`HigherFusion.RotatedPictureExtension.exists_isRibbonCompletion` and
`HigherFusion.RotatedPictureExtension.exists_isRibbonCompletion_iff`.

See more: ayala-francis-cobordism-hypothesis p.17
See more: ayala-francis-cobordism-hypothesis p.16
See more: lurie-classification-tft-cobordism-hypothesis p.36
Convention: carrier in the form in which tangles arise: a functor on solidly framed boxes, frames turned by SO(3), restricting on cells to a Segal space with adjoints; completeness and Kan extension from cells are not asked, so it is called ribbon only with those, as RibbonCategory; n = 3, k = 2; small. -/
structure RotatedPictureExtension where
  /-- The underlying rigid braided monoidal category, presented by its double delooping. -/
  Y : NUpleSimplicialSpace.{0} 3
  /-- It presents a rigid braided monoidal category: it is a triple Segal space, connected in the
  two delooping directions, and its completion is 2-monoidal with adjoints. -/
  isPresentation : IsNFoldSegal Y ∧ IsJConnected 1 Y ∧ ∃ (T : NUpleSimplicialSpace.{0} 3)
    (c : Y ⟶ T), IsDwyerKanEquivalence c ∧ IsKMonoidal 2 0 T ∧ HasAdjoints T
  /-- The operations along pictures. -/
  G : PictureCellᵒᵖ ⥤ SSet.{0}
  /-- The values on cells are Kan complexes. -/
  kanComplex : ∀ J, SSet.KanComplex (G.obj J)
  /-- The comparison on the operators of cells. -/
  comparison :
    (coherentNat (BoxCell.toPicture.op ⋙ G) (BoxCell.toIndex.op ⋙ Y)) _⦋0⦌
  /-- The comparison is a weak equivalence at every cell. -/
  isWeakEquivalence_comparison :
    ∀ J, IsWeakEquivalence (coherentNat.component comparison J)

end HigherFusion
