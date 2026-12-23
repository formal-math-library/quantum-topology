import Canon.CobordismLow.DimensionTwo.Proofs.Generation.BirthsAttached
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.PairAttached
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddleContract
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The upper left boxes of the pair configurations are Morse cells

Over the upper left box of a pair configuration the first time stays left of the inflection of the
standard cubic, so the cubic may be replaced there by a profile with negative second derivative
everywhere.  With positive frames and their slopes as labels the box of sign one is therefore a
saddle whose directions are the first coordinates of the frames, and its cell attaches the step of
saddles.

## Main definitions

* `CobordismLow.Sites.cellProfile`: the concave profile of the upper left box.
* `CobordismLow.Sites.PairData.saddleModel`: the saddle in the upper left box.

## Main results

* `CobordismLow.Sites.eqOn_cellProfile`: it is the cubic left of the inflection.
* `CobordismLow.Sites.PairData.pairMap_upperLeft`: the box is that saddle.
* `CobordismLow.Sites.PairData.exists_attached_upperLeft`: **its cell attaches the saddles.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed
open CobordismLow.Local (pairIndex unitIndex vertexMap)
open scoped ContDiff

noncomputable section

namespace CobordismLow.Sites

/-! ### The concave profile -/

/-- A cut equal to one left of the inflection and zero from before it on. -/
def cellCut (X : ℝ) : ℝ :=
  Real.smoothTransition (-128 * X - 1)

/-- The second derivative of the concave profile. -/
def cellBend (X : ℝ) : ℝ :=
  cellCut X * (3 * X) - (1 - cellCut X)

/-- The first derivative of the concave profile. -/
def cellSlope (X : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..X, cellBend t

/-- The concave profile of the upper left box. -/
def cellProfile (X : ℝ) : ℝ :=
  1 + ∫ t in (-1 : ℝ)..X, cellSlope t

/-- The second derivative is smooth. -/
theorem contDiff_cellBend : ContDiff ℝ ∞ cellBend := by
  unfold cellBend cellCut
  fun_prop

/-- The second derivative is negative. -/
theorem cellBend_neg (X : ℝ) : cellBend X < 0 := by
  rcases le_or_gt X (-1 / 128) with h | h
  · have h₀ : 0 ≤ cellCut X := Real.smoothTransition.nonneg _
    have h₁ : cellCut X ≤ 1 := Real.smoothTransition.le_one _
    simp only [cellBend]
    nlinarith
  · rw [cellBend, cellCut, Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num

/-- The derivative of the first derivative. -/
theorem hasDerivAt_cellSlope (X : ℝ) : HasDerivAt cellSlope (cellBend X) X :=
  contDiff_cellBend.continuous.integral_hasStrictDerivAt (-1) X |>.hasDerivAt

/-- The derivative of the profile. -/
theorem hasDerivAt_cellProfile (X : ℝ) : HasDerivAt cellProfile (cellSlope X) X :=
  ((continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_cellSlope x).continuousAt)
    |>.integral_hasStrictDerivAt (-1) X |>.hasDerivAt).const_add 1

/-- The derivative of the profile, as a function. -/
theorem deriv_cellProfile : deriv cellProfile = cellSlope :=
  funext fun X ↦ (hasDerivAt_cellProfile X).deriv

/-- The profile is smooth. -/
theorem contDiff_cellProfile : ContDiff ℝ ∞ cellProfile := by
  refine contDiff_infty_iff_deriv.2 ⟨fun X ↦ (hasDerivAt_cellProfile X).differentiableAt, ?_⟩
  rw [deriv_cellProfile]
  refine contDiff_infty_iff_deriv.2 ⟨fun X ↦ (hasDerivAt_cellSlope X).differentiableAt, ?_⟩
  rw [show deriv cellSlope = cellBend from funext fun X ↦ (hasDerivAt_cellSlope X).deriv]
  exact contDiff_cellBend

/-- The profile is strictly concave. -/
theorem isConcave_cellProfile : IsConcave cellProfile := fun X ↦ by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_cellProfile, (hasDerivAt_cellSlope X).deriv]
  exact cellBend_neg X

/-- **Left of the inflection the profile is the standard cubic.** -/
theorem eqOn_cellProfile : EqOn cellProfile (pairProfile 0) (Iic (-1 / 64)) := by
  have hI : ∀ {X : ℝ}, X ≤ -1 / 64 → uIcc (-1) X ⊆ Iic (-1 / 64 : ℝ) := fun h x hx ↦
    hx.2.trans (max_le (by norm_num) h)
  have hs : EqOn cellSlope (fun X ↦ 3 * X ^ 2 / 2 - 3 / 2) (Iic (-1 / 64)) := fun X hX ↦ by
    refine (intervalIntegral.integral_congr (g := fun t ↦ 3 * t) fun t ht ↦ ?_).trans ?_
    · show cellCut t * (3 * t) - (1 - cellCut t) = 3 * t
      rw [cellCut, Real.smoothTransition.one_of_one_le
        (by linarith [show t ≤ -1 / 64 from hI hX ht])]
      ring
    · rw [intervalIntegral.integral_const_mul, integral_id]
      ring
  intro X hX
  refine (congrArg (1 + ·) ((intervalIntegral.integral_congr (hs.mono (hI hX))).trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := pairProfile 0)
      (fun t _ ↦ (hasDerivAt_pairProfile 0 t).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) _ _)))).trans ?_
  norm_num [pairProfile]

/-! ### The saddle of the upper left box -/

/-- The intervals of the upper left box. -/
abbrev upperLeftGrid (P : Type) [TopologicalSpace P] : MovingGrid P fun r ↦ (unitIndex r).len :=
  (pairGrid P).reindex fun r ↦ (Local.upperLeftVertices r).toOrderHom

/-- Their ends. -/
theorem upperLeft_grid (P : Type) [TopologicalSpace P] (p : P) (j : Fin 2) :
    ((upperLeftGrid P).lo 0 j p = ![-4, -1 / 32] j ∧
      (upperLeftGrid P).hi 0 j p = ![-3, -1 / 64] j) ∧
    ((upperLeftGrid P).lo 1 j p = ![1 / 16, 2] j ∧
      (upperLeftGrid P).hi 1 j p = ![1 / 8, 3] j) := by
  fin_cases j <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- The concave profile makes the upper left box a box around a saddle. -/
theorem isSaddleGrid_upperLeft (P : Type) [TopologicalSpace P] :
    IsSaddleGrid (upperLeftGrid P) (fun q ↦ cellProfile q.1) (fun _ ↦ -1)
      fun _ ↦ OrderHom.id := by
  have hcentre : cellProfile (-1) = 1 := by simp [cellProfile]
  refine ⟨IsSmoothAlongFibres.of_contDiff contDiff_cellProfile,
    fun _ ↦ isConcave_cellProfile, fun _ ↦ ?_, fun p ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩, fun p j X hX ↦ ?_⟩
  · simp [deriv_cellProfile, cellSlope]
  · refine Fin.forall_fin_two.2 ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    all_goals
      change Fin 2 at j
      obtain ⟨⟨e₀, e₁⟩, e₂, e₃⟩ := upperLeft_grid P p j
      fin_cases j <;> (simp_all; try norm_num)
  · change Fin 2 at j
    obtain ⟨⟨e₀, e₁⟩, -⟩ := upperLeft_grid P p j
    rw [(upperLeft_grid P p 0).2.1]
    rw [e₀, e₁] at hX
    have hX' : X ≤ -1 / 64 := hX.2.trans (by fin_cases j <;> norm_num)
    rw [eqOn_cellProfile hX']
    fin_cases j <;> simp at hX ⊢
    · linarith [pairProfile_left le_rfl hX.2]
    · linarith [(pairProfile_cut_right hX.1 hX.2).2]

namespace PairData

variable {P : Type} [TopologicalSpace P] (A : PairData P 1) (hdet : ∀ p, 0 < frameDet (A.frame p))
  (hlabel : ∀ p, A.label p = (A.frame p 0 0, A.frame p 1 0))

/-- The saddle of the upper left box. -/
def saddleModel : SaddleModel P (k := fun i ↦ (unitIndex i).len) fun _ ↦ OrderHom.id where
  grid := upperLeftGrid P
  profile q := cellProfile q.1
  centre := ContinuousMap.const P (-1)
  frame := A.frame
  isSaddleGrid := isSaddleGrid_upperLeft P
  det_pos := hdet

variable [T2Space P] {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- The families of the upper left boxes at the index of the cell. -/
abbrev upperLeftFamily {ε : ℝ} (A : PairData P ε) {l : SimplexCategoryᵒᵖ} (s : S.obj l) :
    StructuredFamily (fieldStructure labelType) 1 (fun i ↦ (unitIndex i).len) l.unop :=
  (((Functor.whiskerRight upperLeftRegion (tensorRight S) ≫ A.pairMap Rd).app
    (Local.Index.mk 1 unitIndex)).app l (𝟙 (Local.Index.mk 1 unitIndex), s) :)

include hlabel in
/-- **The upper left box is the saddle.** -/
theorem pairMap_upperLeft {l : SimplexCategoryᵒᵖ} (s : S.obj l) :
    A.upperLeftFamily Rd s = (A.saddleModel hdet).labelled (0 : Fin 1) (Rd.read s) := by
  let z : Local.Index.mk 1 pairIndex ⟶ Local.Index.mk 1 unitIndex :=
    Local.faceHom Local.upperLeftVertices (Function.Embedding.refl (Fin 1)) ≫ 𝟙 _
  refine (A.isFoldModel_pair z
    (upperLeft_mem (l := l) (𝟙 (Local.Index.mk 1 unitIndex)))).labelled_congr_on
    A.labelAt.continuous.continuousOn (Rd.read s) ((A.saddleModel hdet).isFoldModel (0 : Fin 1))
    (A.saddleModel hdet).continuous_tag.continuousOn (Rd.read s)
        ((colour_faceHom_comp Local.upperLeftVertices _).trans
      (finSuccEquiv_succ (n := 1) (0 : Fin 1))) rfl
    (fun u X hX ↦ eqOn_cellProfile ?_) fun u y _ ↦ ⟨rfl, (hlabel (Rd.read s y)).symm⟩
  exact (hX.2.trans_eq (upperLeft_grid P (Rd.read s u) 1).1.2).le.trans_eq (by norm_num)

variable (R : DimensionOne.SimplexReading S Slices.Directions)
  (hread : ∀ {l : SimplexCategoryᵒᵖ} (s : S.obj l) (u : Canon.TopologicalSimplex l.unop.len) j,
    (R.read s u).1 j = A.frame (Rd.read s u) j 0)

include hlabel hdet hread in
/-- The box has a positive chart with the first coordinates of the frames as directions. -/
theorem exists_chart_upperLeft {l : SimplexCategoryᵒᵖ} (s : S.obj l) :
    ∃ (C : FoldChart (A.upperLeftFamily Rd s)) (hC : C.IsPositive),
      C.direction hC = R.read s := by
  rw [A.pairMap_upperLeft hdet hlabel Rd s]
  let S₀ := A.saddleModel hdet
  let C : FoldChart (S₀.labelled (0 : Fin 1) (Rd.read s) (a := l.unop)) :=
    (S₀.isSaddleGrid.isSaddlePatch (0 : Fin 1)).chart (S₀.isFoldModel (0 : Fin 1)).isPlaced
      (fun _ ↦ S₀.continuous_tag.continuousOn) (Rd.read s)
  have hframe : ∀ u, C.centreFrame u = A.frame (Rd.read s u) := fun u ↦
    (S₀.isSaddleGrid.isSaddlePatch (0 : Fin 1)).frameCoord_chart
      (S₀.isFoldModel (0 : Fin 1)).isPlaced (fun _ ↦ S₀.continuous_tag.continuousOn) (Rd.read s)
      (C.centre_mem u)
  have hC : C.IsPositive := fun u ↦ (hframe u).symm ▸ hdet _
  refine ⟨C, hC, ContinuousMap.ext fun u ↦ Subtype.ext (funext fun j ↦ ?_)⟩
  rw [hread s u j]
  simp only [FoldChart.direction, ContinuousMap.coe_mk, hframe u]
  fin_cases j <;> rfl

include hlabel hdet hread in
/-- **The cell of the upper left boxes attaches the saddles.** -/
theorem exists_attached_upperLeft (hR : Canon.IsWeakEquivalence (readingMap R)) :
    ∃ (Z : Local.Diagram 2)
      (w₀ : (Local.part (Local.boundary 1 unitIndex)).toDiagram ⋙ tensorRight S ⟶
        Generation.minimumSub.toDiagram)
      (a : Generation.minimumSub.toDiagram ⟶ Z)
      (c : Local.corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ Z)
      (e : Z ⟶ Generation.saddleSub.toDiagram),
      IsPushout w₀ (Functor.whiskerRight (Local.part (Local.boundary 1 unitIndex)).ι
        (tensorRight S)) a c ∧
      Local.IsLocal e ∧ a ≫ e = Local.Sub.homOfLE Generation.minimumSub_le ∧
      c ≫ e ≫ Generation.saddleSub.ι =
        Functor.whiskerRight upperLeftRegion (tensorRight S) ≫ A.pairMap Rd := by
  refine exists_attached_saddle_directions
    (Functor.whiskerRight upperLeftRegion (tensorRight S) ≫ A.pairMap Rd) (fun l s ↦ ?_) R hR
    (fun l s ↦ (A.exists_chart_upperLeft hdet hlabel Rd R hread s).choose)
    (fun l s ↦ (A.exists_chart_upperLeft hdet hlabel Rd R hread s).choose_spec.choose)
    (fun l s ↦ (A.exists_chart_upperLeft hdet hlabel Rd R hread s).choose_spec.choose_spec)
    (fun _ _ _ h ↦ isWeakEquivalence_saddleDirections h) _
  have hoff : ¬ (Local.part (Local.boundary 1 unitIndex)).Mem (d := Local.Index.mk 1 unitIndex)
      (l := l) (𝟙 (Local.Index.mk 1 unitIndex)) :=
    (notMem_boundary_iff _).2 ⟨fun β ↦ Fin.succ_ne_zero β, fun _ ↦ ⟨rfl, rfl⟩⟩
  have hmem : IsSaddleAt (0 : Fin 1) (fun _ ↦ OrderHom.id)
      (A.upperLeftFamily Rd s) := by
    rw [A.pairMap_upperLeft hdet hlabel Rd s]
    exact (A.saddleModel hdet).isSaddleAt_labelled (0 : Fin 1) (Rd.read s)
  obtain ⟨hW, p, hp, -⟩ := (mem_saddlePart_iff (d := Local.Index.mk 1 unitIndex)
    ⟨𝟙 _, hoff⟩ _).1 hmem
  exact ⟨hW, fun hold ↦ hp.2 (hold ⟨p.1, p.2⟩)⟩

end PairData

/-- **The births of indices zero and one start from a cell attaching the saddles.** -/
theorem exists_attached_rotatedFrames :
    ∃ (Z : Local.Diagram 2)
      (w₀ : (Local.part (Local.boundary 1 unitIndex)).toDiagram ⋙
        tensorRight Slices.directionSimplices ⟶ Generation.minimumSub.toDiagram)
      (a : Generation.minimumSub.toDiagram ⟶ Z)
      (c : Local.corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight Slices.directionSimplices ⟶ Z)
      (e : Z ⟶ Generation.saddleSub.toDiagram),
      IsPushout w₀ (Functor.whiskerRight (Local.part (Local.boundary 1 unitIndex)).ι
        (tensorRight _)) a c ∧
      Local.IsLocal e ∧ a ≫ e = Local.Sub.homOfLE Generation.minimumSub_le ∧
      c ≫ e ≫ Generation.saddleSub.ι = Functor.whiskerRight upperLeftRegion (tensorRight _) ≫
        rotatedFrames.pairMap (stdReading Slices.Directions) := by
  refine rotatedFrames.exists_attached_upperLeft (fun b ↦ ?_) (fun _ ↦ rfl) _ (stdReading _)
    (fun _ _ j ↦ ?_) (isWeakEquivalence_readingMap_stdReading _)
  · have hne : 0 < b.1 0 * b.1 0 + b.1 1 * b.1 1 := by
      refine lt_of_le_of_ne (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) fun h ↦ ?_
      obtain ⟨h₀, h₁⟩ := mul_self_add_mul_self_eq_zero.1 h.symm
      exact b.2 (funext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩))
    simpa [rotatedFrames, frameDet] using hne
  · fin_cases j <;> rfl

end CobordismLow.Sites
