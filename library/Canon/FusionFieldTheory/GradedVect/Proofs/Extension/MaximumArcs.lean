/-
The triangle on the short edges above the maximum of the second births as a cut circle.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapTriangle
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.BirthMembers
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedCurves
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedArc
import Canon.FusionFieldTheory.Proofs.Caps.CirclePaths

/-!
# The arcs above the maximum of the second births

In the configuration of the second births the triangle of the first three cuts, over the middle of
the last time, lies around the maximum.  It is joined without critical points to a round cap: the
cubic moves to the parabola and the intervals to those of the cut circle, while the frame is halved
in the first time and the points move to their second coordinate with the opposite sign.  The
curve at the end is the anticlockwise circle, so the curve of the triangle lies in the component of
the cut of the top of the boundary of the cap.

## Main definitions

* `FusionFieldTheory.Extension.maximumTop`: the curve of the triangle.

## Main results

* `FusionFieldTheory.Extension.π₀_mk_maximumTop`: **it is the cut circle up to a path.**
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Sites (pairProfile foldTimes foldPatches IsFoldModel)
open CobordismLow.Slices (forgetLast firstShare secondShare shares_mem continuous_shares
  circleVertex capColour circlePart circleTangent levelPoint middle sliceVector curveSlice
  directionSimplices)
open FusionFieldTheory.Codiagonal (lineIndex lineMap)
open FusionFieldTheory.TwoDim (circleTop topArcs π₀_mk_topArcs)
open scoped ContDiff unitInterval

noncomputable section

namespace FusionFieldTheory.Extension

/-- The profile moving from the cubic to the parabola with its top at height one over the middle
level. -/
def riseProfile (z : ℝ × I) : ℝ :=
  (1 - firstShare z.2) * (z.1 ^ 3 / 2 - 3 * z.1 / 2) +
    firstShare z.2 * (27 / 32 + secondShare z.2 / 4 - (z.1 + 1 - secondShare z.2) ^ 2)

/-- The derivative of the moving profile. -/
theorem deriv_riseProfile (u : I) (X : ℝ) : deriv (fun x ↦ riseProfile (x, u)) X =
    (1 - firstShare u) * (3 * X ^ 2 / 2 - 3 / 2) +
      firstShare u * (-(2 * (X + 1 - secondShare u))) := by
  refine HasDerivAt.deriv ((((((hasDerivAt_pow 3 X).div_const 2).sub
    (((hasDerivAt_id X).const_mul 3).div_const 2)).const_mul (1 - firstShare u)).add
      ((((((hasDerivAt_id X).add_const 1).sub_const (secondShare u)).pow 2).const_sub
        (27 / 32 + secondShare u / 4)).const_mul (firstShare u))).congr_deriv ?_)
  norm_num

/-- The intervals moving from those of the triangle to those of the cut circle. -/
def riseGrid : MovingGrid I (fun i ↦ (cellIndex 2 0 i).len) where
  lo r j := if r = 0
    then ⟨fun u ↦ (if (j : ℕ) = 0 then -4 + secondShare u else
      if (j : ℕ) = 1 then -5 / 8 + secondShare u / 8 else -1 / 32 + 65 / 32 * secondShare u), by
        have := continuous_shares.2
        split_ifs <;> fun_prop⟩
    else ⟨fun _ ↦ 1 / 16, continuous_const⟩
  hi r j := if r = 0
    then ⟨fun u ↦ (if (j : ℕ) = 0 then -3 + secondShare u else
      if (j : ℕ) = 1 then -3 / 8 + 7 / 8 * secondShare u
        else -1 / 64 + 193 / 64 * secondShare u), by
        have := continuous_shares.2
        split_ifs <;> fun_prop⟩
    else ⟨fun _ ↦ 1 / 8, continuous_const⟩
  lo_lt_hi r j u := by
    obtain ⟨-, ⟨h₀, h₁⟩, -⟩ := shares_mem u
    fin_cases r <;> fin_cases j <;> norm_num <;> linarith
  monotone_lo r u := Fin.monotone_iff_le_succ.2 fun j ↦ by
    obtain ⟨-, ⟨h₀, h₁⟩, -⟩ := shares_mem u
    fin_cases r <;> fin_cases j <;> norm_num <;> linarith
  monotone_hi r u := Fin.monotone_iff_le_succ.2 fun j ↦ by
    obtain ⟨-, ⟨h₀, h₁⟩, -⟩ := shares_mem u
    fin_cases r <;> fin_cases j <;> norm_num <;> linarith

/-- The times over the moving intervals. -/
theorem mem_span_rise {u : I} {t : Fin 2 → ℝ} : t ∈ riseGrid.span u ↔
    t 0 ∈ Ioo (-4 + secondShare u) (-1 / 64 + 193 / 64 * secondShare u) ∧
      t 1 ∈ Ioo (1 / 16 : ℝ) (1 / 8) := by
  simp only [MovingGrid.span, mem_ofPred_eq, Fin.forall_fin_two]
  exact Iff.rfl

/-- Inside the moving span the profile has no critical value. -/
theorem riseProfile_critical {u : I} {X : ℝ} (h : ![X, riseProfile (X, u)] ∈ riseGrid.span u)
    (hd : deriv (fun x ↦ riseProfile (x, u)) X = 0) : False := by
  obtain ⟨⟨-, hX⟩, -, hμ⟩ := mem_span_rise.1 h
  obtain ⟨⟨ha₀, ha₁⟩, ⟨hc₀, hc₁⟩, hs⟩ := shares_mem u
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    riseProfile] at hX hμ
  rw [deriv_riseProfile] at hd
  generalize firstShare u = a at *
  generalize secondShare u = c at *
  rcases hs with rfl | rfl
  · have e : (X + 1) * (3 / 2 * (1 - a) * (X - 1) - 2 * a) = 0 := by linear_combination hd
    rcases mul_eq_zero.1 e with h₁ | h₁
    · obtain rfl : X = -1 := by linarith
      nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left (by linarith : X - 1 ≤ -1) (sub_nonneg.2 ha₁)]
  · obtain rfl : X = c - 1 := by linarith
    nlinarith

/-- The crossings stay between the moving intervals. -/
theorem riseProfile_cut {u : I} {X : ℝ} {j : Fin 3} (h : ![X, riseProfile (X, u)] ∈
    riseGrid.span u) :
    X ∉ Icc (riseGrid.lo 0 j u) (riseGrid.hi 0 j u) := by
  rintro ⟨hl, hh⟩
  obtain ⟨-, hμ₀, hμ₁⟩ := mem_span_rise.1 h
  obtain ⟨⟨ha₀, ha₁⟩, ⟨hc₀, hc₁⟩, hs⟩ := shares_mem u
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, riseProfile] at hμ₀ hμ₁
  change (if (j : ℕ) = 0 then -4 + secondShare u else if (j : ℕ) = 1
    then -5 / 8 + secondShare u / 8 else -1 / 32 + 65 / 32 * secondShare u) ≤ X at hl
  change X ≤ (if (j : ℕ) = 0 then -3 + secondShare u else if (j : ℕ) = 1
    then -3 / 8 + 7 / 8 * secondShare u else -1 / 64 + 193 / 64 * secondShare u) at hh
  fin_cases j <;> simp at hl hh <;> generalize firstShare u = a at * <;>
    generalize secondShare u = c at * <;> rcases hs with rfl | rfl
  · have h₁ : X ^ 3 / 2 - 3 * X / 2 ≤ -9 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -3 - X) (sq_nonneg X)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 ha₁),
      mul_nonneg ha₀ (mul_nonneg (by linarith : (0 : ℝ) ≤ -3 - X)
        (by linarith : (0 : ℝ) ≤ -X + 1))]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c - 3 - X)
      (by linarith : (0 : ℝ) ≤ c + 1 - X)]
  · have h₁ := (Sites.pairProfile_cut_left (X := X) (by linarith) (by linarith)).1
    rw [pairProfile] at h₁
    nlinarith [mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.2 ha₁),
      mul_nonneg ha₀ (mul_nonneg (by linarith : (0 : ℝ) ≤ 5 / 8 - (X + 1))
        (by linarith : (0 : ℝ) ≤ 5 / 8 + (X + 1)))]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 5 / 8 - (X + 1 - c))
      (by linarith : (0 : ℝ) ≤ 5 / 8 + (X + 1 - c))]
  · have h₁ := (Sites.pairProfile_cut_right (X := X) (by linarith) (by linarith)).2
    rw [pairProfile] at h₁
    nlinarith [mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.2 ha₁),
      mul_nonneg ha₀ (mul_nonneg (by linarith : (0 : ℝ) ≤ X + 1 / 32)
        (by linarith : (0 : ℝ) ≤ X + 63 / 32))]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ X + 1 - c - (31 / 32 + 33 / 32 * c))
      (by linarith : (0 : ℝ) ≤ X + 1 - c + (31 / 32 + 33 / 32 * c))]

/-- The profile over the moving span is at most sixteen. -/
theorem riseProfile_le {u : I} {X : ℝ} (h : X ∈ Ioo (-4 + secondShare u)
    (-1 / 64 + 193 / 64 * secondShare u)) : riseProfile (X, u) ≤ 16 := by
  obtain ⟨hl, hh⟩ := h
  obtain ⟨⟨ha₀, ha₁⟩, ⟨hc₀, hc₁⟩, -⟩ := shares_mem u
  have h₁ : X ^ 3 / 2 - 3 * X / 2 ≤ 16 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 - X)
      (by nlinarith [sq_nonneg (X + 3 / 2)] : (0 : ℝ) ≤ X ^ 2 + 3 * X + 6)]
  have h₂ : 27 / 32 + secondShare u / 4 - (X + 1 - secondShare u) ^ 2 ≤ 16 := by
    nlinarith [sq_nonneg (X + 1 - secondShare u)]
  have := add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 ha₁))
    (mul_le_mul_of_nonneg_left h₂ ha₀)
  show _ + _ ≤ _
  linarith

/-- The frame halved in the first time along the way. -/
def riseFrame (q : (Fin 2 → ℝ) × I) : Fin 2 → Fin 2 → ℝ :=
  ![![1 - (q.2 : ℝ) / 2, 0], ![0, 1]]

/-- The halved frame is independent. -/
theorem linearIndependent_riseFrame (q : (Fin 2 → ℝ) × I) :
    LinearIndependent ℝ (riseFrame q) := by
  refine Sites.linearIndependent_of_frameDet ?_
  simp [Sites.frameDet, riseFrame]
  linarith [q.2.2.2]

/-- The halved frame is continuous. -/
theorem continuous_riseFrame : Continuous riseFrame :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    fin_cases i <;> fin_cases j <;> simp [riseFrame] <;> fun_prop

/-- The triangle moving to the round cap is a fold model. -/
theorem isFoldModel_rise :
    IsFoldModel riseGrid riseProfile (-1) riseFrame (some (0 : Fin 1)) where
  ne_zero := by norm_num
  smooth := IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : ℝ × ℝ × ℝ ↦ (1 - z.2.1) * (z.1 ^ 3 / 2 - 3 * z.1 / 2) +
      z.2.1 * (27 / 32 + z.2.2 / 4 - (z.1 + 1 - z.2.2) ^ 2)) (by fun_prop)
    (φ := fun u : I ↦ (firstShare u, secondShare u))
    (continuous_shares.1.prodMk continuous_shares.2) univ
  continuousOn_frame := continuous_riseFrame.continuousOn
  frame_indep q _ := linearIndependent_riseFrame q
  first _ _ _ _ h := riseProfile_cut h
  last _ _ _ _ h hd := (riseProfile_critical h hd).elim

/-- The patches of the model on the way. -/
abbrev riseModel : Patches I 2 1 :=
  foldPatches riseGrid riseProfile (-1) riseFrame (some (0 : Fin 1))

/-- The patches moving, over the shares and the stages, to their second coordinate with the
opposite sign. -/
abbrev risePatches : Patches (I × I) 2 1 :=
  riseModel.blend
    (fun _ q (_ : Fin 1) ↦ -q.1 1) (ContinuousMap.const I 1) fun _ q ↦ riseFrame (q.1, q.2.1)

/-- They are placed. -/
theorem isPlaced_risePatches :
    risePatches.IsPlaced (riseGrid.comap ⟨Prod.fst, continuous_fst⟩) := by
  have hA := isFoldModel_rise.isPlaced
  refine hA.blend (fun _ ↦ IsSmoothAlongFibres.of_contDiff
    (g := fun x : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦ -x 1) (by fun_prop))
    (fun {s i i' u u'} _ _ e ht ↦ ⟨(Sites.subsingleton_toList _).elim i i',
      funext (Fin.forall_fin_two.2
        ⟨by simpa [Patches.time, foldTimes] using congrFun ht 0,
          neg_injective (congrFun e 0)⟩)⟩)
    (fun {i q} _ ↦ ?_) (fun i ↦ ?_) (fun _ ↦ (continuous_riseFrame.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousOn)
    (fun _ ↦ linearIndependent_riseFrame _) fun _ h ↦ absurd h one_ne_zero
  · intro v w e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    rw [show riseModel.deriv i q = _ from
      (Sites.hasFDerivAt_foldParam isFoldModel_rise.smooth q).fderiv] at e₂
    have hy : HasFDerivAt (fun x : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦ -x 1)
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) q.1 :=
      hasFDerivAt_pi.2 fun _ ↦ (hasFDerivAt_apply (1 : Fin 2) q.1).neg
    have e₁' := congrFun ((congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] Fin 1 → ℝ ↦ L v)
      hy.fderiv.symm).trans (e₁.trans (congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] Fin 1 → ℝ ↦ L w)
        hy.fderiv))) 0
    exact funext (Fin.forall_fin_two.2
      ⟨by simpa using congrFun e₂ 0, neg_injective (by simpa using e₁')⟩)
  · refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := 4)).subset ?_
    rintro _ ⟨⟨v, s⟩, hq, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun _ ↦ ?_
    obtain ⟨h₀, h₁, -⟩ := mem_span_rise.1 hq
    simp only [foldTimes, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h₀ h₁
    have hle := riseProfile_le h₀
    rw [Real.norm_eq_abs, abs_neg, abs_le]
    constructor <;> nlinarith

/-- The labels of the moving patches. -/
theorem continuousOn_riseTag (i : Fin risePatches.num) :
    ContinuousOn (fun _ : (Fin 2 → ℝ) × I × I ↦ ((1, 1) : ℝ × ℝ)) (risePatches.dom i) :=
  continuousOn_const

variable {a : SimplexCategory}

/-- The moving family over a simplex of shares and stages. -/
def riseFamily (g : C(Canon.TopologicalSimplex a.len, I × I)) :
    StructuredFamily (fieldStructure Framed.labelType) 1 (fun i ↦ (cellIndex 2 0 i).len) a :=
  isPlaced_risePatches.labelled (tag := fun _ _ ↦ (1, 1)) continuousOn_riseTag g

/-- It has no critical points of the last time. -/
theorem isRegular_riseFamily (g : C(Canon.TopologicalSimplex a.len, I × I)) :
    CobordismLow.Slices.IsRegular (riseFamily g).family := by
  intro p hp w
  obtain ⟨i, v, hv, he⟩ := (isPlaced_risePatches.mem_total_family_iff g p).1 hp
  have hA := isFoldModel_rise.isPlaced
  have hder : ∀ x, (risePatches.deriv i (v, g p.2) x).2 1 =
      deriv (fun X ↦ riseProfile (X, (g p.2).1)) (v 0) * x 0 + 2 * (-1) * v 1 * x 1 := fun x ↦ by
    have ht := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ ↦ L x)
      (((isPlaced_risePatches.smooth i).hasFDerivAt hv).snd.unique
        ((hA.smooth i).hasFDerivAt (q := (v, (g p.2).1)) hv).snd)
    refine (congrFun ht 1).trans ?_
    rw [show fibreDeriv (riseModel.param i) (v, (g p.2).1) = _ from
      (Sites.hasFDerivAt_foldParam isFoldModel_rise.smooth (v, (g p.2).1)).fderiv]
    simp
  obtain ⟨x, hx⟩ : ∃ x, (risePatches.deriv i (v, g p.2) x).2 1 = w 1 := by
    rcases ne_or_eq (v 1) 0 with hY | hY
    · refine ⟨![0, w 1 / (2 * (-1) * v 1)], (hder _).trans ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
        zero_add]
      exact mul_div_cancel₀ _ (by simpa using hY)
    · have ht : foldTimes (-1) riseProfile (v, (g p.2).1) =
          ![v 0, riseProfile (v 0, (g p.2).1)] := by simp [foldTimes, hY]
      have hne : deriv (fun X ↦ riseProfile (X, (g p.2).1)) (v 0) ≠ 0 := fun h ↦
        riseProfile_critical (ht ▸ hv) h
      refine ⟨![w 1 / deriv (fun X ↦ riseProfile (X, (g p.2).1)) (v 0), 0], (hder _).trans ?_⟩
      simp [hY, mul_div_cancel₀ _ hne]
  refine ⟨inclLinear 2 _ (risePatches.deriv i (v, g p.2) x), ?_, fun r hr ↦ ?_⟩
  · show _ ∈ verticalTangent (isPlaced_risePatches.family g).total p
    rw [isPlaced_risePatches.total_family, isPlaced_risePatches.verticalTangent_piece g _ trivial
      hv he]
    exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ x)
  · obtain rfl : r = 1 := le_antisymm (Fin.le_last r) hr
    exact hx

/-- The moving families are members without critical points. -/
def riseVertex {L : SimplexCategoryᵒᵖ} (g : C(Canon.TopologicalSimplex L.unop.len, I × I)) :
    (Generation.noCriticalSub.toDiagram.obj (Local.Index.mk 1 (cellIndex 2 0))).obj L :=
  ⟨riseFamily (a := L.unop) g,
    (Slices.hasCriticalPointsIn_false_iff _).2 (isRegular_riseFamily g)⟩

/-- The start of the way is joined to its end. -/
theorem π₀_mk_riseVertex :
    SSet.π₀.mk (riseVertex (L := op ⦋0⦌) (ContinuousMap.const _ ((0 : I), (0 : I)))) =
      SSet.π₀.mk (riseVertex (L := op ⦋0⦌) (ContinuousMap.const _ ((1 : I), (1 : I)))) := by
  let g : C(Canon.TopologicalSimplex 1, I × I) :=
    Sites.BirthPath.share.prodMk Sites.BirthPath.share
  have hmap : ∀ i : Fin 2,
      (Generation.noCriticalSub.toDiagram.obj (Local.Index.mk 1 (cellIndex 2 0))).map
          (SimplexCategory.δ i).op (riseVertex (L := op ⦋1⦌) g) =
        riseVertex (L := op ⦋0⦌) (g.comp (Canon.TopologicalSimplex.map (SimplexCategory.δ i))) :=
    fun i ↦ Subtype.ext (isPlaced_risePatches.labelled_comp_map continuousOn_riseTag g
      (SimplexCategory.δ i)).symm
  have hg : ∀ i : Fin 2, g.comp (Canon.TopologicalSimplex.map (SimplexCategory.δ i)) =
      ContinuousMap.const _ ((if i = 0 then (1 : I) else 0), if i = 0 then (1 : I) else 0) :=
    fun i ↦ ContinuousMap.ext fun x ↦
      Prod.ext (Sites.BirthPath.share_map_δ i x) (Sites.BirthPath.share_map_δ i x)
  refine SSet.π₀.sound (SSet.Edge.mk (riseVertex (L := op ⦋1⦌) g) ?_ ?_)
  · exact (hmap 1).trans (congrArg (riseVertex (L := op ⦋0⦌)) (hg 1))
  · exact (hmap 0).trans (congrArg (riseVertex (L := op ⦋0⦌)) (hg 0))

/-- The face of the triangle of the first three cuts on the middle level. -/
abbrev topFirstFace : Local.Index.mk 1 Local.pairIndex ⟶ Local.Index.mk 1 (cellIndex 2 0) :=
  pairFace (SimplexCategory.mkOfLeComp (n := 3) 0 1 2 (by decide) (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)

/-- The triangle is in the configuration. -/
theorem topFirstFace_mem : Local.face topFirstFace ∈ Local.pairRegion :=
  pairFace_mem (by decide) (by decide)

/-- The triangle of the configuration starts the way. -/
theorem pairMap_topFirstFace :
    ((Sites.birthOneTwoPair.app (Local.Index.mk 1 (cellIndex 2 0))).app (op ⦋0⦌)
        (⟨topFirstFace, topFirstFace_mem⟩, positiveSigns)).1 =
      riseFamily (a := ⦋0⦌) (ContinuousMap.const _ ((0 : I), (0 : I))) := by
  have ecol : Sites.colour topFirstFace = some (0 : Fin 1) := rfl
  refine ((Sites.signFrames.isFoldModel_pair topFirstFace topFirstFace_mem).labelled_congr
    Sites.signFrames.labelAt.continuous.continuousOn _ isFoldModel_rise
      (continuousOn_const (c := ((1, 1) : ℝ × ℝ))) (ContinuousMap.const _ (0 : I)) ecol ?_
      (fun x _ ↦ ?_) fun u x _ ↦ ⟨?_, ?_⟩).trans ?_
  · refine funext fun r ↦ IntervalFamily.ext (funext fun j ↦ funext fun x ↦ ?_)
      (funext fun j ↦ funext fun x ↦ ?_) <;>
    fin_cases r <;> fin_cases j <;>
      norm_num [Sites.pairGrid, Sites.Exchange.boxGrid, riseGrid, secondShare,
        Local.vertexMap] <;> rfl
  · simp [riseProfile, firstShare, pairProfile]
  · show riseFrame (u, 0) = Sites.signFrames.frame (true, true)
    simp [riseFrame, Sites.signFrames, Sites.signValue]
  · show ((1, 1) : ℝ × ℝ) = Sites.signFrames.label (true, true)
    simp [Sites.signFrames, Sites.signValue]
  · refine (isPlaced_risePatches.labelled_congr_point continuousOn_riseTag _
      isFoldModel_rise.isPlaced (fun _ ↦ continuousOn_const) _ (Equiv.refl (Fin 1))
      (fun _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl) rfl (fun i u s _ ↦ ?_) (fun _ _ _ _ ↦ rfl)
      fun _ _ _ _ ↦ rfl).symm
    exact (Patches.point_blend_zero riseModel _ _ _ i u (0 : I)).symm

/-- The derivative of the patch at the end of the way. -/
theorem deriv_riseEnd (i : Fin risePatches.num) (u v : Fin 2 → ℝ) :
    inclLinear 2 risePatches.coords (risePatches.deriv i (u, ((1 : I), (1 : I))) v) =
      inclLinear 2 1 ((fun _ ↦ -v 1), ![v 0, -2 * u 0 * v 0 - 2 * u 1 * v 1]) := by
  have hlin : HasFDerivAt (fun x : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦ -x 1)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) u :=
    hasFDerivAt_pi.2 fun _ ↦ (hasFDerivAt_apply (1 : Fin 2) u).neg
  have he : (fun x ↦ risePatches.param i (x, ((1 : I), (1 : I)))) = fun x ↦
      (Patches.padCoords 1 risePatches.coords (fun _ ↦ -x 1),
        foldTimes (-1) riseProfile (x, (1 : I))) :=
    funext fun x ↦ by simp [Patches.blendPosition, Patches.time]
  have h := ((Patches.padCoords 1 risePatches.coords).hasFDerivAt.comp u hlin).prodMk
    (Sites.hasFDerivAt_foldTimes (ε := -1) isFoldModel_rise.smooth u (1 : I))
  have hd : risePatches.deriv i (u, ((1 : I), (1 : I))) = _ :=
    (congrArg (fun f ↦ fderiv ℝ f u) he).trans h.fderiv
  rw [hd]
  refine Eq.trans ?_ ((Patches.inclLinear_padCoords (K := risePatches.coords) ?_ _ _))
  · refine congrArg (inclLinear 2 _) (Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
    · rfl
    · simp
    · have e₁ : firstShare 1 = 1 := by norm_num [firstShare]
      have e₂ : secondShare 1 = 1 := by norm_num [secondShare]
      simp [deriv_riseProfile, e₁, e₂]
      ring
  · exact (le_max_right _ 1).trans (Nat.le_add_right _ _)

/-- The end of the way is cut by the middle level in the round circle. -/
theorem mem_riseEnd_iff (p : Point 1 0) (β : Fin 1) :
    levelPoint (middle (riseFamily (a := ⦋0⦌)
        (ContinuousMap.const _ ((1 : I), (1 : I)))).family.intervals) p ∈
      (riseFamily (a := ⦋0⦌) (ContinuousMap.const _ ((1 : I), (1 : I)))).family.part β ↔
    p ∈ circlePart 0 := by
  have e₁ : firstShare 1 = 1 := by norm_num [firstShare]
  have e₂ : secondShare 1 = 1 := by norm_num [secondShare]
  have hc : ∀ s, middle (riseFamily (a := ⦋0⦌)
      (ContinuousMap.const _ ((1 : I), (1 : I)))).family.intervals s = 3 / 32 := fun s ↦ by
    show ((1 : ℝ) / 16 + 1 / 8) / 2 = 3 / 32
    norm_num
  have hone : ∀ (i : Fin risePatches.num) (u : Fin 2 → ℝ),
      risePatches.point i (u, ((1 : I), (1 : I))) =
        inclLinear 2 1 ((fun _ ↦ -u 1), foldTimes (-1) riseProfile (u, (1 : I))) := fun i u ↦
    Patches.point_blend_one riseModel _ _ _ i u (1 : I)
  have htime : ∀ u : Fin 2 → ℝ,
      foldTimes (-1) riseProfile (u, (1 : I)) = ![u 0, 35 / 32 - u 0 ^ 2 - u 1 ^ 2] := fun u ↦ by
    simp [foldTimes, riseProfile, e₁, e₂]
    ring
  refine (Patches.mem_piece_iff risePatches
    (ContinuousMap.const (Canon.TopologicalSimplex 0) ((1 : I), (1 : I)))
    (fun i ↦ risePatches.label i = β) _).trans ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨i, u, -, -, he⟩
    have he' := (hone i u).symm.trans he
    rw [htime] at he'
    have h₀ := congrFun (congrArg Prod.fst he') 0
    have ht₀ := congrFun (congrArg Prod.snd he') 0
    have ht₁ := congrFun (congrArg Prod.snd he') 1
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have hj' := congrFun (congrArg Prod.fst he') j
      simpa [inclLinear, levelPoint, show j ≠ 0 by omega] using hj'.symm
    · simp [inclLinear, levelPoint, hc, Fin.snoc] at h₀ ht₀ ht₁
      rw [← h₀, ← ht₀]
      linarith
  · refine ⟨(0 : Fin 1), ![p.1.2 0, -p.1.1 0], Subsingleton.elim _ _, ?_, ?_⟩
    · show foldTimes (-1) riseProfile (![p.1.2 0, -p.1.1 0], (1 : I)) ∈ riseGrid.span 1
      obtain ⟨-, ht⟩ := CobordismLow.Slices.abs_le_one_of_mem_circlePart hp
      rw [abs_le] at ht
      refine mem_span_rise.2 ?_
      rw [htime, e₂]
      have := hp.2
      norm_num
      constructor <;> constructor <;> linarith
    · refine (hone _ _).trans ?_
      rw [htime]
      refine Prod.ext (funext fun j ↦ ?_) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      · rcases j with _ | j
        · simp [inclLinear, levelPoint]
        · simpa [inclLinear, levelPoint] using (hp.1 _ (Nat.le_add_left 1 j)).symm
      · simp [inclLinear, levelPoint, Fin.snoc]
      · have := hp.2
        simp [inclLinear, levelPoint, Fin.snoc, hc]
        linarith

/-- **The curve of the end is the circle**, without its colours. -/
theorem forgetColour_riseEnd :
    ((forgetColour Slices.Directions).app _).app (op ⦋0⦌) ((curveSlice _).app (op ⦋0⦌)
        (riseVertex (L := op ⦋0⦌) (ContinuousMap.const _ ((1 : I), (1 : I))))) =
      ((fieldBord (frameType 1 1)).map circleTop).app (op ⦋0⦌)
        (((forgetColour Slices.Directions).app _).app (op ⦋0⦌) (circleVertex capColour)) := by
  let z := riseVertex (L := op ⦋0⦌) (ContinuousMap.const _ ((1 : I), (1 : I)))
  have e₂ : secondShare 1 = 1 := by norm_num [secondShare]
  rw [CobordismLow.Opens.fieldBord_map_apply]
  have hθ : ∀ i j, (((circleTop.2.unop i).toOrderHom j : Fin 3) : ℕ) = (j : ℕ) := fun i j ↦ by
    fin_cases i
    fin_cases j <;> rfl
  refine StructuredFamily.eq_of_value_eq ((CobordismLow.Slices.family_curveSlice z).trans
    (BordismFamily.ext ?_ (funext fun β ↦ Set.ext fun p ↦ ?_))) fun p hp hp' ↦ ?_
  · refine funext fun r ↦ ?_
    obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine IntervalFamily.ext (funext fun j ↦ funext fun x ↦ ?_)
      (funext fun j ↦ funext fun x ↦ ?_)
    · show (if (j : ℕ) = 0 then -4 + secondShare 1 else if (j : ℕ) = 1
        then -5 / 8 + secondShare 1 / 8 else -1 / 32 + 65 / 32 * secondShare 1) =
          5 / 2 * ((((circleTop.2.unop 0).toOrderHom j : Fin 3) : ℕ) : ℝ) - 3
      refine Eq.trans ?_ (congrArg (fun n : ℕ ↦ 5 / 2 * (n : ℝ) - 3) (hθ 0 j)).symm
      rw [e₂]
      fin_cases j <;> norm_num
    · show (if (j : ℕ) = 0 then -3 + secondShare 1 else if (j : ℕ) = 1
        then -3 / 8 + 7 / 8 * secondShare 1 else -1 / 64 + 193 / 64 * secondShare 1) =
          5 / 2 * ((((circleTop.2.unop 0).toOrderHom j : Fin 3) : ℕ) : ℝ) - 2
      refine Eq.trans ?_ (congrArg (fun n : ℕ ↦ 5 / 2 * (n : ℝ) - 2) (hθ 0 j)).symm
      rw [e₂]
      fin_cases j <;> norm_num
  · refine (mem_riseEnd_iff p β).trans ⟨fun h ↦ ?_, ?_⟩
    · refine ⟨?_, (0 : Fin 1), ?_, ?_⟩
      · intro r
        obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain ⟨-, ht⟩ := CobordismLow.Slices.abs_le_one_of_mem_circlePart h
        rw [abs_le] at ht
        show 5 / 2 * ((((circleTop.2.unop 0).toOrderHom _ : Fin 3) : ℕ) : ℝ) - 3 < p.1.2 0 ∧
          p.1.2 0 < 5 / 2 * ((((circleTop.2.unop 0).toOrderHom _ : Fin 3) : ℕ) : ℝ) - 2
        rw [hθ, hθ]
        change 5 / 2 * ((0 : ℕ) : ℝ) - 3 < p.1.2 0 ∧ p.1.2 0 < 5 / 2 * ((2 : ℕ) : ℝ) - 2
        constructor <;> norm_num <;> linarith
      · obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rfl
      · show (p.1, Canon.TopologicalSimplex.map (𝟙 ⦋0⦌) p.2) ∈ circlePart 0
        simpa [Canon.TopologicalSimplex.map_id] using h
    · rintro ⟨-, γ, -, h⟩
      change (p.1, Canon.TopologicalSimplex.map (𝟙 ⦋0⦌) p.2) ∈ circlePart 0 at h
      simpa [Canon.TopologicalSimplex.map_id] using h
  refine funext fun n ↦ ?_
  obtain rfl : n = 0 := Subsingleton.elim _ _
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  have hc : p ∈ circlePart 0 :=
    (mem_riseEnd_iff p β).1 (show levelPoint (middle z.1.family.intervals) p ∈
      z.1.family.part β from ((congrArg (fun F ↦ p ∈ BordismFamily.part F β)
        (CobordismLow.Slices.family_curveSlice z)).mp hβ))
  obtain ⟨i, u, -, hu, he⟩ := (Patches.mem_piece_iff risePatches
    (ContinuousMap.const (Canon.TopologicalSimplex 0) ((1 : I), (1 : I)))
    (fun i ↦ risePatches.label i = β) _).1 ((mem_riseEnd_iff p β).2 hc)
  have hq : levelPoint (middle z.1.family.intervals) p ∈ z.1.family.total :=
    z.1.family.mem_total_of_mem_part ((mem_riseEnd_iff p β).2 hc)
  refine (CobordismLow.Slices.value_curveSlice z ⟨p, hp⟩ ⟨_, hq⟩ rfl).1.trans ?_
  rw [show value (D := Framed.labelType) z.1 ⟨_, hq⟩ = _ from
    isPlaced_risePatches.value_labelled continuousOn_riseTag _ ⟨_, hq⟩ hu he]
  show sliceVector (fun j ↦ inclLinear 2 risePatches.coords
    (risePatches.deriv i (u, ((1 : I), (1 : I))) (riseFrame (u, (1 : I)) j))) =
      circleTangent (p.1, Canon.TopologicalSimplex.map (𝟙 ⦋0⦌) p.2)
  refine (congrArg sliceVector (funext fun j ↦
    deriv_riseEnd i u (riseFrame (u, (1 : I)) j))).trans ?_
  have he' := (Patches.point_blend_one riseModel _ _ _ i u (1 : I)).symm.trans he
  have h₀ := congrFun (congrArg Prod.fst he') 0
  have ht₀ := congrFun (congrArg Prod.snd he') 0
  simp [inclLinear, levelPoint, Patches.time, foldTimes, Fin.snoc] at h₀ ht₀
  refine Prod.ext (funext fun j ↦ ?_) (funext fun _ ↦ ?_)
  · rcases j with _ | j
    · simp [sliceVector, inclLinear, circleTangent, riseFrame, ← h₀, ← ht₀]
      ring
    · simp [sliceVector, inclLinear, circleTangent, riseFrame]
  · simp [sliceVector, inclLinear, circleTangent, riseFrame, ← h₀, ← ht₀]
    ring

/-- **The curve of the triangle of the first three cuts of the second births**, on the middle
level. -/
def maximumTop : ((fieldBord (frameType 1 1)).obj (lineIndex 1 ⦋2⦌)) _⦋0⦌ :=
  (rowCurves 1 2).app (op ⦋0⦌)
    (cellValue secondBirth (SimplexCategory.mkOfLeComp (n := 3) 0 1 2 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) topFirstFace_mem)

/-- **It is the cut circle up to a path.** -/
theorem π₀_mk_maximumTop (s : directionSimplices _⦋0⦌) :
    SSet.π₀.mk maximumTop =
      SSet.π₀.mk (((fieldBord (frameType 1 1)).map (inv (lineCell 1 2 0))).app (op ⦋0⦌)
        (topArcs s)) := by
  let d : Local.Index 2 := Local.Index.mk 1 (cellIndex 2 0)
  let f := (forgetColour Slices.Directions).app (forgetLast.obj d) ≫
    (fieldBord (frameType 1 1)).map (inv (lineCell 1 2 0))
  have hpost : ∀ g : C(Canon.TopologicalSimplex 0, I × I),
      (rowCurves 1 2).app (op ⦋0⦌) (((Framed.forgetLabels ≫
        frameAt (QuotientGroup.mk 1 : Signs 2)).app d).app (op ⦋0⦌) (riseFamily (a := ⦋0⦌) g)) =
      (curveSlice d ≫ f).app (op ⦋0⦌) (riseVertex (L := op ⦋0⦌) g) :=
    fun g ↦ rowCurves_oriented (riseVertex (L := op ⦋0⦌) g)
  have hstart : maximumTop = (curveSlice d ≫ f).app (op ⦋0⦌)
      (riseVertex (L := op ⦋0⦌) (ContinuousMap.const _ ((0 : I), (0 : I)))) := by
    refine Eq.trans ?_ (hpost _)
    rw [maximumTop, secondBirth, cellValue_ofHom]
    refine congrArg (fun t ↦ (rowCurves 1 2).app (op ⦋0⦌) (((Framed.forgetLabels ≫
      frameAt (QuotientGroup.mk 1 : Signs 2)).app d).app (op ⦋0⦌) t)) ?_
    exact pairMap_topFirstFace
  have h := congrArg (SSet.mapπ₀ (curveSlice d ≫ f)) π₀_mk_riseVertex
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← hstart] at h
  refine h.trans (Eq.trans ?_ (congrArg (SSet.mapπ₀ ((fieldBord (frameType 1 1)).map
    (inv (lineCell 1 2 0)))) (π₀_mk_topArcs s)).symm)
  rw [SSet.mapπ₀_mk]
  exact congrArg (fun t ↦ SSet.π₀.mk (((fieldBord (frameType 1 1)).map
    (inv (lineCell 1 2 0))).app (op ⦋0⦌) t)) forgetColour_riseEnd

end FusionFieldTheory.Extension
