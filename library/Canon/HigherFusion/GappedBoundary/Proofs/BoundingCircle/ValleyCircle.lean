import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.TentUnit
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.ValleyTurn
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarCell

/-!
# The valley is the bounding circle

The planar map of the arm opening to the right sends a planar grid of the type of the valley,
whose function is the height of the round circle, to the pullback of the arm at the beginning of
its deformation; the end of the deformation is the bounding circle.

## Main results

* `HigherFusion.Arm.exists_valley_grid`: the planar cell at the valley is the bounding circle.
-/

open CategoryTheory Bundle Simplicial Opposite Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace HigherFusion.Arm

open HigherBord CobordismProgram CobordismProgram.Fold Canon Canon.Bordism BdryChart

section reindex

variable {a b : SimplexCategory} (u : C(TopologicalSimplex b.len, unitInterval))

/-- Restriction of the parameters restricts the deformation. -/
theorem valleyFamily_reindex (f : a ⟶ b) :
    (valleyFamily u).reindex some (fun _ ↦ OrderHom.id) f =
      valleyFamily (u.comp (TopologicalSimplex.map f)) := by
  have hI : ((valleyFamily u).reindex some (fun _ ↦ OrderHom.id) f).family.intervals =
      valleyBands a := rfl
  have hmem : ∀ p : Point 3 a.len,
      p ∈ ((valleyFamily u).reindex some (fun _ ↦ OrderHom.id) f).family.total ↔
        p ∈ (valleyFamily (u.comp (TopologicalSimplex.map f))).family.total := fun p ↦ by
    constructor
    · intro hp
      have h := ((valleyFamily u).family.isOpenPullback_reindex some (fun _ ↦ OrderHom.id) f p hp).1
      exact (mem_valleyFamily_iff _ p).2 ((mem_valleyFamily_iff u _).1 h)
    · intro hp
      have h := (mem_valleyFamily_iff _ p).1 hp
      obtain ⟨β, hβ⟩ := mem_iUnion.1 ((mem_valleyFamily_iff u
        (p.1, TopologicalSimplex.map f p.2)).2 h)
      exact mem_iUnion.2 ⟨β, (mem_box_bandGrid_iff (q := timeParam p)).2 h.1, β, rfl, hβ⟩
  refine framedFamily_ext ?_ fun p hp hp' ↦ funext fun i ↦ ?_
  · refine bordismFamily_toOfDim_injective (BordismFamilyOfDim.ext ?_ (funext fun β ↦ ?_))
    · exact hI
    · obtain rfl : β = 0 := Subsingleton.elim _ _
      ext q
      simpa [BordismFamily.total, iUnion_const] using hmem q
  · have hb := ((valleyFamily u).family.isOpenPullback_reindex some (fun _ ↦ OrderHom.id) f p hp).1
    refine Eq.trans (vec_valleyFamily u ⟨_, hb⟩ i)
      (Eq.trans ?_ (vec_valleyFamily _ ⟨p, hp'⟩ i).symm)
    have hu : ∀ v, (valleyTurn (u.comp (TopologicalSimplex.map f))).unturn (timeParam p) v =
        (valleyTurn u).unturn (p.1.2, TopologicalSimplex.map f p.2) v := fun _ ↦ rfl
    rw [vec_arcConst, vec_arcConst, hu]
    refine congrArg₂ (fun (c : ℝ) (v : Ambient 3) ↦ c • v) rfl (congrArg _ ?_)
    exact congrArg (fun z ↦ (arcFamily.str : Framing _).vec z i)
      (Subtype.ext (Prod.ext rfl (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)))

end reindex

/-- The deformation of the arm over the interval. -/
def valleyPath : StructuredFamily (framingStructure 3) 1 (fun i ↦ (arrowLevel i).len) ⦋1⦌ :=
  valleyFamily ⟨fun s ↦ ⟨s.1 1, s.2.1 1, stdSimplex.le_one s 1⟩,
    ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _⟩

/-- The two ends of the deformation are in one component. -/
theorem π₀_mk_valleyFamily :
    SSet.π₀.mk (X := ((Canon.PBordFr 3).level 1).obj (op arrowLevel))
        (valleyFamily (a := ⦋0⦌) (ContinuousMap.const _ 0)) =
      SSet.π₀.mk (X := ((Canon.PBordFr 3).level 1).obj (op arrowLevel))
        (valleyFamily (a := ⦋0⦌) (ContinuousMap.const _ 1)) := by
  refine SSet.π₀.sound (X := ((Canon.PBordFr 3).level 1).obj (op arrowLevel))
    (SSet.Edge.mk valleyPath ?_ ?_)
  · refine (valleyFamily_reindex _ (SimplexCategory.δ (1 : Fin 2))).trans
      (congrArg valleyFamily (ContinuousMap.ext fun s ↦ Subtype.ext ?_))
    exact map_δ_apply_one 1 s
  · refine (valleyFamily_reindex _ (SimplexCategory.δ (0 : Fin 2))).trans
      (congrArg valleyFamily (ContinuousMap.ext fun s ↦ Subtype.ext ?_))
    exact map_δ_apply_one 0 s

/-- The centres of the grid of the valley. -/
def valleyCentres : ∀ i : Fin (1 + 2 + 0), Fin ((lineIndex 1 1 i).len + 1) → ℝ := fun i p ↦
  if (i : ℕ) = 0 then (if (p : ℕ) = 0 then 1 / 8 else 7 / 8) else 1 / 2

/-- The function of the walk of the valley is that of the unit, a level lower. -/
theorem walkFn_valley (t : ℝ) :
    walkFn zigzag 2 t = walkFn (Bordism.seq [2, 1, 2]) 2 t - 1 := by
  rw [walkFn_unit]
  simp [walkFn, heightFn, Finset.sum_range_succ, walkHeight, zigzag, Bordism.seq]
  ring

/-- The parabola from the walk to the round circle. -/
theorem isSketch_valley {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsSketch (fun t ↦ (1 + 63 * τ) * (t - (1 - τ / 2)) ^ 2 - 1 / 2) fun i p ↦
      (1 - τ) * walkCentres (lineIndex 1 1) (Bordism.seq [0, 2]) i p + τ * valleyCentres i p := by
  obtain ⟨h0, h1⟩ := hτ
  refine ⟨fun i ↦ ?_, fun t _ j hj ↦ ?_, fun i ↦ Or.inl fun t ht j ↦ ?_⟩
  · refine ((monotone_walkCentres (lineIndex 1 1)
      (by decide : IsWalk 1 0 zigzag (Bordism.seq [0, 2])) i).const_mul (by linarith)).add
      (Monotone.const_mul ?_ h0)
    intro p q hpq
    have hpq' : (p : ℕ) ≤ (q : ℕ) := hpq
    unfold valleyCentres
    split_ifs <;> first | (exfalso; omega) | norm_num
  · have hd : HasDerivAt (fun t : ℝ ↦ (1 + 63 * τ) * (t - (1 - τ / 2)) ^ 2 - 1 / 2)
        ((1 + 63 * τ) * (2 * (t - (1 - τ / 2)))) t :=
      ((((((hasDerivAt_id' t).sub_const _).pow 2)).const_mul _).sub_const _).congr_deriv (by simp)
    rw [hd.deriv]
    intro he
    have ht : t - (1 - τ / 2) = 0 := by
      rcases mul_eq_zero.1 he with h | h <;> linarith
    rw [ht] at hj
    fin_cases j
    simp [walkCentres, valleyCentres, planarSnd] at hj
    rw [abs_lt] at hj
    linarith [hj.1, hj.2]
  · have hD : (3 : ℝ) / 4 + τ / 2 ≤ (1 + 63 * τ) * (7 / 8 - 5 * τ / 8) ^ 2 := by
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]
    have hsq : (7 / 8 - 5 * τ / 8) ^ 2 ≤ (t - (1 - τ / 2)) ^ 2 := by
      fin_cases i <;> simp [walkCentres, valleyCentres, planarFst, Bordism.seq] at ht <;>
        nlinarith [ht.1, ht.2]
    fin_cases j
    simp [walkCentres, valleyCentres, planarSnd]
    nlinarith [mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 1 + 63 * τ by linarith)]

theorem isSketch_roundHeight : IsSketch roundHeight valleyCentres := by
  have e : roundHeight = fun t ↦ (1 + 63 * (1 : ℝ)) * (t - (1 - 1 / 2)) ^ 2 - 1 / 2 := by
    funext t
    unfold roundHeight
    ring
  rw [e]
  simpa using isSketch_valley (τ := 1) ⟨zero_le_one, le_rfl⟩

/-- The grid of the valley. -/
def valleyGrid : PlanarGrid 0 1 (fun i ↦ (lineIndex 1 1 i).len) 0 :=
  sketchGrid (fun i p ↦ ContinuousMap.const _ (valleyCentres i p)) (fun x ↦ roundHeight x.1)
    (by unfold roundHeight; fun_prop) (ContinuousMap.const _ 0) fun _ ↦ isSketch_roundHeight

/-- The grid of the valley has the type of the valley. -/
theorem π₀_mk_valleyGrid :
    SSet.π₀.mk (X := (planarGrids 0 1).obj (op (lineIndex 1 1))) valleyGrid =
      lineWalk 1 1 zigzag (Bordism.seq [0, 2]) (by decide) := by
  have hw := isSketch_walk (r := 1) (lineIndex 1 1)
    (by decide : IsWalk 1 0 zigzag (Bordism.seq [0, 2]))
  have hq : IsSketch (fun t : ℝ ↦ (t - 1) ^ 2 - 1 / 2)
      (walkCentres (lineIndex 1 1) (Bordism.seq [0, 2])) := by
    simpa using isSketch_valley (τ := 0) ⟨le_rfl, zero_le_one⟩
  refine Eq.symm ?_
  show sketchType (lineIndex 1 1) (walkFn zigzag 2) (contDiff_heightFn _ _)
    (walkCentres (lineIndex 1 1) (Bordism.seq [0, 2])) hw =
      sketchType (lineIndex 1 1) roundHeight (by unfold roundHeight; fun_prop) valleyCentres
        isSketch_roundHeight
  refine (sketchType_eq_of_path (hq' := (by fun_prop : ContDiff ℝ ∞ fun t : ℝ ↦
      (t - 1) ^ 2 - 1 / 2)) (h' := hq)
    (fun x ↦ (1 - x.2) * walkFn zigzag 2 x.1 + x.2 * ((x.1 - 1) ^ 2 - 1 / 2))
    (((contDiff_const.sub contDiff_snd).mul ((contDiff_heightFn _ _).comp contDiff_fst)).add
      (by fun_prop)) (fun τ hτ ↦ ?_) (fun t ↦ by simp) (fun t ↦ by simp)).trans
    (sketchType_eq_of_path
      (fun x ↦ (1 + 63 * x.2) * (x.1 - (1 - x.2 / 2)) ^ 2 - 1 / 2) (by fun_prop)
      (fun τ hτ ↦ isSketch_valley hτ) (fun t ↦ by simp) fun t ↦ by unfold roundHeight; ring)
  obtain ⟨h0, h1⟩ := hτ
  refine ⟨fun i ↦ ?_, fun t ht j hj ↦ ?_, fun i ↦ Or.inl fun t ht j ↦ ?_⟩
  · simpa [← add_mul] using hw.monotone i
  · have hj' : abs ((1 - τ) * walkFn zigzag 2 t + τ * ((t - 1) ^ 2 - 1 / 2) -
        walkCentres (lineIndex 1 1) (Bordism.seq [0, 2]) (planarSnd 0 1) j) < 1 / 4 := by
      convert hj using 3
      ring
    have ht' : t ∈ Icc (walkCentres (lineIndex 1 1) (Bordism.seq [0, 2]) (planarFst 0 1) 0 - 1 / 8)
        (walkCentres (lineIndex 1 1) (Bordism.seq [0, 2]) (planarFst 0 1) (Fin.last _) +
            1 / 8) := by
      convert ht using 2 <;> ring
    rcases h0.eq_or_lt with rfl | hτ'
    · simp only [sub_zero, one_mul, zero_mul, add_zero] at hj' ⊢
      exact hw.regular t ht' j hj'
    have hwd : HasDerivAt (walkFn zigzag 2) (deriv (walkFn (Bordism.seq [2, 1, 2]) 2) t) t :=
      (((contDiff_heightFn _ _).differentiable (by simp) t).hasDerivAt.sub_const 1)
        |>.congr_of_eventuallyEq (.of_forall walkFn_valley)
    have hd : HasDerivAt (fun t ↦ (1 - τ) * walkFn zigzag 2 t + τ * ((t - 1) ^ 2 - 1 / 2))
        ((1 - τ) * deriv (walkFn (Bordism.seq [2, 1, 2]) 2) t + τ * (2 * (t - 1))) t :=
      (hwd.const_mul _).add
        ((((((hasDerivAt_id' t).sub_const 1).pow 2).sub_const _).congr_deriv
          (by simp)).const_mul τ)
    rw [hd.deriv]
    rcases lt_trichotomy t 1 with h | h | h
    · exact (show _ < (0 : ℝ) by nlinarith [(deriv_walkFn_unit t).1 h.le]).ne
    · subst h
      exfalso
      rw [show walkFn zigzag 2 1 = -(1 / 2) by
        rw [walkFn_valley, walkFn_unit, smoothTransition.one_of_one_le (by norm_num),
          smoothTransition.zero_of_nonpos (by norm_num)]; norm_num] at hj'
      fin_cases j
      simp [walkCentres, planarSnd] at hj'
      rw [abs_lt] at hj'
      linarith [hj'.1, hj'.2]
    · exact (show (0 : ℝ) < _ by nlinarith [(deriv_walkFn_unit t).2 h.le]).ne'
  · simp only [← add_mul, sub_add_cancel, one_mul] at ht ⊢
    fin_cases i <;> simp [walkCentres, planarFst, Bordism.seq] at ht <;>
      [rw [walkFn_valley, walkFn_unit, smoothTransition.zero_of_nonpos (by linarith [ht.2]),
        smoothTransition.zero_of_nonpos (by linarith [ht.2])];
      rw [walkFn_valley, walkFn_unit, smoothTransition.one_of_one_le (by linarith [ht.1]),
        smoothTransition.one_of_one_le (by linarith [ht.1])]] <;>
      fin_cases j <;> simp [walkCentres, planarSnd] <;>
      nlinarith [mul_le_mul_of_nonneg_left
        (show (49 / 64 : ℝ) ≤ (t - 1) ^ 2 by nlinarith [ht.1, ht.2]) h0]

/-- The centres and radii of the valley's intervals, widened by `u`. -/
def widenedRadius (i : Fin (1 + 2 + 0)) (u : ℝ) : ℝ :=
  if (i : ℕ) = 0 then 1 / 8 else 1 / 8 + 3 * u / 8

/-- The grid of the valley with its levels widened by the parameter. -/
def widenedGrid {l : ℕ} (φ : C(TopologicalSimplex l, unitInterval)) :
    PlanarGrid 0 1 (fun i ↦ (lineIndex 1 1 i).len) l where
  grid i :=
    { lo := fun p s ↦ valleyCentres i p - widenedRadius i (φ s)
      hi := fun p s ↦ valleyCentres i p + widenedRadius i (φ s)
      continuous_lo := fun p ↦ by unfold widenedRadius; split_ifs <;> fun_prop
      continuous_hi := fun p ↦ by unfold widenedRadius; split_ifs <;> fun_prop
      lo_lt_hi := fun p s ↦ by
        unfold widenedRadius
        split_ifs <;> linarith [(φ s).2.1]
      monotone_lo := fun s ↦ fun p q h ↦
        sub_le_sub_right (isSketch_roundHeight.monotone i h) _
      monotone_hi := fun s ↦ fun p q h ↦ by
        dsimp only
        linarith [isSketch_roundHeight.monotone i h] }
  banded i hi := absurd hi (Nat.not_lt_zero _)
  profile _ :=
    { width := ContinuousMap.const _ (1 / 8)
      fn := fun x ↦ roundHeight x.1
      width_pos := fun _ ↦ by norm_num
      smooth := IsSmoothAlongFibres.of_contDiff (g := roundHeight)
        (by unfold roundHeight; fun_prop)
      regular := fun s t _ j t' ht' hd ↦ by
        obtain ⟨h₀, h₁⟩ := (φ s).2
        rw [show (fun u ↦ roundHeight u) = roundHeight from rfl, deriv_roundHeight]
        intro he
        obtain rfl : t = 1 / 2 := by linarith
        simp [valleyCentres, widenedRadius, planarSnd, roundHeight] at ht' hd
        rw [abs_lt] at hd
        linarith [ht'.1, ht'.2, hd.1, hd.2]
      side := fun s i ↦ Or.inl fun t ht ↦ by
        obtain ⟨h₀, h₁⟩ := (φ s).2
        fin_cases i <;>
          simp [valleyCentres, widenedRadius, planarFst, planarSnd, roundHeight] at ht ⊢ <;>
          nlinarith [ht.1, ht.2] }

/-- Restriction of the parameters restricts the widening. -/
theorem widenedGrid_reindex {A B : SimplexCategory}
    (φ : C(TopologicalSimplex B.len, unitInterval)) (f : A ⟶ B) :
    (widenedGrid φ).reindex (fun _ ↦ OrderHom.id) f =
      widenedGrid (φ.comp (TopologicalSimplex.map f)) :=
  PlanarGrid.ext rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- The widened grid has the type of the valley. -/
theorem π₀_mk_widenedGrid :
    SSet.π₀.mk (X := (planarGrids 0 1).obj (op (lineIndex 1 1)))
        (widenedGrid (ContinuousMap.const _ 1)) =
      lineWalk 1 1 zigzag (Bordism.seq [0, 2]) (by decide) := by
  have e₀ : widenedGrid (ContinuousMap.const _ 0) = valleyGrid := by
    refine PlanarGrid.ext (funext fun i ↦ IntervalFamily.ext (funext fun p ↦ funext fun s ↦ ?_)
      (funext fun p ↦ funext fun s ↦ ?_)) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
    · simp [widenedGrid, valleyGrid, sketchGrid, widenedRadius]
    · simp [widenedGrid, valleyGrid, sketchGrid, widenedRadius]
  refine Eq.trans ?_ π₀_mk_valleyGrid
  rw [← e₀]
  refine (SSet.π₀.sound (X := (planarGrids 0 1).obj (op (lineIndex 1 1)))
    (SSet.Edge.mk (widenedGrid ⟨fun s ↦ ⟨s.1 1, s.2.1 1, stdSimplex.le_one s 1⟩,
      ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _⟩) ?_ ?_)).symm
  · exact (widenedGrid_reindex (A := ⦋0⦌) (B := ⦋1⦌) _ (SimplexCategory.δ 1)).trans
      (congrArg widenedGrid (ContinuousMap.ext fun s ↦ Subtype.ext (map_δ_apply_one 1 s)))
  · exact (widenedGrid_reindex (A := ⦋0⦌) (B := ⦋1⦌) _ (SimplexCategory.δ 0)).trans
      (congrArg widenedGrid (ContinuousMap.ext fun s ↦ Subtype.ext (map_δ_apply_one 0 s)))

/-- The level of arrows among the levels of the planar grids. -/
def valleyLevelHom : arrowLevel ⟶ lineIndex 1 1 := fun i ↦
  match i with
  | ⟨0, _⟩ => 𝟙 _
  | ⟨1, _⟩ => 𝟙 _
  | ⟨2, _⟩ => 𝟙 _

/-- A normal arm turned by the turn of the valley is the beginning of the deformation. -/
theorem turned_eq_valleyFamily {T : PlanarTurn 0 1 0}
    {J : IntervalGrid (fun i ↦ (arrowLevel i).len) 0}
    (hσ : IsNormalCell (0 + 1) (arcConst ⦋0⦌)) (hT : T.IsTurnOn J)
    (eT : T = valleyTurn (a := ⦋0⦌) (ContinuousMap.const _ 0)) (eJ : J = valleyBands ⦋0⦌) :
    hσ.turned (a := ⦋0⦌) T J hT = valleyFamily (a := ⦋0⦌) (ContinuousMap.const _ 0) := by
  subst eT eJ
  refine framedFamily_ext rfl fun p hp hp' ↦ funext fun i ↦ ?_
  refine (IsNormalCell.vec_turned hσ hT ⟨p, hp⟩ i).trans
    (Eq.trans ?_ (vec_valleyFamily _ ⟨p, hp'⟩ i).symm)
  have e : valleyStretch (a := ⦋0⦌) (ContinuousMap.const _ 0) (timePoint
      (valleyTurn (a := ⦋0⦌) (ContinuousMap.const _ 0)).timeMap p) i = 1 := by
    fin_cases i <;> simp [valleyStretch]
  rw [e, one_smul]

/-- **The planar cell at the valley is the beginning of the deformation.** -/
theorem planarVertex_widenedGrid :
    (isNormalCell_arcFamily.planarVertex (j := 0) (r := 1) (mul_one (1 : ℝ)) ⦋0⦌
        (widenedGrid (ContinuousMap.const _ 1))).reindex some
      (fun i ↦ (valleyLevelHom i).toOrderHom) (𝟙 ⦋0⦌) =
      valleyFamily (a := ⦋0⦌) (ContinuousMap.const _ 0) := by
  rw [← IsNormalCell.planarVertex_reindex]
  refine turned_eq_valleyFamily _ _ ?_ ?_
  · have h1 : ∀ x : (Fin (1 + 2 + 0) → ℝ) × TopologicalSimplex 0,
        lowerWeight (j := 0) x = 1 := fun x ↦ by simp [lowerWeight]
    rw [PlanarGrid.turn, dif_pos (show MeetsBothBands _ from fun i hi ↦ absurd hi
        (Nat.not_lt_zero _))]
    refine PlanarTurn.ext (funext fun y ↦ ?_) (funext fun x ↦ ?_) (funext fun x ↦ ?_)
    · simp [PlanarProfile.turn, PlanarProfile.time, PlanarProfile.across, PlanarGrid.reindex,
        PlanarProfile.reindex, widenedGrid, valleyTurn, valleyTime]
      ring_nf
    · simp [PlanarProfile.turn, valleyTurn, h1]
    · simp [PlanarProfile.turn, PlanarProfile.time, PlanarProfile.across, PlanarGrid.reindex,
        PlanarProfile.reindex, widenedGrid, valleyTurn, valleyTime, valleyDepth,
        Canon.Bordism.planarPair, h1]
      ring_nf
  · have hg : ∀ i p, ((valleyLevelHom i).toOrderHom p : ℕ) = p := fun i p ↦ by
      fin_cases i <;> rfl
    funext i
    refine IntervalFamily.ext (funext fun p ↦ funext fun s ↦ ?_) (funext fun p ↦ funext fun s ↦ ?_)
    · show valleyCentres i ((valleyLevelHom i).toOrderHom p) -
          widenedRadius i (ContinuousMap.const _ (1 : unitInterval) (TopologicalSimplex.map _ s)) =
        (bandIntervals (arrowLevel i).len 0).lo p s
      simp only [valleyCentres, widenedRadius, hg, ContinuousMap.const_apply, bandIntervals]
      fin_cases i <;> fin_cases p <;> simp [Fin.ext_iff] <;> norm_num
    · show valleyCentres i ((valleyLevelHom i).toOrderHom p) +
          widenedRadius i (ContinuousMap.const _ (1 : unitInterval) (TopologicalSimplex.map _ s)) =
        (bandIntervals (arrowLevel i).len 0).hi p s
      simp only [valleyCentres, widenedRadius, hg, ContinuousMap.const_apply, bandIntervals]
      fin_cases i <;> fin_cases p <;>
        simp [Fin.ext_iff, show (arrowLevel 0).len = 1 from rfl,
          show (arrowLevel 1).len = 0 from rfl, show (arrowLevel 2).len = 0 from rfl] <;> norm_num

/-- The intervals of the long edge of the cut circle. -/
def longInts : ∀ m, IntSimplex (arrowLevel m).len 0 := fun m ↦
  (splitInts m).reindex (selectHom (SimplexCategory.δ 1) m).toOrderHom

theorem longInts_eq : longInts = circleIntervals := by
  funext m
  fin_cases m <;> refine IntSimplex.ext ?_ ?_ <;> funext j s <;> fin_cases j <;> rfl

theorem isBordism_long : roundChart.IsBordism longInts longInts :=
  isBordism_split.reindex fun m ↦ (selectHom (SimplexCategory.δ 1) m).toOrderHom

/-- The bounding circle over the topological simplex. -/
theorem framedRestrict_boundingCircle :
    ((framedRestrict 3 1 (op arrowLevel)).app (op ⦋0⦌)) boundingCircle =
      BdryChart.restrict isBordism_long := by
  rw [← splitCircle_long, splitCircle_face]
  rfl

/-- The height is the parameter near the vertex. -/
theorem deriv_height_of_sq_lt {w : ℝ} (hw : w ^ 2 < 1 / 12) : deriv height w = 1 := by
  have e : height =ᶠ[𝓝 w] id := by
    filter_upwards [(isOpen_lt (continuous_pow 2) continuous_const).mem_nhds hw] with v hv
    rw [height, denom, smoothTransition.zero_of_nonpos (by linarith)]
    simp
  rw [e.deriv_eq, deriv_id]

/-- **The end of the deformation is the bounding circle.** -/
theorem valleyFamily_one :
    valleyFamily (a := ⦋0⦌) (ContinuousMap.const _ 1) = BdryChart.restrict isBordism_long := by
  set F := valleyFamily (a := ⦋0⦌) (ContinuousMap.const _ 1)
  have hbox : ∀ t : Fin 3 → ℝ, t ∈ box longInts longInts 0 ↔ ∀ i, t i ∈ Ioo (0 : ℝ) 1 :=
    fun t ↦ by
    rw [longInts_eq, ← armInts_eq]
    exact mem_box_armInts_iff
  have hden : ∀ d : ℝ, d ∈ Ico (0 : ℝ) (3 / 2) → denom (1 / 2 + d / 64) = 1 := fun d hd ↦ by
    rw [denom, smoothTransition.zero_of_nonpos (by linarith [hd.2]), zero_mul, add_zero]
  have hmem : ∀ p : Point 3 0, p ∈ F.family.total ↔
      p ∈ (BdryChart.restrict isBordism_long).family.total := by
    intro p
    refine (mem_valleyFamily_iff _ p).trans
      (Iff.trans ?_ (BdryChart.mem_total_restrict_iff isBordism_long p).symm)
    rw [hbox]
    refine and_congr_right fun hb ↦ ?_
    have hd : valleyDepth (a := ⦋0⦌) (timeParam p) = p.1.2 1 - roundHeight (p.1.2 0) := rfl
    constructor
    · rintro ⟨hx, he⟩
      simp only [ContinuousMap.const_apply, Icc.coe_one, hd] at he
      have hlt : p.1.2 1 - roundHeight (p.1.2 0) < 3 / 2 := by
        unfold roundHeight
        nlinarith [(hb 1).2, sq_nonneg (p.1.2 0 - 1 / 2)]
      have hge : 0 ≤ p.1.2 1 - roundHeight (p.1.2 0) := by
        by_contra hc
        nlinarith [valleyTime_lt_half (u := 1) ⟨zero_le_one, le_rfl⟩ (not_le.1 hc),
          mul_nonneg (sq_nonneg (p.1.1 0))
            (denom_pos (valleyTime 1 (p.1.2 1 - roundHeight (p.1.2 0)))).le]
      rw [valleyTime_one ⟨by linarith, by linarith⟩, hden _ ⟨hge, hlt⟩] at he
      refine ⟨![p.1.1 0, p.1.2 0, p.1.2 2], Prod.ext (funext fun m ↦ ?_) (funext fun i ↦ ?_)⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [roundChart, Arc.chart, Arc.pos, extendZeroProd, extendZero]
        · simp [extendZeroProd, extendZero, show ¬m < 1 by omega, hx m hm]
      · fin_cases i
        · rfl
        · show p.1.2 1 = 64 * p.1.1 0 ^ 2 + roundHeight (p.1.2 0)
          linarith
        · rfl
    · rintro ⟨q, hq⟩
      have hx0 : p.1.1 0 = q 0 := by
        rw [hq]; simp [roundChart, Arc.chart, Arc.pos, extendZeroProd, extendZero]
      have ht0 : p.1.2 0 = q 1 := by rw [hq]; rfl
      have ht1 : p.1.2 1 = 64 * q 0 ^ 2 + roundHeight (q 1) := by rw [hq]; rfl
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · rw [hq]; simp [extendZeroProd, extendZero, show ¬m < 1 by omega]
      · simp only [ContinuousMap.const_apply, Icc.coe_one, hd, ht0, ht1, add_sub_cancel_right]
        have h2 : 64 * q 0 ^ 2 < 3 / 2 := by
          have := (hb 1).2
          rw [ht1] at this
          unfold roundHeight at this
          nlinarith [sq_nonneg (q 1 - 1 / 2)]
        have h3 : (0 : ℝ) ≤ 64 * q 0 ^ 2 := by positivity
        rw [valleyTime_one ⟨by linarith, by linarith⟩, hden _ ⟨h3, h2⟩, hx0]
        ring
  refine framedFamily_ext ?_ fun p hp hp' ↦ funext fun i ↦ ?_
  · refine bordismFamily_toOfDim_injective (BordismFamilyOfDim.ext ?_ (funext fun β ↦ ?_))
    · refine (intervals_valleyFamily (a := ⦋0⦌) (ContinuousMap.const _ 1)).trans
        (funext fun m ↦ IntervalFamily.ext
        (funext fun j ↦ funext fun s ↦ ((restrict_lo isBordism_long m j s).trans ?_).symm)
        (funext fun j ↦ funext fun s ↦ ((restrict_hi isBordism_long m j s).trans ?_).symm))
      · rw [longInts_eq]
        fin_cases m <;> fin_cases j <;> rfl
      · rw [longInts_eq]
        fin_cases m <;> fin_cases j <;> rfl
    · obtain rfl : β = (0 : Fin 1) := Subsingleton.elim _ _
      ext q
      simpa [BordismFamily.total, iUnion_const] using hmem q
  · obtain ⟨hb, q, hq⟩ := (BdryChart.mem_total_restrict_iff isBordism_long p).1 hp'
    rw [hbox] at hb
    refine (vec_valleyFamily _ ⟨p, hp⟩ i).trans
      (Eq.trans ?_ (BdryChart.vec_restrict isBordism_long ⟨p, hp'⟩ q hq i).symm)
    have hx0 : p.1.1 0 = q 0 := by
      rw [hq]; simp [roundChart, Arc.chart, Arc.pos, extendZeroProd, extendZero]
    have ht0 : p.1.2 0 = q 1 := by rw [hq]; rfl
    have ht1 : p.1.2 1 = 64 * q 0 ^ 2 + roundHeight (q 1) := by rw [hq]; rfl
    set T := valleyTurn (a := ⦋0⦌) (ContinuousMap.const _ 1)
    have hd : valleyDepth (a := ⦋0⦌) (timeParam p) = 64 * q 0 ^ 2 := by
      show p.1.2 1 - roundHeight (p.1.2 0) = _
      rw [ht0, ht1, add_sub_cancel_right]
    have h2 : 64 * q 0 ^ 2 < 3 / 2 := by
      have := (hb 1).2
      rw [ht1] at this
      unfold roundHeight at this
      nlinarith [sq_nonneg (q 1 - 1 / 2)]
    have hI : (64 * q 0 ^ 2) ∈ Ioo (-2 : ℝ) 2 := ⟨by nlinarith [sq_nonneg (q 0)], by linarith⟩
    have hτ : T.timeMap (timeParam p) (planarFst 0 1) = 1 / 2 + q 0 ^ 2 := by
      rw [PlanarTurn.timeMap_planarFst, time_valleyTurn, hd, ContinuousMap.const_apply,
        Icc.coe_one, valleyTime_one hI]
      ring
    have hparam : armParam 1 (timePoint T.timeMap p).1 0 = q 0 := by
      show p.1.1 0 * Real.sqrt
          (denom (1 / 2 + 1 * (T.timeMap (timeParam p) (planarFst 0 1) - 1 / 2)))
        = q 0
      rw [hτ, one_mul, add_sub_cancel_left, denom,
        smoothTransition.zero_of_nonpos (by linarith), hx0]
      simp
    have hdh : deriv height (q 0) = 1 := deriv_height_of_sq_lt (by linarith)
    obtain ⟨hsF, hsS⟩ := slopes_valleyTurn (a := ⦋0⦌) (u := ContinuousMap.const _ 1)
      (x := timeParam p) (hd ▸ hI)
    have hr : valleyRate 1 (64 * q 0 ^ 2) = 1 / 64 := by simp [valleyRate]
    have hw : T.weight (timeParam p) = 1 := by
      show middleWeight (valleyTime _ (valleyDepth (timeParam p))) = 1
      rw [hd, ContinuousMap.const_apply, Icc.coe_one, valleyTime_one hI,
        middleWeight_eq_one (by linarith [sq_nonneg (q 0)]) (by linarith)]
    have hS : T.entrySnd (timeParam p) = 1 / 64 := by
      simp only [PlanarTurn.entrySnd, hw, T, hsS, hd, ContinuousMap.const_apply, Icc.coe_one, hr]
      ring
    have hdet : T.det (timeParam p) = 1 / 64 := (entries_valleyTurn.2).symm.trans hS
    have hF : T.entryFst (timeParam p) = -(2 * (q 1 - 1 / 2)) := by
      simp only [PlanarTurn.entryFst, hw, T, hsF, hd, ContinuousMap.const_apply, Icc.coe_one, hr,
        show (timeParam p).1 (planarFst 0 1) = q 1 from ht0]
      ring
    rw [vec_arcConst]
    erw [vec_armFamily (one_mul (1 : ℝ))]
    have hsp := (speed_pos (q 0)).ne'
    rw [BdryChart.frame, roundChart, Arc.deriv_chart]
    have hang : T.angle (timeParam p) = π / 2 := rfl
    have hstr : valleyStretch (a := ⦋0⦌) (ContinuousMap.const _ 1) (timePoint T.timeMap p) =
        ![speed (q 0), 1, 1] := by
      unfold valleyStretch
      rw [hparam]
      simp
    have hU : ∀ v : Ambient 3, T.unturn (timeParam p) v =
        (v.1, ![-(v.2 1), (v.2 0 - 2 * (q 1 - 1 / 2) * v.2 1) * 64, v.2 2]) := fun v ↦ by
      simp only [PlanarTurn.unturn, hang, hS, hdet, hF, Real.cos_pi_div_two, Real.sin_pi_div_two]
      refine Prod.ext rfl (funext fun n ↦ ?_)
      fin_cases n <;> simp [planarFst, planarSnd]
      all_goals ring
    rw [hstr, hparam, hdh, hU]
    refine Prod.ext (funext fun m ↦ ?_) (funext fun n ↦ ?_)
    · fin_cases i <;> cases m <;> simp [Arc.chart, extendZeroProd, extendZero, hsp]
    · fin_cases i <;> fin_cases n <;>
        simp [Arc.chart, extendZeroProd, deriv_roundHeight]
      all_goals (try field_simp)
      all_goals ring

/-- **The planar cell of the arm at the valley is the bounding circle.** -/
theorem exists_valley_grid :
    ∃ P : ((planarGrids 0 1).obj (op (lineIndex 1 1))) _⦋0⦌,
      SSet.π₀.mk P = lineWalk 1 1 zigzag (Bordism.seq [0, 2]) (by decide) ∧
        SSet.π₀.mk (X := ((Canon.PBordFr 3).level 1).obj (op arrowLevel))
            ((isNormalCell_arcFamily.planarVertex (j := 0) (r := 1) (mul_one (1 : ℝ)) ⦋0⦌ P).reindex
              some (fun i ↦ (valleyLevelHom i).toOrderHom) (𝟙 ⦋0⦌)) =
          SSet.π₀.mk (((framedRestrict 3 1 (op arrowLevel)).app (op ⦋0⦌)) boundingCircle) := by
  refine ⟨widenedGrid (ContinuousMap.const _ 1), π₀_mk_widenedGrid, ?_⟩
  rw [planarVertex_widenedGrid, π₀_mk_valleyFamily, valleyFamily_one,
    ← framedRestrict_boundingCircle]
  rfl

end HigherFusion.Arm

end
