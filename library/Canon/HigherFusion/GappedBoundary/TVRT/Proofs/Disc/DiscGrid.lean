import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.ValleyCircle
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Disc.DiscTurn

/-!
# The grid of the disc

A planar grid of the type of the unit of the planar steps, with the function of the round height
and the intervals of the disc.

## Main definitions

* `FieldTheoryResults.TVRT.discGrid`: the grid of the disc with its intervals widened by the parameter.

## Main results

* `FieldTheoryResults.TVRT.π₀_mk_discGrid`: it has the type of the unit.
-/

open CategoryTheory Bundle Simplicial Opposite Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.TVRT

open HigherFusion HigherFusion.Arm HigherBord CobordismProgram CobordismProgram.Fold Canon
  Canon.Bordism

/-- The walk of the unit: a tent below the upper level. -/
theorem isWalk_unit : IsWalk 1 1 (Bordism.seq [2, 1, 2]) (Bordism.seq [0, 2]) := by decide

/-- The centres of the intervals of the grid of the disc. -/
def discCentres : ∀ i : Fin (1 + 2 + 0), Fin ((squareIndex 1 1 1 i).len + 1) → ℝ := fun i p ↦
  if (i : ℕ) = 0 then (if (p : ℕ) = 0 then 1 / 8 else 7 / 8)
  else if (i : ℕ) = 1 then (if (p : ℕ) = 0 then -3 / 2 else 1 / 2)
  else 1 / 2

/-- The parabola from the walk of the unit to the round height. -/
theorem isSketch_disc {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsSketch (fun t ↦ (1 + 63 * τ) * (t - (1 - τ / 2)) ^ 2 + (1 / 2 - τ)) fun i p ↦
      (1 - τ) * walkCentres (squareIndex 1 1 1) (Bordism.seq [0, 2]) i p +
        τ * discCentres i p := by
  obtain ⟨h0, h1⟩ := hτ
  refine ⟨fun i ↦ ?_, fun t _ j hj ↦ ?_, fun i ↦ Or.inl fun t ht j ↦ ?_⟩
  · refine ((monotone_walkCentres (squareIndex 1 1 1) isWalk_unit i).const_mul (by linarith)).add
      (Monotone.const_mul ?_ h0)
    intro p q hpq
    have hpq' : (p : ℕ) ≤ (q : ℕ) := hpq
    unfold discCentres
    split_ifs <;> first | (exfalso; omega) | norm_num
  · have hd : HasDerivAt
        (fun t : ℝ ↦ (1 + 63 * τ) * (t - (1 - τ / 2)) ^ 2 + (1 / 2 - τ))
        ((1 + 63 * τ) * (2 * (t - (1 - τ / 2)))) t :=
      ((((((hasDerivAt_id' t).sub_const _).pow 2)).const_mul _).add_const _).congr_deriv (by simp)
    rw [hd.deriv]
    intro he
    have ht : t - (1 - τ / 2) = 0 := by
      rcases mul_eq_zero.1 he with h | h <;> linarith
    rw [ht] at hj
    fin_cases j <;> simp [walkCentres, discCentres, planarSnd] at hj <;> rw [abs_lt] at hj <;>
      linarith [hj.1, hj.2]
  · have hD : (3 : ℝ) / 4 + τ / 2 ≤ (1 + 63 * τ) * (7 / 8 - 5 * τ / 8) ^ 2 := by
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]
    have hsq : (7 / 8 - 5 * τ / 8) ^ 2 ≤ (t - (1 - τ / 2)) ^ 2 := by
      fin_cases i <;> simp [walkCentres, discCentres, planarFst, Bordism.seq] at ht <;>
        nlinarith [ht.1, ht.2]
    fin_cases j <;> simp [walkCentres, discCentres, planarSnd] <;>
      nlinarith [mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 1 + 63 * τ by linarith)]

theorem isSketch_roundHeight_disc : IsSketch roundHeight discCentres := by
  have e : roundHeight =
      fun t ↦ (1 + 63 * (1 : ℝ)) * (t - (1 - 1 / 2)) ^ 2 + (1 / 2 - 1) := by
    funext t
    unfold roundHeight
    ring
  rw [e]
  simpa using isSketch_disc (τ := 1) ⟨zero_le_one, le_rfl⟩

/-- The grid of the disc with unwidened intervals. -/
def narrowGrid : PlanarGrid 0 1 (fun i ↦ (squareIndex 1 1 1 i).len) 0 :=
  sketchGrid (fun i p ↦ ContinuousMap.const _ (discCentres i p)) (fun x ↦ roundHeight x.1)
    (by unfold roundHeight; fun_prop) (ContinuousMap.const _ 0) fun _ ↦ isSketch_roundHeight_disc

/-- The grid has the type of the unit. -/
theorem π₀_mk_narrowGrid :
    SSet.π₀.mk (X := (planarGrids 0 1).obj (op (squareIndex 1 1 1))) narrowGrid =
      squareWalk 1 1 1 (Bordism.seq [2, 1, 2]) (Bordism.seq [0, 2]) isWalk_unit := by
  have hw := isSketch_walk (r := 1) (squareIndex 1 1 1) isWalk_unit
  have hq : IsSketch (fun t : ℝ ↦ (t - 1) ^ 2 + 1 / 2)
      (walkCentres (squareIndex 1 1 1) (Bordism.seq [0, 2])) := by
    simpa using isSketch_disc (τ := 0) ⟨le_rfl, zero_le_one⟩
  refine Eq.symm ?_
  show sketchType (squareIndex 1 1 1) (walkFn (Bordism.seq [2, 1, 2]) 2) (contDiff_heightFn _ _)
    (walkCentres (squareIndex 1 1 1) (Bordism.seq [0, 2])) hw =
      sketchType (squareIndex 1 1 1) roundHeight (by unfold roundHeight; fun_prop) discCentres
        isSketch_roundHeight_disc
  refine (sketchType_eq_of_path (hq' := (by fun_prop : ContDiff ℝ ∞ fun t : ℝ ↦
      (t - 1) ^ 2 + 1 / 2)) (h' := hq)
    (fun x ↦ (1 - x.2) * walkFn (Bordism.seq [2, 1, 2]) 2 x.1 + x.2 * ((x.1 - 1) ^ 2 + 1 / 2))
    (((contDiff_const.sub contDiff_snd).mul ((contDiff_heightFn _ _).comp contDiff_fst)).add
      (by fun_prop)) (fun τ hτ ↦ ?_) (fun t ↦ by simp) (fun t ↦ by simp)).trans
    (sketchType_eq_of_path
      (fun x ↦ (1 + 63 * x.2) * (x.1 - (1 - x.2 / 2)) ^ 2 + (1 / 2 - x.2)) (by fun_prop)
      (fun τ hτ ↦ isSketch_disc hτ) (fun t ↦ by simp) fun t ↦ by unfold roundHeight; ring)
  obtain ⟨h0, h1⟩ := hτ
  refine ⟨fun i ↦ ?_, fun t ht j hj ↦ ?_, fun i ↦ Or.inl fun t ht j ↦ ?_⟩
  · simpa [← add_mul] using hw.monotone i
  · have hj' : abs ((1 - τ) * walkFn (Bordism.seq [2, 1, 2]) 2 t + τ * ((t - 1) ^ 2 + 1 / 2) -
        walkCentres (squareIndex 1 1 1) (Bordism.seq [0, 2]) (planarSnd 0 1) j) < 1 / 4 := by
      convert hj using 3
      ring
    have hd : HasDerivAt
        (fun t ↦ (1 - τ) * walkFn (Bordism.seq [2, 1, 2]) 2 t + τ * ((t - 1) ^ 2 + 1 / 2))
        ((1 - τ) * deriv (walkFn (Bordism.seq [2, 1, 2]) 2) t + τ * (2 * (t - 1))) t :=
      ((((contDiff_heightFn _ _).differentiable (by simp) t).hasDerivAt).const_mul _).add
        ((((((hasDerivAt_id' t).sub_const 1).pow 2).add_const _).congr_deriv
          (by simp)).const_mul τ)
    rcases h0.eq_or_lt with rfl | hτ'
    · have ht' : t ∈ Icc
          (walkCentres (squareIndex 1 1 1) (Bordism.seq [0, 2]) (planarFst 0 1) 0 - 1 / 8)
          (walkCentres (squareIndex 1 1 1) (Bordism.seq [0, 2]) (planarFst 0 1) (Fin.last _) +
            1 / 8) := by
        convert ht using 2 <;> ring
      simp only [sub_zero, one_mul, zero_mul, add_zero] at hj' ⊢
      exact hw.regular t ht' j hj'
    rw [hd.deriv]
    rcases lt_trichotomy t 1 with h | h | h
    · exact (show _ < (0 : ℝ) by nlinarith [(deriv_walkFn_unit t).1 h.le]).ne
    · subst h
      exfalso
      rw [walkFn_unit, smoothTransition.one_of_one_le (by norm_num),
        smoothTransition.zero_of_nonpos (by norm_num)] at hj'
      fin_cases j <;> simp [walkCentres, planarSnd] at hj' <;> rw [abs_lt] at hj' <;>
        linarith [hj'.1, hj'.2]
    · exact (show (0 : ℝ) < _ by nlinarith [(deriv_walkFn_unit t).2 h.le]).ne'
  · simp only [← add_mul, sub_add_cancel, one_mul] at ht ⊢
    fin_cases i <;> simp [walkCentres, planarFst, Bordism.seq] at ht <;>
      [rw [walkFn_unit, smoothTransition.zero_of_nonpos (by linarith [ht.2]),
        smoothTransition.zero_of_nonpos (by linarith [ht.2])];
      rw [walkFn_unit, smoothTransition.one_of_one_le (by linarith [ht.1]),
        smoothTransition.one_of_one_le (by linarith [ht.1])]] <;>
      fin_cases j <;> simp [walkCentres, planarSnd] <;>
      nlinarith [mul_le_mul_of_nonneg_left
        (show (49 / 64 : ℝ) ≤ (t - 1) ^ 2 by nlinarith [ht.1, ht.2]) h0]

/-- The grid of the disc with its intervals widened by the parameter. -/
def discGrid {l : ℕ} (φ : C(TopologicalSimplex l, unitInterval)) :
    PlanarGrid 0 1 (fun i ↦ (squareIndex 1 1 1 i).len) l where
  grid i :=
    { lo := fun p s ↦ discCentres i p - widenedRadius i (φ s)
      hi := fun p s ↦ discCentres i p + widenedRadius i (φ s)
      continuous_lo := fun p ↦ by unfold widenedRadius; split_ifs <;> fun_prop
      continuous_hi := fun p ↦ by unfold widenedRadius; split_ifs <;> fun_prop
      lo_lt_hi := fun p s ↦ by
        unfold widenedRadius
        split_ifs <;> linarith [(φ s).2.1]
      monotone_lo := fun s ↦ fun p q h ↦
        sub_le_sub_right (isSketch_roundHeight_disc.monotone i h) _
      monotone_hi := fun s ↦ fun p q h ↦ by
        dsimp only
        linarith [isSketch_roundHeight_disc.monotone i h] }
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
        fin_cases j <;>
          simp [discCentres, widenedRadius, planarSnd, roundHeight] at ht' hd <;>
          rw [abs_lt] at hd <;> linarith [ht'.1, ht'.2, hd.1, hd.2]
      side := fun s i ↦ Or.inl fun t ht ↦ by
        obtain ⟨h₀, h₁⟩ := (φ s).2
        fin_cases i <;>
          simp [discCentres, widenedRadius, planarFst, planarSnd, roundHeight,
            show (squareIndex 1 1 1 1).len = 1 from rfl] at ht ⊢ <;>
          nlinarith [ht.1, ht.2] }

/-- Restriction of the parameters restricts the widening. -/
theorem discGrid_reindex {A B : SimplexCategory}
    (φ : C(TopologicalSimplex B.len, unitInterval)) (f : A ⟶ B) :
    (discGrid φ).reindex (fun _ ↦ OrderHom.id) f =
      discGrid (φ.comp (TopologicalSimplex.map f)) :=
  PlanarGrid.ext rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- The widened grid has the type of the unit. -/
theorem π₀_mk_discGrid :
    SSet.π₀.mk (X := (planarGrids 0 1).obj (op (squareIndex 1 1 1)))
        (discGrid (ContinuousMap.const _ 1)) =
      squareWalk 1 1 1 (Bordism.seq [2, 1, 2]) (Bordism.seq [0, 2]) isWalk_unit := by
  have e₀ : discGrid (ContinuousMap.const _ 0) = narrowGrid := by
    refine PlanarGrid.ext (funext fun i ↦ IntervalFamily.ext (funext fun p ↦ funext fun s ↦ ?_)
      (funext fun p ↦ funext fun s ↦ ?_)) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
    · simp [discGrid, narrowGrid, sketchGrid, widenedRadius]
    · simp [discGrid, narrowGrid, sketchGrid, widenedRadius]
  refine Eq.trans ?_ π₀_mk_narrowGrid
  rw [← e₀]
  refine (SSet.π₀.sound (X := (planarGrids 0 1).obj (op (squareIndex 1 1 1)))
    (SSet.Edge.mk (discGrid ⟨fun s ↦ ⟨s.1 1, s.2.1 1, stdSimplex.le_one s 1⟩,
      ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _⟩) ?_ ?_)).symm
  · exact (discGrid_reindex (A := ⦋0⦌) (B := ⦋1⦌) _ (SimplexCategory.δ 1)).trans
      (congrArg discGrid (ContinuousMap.ext fun s ↦ Subtype.ext (map_δ_apply_one 1 s)))
  · exact (discGrid_reindex (A := ⦋0⦌) (B := ⦋1⦌) _ (SimplexCategory.δ 0)).trans
      (congrArg discGrid (ContinuousMap.ext fun s ↦ Subtype.ext (map_δ_apply_one 0 s)))

end FieldTheoryResults.TVRT

end
