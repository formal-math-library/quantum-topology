import Canon.CobordismLow.Framed.TwoCell
import Canon.Lemmas.CobordismLow.ArcsExistence
import Canon.Lemmas.CobordismLow.Padding
import Canon.Lemmas.CobordismLow.RotationWhisker

/-!
# A uniform turning of a circle from turns of two straight strands

Let `c` go from an empty manifold to `Y`, `e` back, and let a length of sheet of `Y` lie between
them. Turning the closed bordism `c ≫ line ≫ e` uniformly through `k` turns is, up to
equivalence, the composite of two whiskered cylinders: first the sheet, followed by `e`, is turned
into lines making `k` turns, then these lines, preceded by `c`, are turned back.

## Main definitions

* `CobordismLow.FramedBordism.turnedLine Y k`: lines over `Y` which make `k` turns.

## Main results

* `CobordismLow.FramedBordism.exists_rotation_decomposition`.
-/

open Set Topology Filter
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

namespace FramedBordism

variable {X Y Z : FramedPoints}

/-- Turned surfaces of equal bordisms are equal. -/
theorem turningSurface_congr {M M' : FramedBordism X Z} (h : M = M') {θ : SurfaceSpace → ℝ}
    (hθ : ContDiffOn ℝ ∞ θ M.toSurface.carrier) (hθ' : ContDiffOn ℝ ∞ θ M'.toSurface.carrier) :
    M.turningSurface θ hθ = M'.turningSurface θ hθ' := by
  subst h
  rfl

/-- Up to time `1/3` the step is zero. -/
theorem arcsProgress_of_le {t : ℝ} (h : t ≤ 1 / 3) : arcsProgress t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- From time `2/3` on the step is one. -/
theorem arcsProgress_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : arcsProgress t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The angle of `k` turns made along a line. -/
def lineTurn (k : ℤ) (x : ℝ × Ambient) : ℝ := k * (2 * π) * arcsProgress x.1

/-- The angle of the turns of a line is smooth. -/
theorem contDiff_lineTurn (k : ℤ) : ContDiff ℝ ∞ (lineTurn k) :=
  contDiff_const.mul (contDiff_arcsProgress.comp contDiff_fst)

/-- The turns of a line are whole near and beyond its ends. -/
theorem isWholeTurn_lineTurn {k : ℤ} {x : ℝ × Ambient} (h : x.1 < 1 / 3 ∨ 2 / 3 < x.1) :
    IsWholeTurn (lineTurn k x) := by
  rcases h with h | h
  · rw [lineTurn, arcsProgress_of_le h.le, mul_zero]
    exact isWholeTurn_zero
  · exact ⟨k, by rw [lineTurn, arcsProgress_of_ge h.le, mul_one]⟩

/-- The lines over `Y` whose framings make `k` turns. -/
def turnedLine (Y : FramedPoints) (k : ℤ) : FramedBordism Y Y :=
  (cylinder Y 1 zero_le_one).rotate (lineTurn k) (contDiff_lineTurn k).contDiffOn
    ⟨1 / 3, 2 / 3, by norm_num, show (2 / 3 : ℝ) < 1 by norm_num,
      fun _ _ h ↦ isWholeTurn_lineTurn h⟩

/-- A bordism to an empty manifold has no points late. -/
theorem exists_le_of_target_empty (M : FramedBordism X Z) (hZ : Z.carrier = ∅) :
    ∃ b, ∀ q ∈ M.toSurface.carrier, q.2.1 ≤ b := by
  obtain ⟨δ, -, -, hY⟩ := M.exists_collar
  refine ⟨M.length - δ, fun q hq ↦ le_of_not_gt fun h ↦ ?_⟩
  have h' : q.2.2 ∈ Z.carrier := (hY q h).1.1 hq
  simp [hZ] at h'

/-- A bordism from an empty manifold has no points early. -/
theorem exists_pos_of_source_empty (M : FramedBordism X Z) (hX : X.carrier = ∅) :
    ∃ a > 0, ∀ q ∈ M.toSurface.carrier, a ≤ q.2.1 := by
  obtain ⟨δ, hδ, hl, -⟩ := M.exists_collar
  refine ⟨δ, hδ, fun q hq ↦ le_of_not_gt fun h ↦ ?_⟩
  have h' : q.2.2 ∈ X.carrier := (hl q h).1.1 hq
  simp [hX] at h'

/-- The turning of the sheet followed by `e` into turned lines followed by `e`. -/
def turnInAngle (k : ℤ) (q : SurfaceSpace) : ℝ :=
  rotationAngle k q * arcsProgress q.2.1

/-- The turning of turned lines after `c` back into the sheet. -/
def turnOutAngle (L : ℝ) (k : ℤ) (q : SurfaceSpace) : ℝ :=
  k * (2 * π) * arcsProgress (q.2.1 - L) + rotationAngle k q * (1 - arcsProgress (q.2.1 - L))

/-- The first angle is smooth. -/
theorem contDiff_turnInAngle (k : ℤ) : ContDiff ℝ ∞ (turnInAngle k) :=
  (contDiff_rotationAngle k).mul
    (contDiff_arcsProgress.comp (contDiff_fst.comp contDiff_snd))

/-- The second angle is smooth. -/
theorem contDiff_turnOutAngle (L : ℝ) (k : ℤ) : ContDiff ℝ ∞ (turnOutAngle L k) := by
  have h : ContDiff ℝ ∞ fun q : SurfaceSpace ↦ arcsProgress (q.2.1 - L) :=
    contDiff_arcsProgress.comp ((contDiff_fst.comp contDiff_snd).sub contDiff_const)
  exact (contDiff_const.mul h).add ((contDiff_rotationAngle k).mul (contDiff_const.sub h))

/-- The turns of a line, made between the times `L` and `L + 1`. -/
def shiftedTurn (L : ℝ) (k : ℤ) (x : ℝ × Ambient) : ℝ := lineTurn k (x.1 - L, x.2)

/-- The shifted turns are smooth. -/
theorem contDiff_shiftedTurn (L : ℝ) (k : ℤ) : ContDiff ℝ ∞ (shiftedTurn L k) :=
  (contDiff_lineTurn k).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)

/-- The shifted turns are whole outside the middle third of their unit of time. -/
theorem isWholeTurn_shiftedTurn {L : ℝ} {k : ℤ} {x : ℝ × Ambient}
    (h : x.1 < L + 1 / 3 ∨ L + 2 / 3 < x.1) : IsWholeTurn (shiftedTurn L k x) :=
  isWholeTurn_lineTurn (h.imp (fun h ↦ show x.1 - L < 1 / 3 by linarith)
    fun h ↦ show 2 / 3 < x.1 - L by linarith)

/-- The turns of a line are whole near the ends of a bordism longer than two thirds. -/
theorem isWholeNearEnds_lineTurn (N : FramedBordism X Z) (h : 2 / 3 < N.length) (k : ℤ) :
    N.IsWholeNearEnds (lineTurn k) :=
  ⟨1 / 3, 2 / 3, by norm_num, h, fun _ _ h ↦ isWholeTurn_lineTurn h⟩

/-- The shifted turns are whole near the ends of a bordism which reaches beyond them. -/
theorem isWholeNearEnds_shiftedTurn (N : FramedBordism X Z) {L : ℝ} (hL : 0 ≤ L)
    (h : L + 2 / 3 < N.length) (k : ℤ) : N.IsWholeNearEnds (shiftedTurn L k) :=
  ⟨L + 1 / 3, L + 2 / 3, by positivity, h, fun _ _ h ↦ isWholeTurn_shiftedTurn h⟩

/-- Turned lines followed by `e` are the lines followed by `e`, turned. -/
theorem turnedLine_comp (e : FramedBordism Y Z) (k : ℤ)
    (h : ((cylinder Y 1 zero_le_one).comp e).IsWholeNearEnds (lineTurn k)) :
    (turnedLine Y k).comp e =
      ((cylinder Y 1 zero_le_one).comp e).rotate (lineTurn k) (contDiff_lineTurn k).contDiffOn
        h := by
  refine rotate_comp (cylinder Y 1 zero_le_one) e _
    (isWholeNearEnds_lineTurn _ (show (2 / 3 : ℝ) < 1 by norm_num) k) _ h (fun x _ _ ↦ ?_)
    fun x _ h ↦ ?_
  · rw [sub_self]
    exact isWholeTurn_zero
  · have h' : 1 < x.1 := h
    exact isWholeTurn_lineTurn (Or.inr (by linarith))

/-- Turned lines after `c` are the lines after `c`, with shifted turns. -/
theorem comp_turnedLine (c : FramedBordism X Y) (k : ℤ)
    (h : (c.comp (cylinder Y 1 zero_le_one)).IsWholeNearEnds (shiftedTurn c.length k)) :
    c.comp (turnedLine Y k) = (c.comp (cylinder Y 1 zero_le_one)).rotate (shiftedTurn c.length k)
      (contDiff_shiftedTurn c.length k).contDiffOn h := by
  refine comp_rotate c (cylinder Y 1 zero_le_one) _
    (isWholeNearEnds_lineTurn _ (show (2 / 3 : ℝ) < 1 by norm_num) k) _ h
    (fun x _ h ↦ isWholeTurn_shiftedTurn (Or.inl (by linarith))) fun x _ _ ↦ ?_
  simp only [shiftedTurn, sub_self]
  exact isWholeTurn_zero

/-- Turned lines between `c` and `e` are the lines there, with shifted turns. -/
theorem comp_turnedLine_comp (c : FramedBordism X Y) (e : FramedBordism Y Z) (k : ℤ)
    (h : (c.comp ((cylinder Y 1 zero_le_one).comp e)).IsWholeNearEnds (shiftedTurn c.length k)) :
    c.comp ((turnedLine Y k).comp e) = (c.comp ((cylinder Y 1 zero_le_one).comp e)).rotate
      (shiftedTurn c.length k) (contDiff_shiftedTurn c.length k).contDiffOn h := by
  have hw := isWholeNearEnds_lineTurn ((cylinder Y 1 zero_le_one).comp e)
    (show (2 / 3 : ℝ) < 1 + e.length by linarith [e.length_nonneg]) k
  rw [turnedLine_comp e k hw]
  refine comp_rotate c ((cylinder Y 1 zero_le_one).comp e) _ hw _ h
    (fun x _ h ↦ isWholeTurn_shiftedTurn (Or.inl (by linarith))) fun x _ _ ↦ ?_
  simp only [shiftedTurn, sub_self]
  exact isWholeTurn_zero

/-- A closed bordism has no points near or beyond its ends, so every angle is whole there. -/
theorem exists_isWholeTurn_ends (M : FramedBordism X Z) (hX : X.carrier = ∅) (hZ : Z.carrier = ∅)
    (θ : SurfaceSpace → ℝ) : ∃ a b, 0 < a ∧
      ∀ q ∈ M.toSurface.carrier, (q.2.1 < a ∨ b < q.2.1) → IsWholeTurn (θ q) :=
  let ⟨a, b, ha, h⟩ := M.exists_ends_empty hX hZ
  ⟨a, b, ha, fun q hq hab ↦ absurd hab (h q hq)⟩

/-- The first angle at the place of the line after a length `L`. -/
def shiftedTurnInAngle (L : ℝ) (k : ℤ) (q : SurfaceSpace) : ℝ :=
  turnInAngle k (q.1, (q.2.1 - L, q.2.2))

/-- The shifted first angle is smooth. -/
theorem contDiff_shiftedTurnInAngle (L : ℝ) (k : ℤ) : ContDiff ℝ ∞ (shiftedTurnInAngle L k) :=
  (contDiff_turnInAngle k).comp
    (contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).sub contDiff_const).prodMk
      (contDiff_snd.comp contDiff_snd)))

/-- The sheet followed by `e` turns into turned lines followed by `e`, also after `c`. -/
theorem exists_turnIn (hX : X.carrier = ∅) (hZ : Z.carrier = ∅) (c : FramedBordism X Y)
    (e : FramedBordism Y Z) (k : ℤ) :
    ∃ (i : FramedTwoBordism ((cylinder Y 1 zero_le_one).comp e) ((turnedLine Y k).comp e))
      (A : FramedTwoBordism (c.comp ((cylinder Y 1 zero_le_one).comp e))
        (c.comp ((turnedLine Y k).comp e))),
      i.toSurface = ((cylinder Y 1 zero_le_one).comp e).turningSurface (turnInAngle k)
          (contDiff_turnInAngle k).contDiffOn ∧
        A.toSurface = (c.comp ((cylinder Y 1 zero_le_one).comp e)).turningSurface
          (shiftedTurnInAngle c.length k)
          (contDiff_shiftedTurnInAngle c.length k).contDiffOn ∧
        FramedTwoBordism.IsWhiskerLeft c i A := by
  set line := cylinder Y 1 zero_le_one
  set L := c.length
  set M := c.comp (line.comp e)
  have hwmid := isWholeNearEnds_lineTurn (line.comp e)
    (show (2 / 3 : ℝ) < 1 + e.length by linarith [e.length_nonneg]) k
  have hwM := isWholeNearEnds_shiftedTurn M c.length_nonneg
    (show L + 2 / 3 < L + (1 + e.length) by linarith [e.length_nonneg]) k
  have hQe := turnedLine_comp e k hwmid
  have hcQe := comp_turnedLine_comp c e k hwM
  obtain ⟨b, hb⟩ := (line.comp e).exists_le_of_target_empty hZ
  let i : FramedTwoBordism (line.comp e) ((turnedLine Y k).comp e) :=
    (line.comp e).turning (turnInAngle k) (contDiff_turnInAngle k).contDiffOn
      ⟨1 / 3, b, by norm_num, fun q hq h ↦ h.elim
        (fun h ↦ by rw [turnInAngle, arcsProgress_of_le h.le, mul_zero]; exact isWholeTurn_zero)
        fun h ↦ absurd h (not_lt.2 (hb q hq))⟩
      ⟨0, agreeOn_turningSurface_self _ fun q hq _ ↦ by
        rw [turnInAngle, rotationAngle_of_nonpos (le_of_lt hq), zero_mul]
        exact isWholeTurn_zero⟩
      ⟨1, hQe ▸ agreeOn_turningSurface _ _ hwmid fun q hq _ ↦ by
        rw [turnInAngle, rotationAngle_of_one_le (le_of_lt hq)]
        simpa [lineTurn] using isWholeTurn_zero⟩
  let A : FramedTwoBordism (c.comp (line.comp e)) (c.comp ((turnedLine Y k).comp e)) :=
    M.turning (shiftedTurnInAngle L k) (contDiff_shiftedTurnInAngle L k).contDiffOn
      (M.exists_isWholeTurn_ends hX hZ _)
      ⟨0, agreeOn_turningSurface_self _ fun q hq _ ↦ by
        simp only [shiftedTurnInAngle, turnInAngle]
        rw [rotationAngle_of_nonpos (q := (q.1, (q.2.1 - L, q.2.2))) (le_of_lt hq), zero_mul]
        exact isWholeTurn_zero⟩
      ⟨1, hcQe ▸ agreeOn_turningSurface _ _ hwM fun q hq _ ↦ by
        simp only [shiftedTurnInAngle, turnInAngle]
        rw [rotationAngle_of_one_le (q := (q.1, (q.2.1 - L, q.2.2))) (le_of_lt hq)]
        simpa [shiftedTurn, lineTurn, L] using isWholeTurn_zero⟩
  refine ⟨i, A, rfl, rfl, isWhiskerLeft_turning c (line.comp e) (contDiff_turnInAngle k).contDiffOn
    (contDiff_shiftedTurnInAngle L k).contDiffOn rfl rfl (η := 1 / 3) (by norm_num)
    (fun q _ h ↦ ?_) fun q _ _ ↦ ?_⟩
  · simp only [shiftedTurnInAngle, turnInAngle]
    rw [arcsProgress_of_le (by linarith), mul_zero]
    exact isWholeTurn_zero
  · simp only [shiftedTurnInAngle, sub_self, L]
    exact isWholeTurn_zero

/-- Turned lines after `c` turn back into the sheet, also followed by `e`. -/
theorem exists_turnOut (hX : X.carrier = ∅) (hZ : Z.carrier = ∅) (c : FramedBordism X Y)
    (e : FramedBordism Y Z) (k : ℤ) :
    ∃ (j : FramedTwoBordism (c.comp (turnedLine Y k)) (c.comp (cylinder Y 1 zero_le_one)))
      (B : FramedTwoBordism ((c.comp (turnedLine Y k)).comp e)
        ((c.comp (cylinder Y 1 zero_le_one)).comp e)),
      j.toSurface = (c.comp (cylinder Y 1 zero_le_one)).turningSurface
          (turnOutAngle c.length k) (contDiff_turnOutAngle c.length k).contDiffOn ∧
        B.toSurface = (c.comp ((cylinder Y 1 zero_le_one).comp e)).turningSurface
          (turnOutAngle c.length k) (contDiff_turnOutAngle c.length k).contDiffOn ∧
        FramedTwoBordism.IsWhiskerRight j e B := by
  set line := cylinder Y 1 zero_le_one
  set L := c.length
  set M := c.comp (line.comp e)
  have hwcl := isWholeNearEnds_shiftedTurn (c.comp line) c.length_nonneg
    (show L + 2 / 3 < L + 1 by linarith) k
  have hwM := isWholeNearEnds_shiftedTurn M c.length_nonneg
    (show L + 2 / 3 < L + (1 + e.length) by linarith [e.length_nonneg]) k
  have hcQ := comp_turnedLine c k hwcl
  have hcQe := comp_turnedLine_comp c e k hwM
  have hstep' : ∀ {q : SurfaceSpace}, L + 2 / 3 ≤ q.2.1 → arcsProgress (q.2.1 - L) = 1 :=
    fun h ↦ arcsProgress_of_ge (by linarith)
  obtain ⟨a, ha, hab⟩ := (c.comp line).exists_pos_of_source_empty hX
  let j : FramedTwoBordism (c.comp (turnedLine Y k)) (c.comp line) :=
    (c.comp line).turning (turnOutAngle L k) (contDiff_turnOutAngle L k).contDiffOn
      ⟨a, L + 2 / 3, ha, fun q hq h ↦ h.elim (fun h ↦ absurd h (not_lt.2 (hab q hq)))
        fun h ↦ by
          rw [turnOutAngle, hstep' h.le]
          exact ⟨k, by ring⟩⟩
      ⟨0, hcQ ▸ agreeOn_turningSurface _ _ hwcl fun q hq _ ↦ by
        rw [turnOutAngle, rotationAngle_of_nonpos (le_of_lt hq)]
        simpa [shiftedTurn, lineTurn, L] using isWholeTurn_zero⟩
      ⟨1, agreeOn_turningSurface_self _ fun q hq _ ↦ by
        rw [turnOutAngle, rotationAngle_of_one_le (le_of_lt hq)]
        exact ⟨k, by ring⟩⟩
  have hP : (c.comp (turnedLine Y k)).comp e =
      M.rotate (shiftedTurn L k) (contDiff_shiftedTurn L k).contDiffOn hwM := by
    rw [comp_assoc, hcQe]
  have hR : (c.comp line).comp e = M := c.comp_assoc line e
  let B : FramedTwoBordism ((c.comp (turnedLine Y k)).comp e) ((c.comp line).comp e) :=
    M.turning (turnOutAngle L k) (contDiff_turnOutAngle L k).contDiffOn
      (M.exists_isWholeTurn_ends hX hZ _)
      ⟨0, hP ▸ agreeOn_turningSurface _ _ hwM fun q hq _ ↦ by
        rw [turnOutAngle, rotationAngle_of_nonpos (le_of_lt hq)]
        simpa [shiftedTurn, lineTurn, L] using isWholeTurn_zero⟩
      ⟨1, hR ▸ agreeOn_turningSurface_self _ fun q hq _ ↦ by
        rw [turnOutAngle, rotationAngle_of_one_le (le_of_lt hq)]
        exact ⟨k, by ring⟩⟩
  refine ⟨j, B, rfl, rfl, ?_⟩
  refine isWhiskerRight_turning (c.comp line) e (contDiff_turnOutAngle L k).contDiffOn
    (contDiff_turnOutAngle L k).contDiffOn (P := c.comp (turnedLine Y k)) (Q := c.comp line)
    rfl rfl rfl
    (turningSurface_congr hR.symm (contDiff_turnOutAngle L k).contDiffOn
      (contDiff_turnOutAngle L k).contDiffOn) (η := 1 / 3) (by norm_num) (fun q _ h ↦ ?_)
    (fun q _ _ ↦ ?_) fun q _ h ↦ ?_
  · have h' : L + 1 - 1 / 3 < q.2.1 := h
    rw [turnOutAngle, hstep' (by linarith)]
    exact ⟨k, by ring⟩
  · rw [sub_self]
    exact isWholeTurn_zero
  · have h' : L + 1 - 1 / 3 < q.2.1 := h
    rw [turnOutAngle, hstep' (by linarith)]
    exact ⟨k, by ring⟩

/-- The sum of a turning in and a turning out, the latter three units of height later. -/
def turnMergeAngle (L : ℝ) (k : ℤ) (q : SurfaceSpace) : ℝ :=
  rotationAngle k q * arcsProgress (q.2.1 - L) +
    rotationAngle k (q.1 - 3, q.2) * (1 - arcsProgress (q.2.1 - L))

/-- The merged angle is smooth. -/
theorem contDiff_turnMergeAngle (L : ℝ) (k : ℤ) : ContDiff ℝ ∞ (turnMergeAngle L k) := by
  have h : ContDiff ℝ ∞ fun q : SurfaceSpace ↦ arcsProgress (q.2.1 - L) :=
    contDiff_arcsProgress.comp ((contDiff_fst.comp contDiff_snd).sub contDiff_const)
  exact ((contDiff_rotationAngle k).mul h).add (((contDiff_rotationAngle k).comp
    ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)).mul (contDiff_const.sub h))

/-- A closed bordism turned by the merged angle is equivalent to a uniform turning. -/
theorem exists_turnMerge (M : FramedBordism X Z) (hX : X.carrier = ∅) (hZ : Z.carrier = ∅)
    (L : ℝ) (k : ℤ) :
    ∃ U : FramedTwoBordism M M,
      U.toSurface = M.turningSurface (turnMergeAngle L k)
          (contDiff_turnMergeAngle L k).contDiffOn ∧
        U.IsEquivalent (M.rotation hX hZ k) := by
  obtain ⟨a', b', -, hM⟩ := M.exists_ends_empty hX hZ
  have hshift : ∀ {q : SurfaceSpace}, q.1 ≤ 3 → rotationAngle k (q.1 - 3, q.2) = 0 :=
    fun h ↦ rotationAngle_of_nonpos (sub_nonpos.2 h)
  have hshift' : ∀ {q : SurfaceSpace}, 4 ≤ q.1 → rotationAngle k (q.1 - 3, q.2) = k * (2 * π) :=
    fun h ↦ rotationAngle_of_one_le (le_sub_iff_add_le'.2 (by linarith))
  let U : FramedTwoBordism M M :=
    M.turning (turnMergeAngle L k) (contDiff_turnMergeAngle L k).contDiffOn
      (M.exists_isWholeTurn_ends hX hZ _)
      ⟨0, agreeOn_turningSurface_self _ fun q hq _ ↦ by
        have hq' : q.1 < 0 := hq
        simp only [turnMergeAngle]
        rw [rotationAngle_of_nonpos hq'.le, hshift (by linarith)]
        simpa using isWholeTurn_zero⟩
      ⟨4, agreeOn_turningSurface_self _ fun q hq _ ↦ by
        have hq' : 4 < q.1 := hq
        simp only [turnMergeAngle]
        rw [rotationAngle_of_one_le (show 1 ≤ q.1 by linarith), hshift' hq'.le]
        exact ⟨k, by ring⟩⟩
  refine ⟨U, rfl, isEquivalent_turning (K := Icc (0 : ℝ) 4 ×ˢ Icc a' b')
    (contDiff_turnMergeAngle L k).contDiffOn (contDiff_rotationAngle k).contDiffOn
    (isCompact_Icc.prod isCompact_Icc) fun q hq hqK ↦ ?_⟩
  have hs : q.1 ∉ Icc (0 : ℝ) 4 := fun hs ↦ hqK ⟨hs, by
    have h := hM q hq
    simp only [not_or, not_lt] at h
    exact h⟩
  simp only [turnMergeAngle]
  rcases lt_or_ge q.1 0 with h | h
  · rw [rotationAngle_of_nonpos h.le, hshift (by linarith)]
    ring
  · have h4 : 4 < q.1 := lt_of_not_ge fun h' ↦ hs ⟨h, h'⟩
    rw [rotationAngle_of_one_le (show 1 ≤ q.1 by linarith), hshift' h4.le]
    ring

/-- A uniform turning of `c ≫ line ≫ e` is the composite of two whiskered cylinders. -/
theorem exists_rotation_decomposition (hX : X.carrier = ∅) (hZ : Z.carrier = ∅)
    (c : FramedBordism X Y) (e : FramedBordism Y Z) (k : ℤ) :
    ∃ (i : FramedTwoBordism ((cylinder Y 1 zero_le_one).comp e) ((turnedLine Y k).comp e))
      (j : FramedTwoBordism (c.comp (turnedLine Y k)) (c.comp (cylinder Y 1 zero_le_one)))
      (A : FramedTwoBordism (c.comp ((cylinder Y 1 zero_le_one).comp e))
        (c.comp ((turnedLine Y k).comp e)))
      (B : FramedTwoBordism ((c.comp (turnedLine Y k)).comp e)
        ((c.comp (cylinder Y 1 zero_le_one)).comp e))
      (U : FramedTwoBordism (c.comp ((cylinder Y 1 zero_le_one).comp e))
        (c.comp ((cylinder Y 1 zero_le_one).comp e))),
      i.toSurface = ((cylinder Y 1 zero_le_one).comp e).turningSurface (turnInAngle k)
          (contDiff_turnInAngle k).contDiffOn ∧
        j.toSurface = (c.comp (cylinder Y 1 zero_le_one)).turningSurface
          (turnOutAngle c.length k) (contDiff_turnOutAngle c.length k).contDiffOn ∧
        FramedTwoBordism.IsWhiskerLeft c i A ∧ FramedTwoBordism.IsWhiskerRight j e B ∧
        A.IsVertComp (B.copy (c.comp_assoc _ e) (c.comp_assoc _ e)) U ∧
        U.IsEquivalent ((c.comp ((cylinder Y 1 zero_le_one).comp e)).rotation hX hZ k) := by
  set L := c.length
  have hwM := isWholeNearEnds_shiftedTurn (c.comp ((cylinder Y 1 zero_le_one).comp e))
    c.length_nonneg (show L + 2 / 3 < L + (1 + e.length) by linarith [e.length_nonneg]) k
  have hcQe := comp_turnedLine_comp c e k hwM
  obtain ⟨i, A, hi, hA, hiA⟩ := exists_turnIn hX hZ c e k
  obtain ⟨j, B, hj, hB, hjB⟩ := exists_turnOut hX hZ c e k
  obtain ⟨U, hU, hUe⟩ := (c.comp ((cylinder Y 1 zero_le_one).comp e)).exists_turnMerge hX hZ L k
  have hshift : ∀ {q : SurfaceSpace}, q.1 ≤ 3 → rotationAngle k (q.1 - 3, q.2) = 0 :=
    fun h ↦ rotationAngle_of_nonpos (sub_nonpos.2 h)
  refine ⟨i, j, A, B, U, hi, hj, hiA, hjB, ?_, hUe⟩
  refine isVertComp_turning (c := 3) (k₁ := 1) (k₂ := 3)
    (contDiff_shiftedTurnInAngle L k).contDiffOn (contDiff_turnOutAngle L k).contDiffOn
    (contDiff_turnMergeAngle L k).contDiffOn hA
    ((FramedTwoBordism.copy_toSurface B _ _).trans hB) hU (by norm_num) ?_ ?_ ?_ ?_
  · rw [hA, congrArg FramedBordism.toSurface hcQe]
    exact agreeOn_turningSurface _ _ hwM fun q hq _ ↦ by
      simp only [shiftedTurnInAngle, turnInAngle]
      rw [rotationAngle_of_one_le (q := (q.1, (q.2.1 - L, q.2.2))) (le_of_lt hq)]
      simpa [shiftedTurn, lineTurn, L] using isWholeTurn_zero
  · rw [FramedTwoBordism.copy_toSurface, hB, congrArg FramedBordism.toSurface hcQe,
      translate_turningSurface _ ((contDiff_turnOutAngle L k).comp
        ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)).contDiffOn]
    exact agreeOn_turningSurface _ _ hwM fun q hq _ ↦ by
      simp only [turnOutAngle]
      rw [hshift (le_of_lt hq)]
      simpa [shiftedTurn, lineTurn, L] using isWholeTurn_zero
  · intro q _ hq
    simp only [turnMergeAngle, shiftedTurnInAngle, turnInAngle]
    rw [hshift (le_of_lt hq)]
    simpa [rotationAngle] using isWholeTurn_zero
  · intro q _ hq
    simp only [turnMergeAngle, turnOutAngle]
    rw [rotationAngle_of_one_le (le_of_lt hq)]
    simpa using isWholeTurn_zero

end FramedBordism

end CobordismLow
