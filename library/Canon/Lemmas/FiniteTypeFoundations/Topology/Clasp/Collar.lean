/-
The collars of the two dug faces of a row of square clasps.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Sections

/-!
# The collars of the dug faces

The dug face of the square model, that is the face of the cube off the open tubes with the sides
of the tubes, is the level `0`.  Widening the tubes to the half width `5 + 5 s` and pushing the
face into the cube to the height `1 - 7/10 s` carries it to the level `s`, continuously for `s`
from slightly below `0` to slightly above `1`; the levels from `0` to `1` fill the shell.

## Main definitions

* `FiniteTypeFoundations.Clasp.collar`, `collarLevel`, `collarShell`.

## Main results

* `FiniteTypeFoundations.Clasp.collar_mem_collarLevel`, `exists_mem_collarLevel`: the levels.
* `FiniteTypeFoundations.Clasp.mem_closure_openSquares`: the sides are limits of the open tubes.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

/-- A point moved vertically to the height `z`. -/
def setHeight (q : Space) (z : ℝ) : Space :=
  q + (z - q 2) • vertical

theorem setHeight_apply (q : Space) (z : ℝ) :
    setHeight q z 0 = q 0 ∧ setHeight q z 1 = q 1 ∧ setHeight q z 2 = z := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [setHeight, vertical]

theorem setHeight_self (q : Space) : setHeight q (q 2) = q := by
  simp [setHeight]

theorem setHeight_setHeight (q : Space) (z z' : ℝ) :
    setHeight (setHeight q z) z' = setHeight q z' := by
  rw [setHeight, (setHeight_apply q z).2.2]
  simp [setHeight, add_assoc, ← add_smul]

theorem continuous_setHeight {X : Type*} [TopologicalSpace X] {f : X → Space} {z : X → ℝ}
    (hf : Continuous f) (hz : Continuous z) : Continuous fun x => setHeight (f x) (z x) :=
  hf.add ((hz.sub ((PiLp.continuous_apply 2 _ 2).comp hf)).smul continuous_const)

/-- The heights over a face, pinched from `b` to `c` above `1/5`. -/
def pushHeight (top : Bool) (b c : ℝ) (q : Space) : Space :=
  setHeight q (faceHeight top * pinch (1 / 5) b c (11 / 10) (faceHeight top * q 2))

theorem faceHeight_mul_self (top : Bool) (z : ℝ) :
    faceHeight top * (faceHeight top * z) = z := by
  cases top <;> simp [faceHeight]

theorem pushHeight_height (top : Bool) (b c : ℝ) (q : Space) :
    faceHeight top * pushHeight top b c q 2 =
      pinch (1 / 5) b c (11 / 10) (faceHeight top * q 2) := by
  rw [pushHeight, (setHeight_apply _ _).2.2, faceHeight_mul_self]

theorem pushHeight_pushHeight (top : Bool) {b c : ℝ} (hb : b ∈ Ioo (1 / 5 : ℝ) (11 / 10))
    (hc : c ∈ Ioo (1 / 5 : ℝ) (11 / 10)) (q : Space) :
    pushHeight top c b (pushHeight top b c q) = q := by
  conv_lhs => rw [pushHeight, pushHeight_height, pinch_pinch hb.1 hb.2 hc.1 hc.2,
    faceHeight_mul_self, pushHeight, setHeight_setHeight, setHeight_self]

/-- The parameter of a collar, clamped. -/
def collarTime (s : ℝ) : ℝ :=
  max (-(1 / 10)) (min (11 / 10) s)

/-- The half width of the tubes at the level `s`. -/
def collarWidth (s : ℝ) : ℝ :=
  5 + 5 * collarTime s

/-- The height of the face at the level `s`. -/
def collarHeight (s : ℝ) : ℝ :=
  min 1 (1 - 7 / 10 * collarTime s)

theorem collarTime_of_mem {s : ℝ} (hs : s ∈ Icc (-(1 / 10) : ℝ) (11 / 10)) : collarTime s = s := by
  rw [collarTime, min_eq_right hs.2, max_eq_right hs.1]

theorem collarWidth_mem (s : ℝ) : collarWidth s ∈ Icc (9 / 2 : ℝ) (21 / 2) := by
  have h0 : -(1 / 10) ≤ collarTime s := le_max_left _ _
  have h1 : collarTime s ≤ 11 / 10 := max_le (by norm_num) (min_le_left _ _)
  simp only [collarWidth, mem_Icc]
  constructor <;> linarith

theorem collarHeight_mem (s : ℝ) : collarHeight s ∈ Icc (23 / 100 : ℝ) 1 := by
  have h1 : collarTime s ≤ 11 / 10 := max_le (by norm_num) (min_le_left _ _)
  exact ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩

theorem collarWidth_mem_pinch (s : ℝ) : collarWidth s ∈ Icc (3 : ℝ) 11 :=
  ⟨by linarith [(collarWidth_mem s).1], by linarith [(collarWidth_mem s).2]⟩

theorem collarHeight_mem_pinch (s : ℝ) : collarHeight s ∈ Ioo (1 / 5 : ℝ) (11 / 10) :=
  ⟨by linarith [(collarHeight_mem s).1], by linarith [(collarHeight_mem s).2]⟩

/-- The collar of a dug face of the square model, at the level `s`. -/
def collar (g : ℕ) (top : Bool) (s : ℝ) (q : Space) : Space :=
  pushHeight top 1 (collarHeight s) (widenSlabs g top 5 (collarWidth s) q)

/-- The level `s` of the collar of a face: the face at its height off the tubes, with the sides of
the tubes below it. -/
def collarLevel (g : ℕ) (top : Bool) (s : ℝ) : Set Space :=
  {q | q ∈ standardCube ∧
    ((faceHeight top * q 2 = collarHeight s ∧ q ∉ openSquares g top (collarWidth s)) ∨
      (faceHeight top * q 2 ≤ collarHeight s ∧ q ∈ closedSquares g top (collarWidth s) ∧
        q ∉ openSquares g top (collarWidth s)))}

/-- The shell of a face: the levels from `0` to `1`. -/
def collarShell (g : ℕ) (top : Bool) : Set Space :=
  {q | q ∈ standardCube ∧ q ∉ openSquares g top 5 ∧
    (3 / 10 ≤ faceHeight top * q 2 ∨ q ∈ closedSquares g top 10)}

variable {g : ℕ} {top : Bool} {s s' : ℝ} {q : Space}

theorem collar_zero (q : Space) : collar g top 0 q = q := by
  have ht : collarTime 0 = 0 := collarTime_of_mem (by norm_num)
  simp [collar, collarWidth, collarHeight, ht, widenSlabs_self, pushHeight, pinch_self,
    faceHeight_mul_self, setHeight_self]

theorem continuous_collar : Continuous fun x : ℝ × Space => collar g top x.1 x.2 := by
  have ht : Continuous fun x : ℝ × Space => collarTime x.1 := by unfold collarTime; fun_prop
  have hw : Continuous fun x : ℝ × Space =>
      widenSlabs g top 5 (collarWidth x.1) x.2 :=
    Continuous.comp (g := fun y : (ℝ × ℝ) × Space => widenSlabs g top y.1.1 y.1.2 y.2)
      (f := fun x : ℝ × Space => (((5 : ℝ), collarWidth x.1), x.2)) continuous_widenSlabs
      ((continuous_const.prodMk
        (continuous_const.add (continuous_const.mul ht))).prodMk continuous_snd)
  have hh : Continuous fun x : ℝ × Space => collarHeight x.1 :=
    continuous_const.min (continuous_const.sub (continuous_const.mul ht))
  have hz : Continuous fun x : ℝ × Space =>
      faceHeight top * widenSlabs g top 5 (collarWidth x.1) x.2 2 :=
    continuous_const.mul ((PiLp.continuous_apply 2 _ 2).comp hw)
  have hp : Continuous fun x : ℝ × Space => faceHeight top * pinch (1 / 5) 1 (collarHeight x.1)
      (11 / 10) (faceHeight top * widenSlabs g top 5 (collarWidth x.1) x.2 2) :=
    continuous_const.mul (continuous_pinch (a := fun _ => (1 / 5 : ℝ)) (b := fun _ => (1 : ℝ))
      (d := fun _ => (11 / 10 : ℝ)) continuous_const continuous_const hh continuous_const hz
      (fun _ => by norm_num) fun _ => by norm_num)
  exact continuous_setHeight hw hp

/-- The inverse of a collar at a level. -/
def collarInv (g : ℕ) (top : Bool) (s : ℝ) (q : Space) : Space :=
  widenSlabs g top (collarWidth s) 5 (pushHeight top (collarHeight s) 1 q)

theorem collarInv_collar (s : ℝ) (q : Space) : collarInv g top s (collar g top s q) = q := by
  rw [collarInv, collar, pushHeight_pushHeight top (by norm_num) (collarHeight_mem_pinch s),
    widenSlabs_widenSlabs]

theorem collar_collarInv (s : ℝ) (q : Space) : collar g top s (collarInv g top s q) = q := by
  rw [collarInv, collar, widenSlabs_widenSlabs,
    pushHeight_pushHeight top (collarHeight_mem_pinch s) (by norm_num)]

theorem collar_injective (s : ℝ) : Function.Injective (collar g top s) :=
  Function.LeftInverse.injective (collarInv_collar s)

theorem hookDist_pushHeight {b c : ℝ} (hb : b ∈ Ioo (1 / 5 : ℝ) (11 / 10))
    (hc : c ∈ Ioo (1 / 5 : ℝ) (11 / 10)) (i : Fin g) (q : Space) :
    hookDist (hookView top i (pushHeight top b c q)) = hookDist (hookView top i q) := by
  refine hookDist_congr ?_ ?_ ?_
  · cases top <;> simp [hookView_apply, faceTurn, turnHalf_apply, chart_apply, handleCoord,
      pushHeight, (setHeight_apply _ _).1, (setHeight_apply _ _).2.1]
  · cases top <;> simp [hookView_apply, faceTurn, turnHalf_apply, chart_apply, handleCoord,
      pushHeight, (setHeight_apply _ _).1, (setHeight_apply _ _).2.1]
  rw [hookView_height, hookView_height, pushHeight_height]
  rcases le_or_gt (faceHeight top * q 2) (1 / 5) with h | h
  · exact Or.inl (by rw [pinch_of_le h hb.1])
  · refine Or.inr ⟨by linarith, ?_⟩
    have := (strictMono_pinch hb.1 hb.2 hc.1 hc.2) h
    rw [pinch_of_le le_rfl hb.1] at this
    linarith

/-- A collar carries the level `0` onto its level. -/
theorem collar_mem_collarLevel (s : ℝ) :
    collar g top s q ∈ collarLevel g top s ↔ q ∈ collarLevel g top 0 := by
  have ht : collarTime 0 = 0 := collarTime_of_mem (by norm_num)
  have hr := collarWidth_mem_pinch s
  have h0 : collarWidth 0 = 5 ∧ collarHeight 0 = 1 := by simp [collarWidth, collarHeight, ht]
  obtain ⟨hw, hh⟩ := h0
  set p := widenSlabs g top 5 (collarWidth s) q with hp
  obtain ⟨ho, hcl⟩ := widenSlabs_mem_squares (g := g) (top := top) (q := q)
    (show (5 : ℝ) ∈ Icc (3 : ℝ) 11 by norm_num) hr
  rw [← hp] at ho hcl
  have hcube : p ∈ standardCube ↔ q ∈ standardCube :=
    ⟨fun h => by rw [← widenSlabs_widenSlabs (g := g) (top := top) 5 (collarWidth s) q]
                 exact widenSlabs_mem_cube _ _ h, widenSlabs_mem_cube _ _⟩
  have hz : (faceHeight top * p 2 = 1 ↔ faceHeight top * q 2 = 1) ∧
      (faceHeight top * p 2 ≤ 1 ↔ faceHeight top * q 2 ≤ 1) := by
    obtain ⟨hp0, hn0⟩ := widenSlabs_height (g := g) (top := top) 5 (collarWidth s) q
    rw [← hp] at hp0 hn0
    rcases le_or_gt 0 (faceHeight top * q 2) with h | h
    · rw [hp0 h]; exact ⟨Iff.rfl, Iff.rfl⟩
    · have := hn0 h
      exact ⟨iff_of_false (by linarith) (by linarith), iff_of_true (by linarith) (by linarith)⟩
  have hm := strictMono_pinch (show (1 / 5 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 11 / 10 by norm_num)
    (collarHeight_mem_pinch s).1 (collarHeight_mem_pinch s).2
  have hk : pinch (1 / 5) 1 (collarHeight s) (11 / 10) (1 : ℝ) = collarHeight s :=
    pinch_apply_knot (by norm_num) (by norm_num)
  have hneg : pinch (1 / 5) 1 (collarHeight s) (11 / 10) (-1 : ℝ) = -1 := pinch_of_le (by norm_num) (by norm_num)
  have hd := fun i => hookDist_pushHeight (g := g) (top := top)
    (show (1 : ℝ) ∈ Ioo (1 / 5 : ℝ) (11 / 10) by norm_num) (collarHeight_mem_pinch s) i p
  have e := pushHeight_height top 1 (collarHeight s) p
  have hopen : ∀ r, pushHeight top 1 (collarHeight s) p ∈ openSquares g top r ↔ p ∈ openSquares g top r :=
    fun r => exists_congr fun i => by rw [hd i]
  have hclosed : ∀ r, pushHeight top 1 (collarHeight s) p ∈ closedSquares g top r ↔ p ∈ closedSquares g top r :=
    fun r => exists_congr fun i => by rw [hd i]
  obtain ⟨e0, e1, -⟩ :=
    setHeight_apply p (faceHeight top * pinch (1 / 5) 1 (collarHeight s) (11 / 10) (faceHeight top * p 2))
  have hlow : -1 ≤ pinch (1 / 5) 1 (collarHeight s) (11 / 10) (faceHeight top * p 2) ↔
      -1 ≤ faceHeight top * p 2 := by
    have := hm.le_iff_le (a := (-1 : ℝ)) (b := faceHeight top * p 2)
    rwa [hneg] at this
  have hin : pinch (1 / 5) 1 (collarHeight s) (11 / 10) (faceHeight top * p 2) ≤ collarHeight s →
      (pushHeight top 1 (collarHeight s) p ∈ standardCube ↔ p ∈ standardCube) := fun hle => by
    have h1 : faceHeight top * p 2 ≤ 1 := hm.le_iff_le.1 (hle.trans hk.ge)
    show |_| ≤ 1 ∧ |_| ≤ 1 ∧ |_| ≤ 1 ↔ |_| ≤ 1 ∧ |_| ≤ 1 ∧ |_| ≤ 1
    rw [show pushHeight top 1 (collarHeight s) p 0 = p 0 from e0, show pushHeight top 1 (collarHeight s) p 1 = p 1 from e1,
      ← abs_faceHeight_mul (top := top) (z := pushHeight top 1 (collarHeight s) p 2), e,
      ← abs_faceHeight_mul (top := top) (z := p 2), abs_le, abs_le, abs_le, abs_le, hlow]
    simp only [h1, hle.trans (collarHeight_mem s).2, and_true]
  simp only [collarLevel, collar, mem_ofPred_eq, ← hp, e, hopen, hclosed, ho, hcl, hw, hh]
  constructor
  · rintro ⟨hq, (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)⟩
    · replace h1 := hm.injective (h1.trans hk.symm)
      exact ⟨hcube.1 ((hin (by rw [h1, hk])).1 hq), Or.inl ⟨hz.1.1 h1, h2⟩⟩
    · refine ⟨hcube.1 ((hin h1).1 hq), Or.inr ⟨hz.2.1 ?_, h2, h3⟩⟩
      exact hm.le_iff_le.1 (h1.trans hk.ge)
  · rintro ⟨hq, (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)⟩
    · have h1' := hz.1.2 h1
      exact ⟨(hin (by rw [h1', hk])).2 (hcube.2 hq), Or.inl ⟨by rw [h1', hk], h2⟩⟩
    · have h1' : pinch (1 / 5) 1 (collarHeight s) (11 / 10) (faceHeight top * p 2) ≤ collarHeight s := by
        exact (hm.monotone (hz.2.2 h1)).trans hk.le
      exact ⟨(hin h1').2 (hcube.2 hq), Or.inr ⟨h1', h2, h3⟩⟩

theorem image_collar_collarLevel (s : ℝ) :
    collar g top s '' collarLevel g top 0 = collarLevel g top s := by
  refine Subset.antisymm (image_subset_iff.2 fun q hq => (collar_mem_collarLevel s).2 hq)
    fun q hq => ⟨collarInv g top s q, (collar_mem_collarLevel s).1 ?_, collar_collarInv s q⟩
  rwa [collar_collarInv]

/-- The levels from `0` to `1` are disjoint. -/
theorem eq_of_mem_collarLevel (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : q ∈ collarLevel g top s) (h' : q ∈ collarLevel g top s') : s = s' := by
  wlog hle : s ≤ s' generalizing s s'
  · exact (this hs' hs h' h (le_of_not_ge hle)).symm
  by_contra hne
  have hlt : s < s' := lt_of_le_of_ne hle hne
  have e : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      collarHeight s = 1 - 7 / 10 * s ∧ collarWidth s = 5 + 5 * s := fun {s} hs => by
    have ht : collarTime s = s := collarTime_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [collarHeight, collarWidth, ht, and_true]
    exact min_eq_right (by linarith [hs.1])
  obtain ⟨e1, e2⟩ := e hs
  obtain ⟨e1', e2'⟩ := e hs'
  obtain ⟨-, ⟨hz, -⟩ | ⟨-, hc, -⟩⟩ := h
  · obtain ⟨-, ⟨hz', -⟩ | ⟨hz', -⟩⟩ := h' <;> linarith
  · have ho := closedSquares_subset_openSquares
      (show collarWidth s < collarWidth s' by linarith) hc
    obtain ⟨-, ⟨-, hn⟩ | ⟨-, -, hn⟩⟩ := h' <;> exact hn ho

theorem collarLevel_subset_collarShell (hs : s ∈ Icc (0 : ℝ) 1) :
    collarLevel g top s ⊆ collarShell g top := by
  have ht : collarTime s = s := collarTime_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h5 : 5 ≤ collarWidth s := by rw [collarWidth, ht]; linarith [hs.1]
  have h10 : collarWidth s ≤ 10 := by rw [collarWidth, ht]; linarith [hs.2]
  have hh : 3 / 10 ≤ collarHeight s := by
    rw [collarHeight, ht]; exact le_min (by norm_num) (by linarith [hs.2])
  rintro q ⟨hq, ⟨hz, hn⟩ | ⟨-, hc, hn⟩⟩ <;> refine ⟨hq, fun h => hn (openSquares_mono h5 h), ?_⟩
  exacts [Or.inl (hh.trans hz.ge), Or.inr (closedSquares_mono h10 hc)]

/-- The levels from `0` to `1` fill the shell. -/
theorem exists_mem_collarLevel (hq : q ∈ collarShell g top) :
    ∃ s ∈ Icc (0 : ℝ) 1, q ∈ collarLevel g top s := by
  obtain ⟨hcube, h5, h⟩ := hq
  have hz := (abs_le.1 (abs_faceHeight_mul (top := top) (z := q 2) ▸ hcube.2.2)).2
  have hval : ∀ s ∈ Icc (0 : ℝ) 1,
      collarHeight s = 1 - 7 / 10 * s ∧ collarWidth s = 5 + 5 * s := fun s hs => by
    have ht : collarTime s = s := collarTime_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [collarHeight, collarWidth, ht, and_true]
    exact min_eq_right (by linarith [hs.1])
  set s₂ := (1 - faceHeight top * q 2) / (7 / 10) with hs₂
  have h2 : 0 ≤ s₂ := div_nonneg (by linarith) (by norm_num)
  have e2 : 7 / 10 * s₂ = 1 - faceHeight top * q 2 := by rw [hs₂]; ring
  by_cases hc : q ∈ closedSquares g top 10
  · obtain ⟨i, hi⟩ := hc
    set δ := hookDist (hookView top i q) with hδ
    have hlo : 5 ≤ δ := not_lt.1 fun h => h5 ⟨i, h⟩
    have hout : ∀ r ≤ δ, q ∉ openSquares g top r := fun r hr ⟨j, hj⟩ => by
      obtain rfl := eq_of_hookDist (top := top) (top' := top) (i := i) (j := j)
        (by linarith) (by linarith)
      linarith
    rcases le_total ((δ - 5) / 5) s₂ with hle | hle
    · have hs : (δ - 5) / 5 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      obtain ⟨eh, ew⟩ := hval _ hs
      refine ⟨_, hs, hcube, Or.inr ⟨?_, ⟨i, ?_⟩, hout _ ?_⟩⟩ <;> linarith
    · have hs : s₂ ∈ Icc (0 : ℝ) 1 := ⟨h2, by linarith⟩
      obtain ⟨eh, ew⟩ := hval _ hs
      exact ⟨_, hs, hcube, Or.inl ⟨by linarith, hout _ (by linarith)⟩⟩
  · have hs : s₂ ∈ Icc (0 : ℝ) 1 := ⟨h2, by
      have := h.resolve_right hc; linarith⟩
    obtain ⟨eh, ew⟩ := hval _ hs
    refine ⟨_, hs, hcube, Or.inl ⟨by linarith, fun ho => hc ?_⟩⟩
    exact closedSquares_mono (by linarith [hs.2]) (openSquares_subset_closedSquares ho)

/-- A point of a level is a limit of the nearby levels. -/
theorem mem_closure_of_collarLevel {A : Set ℝ} {S : Set Space} (hA : s ∈ closure A)
    (hS : ∀ a ∈ A, collarLevel g top a ⊆ S) (hq : q ∈ collarLevel g top s) : q ∈ closure S := by
  rw [← image_collar_collarLevel] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  exact map_mem_closure (f := fun a => collar g top a p)
    (Continuous.comp (g := fun x : ℝ × Space => collar g top x.1 x.2) (f := fun a : ℝ => (a, p))
      continuous_collar (continuous_id.prodMk continuous_const)) hA
    fun a ha => hS a ha ((collar_mem_collarLevel a).2 hp)

/-- **The sides of the square tubes are limits of the open tubes.** -/
theorem mem_closure_openSquares (hq : q ∈ standardCube) (hc : q ∈ closedSquares g top 5) :
    q ∈ closure (standardCube ∩ openSquares g top 5) := by
  by_cases ho : q ∈ openSquares g top 5
  · exact subset_closure ⟨hq, ho⟩
  rw [← collar_zero (g := g) (top := top) q]
  have h0 : (0 : ℝ) ∈ closure (Ioo (-(1 / 10)) 0) := by
    rw [closure_Ioo (by norm_num)]; norm_num
  refine map_mem_closure (f := fun a => collar g top a q)
    (Continuous.comp (g := fun x : ℝ × Space => collar g top x.1 x.2) (f := fun a : ℝ => (a, q))
      continuous_collar (continuous_id.prodMk continuous_const)) h0
    fun s hs => ?_
  obtain ⟨hs0, hs1⟩ := hs
  have ht : collarTime s = s := collarTime_of_mem ⟨hs0.le, by linarith⟩
  have hh : collarHeight s = 1 := by rw [collarHeight, ht, min_eq_left (by linarith)]
  have e : collar g top s q = widenSlabs g top 5 (collarWidth s) q := by
    rw [collar, hh, pushHeight, pinch_self, faceHeight_mul_self, setHeight_self]
  show collar g top s q ∈ _
  rw [e]
  refine ⟨widenSlabs_mem_cube _ _ hq, closedSquares_subset_openSquares
    (show collarWidth s < 5 by rw [collarWidth, ht]; linarith) ?_⟩
  exact (widenSlabs_mem_squares (by norm_num) (collarWidth_mem_pinch s)).2.2 hc

/-- A level is away from the closed tubes of the other face. -/
theorem collarLevel_notMem_not (hq : q ∈ collarLevel g top s) :
    q ∉ closedSquares g (!top) 14 := by
  refine notMem_closedSquares_not ?_
  obtain ⟨-, ⟨hz, -⟩ | ⟨-, hc, -⟩⟩ := hq
  · exact Or.inl (by linarith [(collarHeight_mem s).1])
  · exact Or.inr (closedSquares_mono (by linarith [(collarWidth_mem s).2]) hc)

/-- On the walls of the cube a collar is vertical. -/
theorem collar_of_wall (hq : max |q 0| |q 1| = 1) :
    collar g top s q = setHeight q (faceHeight top *
      pinch (1 / 5) 1 (collarHeight s) (11 / 10) (faceHeight top * q 2)) := by
  rw [collar, widenSlabs_of_far fun i => le_of_not_gt fun hd => ?_]
  · rfl
  obtain ⟨h0, h1⟩ := abs_lt_one_of_hookDist hd.le
  linarith [max_lt h0 h1]

end Clasp

end FiniteTypeFoundations

end
