import Canon.CobordismGeneral.Generation.Proofs.Models.MorseShape
import Canon.CobordismGeneral.Generation.Proofs.Models.Quadratic

/-!
# Quadratic models of Morse points of index `c`

Data of a quadratic model with a family of framings are Morse data when they are admissible, the
form and the rows have the shape of a Morse point with slope at each framing, and the labels
project to the framing.  The model of data with that shape is admissible when the window of the last
time is narrow against the gaps of the timed intervals: over a timed interval every vector of the
span takes the last time below the window.

## Main definitions

* `CobordismGeneral.Generation.QuadraticData.gap`, `QuadraticData.Separates`: narrow windows.
* `CobordismGeneral.Generation.QuadraticData.IsMorseData`.

## Main results

* `CobordismGeneral.Generation.QuadraticData.Separates.isAdmissible`: narrow windows give models.
-/

open Set Canon Canon.Bordism CobordismLow

noncomputable section

namespace CobordismGeneral.Generation.QuadraticData

variable {n c : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (n + 1) → ℕ} (X : QuadraticData n P k)

/-- The square of the distance of the centre to an interval. -/
def gap (p : P) (r : Fin (n + 1)) (j : Fin (k r + 1)) : ℝ :=
  min ((X.grid.lo r j p - X.centre p r) ^ 2) ((X.grid.hi r j p - X.centre p r) ^ 2)

/-- The gaps are continuous. -/
theorem continuous_gap (r : Fin (n + 1)) (j : Fin (k r + 1)) : Continuous fun p ↦ X.gap p r j :=
  (((X.grid.lo r j).continuous.sub ((continuous_apply r).comp X.centre.continuous)).pow 2).min
    (((X.grid.hi r j).continuous.sub ((continuous_apply r).comp X.centre.continuous)).pow 2)

variable {X} {θ : ∀ r, Fin (k r + 1) →o Fin 2}

/-- The gaps are positive. -/
theorem HasSlots.gap_pos (h : X.HasSlots θ) (p : P) (r : Fin (n + 1)) (j : Fin (k r + 1)) :
    0 < X.gap p r j := by
  refine lt_min (sq_pos_of_ne_zero ?_) (sq_pos_of_ne_zero ?_) <;> refine sub_ne_zero.2 fun e ↦ ?_
  · exact h.centre_notMem p r j ⟨e.le, e ▸ (X.grid.lo_lt_hi r j p).le⟩
  · exact h.centre_notMem p r j ⟨e ▸ (X.grid.lo_lt_hi r j p).le, e.ge⟩

/-- A time of an interval is at least the gap from the centre. -/
theorem HasSlots.gap_le (h : X.HasSlots θ) {p : P} {r : Fin (n + 1)} {j : Fin (k r + 1)} {x : ℝ}
    (hx : X.centre p r + x ∈ Icc (X.grid.lo r j p) (X.grid.hi r j p)) :
    X.gap p r j ≤ x ^ 2 := by
  rcases Fin.exists_fin_two.1 ⟨θ r j, rfl⟩ with e | e
  · have := h.hi_lt p r j e
    exact (min_le_right _ _).trans (sq_le_sq.2 (by
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith [hx.2])]
      linarith [hx.2]))
  · have := h.lt_lo p r j e
    exact (min_le_left _ _).trans (sq_le_sq.2 (by
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith [hx.1])]
      linarith [hx.1]))

variable (X) in
/-- At a parameter the window of the last time is narrow against the gaps of the timed intervals:
the values of the rows on the span, weighed by its depth, stay below the form weighed by the
gaps. -/
def SeparatesAt (B : C(P, FramingSpace c (n + 1))) (p : P) : Prop :=
  ∀ a, frameProjection (B p).1 a = a → ∀ (i : Fin n) j, morseStart n c ≤ i →
    (X.centre p (Fin.last n) - X.grid.lo (Fin.last n) 0 p) * X.rows p a i ^ 2 ≤
      -X.form p a a * X.gap p i.castSucc j

variable (X) in
/-- The window is narrow at all parameters. -/
def Separates (B : C(P, FramingSpace c (n + 1))) : Prop :=
  ∀ p, X.SeparatesAt B p

/-- Where the window is narrow the lower cuts are regular. -/
theorem SeparatesAt.regular {B : C(P, FramingSpace c (n + 1))} {p : P} (h : X.SeparatesAt B p)
    (hs : X.HasSlots θ) (hX : IsMorseShape (B p) (X.rows p) (X.form p)) {w : Coord (n + 1)}
    (hq : X.times (w, p) ∈ X.grid.span p) (i : Fin n) (j : Fin (k i.castSucc + 1))
    (hj : X.times (w, p) i.castSucc ∈ Icc (X.grid.lo i.castSucc j p) (X.grid.hi i.castSucc j p))
    (target : Coord (n + 1)) :
    ∃ v, ∀ r, i.castSucc ≤ r → profileDeriv X.rows 0 X.form (w, p) v r = target r := by
  rcases lt_or_ge (i : ℕ) (morseStart n c) with hi | hi
  · exact (hs.centre_notMem p i.castSucc j (by
      simpa [times_castSucc, hX.untimed w i hi] using hj)).elim
  have hc : c ≤ n := by
    by_contra hc
    rw [morseStart, if_neg hc] at hi
    omega
  by_cases hu : ∃ u, (∀ i', i.castSucc ≤ (i' : Fin n).castSucc → X.rows p u i' = 0) ∧
      X.form p w u + X.form p u w ≠ 0
  · obtain ⟨u, hu, hu'⟩ := hu
    refine exists_profileDeriv_eq (fun z ↦ ?_) hu (by rwa [profileDeriv_zero_last]) target
    obtain ⟨a, -, ha⟩ := hX.onto z
    exact ⟨a, fun i' hi' ↦ ha i' (hi.trans (Fin.castSucc_le_castSucc_iff.1 hi'))⟩
  · push Not at hu
    obtain ⟨a, ha, hT, hle⟩ := hX.le_span_value hc (w := w) fun u h0 ↦
      hu u fun i' hi' ↦ h0 i' (hi.trans (Fin.castSucc_le_castSucc_iff.1 hi'))
    rw [times_castSucc, ← hT] at hj
    have hx : X.rows p a i ≠ 0 := fun e ↦
      hs.centre_notMem p i.castSucc j (by simpa [e] using hj)
    have hneg := hX.neg_of_mem ha fun e ↦ hx (by simp [e])
    have hlow := (hq (Fin.last n)).1
    rw [times_last] at hlow
    have hdepth : -X.form p a a < X.centre p (Fin.last n) - X.grid.lo (Fin.last n) 0 p := by
      simp only at hlow
      linarith
    have := (mul_lt_mul_of_pos_right hdepth (sq_pos_of_ne_zero hx)).trans_le
      ((h a ha i j hi).trans (mul_le_mul_of_nonneg_left (hs.gap_le hj) (neg_nonneg.2 hneg.le)))
    exact (lt_irrefl _ this).elim

/-- The forms of the shape have no kernel and with the rows see every direction. -/
theorem _root_.CobordismGeneral.Generation.IsMorseShape.nondeg {B : FramingSpace c (n + 1)}
    {T : Coord (n + 1) →L[ℝ] Coord n}
    {H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ} (hX : IsMorseShape B T H) {u : Coord (n + 1)}
    (hu : T u = 0) (hf : H u u = 0) : u = 0 := by
  by_contra h0
  have := hX.kernel_definite (fun j _ ↦ congrFun hu j) h0
  rw [hf, mul_zero] at this
  exact lt_irrefl _ this

/-- **Narrow windows give models.** Data of Morse shape with slots and a narrow window are
admissible. -/
theorem Separates.isAdmissible {B : C(P, FramingSpace c (n + 1))} (h : X.Separates B)
    (hs : X.HasSlots θ) (hX : ∀ p, IsMorseShape (B p) (X.rows p) (X.form p)) :
    X.IsAdmissible θ where
  toHasSlots := hs
  nondeg p _ hu hf := (hX p).nondeg hu hf
  nondegenerate p _ hu := (hX p).nondegenerate hu
  regular := fun ⟨_, p⟩ hq i j hj target ↦ (h p).regular hs (hX p) hq i j hj target

variable (X) in
/-- The data of Morse points of index `c` with a slope, read by a family of framings. -/
structure IsMorseData (B : C(P, FramingSpace c (n + 1))) (θ : ∀ r, Fin (k r + 1) →o Fin 2) :
    Prop where
  /-- They are admissible. -/
  admissible : X.IsAdmissible θ
  /-- They have the shape of a Morse point with slope. -/
  shape : ∀ p, IsMorseShape (B p) (X.rows p) (X.form p)
  /-- The labels project to the framing. -/
  label : ∀ p (i : Fin c),
    frameProjection (B p).1 (X.label p (i.castLE (B p).le)) = (B p).1 i

/-- Data with narrow windows, of Morse shape and with labels over the framing are Morse data. -/
theorem Separates.isMorseData {B : C(P, FramingSpace c (n + 1))} (h : X.Separates B)
    (hs : X.HasSlots θ) (hX : ∀ p, IsMorseShape (B p) (X.rows p) (X.form p))
    (hL : ∀ p (i : Fin c), frameProjection (B p).1 (X.label p (i.castLE (B p).le)) = (B p).1 i) :
    X.IsMorseData B θ :=
  ⟨h.isAdmissible hs hX, hX, hL⟩

end CobordismGeneral.Generation.QuadraticData
