import Canon.Lemmas.Braid.Homological.Conf.TwistFamily

/-!
# The pieces of the plane for rays below the standard punctures

A piece is an open set of the plane on which the branch `Braid.Config.rayLog` of the logarithm of
`∏_p (z - p)` is continuous, with a coordinate whose zero set is closed among the unmarked points of
the disc.  The pieces used for the intersection numbers with straight rays and for their images
under a half twist are: strips around straight rays, the two half strips beside the midpoint of two
neighbouring punctures with the straight or a curved ray, the disc of the two punctures with the
segment between them, windows with a curved ray, and cut regions.

## Main definitions and results

* `Braid.Config.Piece n`, `Braid.Config.stripPiece`, `Braid.Config.discPiece`.
* `Braid.Config.rayAngle n k`: the final angles used, next to `-π / 2`.
* `Braid.Config.between_mem_leftWindow`, `Braid.Config.between_mem_rightWindow`.
-/

open Complex Set Metric

namespace Braid

open LKCover

namespace Config

variable {n : ℕ}

/-- The points of the plane at which the sum over the punctures of `lowerLog (z - p)` is
continuous. -/
def rayDomain (n : ℕ) : Set ℂ :=
  {z | ∀ p ∈ standardPunctures n, ¬((z - (p : ℂ)).re = 0 ∧ 0 ≤ (z - (p : ℂ)).im)}

/-- The sum of the logarithms is continuous there. -/
theorem continuousOn_rayLog : ContinuousOn (rayLog n) (rayDomain n) :=
  continuousOn_finsetSum _ fun p hp z hz =>
    (ContinuousAt.comp (g := lowerLog) (f := fun w => w - (p : ℂ))
      (continuousAt_lowerLog (hz p hp)) (by fun_prop)).continuousWithinAt

/-- It is a logarithm of the product of the differences. -/
theorem exp_rayLog {z : ℂ} (hz : z ∈ rayDomain n) :
    exp (rayLog n z) = ∏ p ∈ standardPunctures n, (z - p) := by
  rw [rayLog, exp_sum]
  exact Finset.prod_congr rfl fun p hp => exp_lowerLog fun e => hz p hp (by simp [e])

/-- A point below the axis is in the domain. -/
theorem mem_rayDomain_of_im_neg {z : ℂ} (hz : z.im < 0) : z ∈ rayDomain n := by
  intro p hp h
  obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1
    (⟨p, hp, rfl⟩ : (p : ℂ) ∈ punctures (standardPunctures n))
  rw [← hj, sub_im, ofReal_im] at h
  linarith [h.2]

/-- An open set of the plane with a coordinate that has a closed zero set among the unmarked
points of the disc. -/
structure Piece (n : ℕ) where
  /-- A piece from its parts. -/
  ofData ::
  /-- The region. -/
  region : Set ℂ
  /-- It is open. -/
  isOpen_region : IsOpen region
  /-- The branch at the punctures is continuous on it. -/
  region_subset : region ⊆ rayDomain n
  /-- The coordinate. -/
  height : ℂ → ℝ
  /-- The coordinate is continuous. -/
  continuous_height : Continuous height
  /-- Its zero set in the region is closed among the unmarked points of the disc. -/
  isClosed_zero : IsClosed
    {z : UnmarkedPoint (standardPunctures n) | (z.1 : ℂ) ∈ region ∧ height z.1 = 0}

/-- A zero set is closed if it is cut out by a closed set of the plane. -/
theorem isClosed_zero_of {R C : Set ℂ} {f : ℂ → ℝ} (hC : IsClosed C)
    (h : ∀ z ∈ R, ‖z‖ ≤ 1 → f z = 0 → z ∈ C)
    (h' : ∀ z ∈ C, ‖z‖ ≤ 1 → z ∉ punctures (standardPunctures n) → z ∈ R ∧ f z = 0) :
    IsClosed {z : UnmarkedPoint (standardPunctures n) | (z.1 : ℂ) ∈ R ∧ f z.1 = 0} := by
  have e : {z : UnmarkedPoint (standardPunctures n) | (z.1 : ℂ) ∈ R ∧ f z.1 = 0} =
      (fun z : UnmarkedPoint (standardPunctures n) => (z.1 : ℂ)) ⁻¹' C :=
    Set.ext fun z => ⟨fun hz => h _ hz.1 (mem_closedBall_zero_iff.1 z.1.2) hz.2,
      fun hz => h' _ hz (mem_closedBall_zero_iff.1 z.1.2) z.2⟩
  rw [e]
  exact hC.preimage (continuous_subtype_val.comp continuous_subtype_val)

/-- A real point of the coordinate with absolute value one is a puncture. -/
theorem mem_punctures_of_twistCoord (i : Fin (n - 1)) {z : ℂ}
    (h : twistCoord n i z = -1 ∨ twistCoord n i z = 1) :
    z ∈ punctures (standardPunctures n) := by
  refine mem_punctures_standardPunctures.2 ?_
  rcases h with h | h
  · exact ⟨⟨i, by omega⟩, twistCoord_injective n i ((twistCoord_left n i).trans h.symm)⟩
  · exact ⟨⟨i + 1, by omega⟩, twistCoord_injective n i ((twistCoord_right n i).trans h.symm)⟩

/-- The open set on which the coordinate is within `5 / 2` of the imaginary axis. -/
def activeStrip (n i : ℕ) : Set ℂ :=
  {z | |(twistCoord n i z).re| < 5 / 2}

/-- It is open. -/
theorem isOpen_activeStrip (n i : ℕ) : IsOpen (activeStrip n i) :=
  isOpen_lt (continuous_re.comp (continuous_twistCoord n i)).abs continuous_const

/-- The final angle `-π / 2 + k τ / 8`, `τ` the tolerance. -/
noncomputable def rayAngle (n : ℕ) (k : ℝ) : ℝ :=
  -(Real.pi / 2) + k * (angleTol n / 8)

/-- The angles grow with the index. -/
theorem rayAngle_strictMono (n : ℕ) : StrictMono (rayAngle n) := fun a b h => by
  unfold rayAngle
  nlinarith [angleTol_pos n]

/-- The middle angle. -/
theorem rayAngle_zero (n : ℕ) : rayAngle n 0 = -(Real.pi / 2) := by
  simp [rayAngle]

/-- The angles with index up to eight are within the tolerance. -/
theorem rayAngle_bounds (n : ℕ) {k : ℝ} (h : -8 ≤ k) (h' : k ≤ 8) :
    -(Real.pi / 2) - angleTol n ≤ rayAngle n k ∧ rayAngle n k ≤ -(Real.pi / 2) + angleTol n := by
  unfold rayAngle
  constructor <;> nlinarith [angleTol_pos n]

/-- Hence they lie strictly between `-π` and `0`. -/
theorem rayAngle_mem (n : ℕ) {k : ℝ} (h : -8 ≤ k) (h' : k ≤ 8) :
    -Real.pi < rayAngle n k ∧ rayAngle n k < 0 := by
  have := rayAngle_bounds n h h'
  have := angleTol_lt n
  constructor <;> linarith

/-- The side of a point with respect to a left ray. -/
noncomputable def leftSide (n i : ℕ) (c : ℝ) (z : ℂ) : ℝ :=
  Ray.side (Ray.leftGraph c ‖twistCoord n i z‖) (twistCoord n i z)

/-- The side of a point with respect to a right ray. -/
noncomputable def rightSide (n i : ℕ) (c : ℝ) (z : ℂ) : ℝ :=
  Ray.side (Ray.rightGraph c ‖twistCoord n i z‖) (twistCoord n i z)

/-- The sides are continuous. -/
theorem continuous_leftSide (n i : ℕ) (c : ℝ) : Continuous (leftSide n i c) :=
  (Ray.continuous_side_norm (Ray.continuous_leftGraph c)).comp (continuous_twistCoord n i)

/-- The sides are continuous. -/
theorem continuous_rightSide (n i : ℕ) (c : ℝ) : Continuous (rightSide n i c) :=
  (Ray.continuous_side_norm (Ray.continuous_rightGraph c)).comp (continuous_twistCoord n i)

/-- The region of a window of left rays. -/
def leftRegion (n i : ℕ) (a b : ℝ) : Set ℂ :=
  {z | twistCoord n i z ∈ Ray.leftWindow a b} ∩ activeStrip n i

/-- The region of a window of right rays. -/
def rightRegion (n i : ℕ) (a b : ℝ) : Set ℂ :=
  {z | twistCoord n i z ∈ Ray.rightWindow a b} ∩ activeStrip n i

/-- The points on or between two left rays. -/
def leftBetween (n i : ℕ) (c₁ c₂ : ℝ) : Set ℂ :=
  {z | z.im ≤ 0 ∧ 1 ≤ ‖twistCoord n i z‖ ∧ 0 ≤ leftSide n i c₁ z ∧ leftSide n i c₂ z ≤ 0}

/-- The points on or between two right rays. -/
def rightBetween (n i : ℕ) (c₁ c₂ : ℝ) : Set ℂ :=
  {z | z.im ≤ 0 ∧ 1 ≤ ‖twistCoord n i z‖ ∧ 0 ≤ rightSide n i c₁ z ∧ rightSide n i c₂ z ≤ 0}

/-- The set between two left rays is closed. -/
theorem isClosed_leftBetween (n i : ℕ) (c₁ c₂ : ℝ) : IsClosed (leftBetween n i c₁ c₂) :=
  (isClosed_le continuous_im continuous_const).inter
    ((isClosed_le continuous_const (continuous_twistCoord n i).norm).inter
      ((isClosed_le continuous_const (continuous_leftSide n i c₁)).inter
        (isClosed_le (continuous_leftSide n i c₂) continuous_const)))

/-- The set between two right rays is closed. -/
theorem isClosed_rightBetween (n i : ℕ) (c₁ c₂ : ℝ) : IsClosed (rightBetween n i c₁ c₂) :=
  (isClosed_le continuous_im continuous_const).inter
    ((isClosed_le continuous_const (continuous_twistCoord n i).norm).inter
      ((isClosed_le continuous_const (continuous_rightSide n i c₁)).inter
        (isClosed_le (continuous_rightSide n i c₂) continuous_const)))

/-- Away from the punctures, between two rays means beyond the radius one and below the axis. -/
theorem im_neg_and_one_lt_of_between (i : Fin (n - 1)) {c₁ c₂ : ℝ} {z : ℂ}
    (h₁ : -Real.pi < c₁ ∧ c₁ < 0) (h₂ : -Real.pi < c₂ ∧ c₂ < 0)
    (hz : z ∈ leftBetween n i c₁ c₂ ∨ z ∈ rightBetween n i c₁ c₂)
    (hp : z ∉ punctures (standardPunctures n)) :
    (twistCoord n i z).im < 0 ∧ 1 < ‖twistCoord n i z‖ := by
  set u := twistCoord n i z with hu
  have him : z.im ≤ 0 := by rcases hz with h | h <;> exact h.1
  have hr : 1 ≤ ‖u‖ := by rcases hz with h | h <;> exact h.2.1
  have hpu : u ≠ 1 ∧ u ≠ -1 :=
    ⟨fun e => hp (mem_punctures_of_twistCoord i (Or.inr e)),
      fun e => hp (mem_punctures_of_twistCoord i (Or.inl e))⟩
  have hneg : u.im < 0 := by
    rcases eq_or_lt_of_le him with h0 | h0
    · exfalso
      have h0' : u.im = 0 := by rw [hu, twistCoord_im, h0, zero_mul]
      have habs : 1 < |u.re| := by
        rw [← Ray.norm_eq_abs_re h0']
        refine lt_of_le_of_ne hr fun e => ?_
        rcases Ray.eq_or_eq_of_im_zero h0' ((Ray.norm_eq_abs_re h0').symm.trans e.symm) with h | h
        exacts [hpu.1 h, hpu.2 h]
      have hr' : 1 < ‖u‖ := by rwa [Ray.norm_eq_abs_re h0']
      rcases hz with h | h
      · have e1 := h.2.2.1
        have e2 := h.2.2.2
        simp only [leftSide, ← hu, Ray.side_of_im_zero h0'] at e1 e2
        have s1 := Ray.sin_leftGraph_neg h₁.1 h₁.2 hr'
        have s2 := Ray.sin_leftGraph_neg h₂.1 h₂.2 hr'
        rcases lt_abs.1 habs with h3 | h3 <;> nlinarith
      · have e1 := h.2.2.1
        have e2 := h.2.2.2
        simp only [rightSide, ← hu, Ray.side_of_im_zero h0'] at e1 e2
        have s1 := Ray.sin_rightGraph_neg h₁.1 h₁.2 hr'
        have s2 := Ray.sin_rightGraph_neg h₂.1 h₂.2 hr'
        rcases lt_abs.1 habs with h3 | h3 <;> nlinarith
    · exact (twistCoord_im_neg_iff n i z).2 h0
  refine ⟨hneg, lt_of_le_of_ne hr fun e => ?_⟩
  rcases hz with h | h
  · have e2 := h.2.2.2
    simp only [leftSide, ← hu, ← e, Ray.leftGraph_of_le_one _ le_rfl, Ray.side_eq, Real.cos_neg,
      Real.cos_pi, Real.sin_neg, Real.sin_pi] at e2
    linarith
  · have e1 := h.2.2.1
    simp only [rightSide, ← hu, ← e, Ray.rightGraph_of_le_one _ le_rfl, Ray.side_eq,
      Real.cos_zero, Real.sin_zero] at e1
    linarith

/-- A point between two left rays lies in every wider window. -/
theorem between_mem_leftWindow (i : Fin (n - 1)) {a b c₁ c₂ : ℝ} (ha : -Real.pi ≤ a)
    (hac : a < c₁) (hc₁ : c₁ < 0) (hc₂ : -Real.pi < c₂) (hcb : c₂ < b) (hb : b ≤ 0) {z : ℂ}
    (hz : z ∈ leftBetween n i c₁ c₂) (hp : z ∉ punctures (standardPunctures n)) :
    twistCoord n i z ∈ Ray.leftWindow a b := by
  obtain ⟨him, hr⟩ := im_neg_and_one_lt_of_between i ⟨ha.trans_lt hac, hc₁⟩
    ⟨hc₂, hcb.trans_le hb⟩ (Or.inl hz) hp
  set u := twistCoord n i z with hu
  have e1 := hz.2.2.1
  have e2 := hz.2.2.2
  simp only [leftSide, ← hu] at e1 e2
  have g1 := Ray.leftGraph_mem (ha.trans hac.le) ‖u‖
  have g2 := Ray.leftGraph_mem hc₂.le ‖u‖
  have ga := Ray.leftGraph_mem ha ‖u‖
  have gb := Ray.leftGraph_mem (hc₂.le.trans hcb.le) ‖u‖
  rw [Ray.side_nonneg_iff g1.1 (by linarith) him] at e1
  rw [Ray.side_nonpos_iff g2.1 (by linarith) him] at e2
  refine ⟨him, hr, ?_, ?_⟩
  · rw [Ray.side_pos_iff ga.1 (by linarith) him]
    exact (Ray.leftGraph_lt hac hr).trans_le e1
  · rw [Ray.side_neg_iff gb.1 (by linarith) him]
    exact e2.trans_lt (Ray.leftGraph_lt hcb hr)

/-- A point between two right rays lies in every wider window. -/
theorem between_mem_rightWindow (i : Fin (n - 1)) {a b c₁ c₂ : ℝ} (ha : -Real.pi ≤ a)
    (hac : a < c₁) (hc₁ : c₁ < 0) (hc₂ : -Real.pi < c₂) (hcb : c₂ < b) (hb : b ≤ 0) {z : ℂ}
    (hz : z ∈ rightBetween n i c₁ c₂) (hp : z ∉ punctures (standardPunctures n)) :
    twistCoord n i z ∈ Ray.rightWindow a b := by
  obtain ⟨him, hr⟩ := im_neg_and_one_lt_of_between i ⟨ha.trans_lt hac, hc₁⟩
    ⟨hc₂, hcb.trans_le hb⟩ (Or.inr hz) hp
  set u := twistCoord n i z with hu
  have e1 := hz.2.2.1
  have e2 := hz.2.2.2
  simp only [rightSide, ← hu] at e1 e2
  have g1 := Ray.rightGraph_mem hc₁.le ‖u‖
  have g2 := Ray.rightGraph_mem (hcb.le.trans hb) ‖u‖
  have ga := Ray.rightGraph_mem (hac.le.trans hc₁.le) ‖u‖
  have gb := Ray.rightGraph_mem hb ‖u‖
  rw [Ray.side_nonneg_iff (by linarith) g1.2 him] at e1
  rw [Ray.side_nonpos_iff (by linarith) g2.2 him] at e2
  refine ⟨him, hr, ?_, ?_⟩
  · rw [Ray.side_pos_iff (by linarith) ga.2 him]
    exact (Ray.rightGraph_lt hac hr).trans_le e1
  · rw [Ray.side_neg_iff (by linarith) gb.2 him]
    exact e2.trans_lt (Ray.rightGraph_lt hcb hr)

/-- A window of right rays is the mirror image of one of left rays. -/
theorem mirror_mem_leftWindow {a b : ℝ} {u : ℂ} (h : u ∈ Ray.rightWindow a b) :
    Ray.mirror u ∈ Ray.leftWindow (-Real.pi - b) (-Real.pi - a) := by
  obtain ⟨him, hr, h1, h2⟩ := h
  refine ⟨by rwa [Ray.mirror_im], by rwa [Ray.norm_mirror], ?_, ?_⟩ <;>
    rw [Ray.norm_mirror, Ray.side_mirror, ← Ray.neg_pi_sub_rightGraph, sub_sub_cancel]
  · linarith
  · linarith

/-- Inside the disc a point of a window of rays with final angles within the tolerance is in the
active strip. -/
theorem mem_activeStrip_of_window (i : Fin (n - 1)) {a b : ℝ}
    (ha : -(Real.pi / 2) - angleTol n ≤ a) (hb : b ≤ -(Real.pi / 2) + angleTol n) (hab : a ≤ b)
    {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h : twistCoord n i z ∈ Ray.leftWindow a b ∨ twistCoord n i z ∈ Ray.rightWindow a b) :
    z ∈ activeStrip n i := by
  rcases h with h | h
  · exact abs_re_lt_of_mem_leftWindow i.isLt ha hb hab hz h
  · have h1 := Ray.abs_re_le_of_mem_leftWindow (angleTol_pos n).le (angleTol_lt n)
      (a := -Real.pi - b) (b := -Real.pi - a) (by linarith) (by linarith) (by linarith)
      (mirror_mem_leftWindow h) ((Ray.norm_mirror _).trans_le (norm_twistCoord_le i.isLt hz))
    rw [Ray.mirror_re, abs_neg] at h1
    have h2 : 2 * ((n : ℝ) + 1) * angleTol n = 1 / 4 := by
      rw [angleTol]
      field_simp
      ring
    show |(twistCoord n i z).re| < 5 / 2
    linarith

/-! ### The pieces -/

/-- The strip around the straight ray below the puncture `j`. -/
noncomputable def stripPiece (j : Fin n) : Piece n where
  region := {z | z.im < 0 ∧ |z.re - standardCoord n j| * ((n : ℝ) + 1) < 1 / 2}
  isOpen_region := (isOpen_lt continuous_im continuous_const).inter
    (isOpen_lt ((continuous_re.sub continuous_const).abs.mul continuous_const) continuous_const)
  region_subset := fun _ h => mem_rayDomain_of_im_neg h.1
  height z := z.re - standardCoord n j
  continuous_height := continuous_re.sub continuous_const
  isClosed_zero := isClosed_zero_of (C := {z | z.im ≤ 0 ∧ z.re - standardCoord n j = 0})
    ((isClosed_le continuous_im continuous_const).inter
      (isClosed_eq (continuous_re.sub continuous_const) continuous_const))
    (fun _ hz _ h0 => ⟨hz.1.le, h0⟩) fun z hz _ hp => by
      refine ⟨⟨lt_of_le_of_ne hz.1 fun e => hp ?_, ?_⟩, hz.2⟩
      · exact mem_punctures_standardPunctures.2
          ⟨j, Complex.ext (by simp; linarith [hz.2]) (by simp [e])⟩
      · rw [hz.2]
        norm_num

variable (i : Fin (n - 1))

/-- The disc of the punctures `i`, `i + 1` with the segment between them. -/
noncomputable def discPiece : Piece n where
  region := {z | ‖twistCoord n i z‖ < 1}
  isOpen_region := isOpen_lt (continuous_twistCoord n i).norm continuous_const
  region_subset := fun z hz p hp h => by
    have hre : |(twistCoord n i z).re| < 1 := (abs_re_le_norm _).trans_lt hz
    have e := congrArg Complex.re (twistCoord_sub i z p)
    rw [re_mul_ofReal, sub_re, h.1, zero_mul, sub_eq_zero] at e
    rw [e] at hre
    rcases twistCoord_puncture i hp with (h' | h') | ⟨h', -⟩
    · simp [h'] at hre
    · simp [h'] at hre
    · linarith
  height z := z.im
  continuous_height := continuous_im
  isClosed_zero := isClosed_zero_of (C := {z | z.im = 0 ∧ ‖twistCoord n i z‖ ≤ 1})
    ((isClosed_eq continuous_im continuous_const).inter
      (isClosed_le (continuous_twistCoord n i).norm continuous_const))
    (fun _ hz _ h0 => ⟨h0, hz.le⟩) fun z hz _ hp => by
      refine ⟨lt_of_le_of_ne hz.2 fun e => hp ?_, hz.1⟩
      have h0 : (twistCoord n i z).im = 0 := by rw [twistCoord_im, hz.1, zero_mul]
      exact mem_punctures_of_twistCoord i
        (Ray.eq_or_eq_of_im_zero h0 ((Ray.norm_eq_abs_re h0).symm.trans e)).symm

/-- A window with a left ray. -/
noncomputable def leftPiece (a b c : ℝ) (ha : -(Real.pi / 2) - angleTol n ≤ a) (hac : a < c)
    (hcb : c < b) (hb : b ≤ -(Real.pi / 2) + angleTol n) : Piece n where
  region := leftRegion n i a b
  isOpen_region :=
    ((Ray.isOpen_leftWindow a b).preimage (continuous_twistCoord n i)).inter (isOpen_activeStrip n
        i)
  region_subset := fun _ h => mem_rayDomain_of_im_neg ((twistCoord_im_neg_iff n i _).1 h.1.1)
  height := leftSide n i c
  continuous_height := continuous_leftSide n i c
  isClosed_zero := isClosed_zero_of (isClosed_leftBetween n i c c)
    (fun z hz _ h0 => ⟨((twistCoord_im_neg_iff n i z).1 hz.1.1).le, hz.1.2.1.le, h0.ge, h0.le⟩)
    fun z hz hn hp => by
      have := angleTol_lt n
      have hm : twistCoord n i z ∈ Ray.leftWindow a b :=
        between_mem_leftWindow i (by linarith) hac (by linarith) (by linarith) hcb (by linarith)
          hz hp
      exact ⟨⟨hm, mem_activeStrip_of_window i ha hb (hac.le.trans hcb.le) hn (Or.inl hm)⟩,
        le_antisymm hz.2.2.2 hz.2.2.1⟩

/-- A window with a right ray. -/
noncomputable def rightPiece (a b c : ℝ) (ha : -(Real.pi / 2) - angleTol n ≤ a) (hac : a < c)
    (hcb : c < b) (hb : b ≤ -(Real.pi / 2) + angleTol n) : Piece n where
  region := rightRegion n i a b
  isOpen_region :=
    ((Ray.isOpen_rightWindow a b).preimage (continuous_twistCoord n i)).inter
      (isOpen_activeStrip n i)
  region_subset := fun _ h => mem_rayDomain_of_im_neg ((twistCoord_im_neg_iff n i _).1 h.1.1)
  height := rightSide n i c
  continuous_height := continuous_rightSide n i c
  isClosed_zero := isClosed_zero_of (isClosed_rightBetween n i c c)
    (fun z hz _ h0 => ⟨((twistCoord_im_neg_iff n i z).1 hz.1.1).le, hz.1.2.1.le, h0.ge, h0.le⟩)
    fun z hz hn hp => by
      have := angleTol_lt n
      have hm : twistCoord n i z ∈ Ray.rightWindow a b :=
        between_mem_rightWindow i (by linarith) hac (by linarith) (by linarith) hcb (by linarith)
          hz hp
      exact ⟨⟨hm, mem_activeStrip_of_window i ha hb (hac.le.trans hcb.le) hn (Or.inr hm)⟩,
        le_antisymm hz.2.2.2 hz.2.2.1⟩

end Config

end Braid
