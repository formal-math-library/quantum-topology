import Canon.Bordism.Higher.FoldedStrip
import Canon.Bordism.Higher.SignedPoint

/-!
# Tests of the folded strips, the cap and the saddle

The faces that must be empty are computed with the structure maps of the space of bordisms.  Over
their other ends the strips consist of two sheets framed exactly by `(dx, dy)` and `(dx, -dy)`
for odd windings, the second being the half turn of the framing of the `−` point.  The images
of the coordinate vectors along and across a strip are followed at every height, so that the
angle is `α π`, respectively `β π`, and different windings give different strips.

The cap and the saddle are compared with the strips: at a point of the right half of the cap, or
of the left half of the saddle, the straight path from the flat framing to the framing of `ev(1)`
at the same height and `y` never degenerates, and likewise for the other halves and `coev(1)`;
with `ev(-1)` or `coev(-1)` the path degenerates at the fold, on the cap and on the target of the
saddle.  Over the first interval in `y` the saddle has two sheets, whose framings are joined by
straight paths to `(dx, dy)` and `(dx, -dy)`.
-/

namespace HigherBord.FoldedStripSanity

open CategoryTheory Opposite Bundle Simplicial

open scoped Real

/-- The triples of a point, a tangent vector and its image that make up the graph of a framed
surface in `ℝ^∞ × ℝ^2`. -/
abbrev Triple : Type :=
  GraphInf (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 2 0

/-- The height of the point of a triple. -/
def height (z : Triple) : ℝ := z.1.1.1 0

/-- A box coordinate of the point of a triple. -/
def coord (z : Triple) (i : Fin 2) : ℝ := z.1.1.2.1 i

/-- The vertical component of the tangent vector of a triple. -/
def dHeight (z : Triple) : ℝ := z.1.2.1 0

/-- A box component of the tangent vector of a triple. -/
def dCoord (z : Triple) (i : Fin 2) : ℝ := z.1.2.2 i

/-- A coordinate of the image of the tangent vector of a triple. -/
def image (z : Triple) (i : Fin 2) : ℝ := (z.2.2 : EuclideanSpace ℝ (Fin 2)) i

section General

variable {k : Fin 2 → ℕ} {I : ∀ i : Fin 2, IntSimplex (k i) 0} {a b e f : ℝ}
  {h : CutsOutSurface I (foldQuadric a b e f)}
  {L : levelSurface I (foldQuadric a b e f) →
    ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)}
  {hL : ∀ (x : levelSurface I (foldQuadric a b e f)) u,
    fderiv ℝ (foldQuadric a b e f) (x.1.1, x.1.2.1) u = 0 → L x u = 0 → u = 0}
  {hc : Continuous fun p : levelSurface I (foldQuadric a b e f) ×
    ((Fin 1 → ℝ) × (Fin 2 → ℝ)) => L p.1 p.2}

/-- What a triple of a framed quadric satisfies. -/
theorem exists_of_mem {z : Triple}
    (hz : z ∈ (StrSimplex.levelSurface I (foldQuadric a b e f) h L hL hc).graphInf) :
    ∃ (x : Total 1 2 0) (u : (Fin 1 → ℝ) × (Fin 2 → ℝ))
      (hx : x ∈ levelSurface I (foldQuadric a b e f)),
      (x.1 0 = height z ∧ ∀ i, x.2.1 i = coord z i) ∧
      (u.1 0 = dHeight z ∧ ∀ i, u.2 i = dCoord z i) ∧
      (∀ i, L ⟨x, hx⟩ u i = image z i) ∧ x.2 ∈ boxFamily I ∧
      a * (height z - 1 / 2) ^ 2 + b * (coord z 0 - 1 / 2) ^ 2 - e * (coord z 0 - 1 / 2) -
        f * (coord z 1 - 1 / 2) = 0 ∧
      2 * a * (height z - 1 / 2) * dHeight z + (2 * b * (coord z 0 - 1 / 2) - e) * dCoord z 0 -
        f * dCoord z 1 = 0 := by
  obtain ⟨x, u, hx, hu, rfl⟩ := (StrSimplex.mem_graphInf_levelSurface h L hL hc z).1 hz
  rw [fderiv_foldQuadric] at hu
  have hh : x.1 0 = extendZero 1 x.1 0 := by simp [extendZero]
  have hdh : u.1 0 = extendZero 1 u.1 0 := by simp [extendZero]
  refine ⟨x, u, hx, ⟨hh, fun _ => rfl⟩, ⟨hdh, fun _ => rfl⟩, fun _ => rfl, hx.2, ?_, ?_⟩
  · have h0 : foldQuadric a b e f (x.1, x.2.1) = 0 := hx.1
    simp only [foldQuadric] at h0
    show a * (extendZero 1 x.1 0 - 1 / 2) ^ 2 + _ - _ - _ = _
    rw [← hh]
    exact h0
  · show 2 * a * (extendZero 1 x.1 0 - 1 / 2) * extendZero 1 u.1 0 + _ - _ = _
    rw [← hh, ← hdh]
    exact hu

/-- Every point and tangent vector of a quadric occurs in the graph. -/
theorem exists_mem (H X Y dH dX dY : ℝ)
    (hbox : ((![X, Y] : Fin 2 → ℝ), ExtSimplex.vertex 0) ∈ boxFamily I)
    (h0 : a * (H - 1 / 2) ^ 2 + b * (X - 1 / 2) ^ 2 - e * (X - 1 / 2) - f * (Y - 1 / 2) = 0)
    (h1 : 2 * a * (H - 1 / 2) * dH + (2 * b * (X - 1 / 2) - e) * dX - f * dY = 0) :
    ∃ z ∈ (StrSimplex.levelSurface I (foldQuadric a b e f) h L hL hc).graphInf,
      height z = H ∧ coord z 0 = X ∧ coord z 1 = Y ∧ dHeight z = dH ∧ dCoord z 0 = dX ∧
      dCoord z 1 = dY ∧
      ∀ i, image z i =
        L ⟨(![H], ![X, Y], ExtSimplex.vertex 0), h0, hbox⟩ (![dH], ![dX, dY]) i := by
  refine ⟨_, (StrSimplex.mem_graphInf_levelSurface h L hL hc _).2
    ⟨(![H], ![X, Y], ExtSimplex.vertex 0), (![dH], ![dX, dY]), ⟨h0, hbox⟩, ?_, rfl⟩,
    ?_, rfl, rfl, ?_, rfl, rfl, fun _ => rfl⟩
  · rw [fderiv_foldQuadric]
    exact h1
  · show extendZero 1 ![H] 0 = H
    simp [extendZero]
  · show extendZero 1 ![dH] 0 = dH
    simp [extendZero]

end General

/-- Two linear equations with a non-degenerate matrix: the form in which the straight paths
between the framings occur. -/
theorem eq_zero_of_path {A P w c s H t dh dx dy : ℝ} (hA : A < 0) (hPw : P * w < 0)
    (hsw : 0 ≤ s * w) (hPs : P * s ≤ 0) (hHc : H * c ≤ 0) (hcs : s ^ 2 + c ^ 2 = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hu : A * H * dh + P * dx - dy = 0)
    (h0 : (1 - t) * dx + t * (c * (w * dh) - s * dy) = 0)
    (h1 : (1 - t) * dh + t * (s * (w * dh) + c * dy) = 0) : dh = 0 ∧ dx = 0 ∧ dy = 0 := by
  have hP : P ≠ 0 := fun h => by simp [h] at hPw
  set D := -(1 - t) ^ 2 + t ^ 2 * (P * w) + t * (1 - t) * (-A * (H * c) - s * w + P * s) with hD
  have hDneg : D < 0 := by
    have hm : -A * (H * c) - s * w + P * s ≤ 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.2 hA.le) hHc]
    have hm' : t * (1 - t) * (-A * (H * c) - s * w + P * s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht (by linarith)) hm
    rcases eq_or_lt_of_le ht with rfl | htpos
    · norm_num [hD]
    · have : t ^ 2 * (P * w) < 0 := mul_neg_of_pos_of_neg (by positivity) hPw
      nlinarith [sq_nonneg (1 - t)]
  have hdh : D * dh = 0 := by
    linear_combination (t * c * P) * h0 - (1 - t - t * P * s) * h1 - ((1 - t) * t * c) * hu -
      (t ^ 2 * P * w * dh) * hcs
  have hdy : D * dy = 0 := by
    linear_combination (-((1 - t + t * s * w) * P)) * h0 +
      (t * P * c * w - (1 - t) * A * H) * h1 + ((1 - t) * (1 - t + t * s * w)) * hu -
      (t ^ 2 * P * w * dy) * hcs
  have hdh0 : dh = 0 := (mul_eq_zero.1 hdh).resolve_left hDneg.ne
  have hdy0 : dy = 0 := (mul_eq_zero.1 hdy).resolve_left hDneg.ne
  refine ⟨hdh0, ?_, hdy0⟩
  rw [hdh0, hdy0] at hu
  exact (mul_eq_zero.1 (show P * dx = 0 by linarith)).resolve_left hP

/-- The share of turning grows from `0` to `1`, is half at the fold and linear in between. -/
theorem stripTurn_values :
    (∀ h : ℝ, h ≤ 1 / 4 → stripTurn h = 0) ∧ (∀ h : ℝ, 3 / 4 ≤ h → stripTurn h = 1) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, stripTurn (1 / 4 + s / 2) = s) ∧
    (∀ h : ℝ, h ≤ 1 / 2 → stripTurn h ≤ 1 / 2) ∧ (∀ h : ℝ, 1 / 2 ≤ h → 1 / 2 ≤ stripTurn h) ∧
    ∀ h, 0 ≤ stripTurn h ∧ stripTurn h ≤ 1 := by
  unfold stripTurn
  refine ⟨fun h hh => max_eq_left ((min_le_right _ _).trans (by linarith)), fun h hh => ?_,
    fun s hs => ?_, fun h hh => max_le (by norm_num) ((min_le_right _ _).trans (by linarith)),
    fun h hh => le_max_of_le_right (le_min (by norm_num) (by linarith)),
    fun h => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  · rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · rw [show 2 * (1 / 4 + s / 2) - 1 / 2 = s by ring, min_eq_right hs.2, max_eq_right hs.1]

/-- The signs of the sine and cosine of the angle of `ev(1)` at a height. -/
theorem sin_cos_evaluation (h : ℝ) :
    0 ≤ Real.sin (π * stripTurn h) ∧ (h - 1 / 2) * Real.cos (π * stripTurn h) ≤ 0 := by
  obtain ⟨-, -, -, hlo, hhi, hb⟩ := stripTurn_values
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (hb h).1)
    (mul_le_of_le_one_right Real.pi_pos.le (hb h).2), ?_⟩
  rcases le_total h (1 / 2) with hh | hh
  · refine mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;>
      nlinarith [Real.pi_pos, (hb h).1, hlo h hh]
  · refine mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_) <;>
      nlinarith [Real.pi_pos, (hb h).2, hhi h hh]

/-! ### The triples of the strips -/

/-- A triple of `ev(α)`. -/
theorem evaluation_data {α : ℤ} {z : Triple}
    (hz : z ∈ (PBordFrGamma.evaluationStrip α).1.2 0) :
    (coord z 0 = 2 * height z * (1 - height z) ∧ (0 < coord z 0 ∧ coord z 0 < 1) ∧
      0 < coord z 1 ∧ coord z 1 < 1) ∧
    dCoord z 0 = (2 - 4 * height z) * dHeight z ∧
    image z 0 = Real.cos (α * π * stripTurn (height z)) * (stripSpeed (height z) * dHeight z) -
      Real.sin (α * π * stripTurn (height z)) * dCoord z 1 ∧
    image z 1 = Real.sin (α * π * stripTurn (height z)) * (stripSpeed (height z) * dHeight z) +
      Real.cos (α * π * stripTurn (height z)) * dCoord z 1 := by
  obtain ⟨x, u, hx, ⟨hh, hc⟩, ⟨hdh, hdc⟩, hi, hb, h0, h1⟩ := exists_of_mem hz
  have hb' := (mem_boxFamily_stripIntervals x.2).1 hb
  rw [hc, hc] at hb'
  refine ⟨⟨by linear_combination -h0, hb'⟩, by linear_combination -h1, ?_, ?_⟩
  · rw [← hi, ← hh, ← hdh, ← hdc]
    rfl
  · rw [← hi, ← hh, ← hdh, ← hdc]
    rfl

/-- A triple of `coev(β)`. -/
theorem coevaluation_data {β : ℤ} {z : Triple}
    (hz : z ∈ (PBordFrGamma.coevaluationStrip β).1.2 0) :
    (coord z 0 = 1 - 2 * height z * (1 - height z) ∧ (0 < coord z 0 ∧ coord z 0 < 1) ∧
      0 < coord z 1 ∧ coord z 1 < 1) ∧
    dCoord z 0 = (4 * height z - 2) * dHeight z ∧
    image z 0 = Real.cos (π + β * π * stripTurn (1 - height z)) *
        (-stripSpeed (height z) * dHeight z) -
      Real.sin (π + β * π * stripTurn (1 - height z)) * dCoord z 1 ∧
    image z 1 = Real.sin (π + β * π * stripTurn (1 - height z)) *
        (-stripSpeed (height z) * dHeight z) +
      Real.cos (π + β * π * stripTurn (1 - height z)) * dCoord z 1 := by
  obtain ⟨x, u, hx, ⟨hh, hc⟩, ⟨hdh, hdc⟩, hi, hb, h0, h1⟩ := exists_of_mem hz
  have hb' := (mem_boxFamily_stripIntervals x.2).1 hb
  rw [hc, hc] at hb'
  refine ⟨⟨by linear_combination -h0, hb'⟩, by linear_combination -h1, ?_, ?_⟩
  · rw [← hi, ← hh, ← hdh, ← hdc]
    rfl
  · rw [← hi, ← hh, ← hdh, ← hdc]
    rfl

/-- Every height in `(0, 1)` and every `y` occur on `ev(α)`, with every tangent vector. -/
theorem exists_evaluation (α : ℤ) {H Y : ℝ} (hH : 0 < H ∧ H < 1) (hY : 0 < Y ∧ Y < 1)
    (dH dY : ℝ) :
    ∃ z ∈ (PBordFrGamma.evaluationStrip α).1.2 0,
      height z = H ∧ coord z 1 = Y ∧ dHeight z = dH ∧ dCoord z 1 = dY := by
  obtain ⟨z, hz, h1, -, h2, h3, -, h4, -⟩ := exists_mem
    (h := isCutSurface_strip (a := -2) (Or.inr rfl))
    (L := fun p => stripForm (α * π * stripTurn (p.1.1 0)) (stripSpeed (p.1.1 0)))
    (hL := fun _ _ hu hL => stripForm_eq_zero (stripSpeed_pos _).ne' hu hL)
    (hc := continuous_stripForm (θ := fun h => α * π * stripTurn h) (w := stripSpeed)
      (continuous_const.mul continuous_stripTurn) continuous_stripSpeed)
    H (2 * H * (1 - H)) Y dH ((2 - 4 * H) * dH) dY
    ((mem_boxFamily_stripIntervals _).2
      ⟨⟨show 0 < 2 * H * (1 - H) by nlinarith, show 2 * H * (1 - H) < 1 by nlinarith⟩, hY⟩)
    (by ring) (by ring)
  exact ⟨z, hz, h1, h2, h3, h4⟩

/-- Every height in `(0, 1)` and every `y` occur on `coev(β)`, with every tangent vector. -/
theorem exists_coevaluation (β : ℤ) {H Y : ℝ} (hH : 0 < H ∧ H < 1) (hY : 0 < Y ∧ Y < 1)
    (dH dY : ℝ) :
    ∃ z ∈ (PBordFrGamma.coevaluationStrip β).1.2 0,
      height z = H ∧ coord z 1 = Y ∧ dHeight z = dH ∧ dCoord z 1 = dY := by
  obtain ⟨z, hz, h1, -, h2, h3, -, h4, -⟩ := exists_mem
    (h := isCutSurface_strip (a := 2) (Or.inl rfl))
    (L := fun p => stripForm (π + β * π * stripTurn (1 - p.1.1 0)) (-stripSpeed (p.1.1 0)))
    (hL := fun _ _ hu hL => stripForm_eq_zero (neg_ne_zero.2 (stripSpeed_pos _).ne') hu hL)
    (hc := continuous_stripForm (θ := fun h => π + β * π * stripTurn (1 - h))
      (w := fun h => -stripSpeed h)
      (continuous_const.add (continuous_const.mul
        (continuous_stripTurn.comp (continuous_const.sub continuous_id))))
      continuous_stripSpeed.neg)
    H (1 - 2 * H * (1 - H)) Y dH ((4 * H - 2) * dH) dY
    ((mem_boxFamily_stripIntervals _).2
      ⟨⟨show 0 < 1 - 2 * H * (1 - H) by nlinarith, show 1 - 2 * H * (1 - H) < 1 by nlinarith⟩,
        hY⟩)
    (by ring) (by ring)
  exact ⟨z, hz, h1, h2, h3, h4⟩

/-! ### Ends of the strips -/

/-- The vertex `j` of the first direction. -/
def endVertex (j : Fin 2) :
    (op ![⦋1⦌, ⦋0⦌] : (Fin 2 → SimplexCategory)ᵒᵖ) ⟶ op (HigherCat.zeroIndex 2) :=
  Quiver.Hom.op fun i => match i with
    | 0 => SimplexCategory.const ⦋0⦌ ⦋1⦌ j
    | 1 => SimplexCategory.const ⦋0⦌ ⦋0⦌ 0

/-- The target of every `ev(α)` is the empty manifold. -/
theorem evaluationStrip_target (α : ℤ) :
    ((((PBordFrGamma 2 2).obj (1 : ℕ)).map (endVertex 1)).app (op ⦋0⦌)
      (PBordFrGamma.evaluationStrip α)).1.2 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨hz, hbox⟩ := hz
  have hX : 3 / 4 < coord z 0 := (hbox 0).1
  obtain ⟨⟨h0, -⟩, -⟩ := evaluation_data hz
  nlinarith [sq_nonneg (height z - 1 / 2)]

/-- The source of every `coev(β)` is the empty manifold. -/
theorem coevaluationStrip_source (β : ℤ) :
    ((((PBordFrGamma 2 2).obj (1 : ℕ)).map (endVertex 0)).app (op ⦋0⦌)
      (PBordFrGamma.coevaluationStrip β)).1.2 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨hz, hbox⟩ := hz
  have hX : coord z 0 < 1 / 4 := (hbox 0).2
  obtain ⟨⟨h0, -⟩, -⟩ := coevaluation_data hz
  nlinarith [sq_nonneg (height z - 1 / 2)]

/-- Over the first interval `ev(α)`, for odd `α`, is two sheets, the lower one framed by
`(dx, dy)` and the upper one by `(dx, -dy)`. -/
theorem evaluationStrip_source (α : ℤ) (hα : Odd α) (z : Triple)
    (hz : z ∈ (PBordFrGamma.evaluationStrip α).1.2 0) (hX : coord z 0 ≤ 1 / 4) :
    (height z < 1 / 4 ∧ image z 0 = dCoord z 0 ∧ image z 1 = dCoord z 1) ∨
      (3 / 4 < height z ∧ image z 0 = dCoord z 0 ∧ image z 1 = -dCoord z 1) := by
  obtain ⟨⟨h0, -⟩, hd, hi0, hi1⟩ := evaluation_data hz
  obtain ⟨hlow, hhigh, -⟩ := stripTurn_values
  rw [h0] at hX
  rcases le_total (height z) (1 / 2) with hh | hh
  · have hh4 : height z < 1 / 4 := by nlinarith
    have hw : stripSpeed (height z) = 2 - 4 * height z := by
      rw [stripSpeed, abs_of_nonneg (by linarith), max_eq_left (by linarith)]
    rw [hlow _ hh4.le, mul_zero, Real.cos_zero, Real.sin_zero, hw] at hi0 hi1
    exact Or.inl ⟨hh4, by linarith, by linarith⟩
  · have hh4 : 3 / 4 < height z := by nlinarith
    have hw : stripSpeed (height z) = -(2 - 4 * height z) := by
      rw [stripSpeed, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    rw [hhigh _ hh4.le, mul_one, Real.cos_int_mul_pi, Real.sin_int_mul_pi, hα.neg_one_zpow,
      hw] at hi0 hi1
    exact Or.inr ⟨hh4, by linarith, by linarith⟩

/-- Over the last interval `coev(β)`, for odd `β`, is two sheets framed in the same way. -/
theorem coevaluationStrip_target (β : ℤ) (hβ : Odd β) (z : Triple)
    (hz : z ∈ (PBordFrGamma.coevaluationStrip β).1.2 0) (hX : 3 / 4 ≤ coord z 0) :
    (height z < 1 / 4 ∧ image z 0 = dCoord z 0 ∧ image z 1 = dCoord z 1) ∨
      (3 / 4 < height z ∧ image z 0 = dCoord z 0 ∧ image z 1 = -dCoord z 1) := by
  obtain ⟨⟨h0, -⟩, hd, hi0, hi1⟩ := coevaluation_data hz
  obtain ⟨hlow, hhigh, -⟩ := stripTurn_values
  rw [h0] at hX
  rcases le_total (height z) (1 / 2) with hh | hh
  · have hh4 : height z < 1 / 4 := by nlinarith
    have hw : stripSpeed (height z) = 2 - 4 * height z := by
      rw [stripSpeed, abs_of_nonneg (by linarith), max_eq_left (by linarith)]
    rw [hhigh _ (by linarith), mul_one, Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi,
      Real.cos_int_mul_pi, Real.sin_int_mul_pi, hβ.neg_one_zpow, hw] at hi0 hi1
    exact Or.inl ⟨hh4, by linarith, by linarith⟩
  · have hh4 : 3 / 4 < height z := by nlinarith
    have hw : stripSpeed (height z) = -(2 - 4 * height z) := by
      rw [stripSpeed, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    rw [hlow _ (by linarith), mul_zero, add_zero, Real.cos_pi, Real.sin_pi, hw] at hi0 hi1
    exact Or.inr ⟨hh4, by linarith, by linarith⟩

/-- Both sheets of the source of `ev(α)` are there over every point of the first interval. -/
theorem evaluationStrip_two_sheets (α : ℤ) {X Y : ℝ} (hX : 0 < X ∧ X ≤ 1 / 4)
    (hY : 0 < Y ∧ Y < 1) :
    ∃ H₀ H₁ : ℝ, H₀ < H₁ ∧ ∀ H : ℝ, (H = H₀ ∨ H = H₁) ↔
      ∃ z ∈ (PBordFrGamma.evaluationStrip α).1.2 0,
        height z = H ∧ coord z 0 = X ∧ coord z 1 = Y := by
  have hr : 0 < Real.sqrt (1 - 2 * X) := Real.sqrt_pos.2 (by linarith)
  have hr2 : Real.sqrt (1 - 2 * X) ^ 2 = 1 - 2 * X := Real.sq_sqrt (by linarith)
  have hr1 : Real.sqrt (1 - 2 * X) < 1 := by nlinarith
  refine ⟨(1 - Real.sqrt (1 - 2 * X)) / 2, (1 + Real.sqrt (1 - 2 * X)) / 2, by linarith,
    fun H => ⟨fun hH => ?_, ?_⟩⟩
  · have hH' : (0 < H ∧ H < 1) ∧ 2 * H * (1 - H) = X := by
      rcases hH with rfl | rfl <;> refine ⟨⟨by linarith, by linarith⟩, ?_⟩ <;>
        linear_combination (-(1 : ℝ) / 2) * hr2
    obtain ⟨z, hz, h1, h2, -, -⟩ := exists_evaluation α hH'.1 hY 0 0
    obtain ⟨⟨h0, -⟩, -⟩ := evaluation_data hz
    exact ⟨z, hz, h1, by rw [h0, h1, hH'.2], h2⟩
  · rintro ⟨z, hz, rfl, hX', -⟩
    obtain ⟨⟨h0, -⟩, -⟩ := evaluation_data hz
    have hfac : (2 * height z - 1 - Real.sqrt (1 - 2 * X)) *
        (2 * height z - 1 + Real.sqrt (1 - 2 * X)) = 0 := by
      linear_combination -hr2 + 2 * h0 - 2 * hX'
    rcases mul_eq_zero.1 hfac with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-- The framing `(dx, -dy)` of the dual is the half turn of the framing of the `−` point. -/
theorem dual_frame_eq (v : Fin 2 → ℝ) :
    ![v 0, -v 1] = -((firstSignMatrix 2 (-1) : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) := by
  funext i
  show _ = -((Matrix.diagonal _).mulVec v i)
  rw [Matrix.mulVec_diagonal]
  fin_cases i <;> simp

/-! ### The angles -/

/-- At the share `s` of the way along `ev(α)` the vector across the strip has turned by the angle
`α π s`. -/
theorem evaluationStrip_angle (α : ℤ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ z ∈ (PBordFrGamma.evaluationStrip α).1.2 0,
      height z = 1 / 4 + s / 2 ∧ dHeight z = 0 ∧ dCoord z 1 = 1 ∧
        image z 0 = -Real.sin (α * π * s) ∧ image z 1 = Real.cos (α * π * s) := by
  obtain ⟨z, hz, h1, -, h3, h4⟩ := exists_evaluation α
    (H := 1 / 4 + s / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    (Y := 1 / 2) ⟨by norm_num, by norm_num⟩ 0 1
  obtain ⟨-, -, hi0, hi1⟩ := evaluation_data hz
  rw [h1, h3, h4, stripTurn_values.2.2.1 s hs] at hi0 hi1
  exact ⟨z, hz, h1, h3, h4, by rw [hi0]; ring, by rw [hi1]; ring⟩

/-- At the share `s` of the way along `coev(β)` the vector across the strip has turned by the
angle `π + β π s`. -/
theorem coevaluationStrip_angle (β : ℤ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ z ∈ (PBordFrGamma.coevaluationStrip β).1.2 0,
      height z = 3 / 4 - s / 2 ∧ dHeight z = 0 ∧ dCoord z 1 = 1 ∧
        image z 0 = -Real.sin (π + β * π * s) ∧ image z 1 = Real.cos (π + β * π * s) := by
  obtain ⟨z, hz, h1, -, h3, h4⟩ := exists_coevaluation β
    (H := 3 / 4 - s / 2) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    (Y := 1 / 2) ⟨by norm_num, by norm_num⟩ 0 1
  obtain ⟨-, -, hi0, hi1⟩ := coevaluation_data hz
  rw [h1, h3, h4, show 1 - (3 / 4 - s / 2) = 1 / 4 + s / 2 by ring,
    stripTurn_values.2.2.1 s hs] at hi0 hi1
  exact ⟨z, hz, h1, h3, h4, by rw [hi0]; ring, by rw [hi1]; ring⟩

/-- A share of the way at which two different windings differ by a quarter turn. -/
theorem exists_quarter {α β : ℤ} (h : α ≠ β) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, Real.sin (((α : ℝ) - β) * π * s) ≠ 0 := by
  have hd : (1 : ℝ) ≤ |(α : ℝ) - β| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)
  refine ⟨1 / (2 * |(α : ℝ) - β|), ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩, ?_⟩
  have hne : (α : ℝ) - β ≠ 0 := fun h0 => by simp [h0] at hd; linarith
  rcases abs_choice ((α : ℝ) - β) with h' | h' <;> rw [h']
  · rw [show ((α : ℝ) - β) * π * (1 / (2 * ((α : ℝ) - β))) = π / 2 by field_simp,
      Real.sin_pi_div_two]
    exact one_ne_zero
  · rw [show ((α : ℝ) - β) * π * (1 / (2 * -((α : ℝ) - β))) = -(π / 2) by field_simp,
      Real.sin_neg, Real.sin_pi_div_two]
    norm_num

/-- Different windings give different evaluations. -/
theorem evaluationStrip_injective : Function.Injective PBordFrGamma.evaluationStrip := by
  intro α β hab
  by_contra hne
  obtain ⟨s, hs, hsin⟩ := exists_quarter hne
  obtain ⟨z, hz, h1, h3, h4, ha0, ha1⟩ := evaluationStrip_angle α hs
  rw [hab] at hz
  obtain ⟨-, -, hb0, hb1⟩ := evaluation_data hz
  rw [h1, h3, h4, stripTurn_values.2.2.1 s hs] at hb0 hb1
  refine hsin ?_
  rw [show ((α : ℝ) - β) * π * s = α * π * s - β * π * s by ring, Real.sin_sub]
  linear_combination -(Real.cos (β * π * s)) * (ha0.symm.trans hb0) -
    (Real.sin (β * π * s)) * (ha1.symm.trans hb1)

/-- The pair of strips consists of the evaluations and the coevaluations. -/
theorem dualityStrips_apply (α β : ℤ) :
    PBordFrGamma.dualityStrips.1 α = PBordFrGamma.evaluationStrip α ∧
      PBordFrGamma.dualityStrips.2 β = PBordFrGamma.coevaluationStrip β :=
  ⟨rfl, rfl⟩

/-- Different windings give different coevaluations. -/
theorem coevaluationStrip_injective : Function.Injective PBordFrGamma.coevaluationStrip := by
  intro α β hab
  by_contra hne
  obtain ⟨s, hs, hsin⟩ := exists_quarter hne
  obtain ⟨z, hz, h1, h3, h4, ha0, ha1⟩ := coevaluationStrip_angle α hs
  rw [hab] at hz
  obtain ⟨-, -, hb0, hb1⟩ := coevaluation_data hz
  rw [h1, h3, h4, show 1 - (3 / 4 - s / 2) = 1 / 4 + s / 2 by ring,
    stripTurn_values.2.2.1 s hs] at hb0 hb1
  refine hsin ?_
  rw [show ((α : ℝ) - β) * π * s = (π + α * π * s) - (π + β * π * s) by ring, Real.sin_sub]
  linear_combination -(Real.cos (π + β * π * s)) * (ha0.symm.trans hb0) -
    (Real.sin (π + β * π * s)) * (ha1.symm.trans hb1)

/-- In the pair `ev(1)` is not `ev(-1)` and `coev(-1)` is not the right adjoint `coev(1)`. -/
theorem dualityStrips_distinct :
    PBordFrGamma.dualityStrips.1 1 ≠ PBordFrGamma.dualityStrips.1 (-1) ∧
      PBordFrGamma.dualityStrips.2 (-1) ≠ PBordFrGamma.dualityStrips.2 1 :=
  ⟨fun h => absurd (evaluationStrip_injective h) (by decide),
    fun h => absurd (coevaluationStrip_injective h) (by decide)⟩

/-- The first member of the pair ends in the empty manifold and the second starts at it. -/
theorem dualityStrips_empty_ends (α β : ℤ) :
    ((((PBordFrGamma 2 2).obj (1 : ℕ)).map (endVertex 1)).app (op ⦋0⦌)
      (PBordFrGamma.dualityStrips.1 α)).1.2 0 = ∅ ∧
    ((((PBordFrGamma 2 2).obj (1 : ℕ)).map (endVertex 0)).app (op ⦋0⦌)
      (PBordFrGamma.dualityStrips.2 β)).1.2 0 = ∅ :=
  ⟨evaluationStrip_target α, coevaluationStrip_source β⟩

/-- The coordinate along the strip is oriented from `x` to its dual: going up at the share `s` of
`ev(α)` maps to a positive multiple of the direction `α π s`. -/
theorem evaluationStrip_tangent (α : ℤ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ z ∈ (PBordFrGamma.evaluationStrip α).1.2 0, ∃ w > 0,
      height z = 1 / 4 + s / 2 ∧ dHeight z = 1 ∧
        image z 0 = Real.cos (α * π * s) * w ∧ image z 1 = Real.sin (α * π * s) * w := by
  obtain ⟨z, hz, h1, -, h3, h4⟩ := exists_evaluation α
    (H := 1 / 4 + s / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    (Y := 1 / 2) ⟨by norm_num, by norm_num⟩ 1 0
  obtain ⟨-, -, hi0, hi1⟩ := evaluation_data hz
  rw [h1, h3, h4, stripTurn_values.2.2.1 s hs] at hi0 hi1
  exact ⟨z, hz, _, stripSpeed_pos _, h1, h3, by rw [hi0]; ring, by rw [hi1]; ring⟩

/-- Going down at the share `s` of `coev(β)` maps to a positive multiple of the direction
`π + β π s`. -/
theorem coevaluationStrip_tangent (β : ℤ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ z ∈ (PBordFrGamma.coevaluationStrip β).1.2 0, ∃ w > 0,
      height z = 3 / 4 - s / 2 ∧ dHeight z = -1 ∧
        image z 0 = Real.cos (π + β * π * s) * w ∧
        image z 1 = Real.sin (π + β * π * s) * w := by
  obtain ⟨z, hz, h1, -, h3, h4⟩ := exists_coevaluation β
    (H := 3 / 4 - s / 2) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    (Y := 1 / 2) ⟨by norm_num, by norm_num⟩ (-1) 0
  obtain ⟨-, -, hi0, hi1⟩ := coevaluation_data hz
  rw [h1, h3, h4, show 1 - (3 / 4 - s / 2) = 1 / 4 + s / 2 by ring,
    stripTurn_values.2.2.1 s hs] at hi0 hi1
  exact ⟨z, hz, _, stripSpeed_pos _, h1, h3, by rw [hi0]; ring, by rw [hi1]; ring⟩

/-! ### The pair of strips -/

/-- For odd `α` the first member of the pair at `α` starts at `x ⊔ x^∨`: over the first interval
its lower sheet is framed by `(dx, dy)` and its upper sheet by `(dx, -dy)`. -/
theorem dualityStrips_fst_source (α : ℤ) (hα : Odd α) (z : Triple)
    (hz : z ∈ (PBordFrGamma.dualityStrips.1 α).1.2 0) (hX : coord z 0 ≤ 1 / 4) :
    (height z < 1 / 4 ∧ image z 0 = dCoord z 0 ∧ image z 1 = dCoord z 1) ∨
      (3 / 4 < height z ∧ image z 0 = dCoord z 0 ∧ image z 1 = -dCoord z 1) :=
  evaluationStrip_source α hα z hz hX

/-- For odd `β` the second member of the pair at `β` ends at `x ⊔ x^∨`. -/
theorem dualityStrips_snd_target (β : ℤ) (hβ : Odd β) (z : Triple)
    (hz : z ∈ (PBordFrGamma.dualityStrips.2 β).1.2 0) (hX : 3 / 4 ≤ coord z 0) :
    (height z < 1 / 4 ∧ image z 0 = dCoord z 0 ∧ image z 1 = dCoord z 1) ∨
      (3 / 4 < height z ∧ image z 0 = dCoord z 0 ∧ image z 1 = -dCoord z 1) :=
  coevaluationStrip_target β hβ z hz hX

/-- The source of the first member has two sheets over every point of the first interval. -/
theorem dualityStrips_fst_two_sheets (α : ℤ) {X Y : ℝ} (hX : 0 < X ∧ X ≤ 1 / 4)
    (hY : 0 < Y ∧ Y < 1) :
    ∃ H₀ H₁ : ℝ, H₀ < H₁ ∧ ∀ H : ℝ, (H = H₀ ∨ H = H₁) ↔
      ∃ z ∈ (PBordFrGamma.dualityStrips.1 α).1.2 0,
        height z = H ∧ coord z 0 = X ∧ coord z 1 = Y :=
  evaluationStrip_two_sheets α hX hY

/-- Along the first member at `α` the framing turns by `α π`: at the share `s` of the way from
`x` to its dual the vectors along and across the strip have the angle `α π s`, so that `α` is
determined by the strip. -/
theorem dualityStrips_fst_turning (α : ℤ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∃ z ∈ (PBordFrGamma.dualityStrips.1 α).1.2 0, ∃ w > 0,
      height z = 1 / 4 + s / 2 ∧ dHeight z = 1 ∧
        image z 0 = Real.cos (α * π * s) * w ∧ image z 1 = Real.sin (α * π * s) * w) ∧
    (∃ z ∈ (PBordFrGamma.dualityStrips.1 α).1.2 0,
      height z = 1 / 4 + s / 2 ∧ dHeight z = 0 ∧ dCoord z 1 = 1 ∧
        image z 0 = -Real.sin (α * π * s) ∧ image z 1 = Real.cos (α * π * s)) :=
  ⟨evaluationStrip_tangent α hs, evaluationStrip_angle α hs⟩

/-- Along the second member at `β` the framing turns by `β π` in the same sense: at the share `s`
of the way from `x^∨` to `x` the vectors along and across the strip have the angle
`π + β π s`, the angle `π` being the end of `ev(1)`. -/
theorem dualityStrips_snd_turning (β : ℤ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∃ z ∈ (PBordFrGamma.dualityStrips.2 β).1.2 0, ∃ w > 0,
      height z = 3 / 4 - s / 2 ∧ dHeight z = -1 ∧
        image z 0 = Real.cos (π + β * π * s) * w ∧
        image z 1 = Real.sin (π + β * π * s) * w) ∧
    (∃ z ∈ (PBordFrGamma.dualityStrips.2 β).1.2 0,
      height z = 3 / 4 - s / 2 ∧ dHeight z = 0 ∧ dCoord z 1 = 1 ∧
        image z 0 = -Real.sin (π + β * π * s) ∧ image z 1 = Real.cos (π + β * π * s)) :=
  ⟨coevaluationStrip_tangent β hs, coevaluationStrip_angle β hs⟩

/-- Different windings give different members of the pair. -/
theorem dualityStrips_injective :
    Function.Injective PBordFrGamma.dualityStrips.1 ∧
      Function.Injective PBordFrGamma.dualityStrips.2 :=
  ⟨evaluationStrip_injective, coevaluationStrip_injective⟩

/-! ### The cap and the saddle -/

/-- A triple of the cap. -/
theorem counit_data {z : Triple} (hz : z ∈ PBordFrGamma.dualityCounit.1.2 0) :
    (coord z 1 = 1 / 2 - 2 * ((height z - 1 / 2) ^ 2 + 9 * (coord z 0 - 1 / 2) ^ 2) ∧
      (0 < coord z 0 ∧ coord z 0 < 1) ∧ 0 < coord z 1 ∧ coord z 1 < 1) ∧
    (-4) * (height z - 1 / 2) * dHeight z + -36 * (coord z 0 - 1 / 2) * dCoord z 0 -
      dCoord z 1 = 0 ∧
    image z 0 = dCoord z 0 ∧ image z 1 = dHeight z := by
  obtain ⟨x, u, hx, ⟨hh, hc⟩, ⟨hdh, hdc⟩, hi, hb, h0, h1⟩ := exists_of_mem hz
  have hb' := (mem_boxFamily_squareIntervals x.2).1 hb
  rw [hc, hc] at hb'
  refine ⟨⟨by linear_combination -h0, hb'⟩, by linear_combination h1, ?_, ?_⟩
  · rw [← hi, ← hdc]
    rfl
  · rw [← hi, ← hdh]
    rfl

/-- A triple of the saddle. -/
theorem unit_data {z : Triple} (hz : z ∈ (PBordFrGamma.dualityUnit 1).1.2 0) :
    (coord z 1 = 1 / 2 + 16 * ((coord z 0 - 1 / 2) ^ 2 - (height z - 1 / 2) ^ 2) ∧
      (0 < coord z 0 ∧ coord z 0 < 1) ∧ 0 < coord z 1 ∧ coord z 1 < 1) ∧
    (-32) * (height z - 1 / 2) * dHeight z + 32 * (coord z 0 - 1 / 2) * dCoord z 0 -
      dCoord z 1 = 0 ∧
    image z 0 = dCoord z 0 ∧ image z 1 = dHeight z := by
  obtain ⟨x, u, hx, ⟨hh, hc⟩, ⟨hdh, hdc⟩, hi, hb, h0, h1⟩ := exists_of_mem hz
  have hb' := (mem_boxFamily_squareIntervals x.2).1 hb
  rw [hc, hc] at hb'
  refine ⟨⟨by linear_combination -h0, hb'⟩, by linear_combination h1, ?_, ?_⟩
  · rw [← hi, ← hdc]
    simp [framedFlatForm, flatForm]
  · rw [← hi, ← hdh]
    simp [framedFlatForm, flatForm]

/-- The straight path between the framings at two triples, with the same height, `y`, `dh` and
`dy`, degenerates at the time `t`. -/
def Degenerates (z z' : Triple) (t : ℝ) : Prop :=
  height z' = height z ∧ coord z' 1 = coord z 1 ∧ dHeight z' = dHeight z ∧
    dCoord z' 1 = dCoord z 1 ∧ (dHeight z ≠ 0 ∨ dCoord z 0 ≠ 0 ∨ dCoord z 1 ≠ 0) ∧
      ∀ i, (1 - t) * image z i + t * image z' i = 0

/-- The right half of the cap is `ev(1)`: the straight path from the flat framing to that of
`ev(1)` at the same height and `y` never degenerates. -/
theorem counit_right (z z' : Triple) (t : ℝ) (hz : z ∈ PBordFrGamma.dualityCounit.1.2 0)
    (hX : 1 / 2 < coord z 0) (hz' : z' ∈ (PBordFrGamma.evaluationStrip 1).1.2 0)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ¬ Degenerates z z' t := by
  rintro ⟨hh, -, hdh, hdy, hne, hd⟩
  obtain ⟨-, hu, hz0, hz1⟩ := counit_data hz
  obtain ⟨-, -, hi0, hi1⟩ := evaluation_data hz'
  have h0 := hd 0
  have h1 := hd 1
  rw [hz0, hi0, hh, hdh, hdy, Int.cast_one, one_mul] at h0
  rw [hz1, hi1, hh, hdh, hdy, Int.cast_one, one_mul] at h1
  obtain ⟨hs, hc⟩ := sin_cos_evaluation (height z)
  have hw := stripSpeed_pos (height z)
  obtain ⟨r0, r1, r2⟩ := eq_zero_of_path (A := -4) (P := -36 * (coord z 0 - 1 / 2))
    (by norm_num) (by nlinarith) (by positivity) (by nlinarith) hc
    (Real.sin_sq_add_cos_sq _) ht.1 ht.2 hu h0 h1
  simp [r0, r1, r2] at hne

/-- The left half of the cap is `coev(1)`. -/
theorem counit_left (z z' : Triple) (t : ℝ) (hz : z ∈ PBordFrGamma.dualityCounit.1.2 0)
    (hX : coord z 0 < 1 / 2) (hz' : z' ∈ (PBordFrGamma.coevaluationStrip 1).1.2 0)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ¬ Degenerates z z' t := by
  rintro ⟨hh, -, hdh, hdy, hne, hd⟩
  obtain ⟨-, hu, hz0, hz1⟩ := counit_data hz
  obtain ⟨-, -, hi0, hi1⟩ := coevaluation_data hz'
  have h0 := hd 0
  have h1 := hd 1
  rw [hz0, hi0, hh, hdh, hdy, Int.cast_one, one_mul] at h0
  rw [hz1, hi1, hh, hdh, hdy, Int.cast_one, one_mul] at h1
  obtain ⟨hs, hc⟩ := sin_cos_evaluation (1 - height z)
  have hw := stripSpeed_pos (height z)
  obtain ⟨r0, r1, r2⟩ := eq_zero_of_path (A := -4) (P := -36 * (coord z 0 - 1 / 2))
    (w := -stripSpeed (height z))
    (by norm_num) (by nlinarith)
    (by rw [Real.sin_add, Real.sin_pi, Real.cos_pi]; nlinarith [mul_nonneg hs hw.le])
    (by rw [Real.sin_add, Real.sin_pi, Real.cos_pi]; nlinarith)
    (by rw [Real.cos_add, Real.sin_pi, Real.cos_pi]; linarith)
    (Real.sin_sq_add_cos_sq _) ht.1 ht.2 hu h0 h1
  simp [r0, r1, r2] at hne

/-- The left half of the saddle is `ev(1)`. -/
theorem unit_left (z z' : Triple) (t : ℝ) (hz : z ∈ (PBordFrGamma.dualityUnit 1).1.2 0)
    (hX : coord z 0 < 1 / 2) (hz' : z' ∈ (PBordFrGamma.evaluationStrip 1).1.2 0)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ¬ Degenerates z z' t := by
  rintro ⟨hh, -, hdh, hdy, hne, hd⟩
  obtain ⟨-, hu, hz0, hz1⟩ := unit_data hz
  obtain ⟨-, -, hi0, hi1⟩ := evaluation_data hz'
  have h0 := hd 0
  have h1 := hd 1
  rw [hz0, hi0, hh, hdh, hdy, Int.cast_one, one_mul] at h0
  rw [hz1, hi1, hh, hdh, hdy, Int.cast_one, one_mul] at h1
  obtain ⟨hs, hc⟩ := sin_cos_evaluation (height z)
  have hw := stripSpeed_pos (height z)
  obtain ⟨r0, r1, r2⟩ := eq_zero_of_path (A := -32) (P := 32 * (coord z 0 - 1 / 2))
    (by norm_num) (by nlinarith) (by positivity) (by nlinarith) hc
    (Real.sin_sq_add_cos_sq _) ht.1 ht.2 hu h0 h1
  simp [r0, r1, r2] at hne

/-- The right half of the saddle is `coev(1)`. -/
theorem unit_right (z z' : Triple) (t : ℝ) (hz : z ∈ (PBordFrGamma.dualityUnit 1).1.2 0)
    (hX : 1 / 2 < coord z 0) (hz' : z' ∈ (PBordFrGamma.coevaluationStrip 1).1.2 0)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ¬ Degenerates z z' t := by
  rintro ⟨hh, -, hdh, hdy, hne, hd⟩
  obtain ⟨-, hu, hz0, hz1⟩ := unit_data hz
  obtain ⟨-, -, hi0, hi1⟩ := coevaluation_data hz'
  have h0 := hd 0
  have h1 := hd 1
  rw [hz0, hi0, hh, hdh, hdy, Int.cast_one, one_mul] at h0
  rw [hz1, hi1, hh, hdh, hdy, Int.cast_one, one_mul] at h1
  obtain ⟨hs, hc⟩ := sin_cos_evaluation (1 - height z)
  have hw := stripSpeed_pos (height z)
  obtain ⟨r0, r1, r2⟩ := eq_zero_of_path (A := -32) (P := 32 * (coord z 0 - 1 / 2))
    (w := -stripSpeed (height z))
    (by norm_num) (by nlinarith)
    (by rw [Real.sin_add, Real.sin_pi, Real.cos_pi]; nlinarith [mul_nonneg hs hw.le])
    (by rw [Real.sin_add, Real.sin_pi, Real.cos_pi]; nlinarith)
    (by rw [Real.cos_add, Real.sin_pi, Real.cos_pi]; linarith)
    (Real.sin_sq_add_cos_sq _) ht.1 ht.2 hu h0 h1
  simp [r0, r1, r2] at hne

/-- A point of the cap at a fold, with the vertical vector. -/
theorem exists_counit_fold (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ z ∈ PBordFrGamma.dualityCounit.1.2 0, height z = 1 / 2 ∧
      coord z 0 = 1 / 2 + σ / 8 ∧ coord z 1 = 7 / 32 ∧ dHeight z = 1 ∧ dCoord z 1 = 0 ∧
      image z 0 = 0 ∧ image z 1 = 1 := by
  obtain ⟨z, hz, h1, h2, h3, h4, h5, h6, -⟩ := exists_mem (h := isCutSurface_cap)
    (L := fun _ => flatForm) (hL := fun _ _ hu hL => flatForm_eq_zero hu hL)
    (hc := continuous_flatForm) (1 / 2) (1 / 2 + σ / 8) (7 / 32) 1 0 0
    ((mem_boxFamily_squareIntervals _).2
      ⟨by rcases hσ with rfl | rfl <;> constructor <;> norm_num, by norm_num, by norm_num⟩)
    (by rcases hσ with rfl | rfl <;> norm_num) (by norm_num)
  obtain ⟨-, -, hi0, hi1⟩ := counit_data hz
  exact ⟨z, hz, h1, h2, h3, h4, h6, hi0.trans h5, hi1.trans h4⟩

/-- At a fold, `ev(-1)` turns the wrong way for the cap. -/
theorem counit_not_evaluation_neg_one :
    ∃ z ∈ PBordFrGamma.dualityCounit.1.2 0, 1 / 2 < coord z 0 ∧
      ∃ z' ∈ (PBordFrGamma.evaluationStrip (-1)).1.2 0, Degenerates z z' (1 / 2) := by
  obtain ⟨z, hz, h1, h2, h3, h4, h6, h7, h8⟩ := exists_counit_fold 1 (Or.inl rfl)
  obtain ⟨z', hz', g1, g2, g3, g4⟩ := exists_evaluation (-1) (H := 1 / 2) (Y := 7 / 32)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ 1 0
  refine ⟨z, hz, by rw [h2]; norm_num, z', hz', g1.trans h1.symm, g2.trans h3.symm,
    g3.trans h4.symm, g4.trans h6.symm, Or.inl (by rw [h4]; exact one_ne_zero), ?_⟩
  obtain ⟨-, -, hi0, hi1⟩ := evaluation_data hz'
  have hT : stripTurn (1 / 2) = 1 / 2 := by norm_num [stripTurn]
  have hS : stripSpeed (1 / 2) = 1 := by norm_num [stripSpeed]
  have harg : ((-1 : ℤ) : ℝ) * π * (1 / 2) = -(π / 2) := by push_cast; ring
  rw [g1, g3, g4, hT, hS, harg, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
    Real.sin_pi_div_two] at hi0 hi1
  rw [Fin.forall_fin_two, h7, h8, hi0, hi1]
  norm_num

/-- At a fold, `coev(-1)` turns the wrong way for the cap: it is not the partner of `ev(1)`. -/
theorem counit_not_coevaluation_neg_one :
    ∃ z ∈ PBordFrGamma.dualityCounit.1.2 0, coord z 0 < 1 / 2 ∧
      ∃ z' ∈ (PBordFrGamma.coevaluationStrip (-1)).1.2 0, Degenerates z z' (1 / 2) := by
  obtain ⟨z, hz, h1, h2, h3, h4, h6, h7, h8⟩ := exists_counit_fold (-1) (Or.inr rfl)
  obtain ⟨z', hz', g1, g2, g3, g4⟩ := exists_coevaluation (-1) (H := 1 / 2) (Y := 7 / 32)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ 1 0
  refine ⟨z, hz, by rw [h2]; norm_num, z', hz', g1.trans h1.symm, g2.trans h3.symm,
    g3.trans h4.symm, g4.trans h6.symm, Or.inl (by rw [h4]; exact one_ne_zero), ?_⟩
  obtain ⟨-, -, hi0, hi1⟩ := coevaluation_data hz'
  have hT : stripTurn (1 - 1 / 2) = 1 / 2 := by norm_num [stripTurn]
  have hS : stripSpeed (1 / 2) = 1 := by norm_num [stripSpeed]
  have harg : π + ((-1 : ℤ) : ℝ) * π * (1 / 2) = π / 2 := by push_cast; ring
  rw [g1, g3, g4, hT, hS, harg, Real.cos_pi_div_two, Real.sin_pi_div_two] at hi0 hi1
  rw [Fin.forall_fin_two, h7, h8, hi0, hi1]
  norm_num

/-- A point of the saddle at a fold of its target, with the vertical vector. -/
theorem exists_unit_fold (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ z ∈ (PBordFrGamma.dualityUnit 1).1.2 0, height z = 1 / 2 ∧
      coord z 0 = 1 / 2 + σ * (9 / 64) ∧ coord z 1 = 209 / 256 ∧ dHeight z = 1 ∧
      dCoord z 1 = 0 ∧ image z 0 = 0 ∧ image z 1 = 1 := by
  obtain ⟨z, hz, h1, h2, h3, h4, h5, h6, -⟩ := exists_mem (h := isCutSurface_saddle)
    (L := fun p => framedFlatForm 1 (squareCoord p))
    (hL := fun _ _ hu hL => framedFlatForm_eq_zero 1 hu hL)
    (hc := continuous_framedFlatForm 1) (1 / 2) (1 / 2 + σ * (9 / 64)) (209 / 256) 1 0 0
    ((mem_boxFamily_squareIntervals _).2
      ⟨by rcases hσ with rfl | rfl <;> constructor <;> norm_num, by norm_num, by norm_num⟩)
    (by rcases hσ with rfl | rfl <;> norm_num) (by norm_num)
  obtain ⟨-, -, hi0, hi1⟩ := unit_data hz
  exact ⟨z, hz, h1, h2, h3, h4, h6, hi0.trans h5, hi1.trans h4⟩

/-- At the left fold of its target the saddle is not `ev(-1)`. -/
theorem unit_not_evaluation_neg_one :
    ∃ z ∈ (PBordFrGamma.dualityUnit 1).1.2 0, 3 / 4 ≤ coord z 1 ∧ coord z 0 < 1 / 2 ∧
      ∃ z' ∈ (PBordFrGamma.evaluationStrip (-1)).1.2 0, Degenerates z z' (1 / 2) := by
  obtain ⟨z, hz, h1, h2, h3, h4, h6, h7, h8⟩ := exists_unit_fold (-1) (Or.inr rfl)
  obtain ⟨z', hz', g1, g2, g3, g4⟩ := exists_evaluation (-1) (H := 1 / 2) (Y := 209 / 256)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ 1 0
  refine ⟨z, hz, by rw [h3]; norm_num, by rw [h2]; norm_num, z', hz', g1.trans h1.symm,
    g2.trans h3.symm, g3.trans h4.symm, g4.trans h6.symm,
    Or.inl (by rw [h4]; exact one_ne_zero), ?_⟩
  obtain ⟨-, -, hi0, hi1⟩ := evaluation_data hz'
  have hT : stripTurn (1 / 2) = 1 / 2 := by norm_num [stripTurn]
  have hS : stripSpeed (1 / 2) = 1 := by norm_num [stripSpeed]
  have harg : ((-1 : ℤ) : ℝ) * π * (1 / 2) = -(π / 2) := by push_cast; ring
  rw [g1, g3, g4, hT, hS, harg, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
    Real.sin_pi_div_two] at hi0 hi1
  rw [Fin.forall_fin_two, h7, h8, hi0, hi1]
  norm_num

/-- At the right fold of its target the saddle is not `coev(-1)`: read from the dual to the point,
the framing of the plane turns there in the same sense as at the left fold. -/
theorem unit_not_coevaluation_neg_one :
    ∃ z ∈ (PBordFrGamma.dualityUnit 1).1.2 0, 3 / 4 ≤ coord z 1 ∧ 1 / 2 < coord z 0 ∧
      ∃ z' ∈ (PBordFrGamma.coevaluationStrip (-1)).1.2 0, Degenerates z z' (1 / 2) := by
  obtain ⟨z, hz, h1, h2, h3, h4, h6, h7, h8⟩ := exists_unit_fold 1 (Or.inl rfl)
  obtain ⟨z', hz', g1, g2, g3, g4⟩ := exists_coevaluation (-1) (H := 1 / 2) (Y := 209 / 256)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ 1 0
  refine ⟨z, hz, by rw [h3]; norm_num, by rw [h2]; norm_num, z', hz', g1.trans h1.symm,
    g2.trans h3.symm, g3.trans h4.symm, g4.trans h6.symm,
    Or.inl (by rw [h4]; exact one_ne_zero), ?_⟩
  obtain ⟨-, -, hi0, hi1⟩ := coevaluation_data hz'
  have hT : stripTurn (1 - 1 / 2) = 1 / 2 := by norm_num [stripTurn]
  have hS : stripSpeed (1 / 2) = 1 := by norm_num [stripSpeed]
  have harg : π + ((-1 : ℤ) : ℝ) * π * (1 / 2) = π / 2 := by push_cast; ring
  rw [g1, g3, g4, hT, hS, harg, Real.cos_pi_div_two, Real.sin_pi_div_two] at hi0 hi1
  rw [Fin.forall_fin_two, h7, h8, hi0, hi1]
  norm_num

/-- The face over the vertex `j` of the second direction. -/
def sideFace (j : Fin 2) :
    (op ![⦋1⦌, ⦋1⦌] : (Fin 2 → SimplexCategory)ᵒᵖ) ⟶ op ![⦋1⦌, ⦋0⦌] :=
  Quiver.Hom.op fun i => match i with
    | 0 => 𝟙 ⦋1⦌
    | 1 => SimplexCategory.const ⦋0⦌ ⦋1⦌ j

/-- The target of the cap is the identity of the empty manifold. -/
theorem counit_target :
    ((((PBordFrGamma 2 2).obj (1 : ℕ)).map (sideFace 1)).app (op ⦋0⦌)
      PBordFrGamma.dualityCounit).1.2 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨hz, hbox⟩ := hz
  have hY : 3 / 4 < coord z 1 := (hbox 1).1
  obtain ⟨⟨h0, -⟩, -⟩ := counit_data hz
  nlinarith [sq_nonneg (height z - 1 / 2), sq_nonneg (coord z 0 - 1 / 2)]

/-- The cap is closed: it has no points over the intervals in the first direction, and it lies
between the heights `0` and `1`. -/
theorem counit_sides (z : Triple) (hz : z ∈ PBordFrGamma.dualityCounit.1.2 0) :
    (1 / 4 < coord z 0 ∧ coord z 0 < 3 / 4) ∧ 0 < height z ∧ height z < 1 := by
  obtain ⟨⟨h0, -, hy, -⟩, -⟩ := counit_data hz
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg (height z - 1 / 2),
    sq_nonneg (coord z 0 - 1 / 2)]

/-- Over the last interval in `y` the saddle has no point near the middle of the first
direction, and it lies between the heights `0` and `1`. -/
theorem unit_target (z : Triple) (hz : z ∈ (PBordFrGamma.dualityUnit 1).1.2 0)
    (hY : 3 / 4 ≤ coord z 1) :
    (coord z 0 ≤ 3 / 8 ∨ 5 / 8 ≤ coord z 0) ∧ 0 < height z ∧ height z < 1 := by
  obtain ⟨⟨h0, ⟨hx0, hx1⟩, -⟩, -⟩ := unit_data hz
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total (coord z 0) (1 / 2) with h | h
    · exact Or.inl (by nlinarith [sq_nonneg (height z - 1 / 2)])
    · exact Or.inr (by nlinarith [sq_nonneg (height z - 1 / 2)])
  all_goals nlinarith

/-- Over the first interval in `y` there are two points of the saddle over every `(x, y)`. -/
theorem unit_source_sheets {X Y : ℝ} (hX : 0 < X ∧ X < 1) (hY : 0 < Y ∧ Y ≤ 1 / 4) :
    ∃ z ∈ (PBordFrGamma.dualityUnit 1).1.2 0, ∃ z' ∈ (PBordFrGamma.dualityUnit 1).1.2 0,
      height z < 1 / 2 ∧ 1 / 2 < height z' ∧ coord z 0 = X ∧ coord z' 0 = X ∧
        coord z 1 = Y ∧ coord z' 1 = Y := by
  set r := Real.sqrt ((X - 1 / 2) ^ 2 + (1 / 2 - Y) / 16) with hr
  have harg : 0 < (X - 1 / 2) ^ 2 + (1 / 2 - Y) / 16 := by
    nlinarith [sq_nonneg (X - 1 / 2)]
  have hr0 : 0 < r := Real.sqrt_pos.2 harg
  have hr2 : r ^ 2 = (X - 1 / 2) ^ 2 + (1 / 2 - Y) / 16 := Real.sq_sqrt harg.le
  have hbox : ((![X, Y] : Fin 2 → ℝ), ExtSimplex.vertex 0) ∈ boxFamily squareIntervals :=
    (mem_boxFamily_squareIntervals _).2 ⟨hX, hY.1, show Y < 1 by linarith⟩
  obtain ⟨z, hz, h1, h2, h3, -⟩ := exists_mem (h := isCutSurface_saddle)
    (L := fun p => framedFlatForm 1 (squareCoord p))
    (hL := fun _ _ hu hL => framedFlatForm_eq_zero 1 hu hL)
    (hc := continuous_framedFlatForm 1) (1 / 2 - r) X Y 0 0 0 hbox
    (by linear_combination (-16 : ℝ) * hr2) (by ring)
  obtain ⟨z', hz', g1, g2, g3, -⟩ := exists_mem (h := isCutSurface_saddle)
    (L := fun p => framedFlatForm 1 (squareCoord p))
    (hL := fun _ _ hu hL => framedFlatForm_eq_zero 1 hu hL)
    (hc := continuous_framedFlatForm 1) (1 / 2 + r) X Y 0 0 0 hbox
    (by linear_combination (-16 : ℝ) * hr2) (by ring)
  exact ⟨z, hz, z', hz', by linarith, by linarith, h2, g2, h3, g3⟩

/-- The source of the saddle is the identity of `x ⊔ x^∨`: wherever the saddle is not vertical
the straight path from its framing to `(dx, dy)` below the middle height and to `(dx, -dy)` above
never degenerates, and over the first interval in `y` it is nowhere at the middle height. -/
theorem unit_source_frames (z : Triple) (hz : z ∈ (PBordFrGamma.dualityUnit 1).1.2 0) :
    (coord z 1 ≤ 1 / 4 → height z ≠ 1 / 2) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ σ : ℝ,
      (height z < 1 / 2 ∧ σ = 1 ∨ 1 / 2 < height z ∧ σ = -1) →
      (1 - t) * image z 0 + t * dCoord z 0 = 0 →
      (1 - t) * image z 1 + t * (σ * dCoord z 1) = 0 →
      dHeight z = 0 ∧ dCoord z 0 = 0 ∧ dCoord z 1 = 0 := by
  obtain ⟨⟨h0, -⟩, hu, hz0, hz1⟩ := unit_data hz
  refine ⟨fun hY hH => ?_, fun t ht σ hσ e0 e1 => ?_⟩
  · rw [hH] at h0
    nlinarith [sq_nonneg (coord z 0 - 1 / 2)]
  · rw [hz0] at e0
    rw [hz1] at e1
    have hx : dCoord z 0 = 0 := by linarith
    have hy : dCoord z 1 = -32 * (height z - 1 / 2) * dHeight z := by
      rw [hx] at hu
      linarith
    have hpos : 0 < (1 - t) + t * (σ * (-32 * (height z - 1 / 2))) := by
      rcases hσ with ⟨hh, rfl⟩ | ⟨hh, rfl⟩ <;>
        rcases eq_or_lt_of_le ht.1 with rfl | htp <;> nlinarith [ht.2]
    have hdh : dHeight z = 0 := by
      refine (mul_eq_zero.1 (?_ : ((1 - t) + t * (σ * (-32 * (height z - 1 / 2)))) *
        dHeight z = 0)).resolve_left hpos.ne'
      rw [hy] at e1
      linear_combination e1
    exact ⟨hdh, hx, by rw [hy, hdh, mul_zero]⟩

/-- The projection to `x` and `h` embeds the saddle: the framing is pulled back from that plane. -/
theorem unit_projection (z z' : Triple) (hz : z ∈ (PBordFrGamma.dualityUnit 1).1.2 0)
    (hz' : z' ∈ (PBordFrGamma.dualityUnit 1).1.2 0) (hh : height z = height z')
    (hx : coord z 0 = coord z' 0) :
    coord z 1 = coord z' 1 ∧ image z 0 = dCoord z 0 ∧ image z 1 = dHeight z := by
  obtain ⟨⟨h0, -⟩, -, hz0, hz1⟩ := unit_data hz
  obtain ⟨⟨g0, -⟩, -⟩ := unit_data hz'
  exact ⟨by rw [h0, g0, hh, hx], hz0, hz1⟩

/-- The source of the cap is a family of ovals: at every height strictly inside the oval of a
`y` there is one point on the right and one on the left. -/
theorem counit_source_ovals {H Y : ℝ} (hY : 0 < Y) (hH : 2 * (H - 1 / 2) ^ 2 < 1 / 2 - Y) :
    ∃ z ∈ PBordFrGamma.dualityCounit.1.2 0, ∃ z' ∈ PBordFrGamma.dualityCounit.1.2 0,
      coord z 0 < 1 / 2 ∧ 1 / 2 < coord z' 0 ∧ height z = H ∧ height z' = H ∧
        coord z 1 = Y ∧ coord z' 1 = Y := by
  have hq : 0 < ((1 / 2 - Y) / 2 - (H - 1 / 2) ^ 2) / 9 := by linarith
  set r := Real.sqrt (((1 / 2 - Y) / 2 - (H - 1 / 2) ^ 2) / 9)
  have hr0 : 0 < r := Real.sqrt_pos.2 hq
  have hr2 : r ^ 2 = ((1 / 2 - Y) / 2 - (H - 1 / 2) ^ 2) / 9 := Real.sq_sqrt hq.le
  have hY1 : Y < 1 := by nlinarith [sq_nonneg (H - 1 / 2)]
  have hr1 : r < 1 / 2 := by nlinarith [sq_nonneg (H - 1 / 2)]
  obtain ⟨z, hz, h1, h2, h3, -⟩ := exists_mem (h := isCutSurface_cap)
    (L := fun _ => flatForm) (hL := fun _ _ hu hL => flatForm_eq_zero hu hL)
    (hc := continuous_flatForm) H (1 / 2 - r) Y 0 0 0
    ((mem_boxFamily_squareIntervals _).2
      ⟨⟨show 0 < 1 / 2 - r by linarith, show 1 / 2 - r < 1 by linarith⟩, hY, hY1⟩)
    (by linear_combination (-18 : ℝ) * hr2) (by ring)
  obtain ⟨z', hz', g1, g2, g3, -⟩ := exists_mem (h := isCutSurface_cap)
    (L := fun _ => flatForm) (hL := fun _ _ hu hL => flatForm_eq_zero hu hL)
    (hc := continuous_flatForm) H (1 / 2 + r) Y 0 0 0
    ((mem_boxFamily_squareIntervals _).2
      ⟨⟨show 0 < 1 / 2 + r by linarith, show 1 / 2 + r < 1 by linarith⟩, hY, hY1⟩)
    (by linear_combination (-18 : ℝ) * hr2) (by ring)
  exact ⟨z, hz, z', hz', by linarith, by linarith, h1, g1, h3, g3⟩

/-- The target of the saddle has a fold on each side: at the middle height it has a point to the
left and one to the right over every `y` of the last interval. -/
theorem unit_target_folds {Y : ℝ} (hY : 3 / 4 ≤ Y ∧ Y < 1) :
    ∃ z ∈ (PBordFrGamma.dualityUnit 1).1.2 0, ∃ z' ∈ (PBordFrGamma.dualityUnit 1).1.2 0,
      height z = 1 / 2 ∧ height z' = 1 / 2 ∧ coord z 0 < 1 / 2 ∧ 1 / 2 < coord z' 0 ∧
        coord z 1 = Y ∧ coord z' 1 = Y := by
  have hq : 0 < (Y - 1 / 2) / 16 := by linarith [hY.1]
  set r := Real.sqrt ((Y - 1 / 2) / 16)
  have hr0 : 0 < r := Real.sqrt_pos.2 hq
  have hr2 : r ^ 2 = (Y - 1 / 2) / 16 := Real.sq_sqrt hq.le
  have hr1 : r < 1 / 2 := by nlinarith [hY.2]
  obtain ⟨z, hz, h1, h2, h3, -⟩ := exists_mem (h := isCutSurface_saddle)
    (L := fun p => framedFlatForm 1 (squareCoord p))
    (hL := fun _ _ hu hL => framedFlatForm_eq_zero 1 hu hL)
    (hc := continuous_framedFlatForm 1) (1 / 2) (1 / 2 - r) Y 0 0 0
    ((mem_boxFamily_squareIntervals _).2
      ⟨⟨show 0 < 1 / 2 - r by linarith, show 1 / 2 - r < 1 by linarith⟩,
        show 0 < Y by linarith [hY.1], hY.2⟩)
    (by linear_combination (16 : ℝ) * hr2) (by ring)
  obtain ⟨z', hz', g1, g2, g3, -⟩ := exists_mem (h := isCutSurface_saddle)
    (L := fun p => framedFlatForm 1 (squareCoord p))
    (hL := fun _ _ hu hL => framedFlatForm_eq_zero 1 hu hL)
    (hc := continuous_framedFlatForm 1) (1 / 2) (1 / 2 + r) Y 0 0 0
    ((mem_boxFamily_squareIntervals _).2
      ⟨⟨show 0 < 1 / 2 + r by linarith, show 1 / 2 + r < 1 by linarith⟩,
        show 0 < Y by linarith [hY.1], hY.2⟩)
    (by linear_combination (16 : ℝ) * hr2) (by ring)
  exact ⟨z, hz, z', hz', h1, g1, by linarith, by linarith, h3, g3⟩

/-- The unit at a framing `F` of the square is the unit at the standard framing followed at each
point by the matrix of `F` at its box coordinates. -/
theorem unit_reframe (F : C(openSquare, Matrix.GeneralLinearGroup (Fin 2) ℝ)) (z : Triple)
    (hz : z ∈ (PBordFrGamma.dualityUnit F).1.2 0) :
    ∃ z₀ ∈ (PBordFrGamma.dualityUnit 1).1.2 0, z₀.1 = z.1 ∧
      ∃ t : openSquare, (∀ i, t.1 i = coord z i) ∧ ∀ i, image z i =
        (F t : Matrix (Fin 2) (Fin 2) ℝ).mulVec (fun j => image z₀ j) i := by
  obtain ⟨x, u, hx, hu, rfl⟩ := (StrSimplex.mem_graphInf_levelSurface _ _ _ _ _).1 hz
  refine ⟨_, (StrSimplex.mem_graphInf_levelSurface _ _ _ _ _).2 ⟨x, u, hx, hu, rfl⟩, rfl,
    squareCoord ⟨x, hx⟩, fun _ => rfl, fun i => ?_⟩
  simp [image, framedFlatForm]

/-- At a framing `F` of the square the lower sheet of the source of the unit is `x` and the upper
one its dual: the straight path from the framing of the unit to `F` applied to `(dx, dy)`,
respectively to `(dx, -dy)`, never degenerates. -/
theorem unit_source_frames_general (F : C(openSquare, Matrix.GeneralLinearGroup (Fin 2) ℝ))
    (z : Triple) (hz : z ∈ (PBordFrGamma.dualityUnit F).1.2 0) :
    ∃ t₀ : openSquare, (∀ i, t₀.1 i = coord z i) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ σ : ℝ,
      (height z < 1 / 2 ∧ σ = 1 ∨ 1 / 2 < height z ∧ σ = -1) →
      (∀ i, (1 - t) * image z i +
        t * (F t₀ : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![dCoord z 0, σ * dCoord z 1] i = 0) →
      dHeight z = 0 ∧ dCoord z 0 = 0 ∧ dCoord z 1 = 0 := by
  obtain ⟨z₀, hz₀, h1, t₀, ht₀, hi⟩ := unit_reframe F z hz
  obtain ⟨-, hf⟩ := unit_source_frames z₀ hz₀
  refine ⟨t₀, ht₀, fun t ht σ hσ he => ?_⟩
  have hv : (F t₀ : Matrix (Fin 2) (Fin 2) ℝ).mulVec
      ((1 - t) • (fun j => image z₀ j) + t • ![dCoord z 0, σ * dCoord z 1]) = 0 := by
    funext i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simpa [hi i] using he i
  have hv0 := congrArg ((↑(F t₀)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ).mulVec) hv
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hv0
  simp only [height, dHeight, dCoord, h1] at hf hσ hv0 ⊢
  exact hf t ht σ hσ (by simpa using congrFun hv0 0) (by simpa using congrFun hv0 1)

/-- The zero function cuts out no surface: its zero set is the whole box, on which its derivative
vanishes. -/
theorem not_isCutSurface_zero : ¬ CutsOutSurface squareIntervals (fun _ => (0 : ℝ)) := fun h => by
  have hb : (((![1 / 2, 1 / 2] : Fin 2 → ℝ), ExtSimplex.vertex (0 : Fin 1)) :
      (Fin 2 → ℝ) × ExtSimplex 0) ∈ boxFamily squareIntervals :=
    (mem_boxFamily_squareIntervals _).2 ⟨by norm_num, by norm_num⟩
  obtain ⟨u, hu⟩ := h.regular ((0 : Fin 1 → ℝ), ![1 / 2, 1 / 2], ExtSimplex.vertex 0) ⟨rfl, hb⟩
  exact hu (by simp)

end HigherBord.FoldedStripSanity
