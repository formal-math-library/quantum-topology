/-
The automorphism of the disc that reads a middle vertex of a rectangle at `-i`.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexEnd
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartFamily

/-!
# Moving a middle vertex to the bottom

The chart at the vertex `heightPoint c`, moved by `δ`, is the map of the strip onto the disc
followed by an automorphism of the closed disc.  It sends `-i` to the vertex and depends
continuously on `(c, δ)`, and so does its inverse.  A map of the disc composed with it is read by
the chart of the strip as the map itself by the chart at the vertex.

## Main definitions

* `FloerAnalysis.vertexMove`: the automorphism.
* `FloerAnalysis.vertexBack`: its inverse.

## Main results

* `FloerAnalysis.vertexMove_bottom`: the vertex.
* `FloerAnalysis.cornerForm_comp_vertexMove`: the reading.
-/

open Complex Set Filter Metric HeegaardFloer
open scoped Real Topology

noncomputable section

namespace FloerAnalysis


/-- The translation by `δ` of the half plane, in the coordinate turned to the bottom. -/
def bottomMove (δ : ℝ) (z : ℂ) : ℂ :=
  ((δ : ℂ) + (2 - I * δ) * z) / (2 * I - δ + I * δ * z)

/-- Numerator and denominator differ in square modulus by `4 (|z|² - 1)`. -/
theorem normSq_bottomMove_sub (δ : ℝ) (z : ℂ) :
    normSq ((δ : ℂ) + (2 - I * δ) * z) - normSq (2 * I - δ + I * δ * z) = 4 * (normSq z - 1) := by
  simp [normSq_apply]
  ring

/-- The denominator does not vanish on the closed disc. -/
theorem bottomMove_den_ne_zero (δ : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    2 * I - δ + I * δ * z ≠ 0 := fun h => by
  have key := normSq_bottomMove_sub δ z
  have h' : normSq z ≤ 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hz
  rw [h, map_zero, sub_zero] at key
  have hn : ((δ : ℂ) + (2 - I * δ) * z) = 0 := by
    rw [← normSq_eq_zero]
    linarith [normSq_nonneg ((δ : ℂ) + (2 - I * δ) * z)]
  refine two_ne_zero' ℂ ?_
  linear_combination (-I / 2 * (2 - I * δ)) * h + (I / 2 * (I * δ)) * hn +
    (2 - I * δ) * I_sq

/-- It keeps the closed disc. -/
theorem norm_bottomMove_le (δ : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖bottomMove δ z‖ ≤ 1 := by
  rw [bottomMove, norm_div, div_le_one (norm_pos_iff.2 (bottomMove_den_ne_zero δ hz))]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  have key := normSq_bottomMove_sub δ z
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq] at key
  linarith [pow_le_one₀ (norm_nonneg z) hz (n := 2)]

/-- It keeps the open disc. -/
theorem norm_bottomMove_lt (δ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) : ‖bottomMove δ z‖ < 1 := by
  rw [bottomMove, norm_div, div_lt_one (norm_pos_iff.2 (bottomMove_den_ne_zero δ hz.le))]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have key := normSq_bottomMove_sub δ z
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq] at key
  linarith [pow_lt_one₀ (norm_nonneg z) hz (n := 2) two_ne_zero]

/-- Its inverse, with the quarter turn. -/
theorem bottomMove_I_mul_bottomMove (δ : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    bottomMove δ (I * bottomMove (-δ) (I * w)) = w ∧
      I * bottomMove (-δ) (I * bottomMove δ w) = w := by
  have h1 : ‖I * w‖ ≤ 1 := by simpa using hw
  have h2 : ‖I * bottomMove δ w‖ ≤ 1 := by simpa using norm_bottomMove_le δ hw
  have h3 : ‖I * bottomMove (-δ) (I * w)‖ ≤ 1 := by simpa using norm_bottomMove_le (-δ) h1
  have d1 := bottomMove_den_ne_zero (-δ) h1
  have d2 := bottomMove_den_ne_zero δ hw
  have d3 := bottomMove_den_ne_zero δ h3
  have d4 := bottomMove_den_ne_zero (-δ) h2
  simp only [bottomMove, ofReal_neg] at d1 d2 d3 d4 ⊢
  refine ⟨?_, ?_⟩
  · set N := -(δ : ℂ) + (2 - I * -δ) * (I * w) with hN
    set M := 2 * I - -(δ : ℂ) + I * -δ * (I * w) with hM
    have num : (δ : ℂ) + (2 - I * δ) * (I * (N / M)) = -4 * w / M := by
      rw [eq_div_iff d1]; simp only [add_mul, mul_assoc, div_mul_cancel₀ _ d1]; rw [hN, hM]
      linear_combination (4 * w + (δ : ℂ) ^ 2 * w * (-I ^ 2) + (δ : ℂ) ^ 2) * I_sq
    have den : 2 * I - (δ : ℂ) + I * δ * (I * (N / M)) = -4 / M := by
      rw [eq_div_iff d1]; simp only [add_mul, mul_assoc, div_mul_cancel₀ _ d1]; rw [hN, hM]
      linear_combination (4 - (δ : ℂ) ^ 2 + (δ : ℂ) ^ 2 * w * I ^ 2) * I_sq
    rw [num, den, div_div_div_cancel_right₀ d1, mul_div_cancel_left₀ _ (by norm_num)]
  · set N := (δ : ℂ) + (2 - I * δ) * w with hN
    set M := 2 * I - (δ : ℂ) + I * δ * w with hM
    have num : -(δ : ℂ) + (2 - I * -δ) * (I * (N / M)) = 4 * I * w / M := by
      rw [eq_div_iff d2]; simp only [add_mul, mul_assoc, div_mul_cancel₀ _ d2]; rw [hN, hM]
      linear_combination ((δ : ℂ) ^ 2 - I * (δ : ℂ) ^ 2 * w) * I_sq
    have den : 2 * I - -(δ : ℂ) + I * -δ * (I * (N / M)) = -4 / M := by
      rw [eq_div_iff d2]; simp only [add_mul, mul_assoc, div_mul_cancel₀ _ d2]; rw [hN, hM]
      linear_combination (4 - (δ : ℂ) ^ 2 + I * (δ : ℂ) ^ 2 * w) * I_sq
    rw [num, den, div_div_div_cancel_right₀ d2]
    linear_combination (-w) * I_sq

/-- It is continuous in the translation and the point together. -/
theorem continuous_bottomMove :
    Continuous fun p : ℝ × closedBall (0 : ℂ) 1 => bottomMove p.1 p.2 :=
  (by fun_prop : Continuous fun p : ℝ × closedBall (0 : ℂ) 1 =>
      (p.1 : ℂ) + (2 - I * p.1) * (p.2 : ℂ)).div
    (by fun_prop : Continuous fun p : ℝ × closedBall (0 : ℂ) 1 =>
      2 * I - (p.1 : ℂ) + I * p.1 * (p.2 : ℂ))
    fun p => bottomMove_den_ne_zero p.1 (mem_closedBall_zero_iff.1 p.2.2)


/-- The move is continuous in the vertex, the translation and the point together. -/
theorem continuous_stripShift_bottomMove :
    Continuous fun p : (ℝ × ℝ) × closedBall (0 : ℂ) 1 =>
      stripShift p.1.1 (bottomMove p.1.2 p.2) := by
  have hg : Continuous fun p : (ℝ × ℝ) × closedBall (0 : ℂ) 1 => bottomMove p.1.2 p.2 :=
    Continuous.comp' continuous_bottomMove
      (((continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  exact Continuous.congr (f := (fun q : ℝ × ℂ => stripShift q.1 q.2) ∘
      fun p : (ℝ × ℝ) × closedBall (0 : ℂ) 1 => (p.1.1, bottomMove p.1.2 p.2))
    (contDiffOn_stripShift_prod.continuousOn.comp_continuous
      ((continuous_fst.comp continuous_fst).prodMk hg)
      fun p => ⟨mem_univ _, mem_closedBall_zero_iff.2
        (norm_bottomMove_le _ (mem_closedBall_zero_iff.1 p.2.2))⟩)
    fun p => by simp only [Function.comp_apply]

/-- The automorphism of the disc at the vertex `heightPoint c`, moved by `δ`. -/
def vertexMove (c δ : ℝ) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun z := ⟨stripShift c (bottomMove δ z), mem_closedBall_zero_iff.2
    (norm_stripShift_le c (norm_bottomMove_le δ (mem_closedBall_zero_iff.1 z.2)))⟩
  continuous_toFun := Continuous.subtype_mk (continuous_stripShift_bottomMove.comp
    (f := fun z : closedBall (0 : ℂ) 1 => ((c, δ), z)) (by fun_prop)) _

/-- Its values. -/
theorem coe_vertexMove (c δ : ℝ) (z : closedBall (0 : ℂ) 1) :
    (vertexMove c δ z : ℂ) = stripShift c (bottomMove δ z) := rfl

/-- The inverse is continuous in the vertex, the translation and the point together. -/
theorem continuous_bottomMove_stripShift :
    Continuous fun p : (ℝ × ℝ) × closedBall (0 : ℂ) 1 =>
      I * bottomMove (-p.1.2) (I * stripShift (-p.1.1) p.2) := by
  have hs : Continuous fun p : (ℝ × ℝ) × closedBall (0 : ℂ) 1 => stripShift (-p.1.1) p.2 :=
    contDiffOn_stripShift_prod.continuousOn.comp_continuous
      (f := fun p : (ℝ × ℝ) × closedBall (0 : ℂ) 1 => (-p.1.1, (p.2 : ℂ))) (by fun_prop)
      fun p => ⟨mem_univ _, p.2.2⟩
  have hmem : ∀ p : (ℝ × ℝ) × closedBall (0 : ℂ) 1,
      I * stripShift (-p.1.1) p.2 ∈ closedBall (0 : ℂ) 1 := fun p => by
    simpa using norm_stripShift_le (-p.1.1) (mem_closedBall_zero_iff.1 p.2.2)
  exact continuous_const.mul (Continuous.comp' continuous_bottomMove
    ((continuous_snd.comp continuous_fst).neg.prodMk
      ((continuous_const.mul hs).subtype_mk hmem)))

/-- The inverse of the automorphism. -/
def vertexBack (c δ : ℝ) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun z := ⟨I * bottomMove (-δ) (I * stripShift (-c) z), by
    simpa using norm_bottomMove_le (-δ) (z := I * stripShift (-c) z)
      (by simpa using norm_stripShift_le (-c) (mem_closedBall_zero_iff.1 z.2))⟩
  continuous_toFun := Continuous.subtype_mk (continuous_bottomMove_stripShift.comp
    (f := fun z : closedBall (0 : ℂ) 1 => ((c, δ), z)) (by fun_prop)) _

/-- Its values. -/
theorem coe_vertexBack (c δ : ℝ) (z : closedBall (0 : ℂ) 1) :
    (vertexBack c δ z : ℂ) = I * bottomMove (-δ) (I * stripShift (-c) z) := rfl

/-- The inverse on the right. -/
theorem vertexMove_vertexBack (c δ : ℝ) (z : closedBall (0 : ℂ) 1) :
    vertexMove c δ (vertexBack c δ z) = z := by
  have hz := mem_closedBall_zero_iff.1 z.2
  refine Subtype.ext ?_
  rw [coe_vertexMove, coe_vertexBack,
    (bottomMove_I_mul_bottomMove δ (norm_stripShift_le (-c) hz)).1]
  simpa using stripShift_neg_stripShift (-c) hz

/-- The inverse on the left. -/
theorem vertexBack_vertexMove (c δ : ℝ) (z : closedBall (0 : ℂ) 1) :
    vertexBack c δ (vertexMove c δ z) = z := by
  have hz := mem_closedBall_zero_iff.1 z.2
  refine Subtype.ext ?_
  rw [coe_vertexBack, coe_vertexMove, stripShift_neg_stripShift _ (norm_bottomMove_le δ hz),
    (bottomMove_I_mul_bottomMove δ hz).2]

/-- Both depend continuously on the vertex and the translation. -/
theorem tendsto_vertexMove {ι : Type*} {F : Filter ι} {c δ : ι → ℝ} {c₀ δ₀ : ℝ}
    (hc : Tendsto c F (𝓝 c₀)) (hδ : Tendsto δ F (𝓝 δ₀)) :
    Tendsto (fun i => vertexMove (c i) (δ i)) F (𝓝 (vertexMove c₀ δ₀)) ∧
      Tendsto (fun i => vertexBack (c i) (δ i)) F (𝓝 (vertexBack c₀ δ₀)) := by
  have h₁ : Continuous fun p : ℝ × ℝ => vertexMove p.1 p.2 :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_induced_rng.2 (continuous_stripShift_bottomMove.congr fun p =>
        (coe_vertexMove p.1.1 p.1.2 p.2).symm))
  have h₂ : Continuous fun p : ℝ × ℝ => vertexBack p.1 p.2 :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_induced_rng.2 (continuous_bottomMove_stripShift.congr fun p =>
        (coe_vertexBack p.1.1 p.1.2 p.2).symm))
  have h₁' := (h₁.tendsto (c₀, δ₀)).comp (hc.prodMk_nhds hδ)
  have h₂' := (h₂.tendsto (c₀, δ₀)).comp (hc.prodMk_nhds hδ)
  simp only [Function.comp_def] at h₁' h₂'
  exact ⟨h₁', h₂'⟩

/-- The bottom goes to the vertex. -/
theorem vertexMove_bottom (c δ : ℝ) {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = -I) :
    vertexMove c δ z = heightPoint c := by
  refine Subtype.ext ?_
  rw [coe_vertexMove, hz, heightPoint_eq_stripShift]
  congr 1
  rw [bottomMove, div_eq_iff (bottomMove_den_ne_zero δ (by simp))]
  ring

/-- It keeps the open disc. -/
theorem norm_vertexMove_lt (c δ : ℝ) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) :
    ‖(vertexMove c δ z : ℂ)‖ < 1 :=
  norm_stripShift_lt c (norm_bottomMove_lt δ hz)

/-- So does the inverse. -/
theorem norm_vertexBack_lt (c δ : ℝ) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) :
    ‖(vertexBack c δ z : ℂ)‖ < 1 := by
  rw [coe_vertexBack, norm_mul, norm_I, one_mul]
  exact norm_bottomMove_lt _ (by simpa using norm_stripShift_lt (-c) hz)

/-- On the strip the automorphism is the chart at the vertex. -/
theorem vertexMove_stripMap (c δ : ℝ) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1)
    {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = stripMap w) :
    (vertexMove c δ z : ℂ) = vertexChart c δ w := by
  rw [coe_vertexMove, vertexChart]
  congr 1
  have hZ := exp_pi_I_mul_add_I_ne_zero hw.1 hw.2
  have hq := vertexChart_den_ne_zero δ hw
  have hd := bottomMove_den_ne_zero δ (mem_closedBall_zero_iff.1 z.2)
  simp only [hz, bottomMove, stripMap] at hd ⊢
  generalize cexp (π * I * w) = Z at hZ hq hd ⊢
  rw [eq_comm, neg_eq_iff_eq_neg, ← neg_div, div_eq_div_iff hq hd]
  field_simp
  linear_combination (2 * I * (δ : ℂ) * Z - 2 * I ^ 2 * δ) * I_mul_I

/-- A map composed with the automorphism is read by the chart of the strip as the map by the
chart at the vertex. -/
theorem cornerForm_comp_vertexMove {X : Type*} [TopologicalSpace X]
    (u : C(closedBall (0 : ℂ) 1, X)) (c δ : ℝ) :
    EqOn (cornerForm 1 (diskExtension (u.comp (vertexMove c δ))))
      (vertexForm c δ (diskExtension u)) (Icc (0 : ℝ) 1 ×ˢ univ) := fun p hp => by
  have hre : ((p.1 : ℂ) + p.2 * I).re ∈ Icc (0 : ℝ) 1 := re_coord_mem hp
  have hm : discChart 1 ((p.1 : ℂ) + p.2 * I) ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (norm_discChart_le norm_one hre)
  have hv : vertexChart c δ ((p.1 : ℂ) + p.2 * I) ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (norm_vertexChart_le c δ hre)
  simp only [cornerForm, vertexForm, StripDisc.diskExtension_apply hm,
    StripDisc.diskExtension_apply hv, ContinuousMap.comp_apply]
  exact congrArg u (Subtype.ext (vertexMove_stripMap c δ hre (by simp [discChart])))

end FloerAnalysis
