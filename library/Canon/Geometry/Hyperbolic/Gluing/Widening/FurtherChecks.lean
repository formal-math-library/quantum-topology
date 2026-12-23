import Canon.Geometry.Hyperbolic.Gluing
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

noncomputable section

namespace GluingFurtherChecks

open Complex UpperHalfPlane
open scoped MatrixGroups

/-- The Möbius map `z ↦ z / (z + 1)` of `SL(2, ℝ)`, carrying the side `0∞` onto the side `01`
(an auxiliary matrix of the proofs below). Catalogue: qt-def-ideal-triangle. -/
theorem exists_sl_side_two : ∃ g : SL(2, ℝ), ∀ z : ℍ, ((g • z : ℍ) : ℂ) = z / (z + 1) := by
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℝ), (g : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 1, 1] :=
    ⟨⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩, rfl⟩
  refine ⟨g, fun z => ?_⟩
  have h := coe_specialLinearGroup_apply g z
  simp only [hg] at h
  simpa using h

/-- The side `01` is the image of the side `0∞` under `z ↦ z / (z + 1)`. Catalogue: qt-def-ideal-triangle. -/
theorem idealTriangleSide_two_eq (t : ℝ) :
    idealTriangleSide 2 t = idealTriangleSide 0 t / (idealTriangleSide 0 t + 1) := by
  simp [idealTriangleSide]

/-- The side `0∞` in coordinates: its point at `t` is `i eᵗ`. Catalogue: qt-def-ideal-triangle. -/
theorem idealTriangleSide_zero_eq_mk (t : ℝ) :
    idealTriangleSide 0 t = (⟨0, Real.exp t⟩ : ℂ) := by
  simp [idealTriangleSide, Complex.ext_iff, Complex.exp_ofReal_re, Complex.exp_ofReal_im]

/-- The side `1∞` in coordinates: its point at `t` is `1 + i eᵗ`.
Catalogue: qt-def-ideal-triangle. -/
theorem idealTriangleSide_one_eq_mk (t : ℝ) :
    idealTriangleSide 1 t = (⟨1, Real.exp t⟩ : ℂ) := by
  simp [idealTriangleSide, Complex.ext_iff, Complex.exp_ofReal_re, Complex.exp_ofReal_im]

/-- The side `01` in coordinates: its point at `t` is `(e²ᵗ + i eᵗ) / (1 + e²ᵗ)`.
Catalogue: qt-def-ideal-triangle. -/
theorem idealTriangleSide_two_eq_mk (t : ℝ) :
    idealTriangleSide 2 t = (⟨Real.exp t ^ 2 / (1 + Real.exp t ^ 2),
      Real.exp t / (1 + Real.exp t ^ 2)⟩ : ℂ) := by
  have hd : (⟨0, Real.exp t⟩ : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  rw [idealTriangleSide_two_eq, idealTriangleSide_zero_eq_mk, div_eq_iff hd]
  have hp : 0 < 1 + Real.exp t ^ 2 := by positivity
  apply Complex.ext <;> simp <;> field_simp <;> ring

/-- Every point of every side `idealTriangleSide j t` lies in the open upper half-plane.
Catalogue: qt-def-ideal-triangle. -/
theorem idealTriangleSide_im_pos (j : Fin 3) (t : ℝ) : 0 < (idealTriangleSide j t).im := by
  have h0 : 0 < (idealTriangleSide 0 t).im := by
    simp [idealTriangleSide, Complex.exp_ofReal_re, Real.exp_pos]
  fin_cases j
  · exact h0
  · simp [idealTriangleSide, Complex.exp_ofReal_re, Real.exp_pos]
  · obtain ⟨g, hg⟩ := exists_sl_side_two
    have h := (g • UpperHalfPlane.mk _ h0).im_pos
    rw [← UpperHalfPlane.coe_im, hg] at h
    simpa [idealTriangleSide_two_eq] using h

/-- Each side `idealTriangleSide j`, read in Mathlib's upper half-plane `ℍ` with its hyperbolic
metric, is an isometry of `ℝ` into `ℍ`: a unit-speed parametrisation of a geodesic.
Catalogue: qt-def-ideal-triangle. -/
theorem isometry_idealTriangleSide (j : Fin 3) :
    Isometry fun t : ℝ => UpperHalfPlane.mk (idealTriangleSide j t)
      (idealTriangleSide_im_pos j t) := by
  have e0 := idealTriangleSide_zero_eq_mk
  fin_cases j
  · convert isometry_vertical_line 0 using 2 with t
    apply UpperHalfPlane.ext
    exact e0 t
  · convert isometry_vertical_line 1 using 2 with t
    apply UpperHalfPlane.ext
    exact idealTriangleSide_one_eq_mk t
  · obtain ⟨g, hg⟩ := exists_sl_side_two
    have h : Isometry fun t : ℝ => g • UpperHalfPlane.mk ⟨0, Real.exp t⟩ (Real.exp_pos t) :=
      (isometry_smul ℍ g).comp (isometry_vertical_line 0)
    convert h using 2 with t
    apply UpperHalfPlane.ext
    rw [hg, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_mk]
    show idealTriangleSide 2 t = _
    rw [idealTriangleSide_two_eq, e0]

/-- The hyperbolic distance between the points of the side `idealTriangleSide j` at `s` and `t`
is `|s - t|`. Catalogue: qt-def-ideal-triangle. -/
theorem dist_idealTriangleSide (j : Fin 3) (s t : ℝ) :
    dist (UpperHalfPlane.mk (idealTriangleSide j s) (idealTriangleSide_im_pos j s))
      (UpperHalfPlane.mk (idealTriangleSide j t) (idealTriangleSide_im_pos j t)) = |s - t| := by
  rw [(isometry_idealTriangleSide j).dist_eq, Real.dist_eq]

/-- Each side `idealTriangleSide j` is injective. Catalogue: qt-def-ideal-triangle. -/
theorem idealTriangleSide_injective (j : Fin 3) : Function.Injective (idealTriangleSide j) := by
  intro s t h
  have h' : UpperHalfPlane.mk (idealTriangleSide j s) (idealTriangleSide_im_pos j s) =
      UpperHalfPlane.mk (idealTriangleSide j t) (idealTriangleSide_im_pos j t) :=
    UpperHalfPlane.ext h
  exact (isometry_idealTriangleSide j).injective h'

/-- The side `0∞` sweeps out the whole geodesic `Re z = 0` of the upper half-plane.
Catalogue: qt-def-ideal-triangle. -/
theorem range_idealTriangleSide_zero :
    Set.range (idealTriangleSide 0) = {z : ℂ | z.re = 0 ∧ 0 < z.im} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    simp [idealTriangleSide_zero_eq_mk, Real.exp_pos]
  · rintro ⟨h0, hy⟩
    refine ⟨Real.log z.im, ?_⟩
    rw [idealTriangleSide_zero_eq_mk, Real.exp_log hy]
    apply Complex.ext <;> simp [h0]

/-- The side `1∞` sweeps out the whole geodesic `Re z = 1` of the upper half-plane.
Catalogue: qt-def-ideal-triangle. -/
theorem range_idealTriangleSide_one :
    Set.range (idealTriangleSide 1) = {z : ℂ | z.re = 1 ∧ 0 < z.im} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    simp [idealTriangleSide_one_eq_mk, Real.exp_pos]
  · rintro ⟨h0, hy⟩
    refine ⟨Real.log z.im, ?_⟩
    rw [idealTriangleSide_one_eq_mk, Real.exp_log hy]
    apply Complex.ext <;> simp [h0]

/-- The side `01` sweeps out the whole geodesic `|z - 1/2| = 1/2` of the upper half-plane.
Catalogue: qt-def-ideal-triangle. -/
theorem range_idealTriangleSide_two :
    Set.range (idealTriangleSide 2) =
      {z : ℂ | 0 < z.im ∧ (z.re - 1 / 2) ^ 2 + z.im ^ 2 = 1 / 4} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    rw [idealTriangleSide_two_eq_mk]
    have hp : 0 < 1 + Real.exp t ^ 2 := by positivity
    refine ⟨by simp only; positivity, ?_⟩
    simp only
    field_simp
    ring
  · rintro ⟨hy, hc⟩
    have hyy : z.im ^ 2 = z.re - z.re ^ 2 := by linear_combination hc
    have hx1 : z.re < 1 := by
      by_contra h
      have h := not_lt.1 h
      nlinarith [mul_pos hy hy]
    have hd : 0 < 1 - z.re := by linarith
    refine ⟨Real.log (z.im / (1 - z.re)), ?_⟩
    rw [idealTriangleSide_two_eq_mk, Real.exp_log (div_pos hy hd)]
    have h1 : 1 + (z.im / (1 - z.re)) ^ 2 = 1 / (1 - z.re) := by
      field_simp
      linear_combination hyy
    apply Complex.ext <;> simp only <;> rw [h1] <;> field_simp
    linear_combination hyy

/-- Every point of every side `idealTriangleSide j t` lies in `idealTriangle`.
Catalogue: qt-def-ideal-triangle. -/
theorem idealTriangleSide_mem_idealTriangle (j : Fin 3) (t : ℝ) :
    idealTriangleSide j t ∈ idealTriangle := by
  refine ⟨idealTriangleSide_im_pos j t, ?_⟩
  fin_cases j
  · have h := idealTriangleSide_zero_eq_mk t
    simp only [Fin.zero_eta] at h ⊢
    rw [h]
    refine ⟨le_rfl, zero_le_one, ?_⟩
    simp only
    nlinarith [sq_nonneg (Real.exp t)]
  · have h := idealTriangleSide_one_eq_mk t
    simp only [Fin.mk_one] at h ⊢
    rw [h]
    refine ⟨zero_le_one, le_rfl, ?_⟩
    simp only
    nlinarith [sq_nonneg (Real.exp t)]
  · have h : idealTriangleSide 2 t ∈ Set.range (idealTriangleSide 2) := ⟨t, rfl⟩
    rw [range_idealTriangleSide_two] at h
    obtain ⟨hy, hc⟩ := h
    have hyy : (idealTriangleSide 2 t).im ^ 2 =
        (idealTriangleSide 2 t).re - (idealTriangleSide 2 t).re ^ 2 := by
      linear_combination hc
    show 0 ≤ (idealTriangleSide 2 t).re ∧ (idealTriangleSide 2 t).re ≤ 1 ∧ _
    refine ⟨by nlinarith [sq_nonneg (idealTriangleSide 2 t).re],
      by nlinarith [sq_nonneg (idealTriangleSide 2 t).re], hc.ge⟩

/-- The three sides make up the frontier of `idealTriangle` within the upper half-plane: a point
`z` with `0 < Im z` lies on the frontier of `idealTriangle` iff it lies on one of the sides.
Catalogue: qt-def-ideal-triangle. -/
theorem upperHalfPlane_inter_frontier_idealTriangle :
    {z : ℂ | 0 < z.im} ∩ frontier idealTriangle = ⋃ j, Set.range (idealTriangleSide j) := by
  have hA : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 1 / 4 ≤ (z.re - 1 / 2) ^ 2 + z.im ^ 2} := by
    simp only [Set.ofPred_and]
    refine (isClosed_le ?_ ?_).inter ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)) <;> fun_prop
  have hU : IsOpen {z : ℂ | 0 < z.im ∧ 0 < z.re ∧ z.re < 1 ∧
      1 / 4 < (z.re - 1 / 2) ^ 2 + z.im ^ 2} := by
    simp only [Set.ofPred_and]
    refine (isOpen_lt ?_ ?_).inter ((isOpen_lt ?_ ?_).inter ((isOpen_lt ?_ ?_).inter
      (isOpen_lt ?_ ?_))) <;> fun_prop
  have hUT : {z : ℂ | 0 < z.im ∧ 0 < z.re ∧ z.re < 1 ∧
      1 / 4 < (z.re - 1 / 2) ^ 2 + z.im ^ 2} ⊆ idealTriangle :=
    fun z hz => ⟨hz.1, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  have hTA : idealTriangle ⊆
      {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 1 / 4 ≤ (z.re - 1 / 2) ^ 2 + z.im ^ 2} :=
    fun z hz => hz.2
  have notInt : ∀ (z : ℂ) (g : ℝ → ℂ), Continuous g → g 0 = z →
      (∀ ε : ℝ, 0 < ε → g ε ∉ idealTriangle) → z ∉ interior idealTriangle := by
    intro z g hg h0 hout hz
    have ht : Filter.Tendsto g (nhds 0) (nhds z) := h0 ▸ hg.tendsto 0
    have hev : ∀ᶠ ε in nhds (0 : ℝ), g ε ∈ idealTriangle :=
      ht (mem_interior_iff_mem_nhds.1 hz)
    obtain ⟨ε, hε, hpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    exact hout ε hpos hε
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨hy, hf⟩
    obtain ⟨hx0, hx1, hq⟩ := closure_minimal hTA hA hf.1
    have hzU : ¬(0 < z.im ∧ 0 < z.re ∧ z.re < 1 ∧ 1 / 4 < (z.re - 1 / 2) ^ 2 + z.im ^ 2) :=
      fun h => hf.2 (interior_maximal hUT hU h)
    rcases hx0.eq_or_lt with h | h
    · have hr : z ∈ Set.range (idealTriangleSide 0) := by
        rw [range_idealTriangleSide_zero]; exact ⟨h.symm, hy⟩
      exact ⟨0, hr⟩
    rcases hx1.eq_or_lt with h' | h'
    · have hr : z ∈ Set.range (idealTriangleSide 1) := by
        rw [range_idealTriangleSide_one]; exact ⟨h', hy⟩
      exact ⟨1, hr⟩
    · have hr : z ∈ Set.range (idealTriangleSide 2) := by
        rw [range_idealTriangleSide_two]
        exact ⟨hy, le_antisymm (not_lt.1 fun hl => hzU ⟨hy, h, h', hl⟩) hq⟩
      exact ⟨2, hr⟩
  · rintro ⟨j, t, rfl⟩
    refine ⟨idealTriangleSide_im_pos j t, subset_closure (idealTriangleSide_mem_idealTriangle j t),
      ?_⟩
    have h0 : idealTriangleSide 0 t ∉ interior idealTriangle := by
      refine notInt _ (fun ε => idealTriangleSide 0 t - ε) (by fun_prop) (by simp) ?_
      intro ε hε hm
      have := hm.2.1
      simp [idealTriangleSide_zero_eq_mk] at this
      linarith
    have h1 : idealTriangleSide 1 t ∉ interior idealTriangle := by
      refine notInt _ (fun ε => idealTriangleSide 1 t + ε) (by fun_prop) (by simp) ?_
      intro ε hε hm
      have := hm.2.2.1
      simp [idealTriangleSide_one_eq_mk] at this
      linarith
    have h2 : idealTriangleSide 2 t ∉ interior idealTriangle := by
      have h : idealTriangleSide 2 t ∈ Set.range (idealTriangleSide 2) := ⟨t, rfl⟩
      rw [range_idealTriangleSide_two] at h
      obtain ⟨hy, hc⟩ := h
      refine notInt _ (fun ε => (Real.exp (-ε) : ℂ) * idealTriangleSide 2 t) (by fun_prop)
        (by simp) ?_
      intro ε hε hm
      have hq := hm.2.2.2
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hq
      have hc0 : 0 < Real.exp (-ε) := Real.exp_pos _
      have hc1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      have hx : 0 < (idealTriangleSide 2 t).re := by nlinarith [mul_pos hy hy]
      have key : (Real.exp (-ε) * (idealTriangleSide 2 t).re - 1 / 2) ^ 2 +
          (Real.exp (-ε) * (idealTriangleSide 2 t).im) ^ 2 =
          1 / 4 - Real.exp (-ε) * (1 - Real.exp (-ε)) * (idealTriangleSide 2 t).re := by
        linear_combination Real.exp (-ε) ^ 2 * hc
      have hpos := mul_pos (mul_pos hc0 (sub_pos.2 hc1)) hx
      linarith
    fin_cases j
    · exact h0
    · exact h1
    · exact h2

/-- The Möbius group `GL(2, ℝ)` (acting on `ℝ ∪ {∞}` through `PGL(2, ℝ)`) is transitive on
triples of distinct points: any three distinct points `a, b, c` of `ℝ ∪ {∞}` are the images of
the vertices `0, 1, ∞` of `idealTriangle` under one Möbius map.
Catalogue: qt-def-ideal-triangle. -/
theorem exists_gl_smul_zero_one_infty (a b c : OnePoint ℝ) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ∃ g : GL (Fin 2) ℝ, g • ((0 : ℝ) : OnePoint ℝ) = a ∧ g • ((1 : ℝ) : OnePoint ℝ) = b ∧
      g • (OnePoint.infty : OnePoint ℝ) = c := by
  cases a with
  | infty =>
    cases b with
    | infty => exact absurd rfl hab
    | coe b =>
      cases c with
      | infty => exact absurd rfl hac
      | coe c =>
        have h1 : b - c ≠ 0 := sub_ne_zero.2 fun h => hbc (by rw [h])
        have hd : (!![c, b - c; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
          simp [Matrix.det_fin_two]
          intro h
          exact h1 (by linarith)
        obtain ⟨g, hg⟩ : ∃ g : GL (Fin 2) ℝ,
            (g : Matrix (Fin 2) (Fin 2) ℝ) = !![c, b - c; 1, 0] :=
          ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, rfl⟩
        refine ⟨g, ?_, ?_, ?_⟩ <;>
          simp [OnePoint.smul_some_eq_ite, OnePoint.smul_infty_eq_ite, hg]
  | coe a =>
    cases b with
    | infty =>
      cases c with
      | infty => exact absurd rfl hbc
      | coe c =>
        have h1 : a - c ≠ 0 := sub_ne_zero.2 fun h => hac (by rw [h])
        have hd : (!![c, -a; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
          simp [Matrix.det_fin_two]
          intro h
          exact h1 (by linarith)
        obtain ⟨g, hg⟩ : ∃ g : GL (Fin 2) ℝ,
            (g : Matrix (Fin 2) (Fin 2) ℝ) = !![c, -a; 1, -1] :=
          ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, rfl⟩
        refine ⟨g, ?_, ?_, ?_⟩ <;>
          simp [OnePoint.smul_some_eq_ite, OnePoint.smul_infty_eq_ite, hg]
    | coe b =>
      have h1 : b - a ≠ 0 := sub_ne_zero.2 fun h => hab (by rw [h])
      cases c with
      | infty =>
        have hd : (!![b - a, a; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
          simp [Matrix.det_fin_two]
          exact h1
        obtain ⟨g, hg⟩ : ∃ g : GL (Fin 2) ℝ,
            (g : Matrix (Fin 2) (Fin 2) ℝ) = !![b - a, a; 0, 1] :=
          ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, rfl⟩
        refine ⟨g, ?_, ?_, ?_⟩ <;>
          simp [OnePoint.smul_some_eq_ite, OnePoint.smul_infty_eq_ite, hg]
      | coe c =>
        have h2 : c - b ≠ 0 := sub_ne_zero.2 fun h => hbc (by rw [h])
        have h3 : c - a ≠ 0 := sub_ne_zero.2 fun h => hac (by rw [h])
        have hd : (!![c * (b - a), a * (c - b); b - a, c - b] :
            Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
          have e : (!![c * (b - a), a * (c - b); b - a, c - b] :
              Matrix (Fin 2) (Fin 2) ℝ).det = (b - a) * (c - b) * (c - a) := by
            simp [Matrix.det_fin_two]
            ring
          rw [e]
          exact mul_ne_zero (mul_ne_zero h1 h2) h3
        obtain ⟨g, hg⟩ : ∃ g : GL (Fin 2) ℝ,
            (g : Matrix (Fin 2) (Fin 2) ℝ) = !![c * (b - a), a * (c - b); b - a, c - b] :=
          ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, rfl⟩
        have e1 : b - a + (c - b) = c - a := by ring
        refine ⟨g, ?_, ?_, ?_⟩ <;>
          simp [OnePoint.smul_some_eq_ite, OnePoint.smul_infty_eq_ite, hg, h1, h2, e1, h3]
        rw [div_eq_iff h3]
        ring

end GluingFurtherChecks
