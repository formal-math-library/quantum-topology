import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.Code

/-!
# The diagram of the solid torus with its base point in a triangle

The two loops of the diagram of the solid torus are exchanged, and one of them is reversed.  This
turns the axes at their common point by a quarter, so that the base point moves from the hexagon
into a triangle.  The curves and the regions stay, and the hexagon is now a region away from the
base point.  The clauses of the diagram and of its code follow from those of the first diagram.
-/

namespace BorderedFloer.BorderedDiagramTest

noncomputable section

open HeegaardFloer SolidTorus
open Set Topology

/-- The two loops in the other order, the second one reversed. -/
def turnedLoop : Fin 2 → Circle → Space := ![solidLoop 1, fun u => solidLoop 0 u⁻¹]

/-- The quarters by which the chart at a crossing is turned: one at the common point of the loops,
none elsewhere. -/
def quarter : Fin 3 → ZMod 4 := ![1, 0, 0]

/-- The direction into which the positive real axis is turned. -/
def spin (p : Fin 3) : ℂ := Complex.I ^ (quarter p).val

theorem spin_zero : spin 0 = Complex.I := pow_one _

theorem spin_of_ne {p : Fin 3} (hp : p ≠ 0) : spin p = 1 := by
  fin_cases p
  · exact absurd rfl hp
  all_goals exact pow_zero _

theorem norm_spin (p : Fin 3) : ‖spin p‖ = 1 := by simp [spin]

theorem spin_ne_zero (p : Fin 3) : spin p ≠ 0 := by simp [spin]

/-- The charts of the turned diagram. -/
def turnedChart (p : Fin 3) : OpenPartialHomeomorph surface ℂ :=
  (chart p).transHomeomorph (Homeomorph.mulLeft₀ (spin p) (spin_ne_zero p)).symm

theorem turnedChart_symm (p : Fin 3) (z : ℂ) :
    (turnedChart p).symm z = (chart p).symm (spin p * z) := rfl

theorem spin_mul_mem_ball {p : Fin 3} {z : ℂ} {r : ℝ} :
    spin p * z ∈ Metric.ball (0 : ℂ) r ↔ z ∈ Metric.ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, norm_spin, one_mul]

theorem turnedChart_target (p : Fin 3) : (turnedChart p).target = Metric.ball 0 1 :=
  Set.ext fun _ => spin_mul_mem_ball

/-- The directions of the ends are turned. -/
theorem spin_mul_pow (p : Fin 3) (j : ZMod 4) :
    spin p * Complex.I ^ j.val = Complex.I ^ (j + quarter p).val := by
  rw [spin, ← pow_add, ZMod.val_add, ← Complex.I_pow_eq_pow_mod, add_comm]

/-- So are the corners. -/
theorem cornerSet_turnedChart (p : Fin 3) (j : ZMod 4) :
    cornerSet (turnedChart p) j = cornerSet (chart p) (j + quarter p) := by
  have h4 : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, Complex.I_pow_four]; norm_num
  have h : ∀ z : ℂ, z * (-Complex.I) ^ j.val =
      spin p * z * (-Complex.I) ^ (j + quarter p).val := fun z => by
    have hI : Complex.I ^ (quarter p).val * (-Complex.I) ^ (quarter p).val = 1 := by
      rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
    rw [ZMod.val_add, ← pow_eq_pow_mod _ h4, pow_add, spin]
    linear_combination (-z * (-Complex.I) ^ j.val) * hI
  ext y
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    rw [h z] at h2
    exact ⟨spin p * z, ⟨by rwa [norm_mul, norm_spin, one_mul], h2⟩, rfl⟩
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    have hz : spin p * ((spin p)⁻¹ * z) = z := mul_inv_cancel_left₀ (spin_ne_zero p) z
    refine ⟨(spin p)⁻¹ * z, ⟨?_, ?_⟩, ?_⟩
    · rwa [norm_mul, norm_inv, norm_spin, inv_one, one_mul]
    · rw [h, hz]
      exact h2
    · simp only [turnedChart_symm, hz]

/-! ### The curves -/

theorem range_turnedLoop :
    range (turnedLoop 0) = range (solidLoop 1) ∧ range (turnedLoop 1) = range (solidLoop 0) :=
  ⟨rfl, (Equiv.inv Circle).surjective.range_comp (solidLoop 0)⟩

/-- The α-curves are the same. -/
theorem turnedA_eq : (⋃ i : Fin 0, range (i.elim0 : Circle → Space)) ∪ ⋃ s, range (turnedLoop s) =
    solidA := by
  ext y
  simp [solidA, Fin.exists_fin_two, -mem_range, range_turnedLoop, or_comm]

/-- The loops are simple closed curves on the surface that meet only at their base point. -/
theorem turnedLoop_spec : (∀ s, IsEmbedding (turnedLoop s) ∧ range (turnedLoop s) ⊆ surface) ∧
    range (turnedLoop 0) ∩ range (turnedLoop 1) = {turnedLoop 0 1} ∧
    turnedLoop 1 1 = turnedLoop 0 1 := by
  obtain ⟨h, hmeet, h1⟩ := solidLoop_spec
  have h1' : turnedLoop 1 1 = solidLoop 0 1 := congrArg (solidLoop 0) inv_one
  refine ⟨fun s => ?_, ?_, h1'.trans h1.symm⟩
  · fin_cases s
    · exact h 1
    · exact ⟨(h 0).1.comp (Homeomorph.inv Circle).isEmbedding,
        range_turnedLoop.2.trans_subset (h 0).2⟩
  · rw [range_turnedLoop.1, range_turnedLoop.2, inter_comm, hmeet, ← h1]
    rfl

/-- The last parts of the loops are the positive axes of the turned chart. -/
theorem turned_ends : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
    (∃ r ∈ Ioo (0 : ℝ) 1, turnedLoop 0 (Circle.exp (2 * Real.pi * -t)) =
      (((turnedChart 0).symm (r : ℂ) : surface) : Space)) ∧
    ∃ r ∈ Ioo (0 : ℝ) 1, turnedLoop 1 (Circle.exp (2 * Real.pi * -t)) =
      (((turnedChart 0).symm (r * Complex.I) : surface) : Space) := by
  refine ⟨1 / 16, by norm_num, fun t ht => ?_⟩
  have hr : 16 * t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨⟨16 * t, hr, (solidLoop_exp (-t)).2.trans ?_⟩, 16 * t, hr, Eq.trans ?_
    ((solidLoop_exp t).1.trans ?_)⟩
  · rw [turnedChart_symm, spin_zero]
    congr 2
    push_cast
    ring
  · refine congrArg (solidLoop 0) ?_
    rw [← Circle.exp_neg]
    congr 1
    ring
  · rw [turnedChart_symm, spin_zero]
    congr 2
    push_cast
    linear_combination (-16 * t : ℂ) * Complex.I_mul_I

/-- In the charts the curves are the axes. -/
theorem turned_charts (p : Fin 3) : (turnedChart p).target = Metric.ball 0 1 ∧
    (((turnedChart p).symm 0 : surface) : Space) = crossing p ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((((turnedChart p).symm z : surface) : Space) ∈
        (if p = 0 then range (turnedLoop 0) else solidA) ↔ z.im = 0) ∧
      ((((turnedChart p).symm z : surface) : Space) ∈
        (if p = 0 then range (turnedLoop 1) else solidB) ↔ z.re = 0) ∧
      (p = 0 → (((turnedChart p).symm z : surface) : Space) ∈ solidA → z.im = 0 ∨ z.re = 0) ∧
      (p = 0 → (((turnedChart p).symm z : surface) : Space) ∉ solidB) := by
  obtain ⟨-, h0, h⟩ := solid_charts areCharts_chart p
  refine ⟨turnedChart_target p, by rw [turnedChart_symm, mul_zero, h0], fun z hz => ?_⟩
  have hz' := h (spin p * z) (spin_mul_mem_ball.2 hz)
  rw [turnedChart_symm]
  by_cases hp : p = 0
  · subst hp
    simp only [if_true, spin_zero, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, zero_sub, neg_eq_zero, forall_const] at hz' ⊢
    rw [range_turnedLoop.1, range_turnedLoop.2]
    exact ⟨hz'.2.1, hz'.1, fun h => (hz'.2.2.1 h).symm, hz'.2.2.2⟩
  · simpa only [hp, if_false, spin_of_ne hp, one_mul] using hz'

/-- The charts induce one orientation. -/
theorem turned_coherent : AreCoherentlyOriented turnedChart := by
  let θ : Fin 3 → ℝ := ![Real.pi / 2, 0, 0]
  have hθ : ∀ p, Complex.exp (θ p * Complex.I) = spin p := fun p => by
    fin_cases p
    · simp [θ, spin_zero, Complex.exp_pi_div_two_mul_I]
    all_goals simp [θ, spin_of_ne]
  refine fun p q => ⟨fun t z => (torusMap
    ((1 - t) • planeChart p (Complex.exp (((1 - t) * θ p + t * θ q : ℝ) * Complex.I) * z) +
      t • planeChart q (Complex.exp (((1 - t) * θ p + t * θ q : ℝ) * Complex.I) * z)) : Space),
    ?_, fun t ht => ⟨fun z hz w hw h => ?_, fun z hz => (torusMap _).2⟩, fun z hz => ⟨?_, ?_⟩⟩
  · refine (continuous_torusMap.comp ?_).continuousOn
    have h : Continuous fun x : ℝ × ℂ =>
        Complex.exp (((1 - x.1) * θ p + x.1 * θ q : ℝ) * Complex.I) * x.2 := by fun_prop
    exact ((continuous_const.sub continuous_fst).smul ((continuous_planeChart p).comp h)).add
      (continuous_fst.smul ((continuous_planeChart q).comp h))
  · have hb : ∀ x ∈ Metric.ball (0 : ℂ) 1,
        Complex.exp (((1 - t) * θ p + t * θ q : ℝ) * Complex.I) * x ∈ Metric.ball (0 : ℂ) 1 :=
      fun x hx => by
        rw [mem_ball_zero_iff] at hx ⊢
        rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _)
      (injOn_interp p q ht (hb z hz) (hb w hw) (Subtype.ext h))
  · simp [turnedChart_symm, chart_symm, hθ]
  · simp [turnedChart_symm, chart_symm, hθ]

/-! ### The code -/

/-- The α-curve through a crossing. -/
def turnedLow : Fin 3 → Fin 0 ⊕ Fin 2 := ![Sum.inr 0, Sum.inr 0, Sum.inr 1]

/-- The arcs: those of the first diagram, with other labels at the common point of the loops. -/
def turnedEdge (d : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 :=
  let d' := solidEdge (d.1, d.2 + quarter d.1)
  (d'.1, d'.2 - quarter d'.1)

/-- The corners in the region of the base point, those of a triangle. -/
def turnedBase : Finset (Fin 3 × ZMod 4) := {(0, 0), (1, 3), (2, 0)}

/-- The crossings of the diagram. -/
theorem turned_points : Function.Injective crossing ∧ crossing 0 = turnedLoop 0 1 ∧
    crossing 0 ∉ solidB ∧
    ∀ y, y ∈ range crossing ↔ y = turnedLoop 0 1 ∨ y ∈ solidA ∩ solidB := by
  have h : turnedLoop 0 1 = solidLoop 0 1 := solidLoop_spec.2.2
  rw [h]
  exact solid_points

/-- The crossing `1` is on the first loop, the crossing `2` on the second. -/
theorem turned_curves {p : Fin 3} (hp : p ≠ 0) :
    (∃ u, Sum.elim (fun i : Fin 0 => (i.elim0 : Circle → Space)) turnedLoop (turnedLow p) u =
      crossing p) ∧ ∃ u, solidBeta (solidUp p) u = crossing p := by
  refine ⟨?_, (solid_curves hp).2⟩
  have h := (solid_curves hp).1
  fin_cases p
  · exact absurd rfl hp
  · exact h
  · exact range_turnedLoop.2.ge h

/-- Each arc bounds a strip that runs from corner to corner. -/
theorem turned_arcs (d : Fin 3 × ZMod 4) :
    turnedEdge (turnedEdge d) = d ∧ turnedEdge d ≠ d ∧ ∃ h : ℝ → ℝ → Space,
      ContinuousOn (Function.uncurry h) (Icc 0 1 ×ˢ Icc 0 1) ∧
      h 0 0 = crossing d.1 ∧ h 1 0 = crossing (turnedEdge d).1 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, h t 0 ∈ solidA ∪ solidB ∧ h t 0 ∉ range crossing) ∧
      (∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
        h t 0 = (((turnedChart d.1).symm (r * Complex.I ^ d.2.val) : surface) : Space)) ∧
      (∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
        h t 0 = (((turnedChart (turnedEdge d).1).symm
          (r * Complex.I ^ (turnedEdge d).2.val) : surface) : Space)) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ cornerSet (turnedChart d.1) d.2 ∧
        h 1 s ∈ cornerSet (turnedChart (faceNext turnedEdge d).1) (faceNext turnedEdge d).2 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, h t s ∈ surface \ (solidA ∪ solidB) := by
  have he : ∀ (e : Fin 3 × ZMod 4) (r : ℝ), (turnedChart e.1).symm (r * Complex.I ^ e.2.val) =
      (chart e.1).symm (r * Complex.I ^ (e.2 + quarter e.1).val) := fun e r => by
    rw [turnedChart_symm, mul_left_comm, spin_mul_pow]
  have h2 : (turnedEdge d).2 + quarter (turnedEdge d).1 =
      (solidEdge (d.1, d.2 + quarter d.1)).2 := sub_add_cancel _ _
  have h3 : (faceNext turnedEdge d).2 + quarter (faceNext turnedEdge d).1 =
      (faceNext solidEdge (d.1, d.2 + quarter d.1)).2 := by
    rw [faceNext, faceNext, ← h2]
    exact sub_add_eq_add_sub _ _ _
  simp only [he, cornerSet_turnedChart, h2, h3]
  exact ⟨(by decide : ∀ d, turnedEdge (turnedEdge d) = d) d,
    (by decide : ∀ d, turnedEdge d ≠ d) d,
    (solid_arcs isAlmostAll_surface areCharts_chart (d.1, d.2 + quarter d.1)).2.2⟩

/-- The corners in a face, in the turned labels. -/
theorem turned_corners {i : Fin 3} {w : Space} (hw : w ∈ face i) (d : Fin 3 × ZMod 4) :
    cornerSet (turnedChart d.1) d.2 ⊆ region surface (solidA ∪ solidB) w ↔
      pieceOf (d.1, d.2 + quarter d.1) = i := by
  rw [cornerSet_turnedChart]
  exact (solid_corners subset_rfl areCharts_chart hw ((face_subset i).trans sdiff_subset)).2
    (d.1, d.2 + quarter d.1)

/-- A point in the region of the base point. -/
def turnedMiddle : Space := torusMap ⟨5 / 6, 1 / 6⟩

theorem turnedMiddle_mem_face : turnedMiddle ∈ face 1 :=
  ⟨⟨5 / 6, 1 / 6⟩, by norm_num [piece], rfl⟩

/-- The corners in the region of the base point. -/
theorem turned_base :
    cornerSet (turnedChart 0) 0 ⊆ region surface (solidA ∪ solidB) turnedMiddle ∧
      ∀ d, d ∈ turnedBase ↔
        cornerSet (turnedChart d.1) d.2 ⊆ region surface (solidA ∪ solidB) turnedMiddle :=
  ⟨(turned_corners turnedMiddle_mem_face (0, 0)).2 rfl, fun d =>
    (by decide : ∀ d, d ∈ turnedBase ↔ pieceOf (d.1, d.2 + quarter d.1) = 1) d |>.trans
      (turned_corners turnedMiddle_mem_face d).symm⟩

/-- All regions are discs with corners. -/
theorem turned_discs {y : Space} (hy : y ∈ offCurves) :
    Nonempty (region surface (solidA ∪ solidB) y ≃ₜ Metric.ball (0 : ℂ) 1) ∧
      ∃ d : Fin 3 × ZMod 4,
        cornerSet (turnedChart d.1) d.2 ⊆ region surface (solidA ∪ solidB) y := by
  obtain ⟨i, hi⟩ := exists_face hy
  obtain ⟨d, hd⟩ := (by decide : ∀ i, ∃ d : Fin 3 × ZMod 4,
    pieceOf (d.1, d.2 + quarter d.1) = i) i
  exact ⟨by rw [region_eq_face hi]; exact nonempty_homeomorph_face _,
    d, (turned_corners hi d).2 hd⟩

/-- The disc of radius one half of the turned chart. -/
theorem turned_halfDisc :
    (fun x => (((turnedChart 0).symm x : surface) : Space)) '' Metric.ball 0 (1 / 2) =
      halfDisc := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨spin 0 * z, spin_mul_mem_ball.2 hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have h : spin 0 * ((spin 0)⁻¹ * z) = z := mul_inv_cancel_left₀ (spin_ne_zero 0) z
    refine ⟨(spin 0)⁻¹ * z, spin_mul_mem_ball.1 (h.symm ▸ hz), ?_⟩
    simp only [turnedChart_symm, h]

end

end BorderedFloer.BorderedDiagramTest
