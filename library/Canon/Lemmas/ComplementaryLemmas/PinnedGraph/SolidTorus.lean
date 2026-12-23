import Canon.Lemmas.ComplementaryLemmas.PinnedGraph.Annulus
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The core of the open solid torus

A ball around a point of the core of the open solid torus and a band around the core that starts and
ends at this point.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.PinnedGraph

/-- The covering of the open solid torus by `ℝ³`.  The unit ball becomes a ball around a point of the
core. -/
def coreBall : C(EuclideanSpace ℝ (Fin 3), Circle × ℝ × ℝ) :=
  ⟨fun x => (Circle.exp (x 0), x 1, x 2), by fun_prop⟩

theorem isLocalHomeomorph_coreBall : IsLocalHomeomorph coreBall := by
  have h : IsLocalHomeomorph (Prod.map Circle.exp id : ℝ × ℝ × ℝ → Circle × ℝ × ℝ) := by
    intro x
    obtain ⟨φ, hx, hφ⟩ := isLocalHomeomorph_circleExp x.1
    exact ⟨φ.prod (OpenPartialHomeomorph.refl _), ⟨hx, mem_univ _⟩, by rw [hφ]; rfl⟩
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ ℝ × ℝ × ℝ :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun p => !₂[p.1, p.2.1, p.2.2]
      left_inv := fun x => by ext i; fin_cases i <;> rfl
      right_inv := fun p => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i <;> simp <;> fun_prop }
  exact h.comp e.isLocalHomeomorph

theorem abs_apply_le {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) (i : Fin 3) : |x i| ≤ 1 :=
  (PiLp.norm_apply_le x i).trans hx

theorem exp_injective {a b : ℝ} (h : |a - b| < 2 * Real.pi) (he : Circle.exp a = Circle.exp b) :
    a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have hp := Real.pi_pos
  rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
  have h1 : |(m : ℝ)| < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have h2 : |m| < 1 := by exact_mod_cast h1
  rw [Int.abs_lt_one_iff] at h2
  rw [hm, h2]
  simp

theorem injOn_coreBall : InjOn coreBall (Metric.closedBall 0 1) := by
  intro x hx y hy h
  rw [mem_closedBall_zero_iff] at hx hy
  have h0 : Circle.exp (x 0) = Circle.exp (y 0) := congrArg Prod.fst h
  have h1 : x 1 = y 1 := congrArg (fun p => p.2.1) h
  have h2 : x 2 = y 2 := congrArg (fun p => p.2.2) h
  have hx := abs_le.1 (abs_apply_le hx 0)
  have hy := abs_le.1 (abs_apply_le hy 0)
  have h3 := exp_injective (abs_lt.2 ⟨by linarith [Real.pi_gt_three], by
    linarith [Real.pi_gt_three]⟩) h0
  ext i
  fin_cases i
  exacts [h3, h1, h2]

theorem isEmbedding_coreBall :
    IsEmbedding fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 => coreBall x :=
  ((coreBall.continuous.comp continuous_subtype_val).isClosedEmbedding fun x y h =>
    Subtype.ext (injOn_coreBall x.2 y.2 h)).isEmbedding

theorem image_coreBall_mem_nhds :
    coreBall '' Metric.closedBall 0 1 ∈ 𝓝 ((1, 0, 0) : Circle × ℝ × ℝ) := by
  have ha : ContinuousAt (fun p : Circle × ℝ × ℝ => |Complex.arg (p.1 : ℂ)|) (1, 0, 0) := by
    have : ContinuousAt (fun p : Circle × ℝ × ℝ => (p.1 : ℂ)) (1, 0, 0) := by fun_prop
    exact (ContinuousAt.comp (f := fun p : Circle × ℝ × ℝ => (p.1 : ℂ))
      (Complex.continuousAt_arg (by simp)) this).abs
  have hb : ContinuousAt (fun p : Circle × ℝ × ℝ => |p.2.1|) (1, 0, 0) := by fun_prop
  have hc : ContinuousAt (fun p : Circle × ℝ × ℝ => |p.2.2|) (1, 0, 0) := by fun_prop
  have h1 := ha.eventually_lt_const (u := 1 / 2) (by simp)
  have h2 := hb.eventually_lt_const (u := 1 / 2) (by simp)
  have h3 := hc.eventually_lt_const (u := 1 / 2) (by simp)
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  refine ⟨!₂[Complex.arg (p.1 : ℂ), p.2.1, p.2.2], ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_iff]
    refine ⟨zero_le_one, ?_⟩
    simp only [Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [abs_nonneg (Complex.arg (p.1 : ℂ)), abs_nonneg p.2.1, abs_nonneg p.2.2]
  · exact Prod.ext (Circle.exp_arg p.1) rfl

/-- The core meets the ball in the rays to the poles. -/
theorem inter_image_coreBall {Γ : Set (Circle × ℝ × ℝ)} (hΓ : ∀ p, p ∈ Γ ↔ p.2 = 0) :
    Γ ∩ coreBall '' Metric.closedBall 0 1 = coreBall '' {x | ‖x‖ ≤ 1 ∧ ∃ j, ∃ t : ℝ, 0 ≤ t ∧
      x = t • (pole j : EuclideanSpace ℝ (Fin 3))} := by
  ext p
  constructor
  · rintro ⟨hp, x, hx, rfl⟩
    have h := (hΓ _).1 hp
    have h1 : x 1 = 0 := congrArg Prod.fst h
    have h2 : x 2 = 0 := congrArg Prod.snd h
    refine ⟨x, ⟨mem_closedBall_zero_iff.1 hx, ?_⟩, rfl⟩
    rcases le_total 0 (x 0) with h0 | h0
    · refine ⟨0, x 0, h0, ?_⟩
      ext i
      fin_cases i <;> simp [pole, h1, h2]
    · refine ⟨1, -x 0, by linarith, ?_⟩
      ext i
      fin_cases i <;> simp [pole, h1, h2]
  · rintro ⟨x, ⟨hx, j, t, -, ht⟩, rfl⟩
    refine ⟨(hΓ _).2 (Prod.ext ?_ ?_), mem_image_of_mem _ (mem_closedBall_zero_iff.2 hx)⟩
    · show x 1 = 0
      rw [ht]
      simp [pole]
    · show x 2 = 0
      rw [ht]
      simp [pole]

/-- The band around the core of the open solid torus, which starts and ends at `1`. -/
def coreBand : C(I × I, Circle × ℝ × ℝ) :=
  ⟨fun p => (Circle.exp (2 * Real.pi * p.1), (p.2 : ℝ) - 1 / 2, 0), by fun_prop⟩

theorem coreBand_eq {p p' : I × I} (h : |(p.1 : ℝ) - p'.1| < 1) (he : coreBand p = coreBand p') :
    p = p' := by
  have h0 : Circle.exp (2 * Real.pi * p.1) = Circle.exp (2 * Real.pi * p'.1) :=
    congrArg Prod.fst he
  have h1 : (p.2 : ℝ) - 1 / 2 = p'.2 - 1 / 2 := congrArg (fun q => q.2.1) he
  have hp := Real.pi_pos
  have h2 := exp_injective (by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith) h0
  exact Prod.ext (Subtype.ext (mul_left_cancel₀ (by positivity) h2))
    (Subtype.ext (by linarith))

theorem coreBand_zero : coreBand (0, ⟨1 / 2, by norm_num, by norm_num⟩) = (1, 0, 0) := by
  simp [coreBand]

theorem coreBand_one : coreBand (1, ⟨1 / 2, by norm_num, by norm_num⟩) = (1, 0, 0) := by
  simp [coreBand]

theorem mem_range_coreBand {p : Circle × ℝ × ℝ} :
    p ∈ range (fun t => coreBand (t, ⟨1 / 2, by norm_num, by norm_num⟩)) ↔ p.2 = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [coreBand]
  · rintro hp
    have hpi := Real.pi_pos
    have ha := Complex.neg_pi_lt_arg (p.1 : ℂ)
    have hb := Complex.arg_le_pi (p.1 : ℂ)
    rcases le_total 0 (Complex.arg (p.1 : ℂ)) with h0 | h0
    · refine ⟨⟨Complex.arg (p.1 : ℂ) / (2 * Real.pi), by positivity, ?_⟩, ?_⟩
      · rw [div_le_one (by positivity)]
        linarith
      · refine Prod.ext ?_ (by rw [hp]; simp [coreBand])
        show Circle.exp (2 * Real.pi * (Complex.arg (p.1 : ℂ) / (2 * Real.pi))) = p.1
        rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
    · refine ⟨⟨Complex.arg (p.1 : ℂ) / (2 * Real.pi) + 1, ?_, ?_⟩, ?_⟩
      · rw [← neg_le_iff_add_nonneg, le_div_iff₀ (by positivity)]
        linarith
      · have := div_nonpos_of_nonpos_of_nonneg h0 (by positivity : 0 ≤ 2 * Real.pi)
        linarith
      · refine Prod.ext ?_ (by rw [hp]; simp [coreBand])
        show Circle.exp (2 * Real.pi * (Complex.arg (p.1 : ℂ) / (2 * Real.pi) + 1)) = p.1
        rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one, Circle.exp_add_two_pi,
          Circle.exp_arg]

theorem coreBand_mem_image_coreBall {t : I} {a : ℝ} (ha : |a| ≤ 1)
    (h : Circle.exp (2 * Real.pi * t) = Circle.exp a) :
    coreBand (t, ⟨1 / 2, by norm_num, by norm_num⟩) ∈ coreBall '' Metric.closedBall 0 1 := by
  refine ⟨!₂[a, 0, 0], ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_iff]
    exact ⟨zero_le_one, by simpa using ha⟩
  · simp [coreBall, coreBand, h]

/-- On the band the starts of the boundary circles lie on one side of the core, and between them
and the vertex the core runs in the ball. -/
theorem exists_coreBand_eq_coreBall (j : Fin 2) : ∃ p : I × I, 1 / 2 < (p.2 : ℝ) ∧
    (∀ t : I, (if j = 1 then p.1 ≤ t else t ≤ p.1) →
      coreBand (t, ⟨1 / 2, by norm_num, by norm_num⟩) ∈ coreBall '' Metric.closedBall 0 1) ∧
    coreBand p = coreBall !₂[if j = 0 then 7 / 8 else -(7 / 8), √(1 - (7 / 8) ^ 2), 0] := by
  have hp := Real.pi_gt_three
  have hs : √(1 - (7 / 8) ^ 2) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hs' : 0 < √(1 - (7 / 8 : ℝ) ^ 2) := Real.sqrt_pos.2 (by norm_num)
  have ht : 7 / (16 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  let y : I := ⟨1 / 2 + √(1 - (7 / 8) ^ 2), by positivity, by linarith⟩
  let x : I := ⟨7 / (16 * Real.pi), by positivity, ht⟩
  have hx : 2 * Real.pi * x = 7 / 8 := by
    simp only [x]
    field_simp
    norm_num
  fin_cases j
  · refine ⟨(x, y), by simpa [y] using hs', fun t h => ?_, ?_⟩
    · have h' : (t : ℝ) ≤ x := by simpa using h
      have h0 := t.2.1
      refine coreBand_mem_image_coreBall (a := 2 * Real.pi * t) ?_ rfl
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    · simp [coreBand, coreBall, hx, y]
  · have hsx : ((unitInterval.symm x : I) : ℝ) = 1 - x := rfl
    have he : ∀ t : ℝ, Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * (t - 1)) := by
      intro t
      rw [mul_sub, mul_one, Circle.exp_sub]
      simp
    refine ⟨(unitInterval.symm x, y), by simpa [y] using hs', fun t h => ?_, ?_⟩
    · have h' : ((unitInterval.symm x : I) : ℝ) ≤ t := by exact_mod_cast (if_pos rfl).mp h
      rw [hsx] at h'
      refine coreBand_mem_image_coreBall (a := 2 * Real.pi * (t - 1)) ?_ (he t)
      rw [abs_le]
      constructor <;> nlinarith [t.2.2]
    · have hc : 2 * Real.pi * (1 - (x : ℝ) - 1) = -(7 / 8) := by linarith
      simp [coreBand, coreBall, y]
      rw [he, hc, Circle.exp_neg]

theorem isEmbedding_coreBand_restrict {S : Set (I × I)} (hS : IsClosed S)
    (h : ∀ p ∈ S, ∀ p' ∈ S, |(p.1 : ℝ) - p'.1| < 1) :
    IsEmbedding fun p : S => coreBand p := by
  have := isCompact_iff_compactSpace.1 hS.isCompact
  exact ((coreBand.continuous.comp continuous_subtype_val).isClosedEmbedding fun p p' hp =>
    Subtype.ext (coreBand_eq (h p p.2 p' p'.2) hp)).isEmbedding

end ComplementaryLemmas.PinnedGraph
