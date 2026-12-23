/-
Two points that move together around a circle.
-/
import Canon.Lemmas.FactorizationHomology.Particles.ConfigurationSheets
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Two points of the plane that move around a circle

Two points `w + r` and `w - r` move with a point `w` on a circle around zero of radius greater than
`r`. Up to homotopy, this path of configurations of points different from zero is composed of two
paths on which one point moves around zero and the other stays far away, once on the right and once
on the left.

* `FactorizationHomology.AnnulusReversal.IsCocycle.circle_eq_add`: the values of a cocycle.
-/

open CategoryTheory Simplicial Opposite Topology Set Metric
open scoped Real

noncomputable section

namespace FactorizationHomology.AnnulusReversal

/-- A point that moves around a circle. -/
def circle : C(ℝ, ℂ) := ⟨fun t => 2 * Complex.exp (2 * π * Complex.I * t), by fun_prop⟩

/-- The distance from zero. -/
theorem circle_mem (t : ℝ) : circle t ∈ sphere (0 : ℂ) 2 := by
  rw [mem_sphere_zero_iff_norm, circle, ContinuousMap.coe_mk, norm_mul, Complex.norm_exp]
  simp

/-- The real part. -/
theorem re_circle (t : ℝ) : (circle t).re = 2 * Real.cos (2 * π * t) := by
  simp [circle, Complex.exp_re]

/-- The circle as a path. -/
def loop : C(stdSimplex ℝ (Fin 2), ℂ) := circle.comp (affineSimplex ![0, 1])

/-- The points of the circle. -/
theorem loop_apply (p) : loop p = 2 * Complex.exp (2 * π * Complex.I * p 1) := by
  simp [loop, affineSimplex, circle]

/-- The distance from zero. -/
theorem loop_mem (p) : loop p ∈ sphere (0 : ℂ) 2 := circle_mem _

/-- A smaller circle. -/
def smallLoop : C(stdSimplex ℝ (Fin 2), ℂ) := ⟨fun p => loop p / 4, by fun_prop⟩

/-- The circle with another centre. -/
def movedLoop (r : ℝ) : C(stdSimplex ℝ (Fin 2), ℂ) := ⟨fun p => loop p + r, by fun_prop⟩

variable {X : TopCat.{0}} {R : X → X → Prop} {z : C(X, ℂ)} {G : Type*} [AddCommGroup G]
  {c : (TopCat.configurations X R) _⦋1⦌ → G} (hc : IsCocycle c) (hz : IsEmbedding z)
  (hR : ∀ x y, R x y ↔ x ≠ y)
include hc hz hR

section

variable {ι : Type*} [Finite ι]

/-- A cocycle has the same value on all families of points that move with a point on a circle. -/
theorem IsCocycle.eq_of_loop {F : ι → C(ℝ × ℂ, ℂ)} (h : IsSheet z (Icc 0 1 ×ˢ sphere 0 2) F)
    {S S' : (TopCat.configurations X R) _⦋1⦌}
    (hS : tracks z S = range fun i => (F i).comp (.prodMk (.const _ 0) loop))
    (hS' : tracks z S' = range fun i => (F i).comp (.prodMk (.const _ 1) loop)) : c S = c S' := by
  have hm (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
      (p.1, circle p.2) ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 2 := ⟨hp.1, circle_mem _⟩
  refine hc.eq_of_isSheet hz hR (g := fun i => (F i).comp (.prodMap (.id _) circle))
    ⟨fun i p hp => h.mem_range i _ (hm p hp), fun i j hij p hp => h.ne i j hij _ (hm p hp)⟩
    (fun i s _ => congrArg (fun w => F i (s, w)) ?_) hS (fun i p => ?_) hS' (fun i p => ?_)
  · simp [circle]
  · simp [loop, affineSimplex]
  · simp [loop, affineSimplex]

/-- Points that move with a point on a circle can be exchanged on one half of it. -/
theorem IsCocycle.add_eq_add {g : Fin 2 → Fin 2 → ι → C(ℂ, ℂ)}
    (h : ∀ i j, IsSheet z (sphere 0 2) (g i j))
    (h₁ : ∀ j k, ∀ w : ℂ, 0 ≤ w.re → g 0 j k w = g 1 j k w)
    (h₂ : ∀ i k, ∀ w : ℂ, w.re ≤ 0 → g i 0 k w = g i 1 k w)
    {S : Fin 2 → Fin 2 → (TopCat.configurations X R) _⦋1⦌}
    (hS : ∀ i j, tracks z (S i j) = range fun k => (g i j k).comp loop) :
    c (S 0 0) + c (S 1 1) = c (S 0 1) + c (S 1 0) := by
  have h' (i j) : IsSheet z (Icc 0 1) fun k => (g i j k).comp circle :=
    ⟨fun k t _ => (h i j).mem_range k _ (circle_mem t), fun k l hkl t _ =>
      (h i j).ne k l hkl _ (circle_mem t)⟩
  choose F hF using fun i j => (h' i j).exists_primitive hz hR (convex_Icc 0 1) hc
  have key {i j k l : Fin 2} {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q)
      (h'' : ∀ m, ∀ t ∈ Icc p q, g i j m (circle t) = g k l m (circle t)) :
      F i j q - F i j p = F k l q - F k l p := by
    have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp, hpq.trans hq⟩
    have hq' : q ∈ Icc (0 : ℝ) 1 := ⟨hp.trans hpq, hq⟩
    have hu := affineSimplex_mem (convex_Icc p q) (a := ![p, q])
      (by simp [Fin.forall_fin_succ, hpq])
    obtain ⟨T, hT⟩ := (h' i j).exists_tracks_eq hz hR
      fun s => (Icc_subset_Icc hp hq (hu s) : affineSimplex ![p, q] s ∈ Icc (0 : ℝ) 1)
    rw [← hF i j p hp' q hq' T hT, hF k l p hp' q hq' T (hT.trans (congrArg range (funext fun i =>
      ContinuousMap.ext fun s => h'' i _ (hu s))))]
  -- the first quarter, the half on the left and the last quarter
  have l (j k) (t) (ht : t ∈ Icc (0 : ℝ) (1 / 4)) := h₁ j k (circle t) (by
    rw [re_circle]
    exact mul_nonneg zero_le_two (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2])))
  have m (i k) (t) (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) := h₂ i k (circle t) (by
    rw [re_circle]
    exact mul_nonpos_of_nonneg_of_nonpos zero_le_two (Real.cos_nonpos_of_pi_div_two_le_of_le
      (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2])))
  have r (j k) (t) (ht : t ∈ Icc (3 / 4 : ℝ) 1) := h₁ j k (circle t) (by
    rw [re_circle, ← Real.cos_sub_two_pi]
    exact mul_nonneg zero_le_two (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2])))
  have e₁ : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have e₂ : (1 / 4 : ℝ) ≤ 3 / 4 := by norm_num
  have e₃ : (3 / 4 : ℝ) ≤ 1 := by norm_num
  have k (i j) := hF i j 0 (by simp) 1 (by simp) (S i j) (hS i j)
  rw [k, k, k, k]
  linear_combination (norm := abel)
    key le_rfl (e₂.trans e₃) e₁ (l 0) - key le_rfl (e₂.trans e₃) e₁ (l 1) +
    key (e₁.trans e₂) le_rfl e₃ (r 0) - key (e₁.trans e₂) le_rfl e₃ (r 1) +
    key e₁ e₃ e₂ (m 0) - key e₁ e₃ e₂ (m 1)

end

omit hc hz hR

/-- A point on a circle, moved by `r` and then drawn towards zero. -/
def inward (r : ℝ) : C(ℝ × ℂ, ℂ) :=
  ⟨fun p => (1 - p.1) * (p.2 + r) + p.1 * (p.2 / 4), by fun_prop⟩

/-- A point on the right half of a circle, moved by `r` and then drawn to `2`. -/
def rightward (r : ℝ) : C(ℝ × ℂ, ℂ) :=
  ⟨fun p => (1 - p.1) * ((max p.2.re 0 : ℝ) + p.2.im * Complex.I + r) + p.1 * 2, by fun_prop⟩

/-- A point on the left half of a circle, moved by `-r` and then drawn to `-2`. -/
def leftward (r : ℝ) : C(ℝ × ℂ, ℂ) :=
  ⟨fun p => (1 - p.1) * ((min p.2.re 0 : ℝ) + p.2.im * Complex.I - r) - p.1 * 2, by fun_prop⟩

/-- Two points on a circle, moved apart. -/
def apart (r : ℝ) (i j : Fin 2) : Fin 2 → C(ℝ × ℂ, ℂ) :=
  ![![inward r, rightward r] i, ![inward (-r), leftward r] j]

section

variable {r s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 2)
include hs

/-- Positive numbers between positive numbers. -/
theorem lerp_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < (1 - s) * x + s * y :=
  convex_Ioi (0 : ℝ) hx hy (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)

/-- The point on the right. -/
theorem re_rightward_pos (hr : 0 < r) : 0 < (rightward r (s, w)).re := by
  simpa [rightward] using lerp_pos hs (add_pos_of_nonneg_of_pos (le_max_right w.re 0) hr) two_pos

/-- The point on the left. -/
theorem re_leftward_neg (hr : 0 < r) : (leftward r (s, w)).re < 0 := by
  have := lerp_pos hs (add_pos_of_nonneg_of_pos (neg_nonneg.2 (min_le_right w.re 0)) hr) two_pos
  simp [leftward]
  linarith

include hw

/-- The point that is drawn inwards does not meet zero. -/
theorem inward_ne_zero (hr : |r| < 2) : inward r (s, w) ≠ 0 := fun h => by
  have h' : ((1 - s + s / 4 : ℝ) : ℂ) * w = -((1 - s) * r : ℝ) := by
    change (1 - (s : ℂ)) * (w + r) + s * (w / 4) = 0 at h
    push_cast
    linear_combination h
  have h'' := congrArg norm h'
  rw [norm_mul, norm_neg, mem_sphere_zero_iff_norm.1 hw, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hs.1, hs.2]), norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 hs.2)] at h''
  linarith [lerp_pos hs (sub_pos.2 hr) one_half_pos]

/-- The point on the right stays on the right of the other point. -/
theorem re_inward_lt_re_rightward (hr : 0 < r) :
    (inward (-r) (s, w)).re < (rightward r (s, w)).re := by
  have h := (Complex.re_le_norm w).trans_eq (mem_sphere_zero_iff_norm.1 hw)
  have := lerp_pos hs (x := max w.re 0 - w.re + 2 * r) (y := 2 - w.re / 4)
    (by linarith [le_max_left w.re 0]) (by linarith)
  simp [inward, rightward]
  linarith

/-- The point on the left stays on the left of the other point. -/
theorem re_leftward_lt_re_inward (hr : 0 < r) :
    (leftward r (s, w)).re < (inward r (s, w)).re := by
  have h := neg_le_of_abs_le ((Complex.abs_re_le_norm w).trans_eq (mem_sphere_zero_iff_norm.1 hw))
  have := lerp_pos hs (x := w.re - min w.re 0 + 2 * r) (y := 2 + w.re / 4)
    (by linarith [min_le_left w.re 0]) (by linarith)
  simp [inward, leftward]
  linarith

end

include hc hz hR

/-- **Two points that move together around a circle.** -/
theorem IsCocycle.circle_eq_add (hz' : range z = {w | w ≠ (0 : ℂ)}) {r : ℝ} (hr : 0 < r)
    (hr' : r < 2) {S S₁ S₂ : (TopCat.configurations X R) _⦋1⦌}
    (hS : tracks z S = {movedLoop r, movedLoop (-r)})
    (hS₁ : tracks z S₁ = {.const _ 2, smallLoop}) (hS₂ : tracks z S₂ = {smallLoop, .const _ (-2)}) :
    c S = c S₁ + c S₂ := by
  have hre {a b : ℂ} (h : a.re < b.re) : a ≠ b := fun e => h.ne (congrArg _ e)
  have hr₁ : |r| < 2 := by rwa [abs_of_pos hr]
  have hr₂ : |-r| < 2 := by rwa [abs_neg]
  have hF (i j : Fin 2) (hij : ¬ (i = 0 ∧ j = 0)) :
      IsSheet z (Icc 0 1 ×ˢ sphere 0 2) (apart r i j) := isSheet_pair fun x hx => by
    rw [hz']
    fin_cases i <;> fin_cases j
    · exact (hij ⟨rfl, rfl⟩).elim
    · exact ⟨inward_ne_zero hx.1 hx.2 hr₁, hre (re_leftward_neg hx.1 hr),
        (hre (re_leftward_lt_re_inward hx.1 hx.2 hr)).symm⟩
    · exact ⟨(hre (re_rightward_pos hx.1 hr)).symm, inward_ne_zero hx.1 hx.2 hr₂,
        (hre (re_inward_lt_re_rightward hx.1 hx.2 hr)).symm⟩
    · exact ⟨(hre (re_rightward_pos hx.1 hr)).symm, hre (re_leftward_neg hx.1 hr),
        (hre ((re_leftward_neg hx.1 hr).trans (re_rightward_pos hx.1 hr))).symm⟩
  have hg (i j) : IsSheet z (sphere 0 2) fun k =>
      (apart r i j k).comp (.prodMk (.const _ 0) (.id _)) := isSheet_pair fun w hw => by
    have hx : ((0 : ℝ), w) ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 2 := ⟨by simp, hw⟩
    by_cases hij : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hij
      rw [hz']
      refine ⟨inward_ne_zero hx.1 hw hr₁, inward_ne_zero hx.1 hw hr₂, (hre ?_).symm⟩
      simp [apart, inward]
      linarith
    · exact ⟨(hF i j hij).mem_range _ _ hx, (hF i j hij).mem_range _ _ hx,
        (hF i j hij).ne _ _ zero_ne_one _ hx⟩
  choose T hT using fun i j => (hg i j).exists_tracks_eq hz hR loop_mem
  have h := hc.add_eq_add hz hR hg (fun j k w hw => ?_) (fun i k w hw => ?_) hT
  · have e {f g : C(stdSimplex ℝ (Fin 2), ℂ)} {a : Fin 2 → C(stdSimplex ℝ (Fin 2), ℂ)}
        (h : ∀ p, f p = a 0 p ∧ g p = a 1 p) : {f, g} = range a := by
      rw [range_fin_two, ContinuousMap.ext fun p => (h p).1, ContinuousMap.ext fun p => (h p).2]
    have h₀ : T 0 0 = S := eq_of_tracks_eq hz ((hT 0 0).trans ((hS.trans (e fun p => by
      simp [apart, inward, movedLoop])).symm))
    have h₁ := hc.eq_of_loop hz hR (hF 1 0 (by simp)) (hT 1 0) (hS₁.trans (e fun p => by
      simp [apart, inward, rightward, smallLoop]))
    have h₂ := hc.eq_of_loop hz hR (hF 0 1 (by simp)) (hT 0 1) (hS₂.trans (e fun p => by
      simp [apart, inward, leftward, smallLoop]))
    obtain ⟨K, hK⟩ := (hF 1 1 (by simp)).exists_tracks_eq hz hR (n := 1)
      (u := .prodMk (.const _ 1) loop) fun p => ⟨by simp, loop_mem p⟩
    have h₃ := hc.eq_of_loop hz hR (hF 1 1 (by simp)) (hT 1 1) hK
    have h₄ := hc.eq_zero_of_const hz hR (S := K) (by
      rw [hK]
      rintro _ ⟨i, rfl⟩ p
      fin_cases i <;> simp [apart, rightward, leftward])
    rw [h₀, h₁, h₂, h₃, h₄, add_zero] at h
    rw [h, add_comm]
  · fin_cases k
    · simp [apart, inward, rightward, hw]
    · rfl
  · fin_cases k
    · rfl
    · simp [apart, inward, leftward, hw, sub_eq_add_neg]

end FactorizationHomology.AnnulusReversal
