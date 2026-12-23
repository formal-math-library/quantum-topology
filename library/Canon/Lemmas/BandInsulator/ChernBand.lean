import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# A line field on the two-torus without a section

Over one half of the first circle the line turns from `(1, 0)` to `(0, w)`, `w` the coordinate on
the second circle, and over the other half it returns by real vectors: a projection field of Chern
number one. A continuous unit vector in it would give a homotopy between loops of the circle with
different winding numbers.

## Main definitions

* `ChernBand.proj`: the field of projections.

## Main results

* `ChernBand.not_exists_unit_section`: the line has no continuous unit vector.
* `ChernBand.not_exists_isometry`: no continuous field of isometries is onto the line.
-/

noncomputable section

open unitInterval
open scoped Matrix ComplexConjugate

namespace ChernBand

/-- A loop of nonzero winding is no end of a homotopy of loops that starts at a constant. -/
theorem not_exists_homotopy (q : C(I × I, Circle)) (h₀ : ∀ t, q (0, t) = 1)
    (hper : ∀ s, q (s, 0) = q (s, 1))
    (h₁ : ∀ t : I, q (1, t) = Circle.exp (Real.pi - 2 * Real.pi * t)) : False := by
  let Q := Circle.isCoveringMap_exp.liftHomotopy q (ContinuousMap.const I (0 : ℝ))
    fun t => by simp [h₀]
  have hQ : ∀ p, Circle.exp (Q p) = q p := fun p =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts q _ _) p
  have hQ₀ : ∀ t, Q (0, t) = 0 := fun t =>
    Circle.isCoveringMap_exp.liftHomotopy_zero q _ _ t
  have hint : ∀ (a b : ℝ), Circle.exp a = Circle.exp b →
      (a - b) ∈ Set.range fun k : ℤ => (k : ℝ) * (2 * Real.pi) := fun a b h => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    exact ⟨k, by rw [hk]; ring⟩
  have hconst : ∀ f : I → ℝ, Continuous f →
      (∀ s, f s ∈ Set.range fun k : ℤ => (k : ℝ) * (2 * Real.pi)) → ∀ s s', f s = f s' := by
    intro f hf hr s s'
    have hd : IsTotallyDisconnected (Set.range fun k : ℤ => (k : ℝ) * (2 * Real.pi)) :=
      Set.Countable.isTotallyDisconnected (Set.countable_range _)
    exact (hd _ (Set.range_subset_iff.2 hr) (isPreconnected_range hf)) ⟨s, rfl⟩ ⟨s', rfl⟩
  have hw : ∀ s, Q (s, 1) - Q (s, 0) = 0 := fun s => by
    have := hconst (fun s => Q (s, 1) - Q (s, 0)) (by fun_prop)
      (fun s => hint _ _ (by rw [hQ, hQ, hper])) s 0
    rw [this, hQ₀, hQ₀, sub_zero]
  have he := hconst (fun t : I => Q (1, t) - (Real.pi - 2 * Real.pi * t)) (by fun_prop)
    (fun t => hint _ _ (by rw [hQ, h₁])) 1 0
  have := hw 1
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero, sub_zero] at he
  linarith [Real.pi_pos]

/-- The coupling of the two components. -/
def coupling (p : Circle × Circle) : ℂ :=
  2⁻¹ * ((max (p.1 : ℂ).im 0 : ℝ) * (p.2 : ℂ) + (min (p.1 : ℂ).im 0 : ℝ))

/-- The field of projections. -/
def proj (p : Circle × Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + ((p.1 : ℂ).re : ℂ)) / 2, conj (coupling p); coupling p, (1 - ((p.1 : ℂ).re : ℂ)) / 2]

/-- The field is continuous. -/
theorem continuous_proj : Continuous proj := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [proj, coupling] <;> fun_prop

/-- The squared size of the coupling. -/
theorem coupling_mul_conj (p : Circle × Circle) :
    coupling p * conj (coupling p) = (((p.1 : ℂ).im ^ 2 / 4 : ℝ) : ℂ) := by
  have hw : (p.2 : ℂ) * conj (p.2 : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  rcases le_total 0 (p.1 : ℂ).im with h | h
  · simp only [coupling, max_eq_left h, min_eq_right h, map_mul, Complex.conj_ofReal,
      map_inv₀, map_ofNat, Complex.ofReal_zero, add_zero]
    push_cast
    linear_combination ((p.1 : ℂ).im : ℂ) ^ 2 / 4 * hw
  · simp only [coupling, max_eq_right h, min_eq_left h, map_mul, Complex.conj_ofReal,
      map_inv₀, map_ofNat, Complex.ofReal_zero, zero_mul, zero_add]
    push_cast
    ring

/-- The values are idempotent. -/
theorem proj_idem (p : Circle × Circle) : proj p * proj p = proj p := by
  have hz : (((p.1 : ℂ).re : ℝ) : ℂ) ^ 2 + (((p.1 : ℂ).im : ℝ) : ℂ) ^ 2 = 1 := by
    have := Circle.normSq_coe p.1
    rw [Complex.normSq_apply] at this
    exact_mod_cast (by nlinarith [this] : (p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2 = (1 : ℝ))
  have hc := coupling_mul_conj p
  push_cast at hc
  ext i j
  fin_cases i <;> fin_cases j <;> simp [proj, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hc + hz / 4
  · ring
  · ring
  · linear_combination hc + hz / 4

/-- The values are Hermitian. -/
theorem proj_herm (p : Circle × Circle) : (proj p).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [proj]

/-- The line has trace one. -/
theorem proj_trace (p : Circle × Circle) : (proj p).trace = 1 := by
  simp [proj, Matrix.trace_fin_two]
  ring

/-- The frame of the line along the interval, with the second component turned by `g`. -/
def frame (s : ℝ) (g : ℂ) : Fin 2 → ℂ :=
  ![(Real.cos (Real.pi * s) : ℂ), (Real.sin (Real.pi * s) : ℂ) * g]

/-- The line at a point is spanned by its frame. -/
theorem proj_mulVec_eq (s : ℝ) (w g : Circle) (v : Fin 2 → ℂ)
    (hg : coupling (Circle.exp (2 * Real.pi * s), w) =
      ((Real.sin (2 * Real.pi * s) : ℝ) : ℂ) / 2 * (g : ℂ)) :
    proj (Circle.exp (2 * Real.pi * s), w) *ᵥ v =
      (star (frame s g) ⬝ᵥ v) • frame s g := by
  have hre : ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ).re =
      2 * Real.cos (Real.pi * s) ^ 2 - 1 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_two_mul]
    ring_nf
  have hsin : Real.sin (2 * Real.pi * s) = 2 * Real.sin (Real.pi * s) * Real.cos (Real.pi * s) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hgg : (g : ℂ) * conj (g : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hsc : (((Real.sin (Real.pi * s) : ℝ) : ℂ)) ^ 2 + ((Real.cos (Real.pi * s) : ℝ) : ℂ) ^ 2 =
      1 :=
    by exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi * s)
  funext i
  fin_cases i <;>
    simp only [proj, hg, hre, hsin, frame, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.star_apply, Pi.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, star_mul', Complex.star_def,
      Complex.conj_ofReal, map_mul, map_div₀, map_ofNat, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    generalize Real.sin (Real.pi * s) = S at hsc ⊢ <;>
    generalize Real.cos (Real.pi * s) = C at hsc ⊢ <;>
    push_cast
  · ring
  · linear_combination -((S : ℂ) ^ 2 * v 1) * hgg - v 1 * hsc

/-- The line has no continuous unit vector. -/
theorem not_exists_unit_section : ¬ ∃ u : Circle × Circle → Fin 2 → ℂ, Continuous u ∧
    ∀ p, proj p *ᵥ u p = u p ∧ star (u p) ⬝ᵥ u p = 1 := by
  rintro ⟨u, hu, h⟩
  let pt : I × I → Circle × Circle := fun x =>
    (Circle.exp (2 * Real.pi * x.1), Circle.exp (2 * Real.pi * x.2))
  have hunit : ∀ (x : I × I) (g : Circle),
      coupling (pt x) = ((Real.sin (2 * Real.pi * x.1) : ℝ) : ℂ) / 2 * (g : ℂ) →
      star (frame (x.1 : ℝ) g) ⬝ᵥ u (pt x) ∈ Submonoid.unitSphere ℂ := by
    intro x g hg
    let l := star (frame (x.1 : ℝ) g) ⬝ᵥ u (pt x)
    have he : u (pt x) = l • frame (x.1 : ℝ) g :=
      (h (pt x)).1.symm.trans (proj_mulVec_eq _ _ g _ hg)
    have hn := (h (pt x)).2
    nth_rw 1 [he] at hn
    rw [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.ofReal_eq_one] at hn
    exact mem_sphere_zero_iff_norm.2 (by rw [Complex.norm_def, hn, Real.sqrt_one])
  have him : ∀ x : I × I, ((pt x).1 : ℂ).im = Real.sin (2 * Real.pi * x.1) := fun x => by
    show ((Circle.exp (2 * Real.pi * x.1) : Circle) : ℂ).im = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hlo : ∀ x : I × I, (x.1 : ℝ) ≤ 1 / 2 →
      coupling (pt x) = ((Real.sin (2 * Real.pi * x.1) : ℝ) : ℂ) / 2 * ((pt x).2 : ℂ) :=
          fun x hx => by
    have hp : 0 ≤ Real.sin (2 * Real.pi * x.1) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [x.1.2.1, Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [coupling, him, max_eq_left hp, min_eq_right hp]
    push_cast
    ring
  have hhi : ∀ x : I × I, 1 / 2 ≤ (x.1 : ℝ) →
      coupling (pt x) = ((Real.sin (2 * Real.pi * x.1) : ℝ) : ℂ) / 2 * ((1 : Circle) : ℂ) :=
    fun x hx => by
    have hp : Real.sin (2 * Real.pi * x.1) ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * x.1 - Real.pi)
        (by nlinarith [Real.pi_pos]) (by nlinarith [x.1.2.2, Real.pi_pos])
      rw [Real.sin_sub_pi] at this
      linarith
    rw [coupling, him, max_eq_right hp, min_eq_left hp]
    simp
    ring
  let G : I × I → ℂ := fun x => if (x.1 : ℝ) ≤ 1 / 2
    then star (frame (x.1 : ℝ) (pt x).2) ⬝ᵥ u (pt x)
    else (star (frame (x.1 : ℝ) 1) ⬝ᵥ u (pt x)) * conj ((pt x).2 : ℂ)
  have hpt : Continuous pt := by fun_prop
  have hG : Continuous G := by
    refine continuous_if_le (by fun_prop) continuous_const ?_ ?_ fun x hx => ?_
    · exact Continuous.continuousOn
        (by simp only [frame, dotProduct, Fin.sum_univ_two]; simp; fun_prop)
    · exact Continuous.continuousOn
        (by simp only [frame, dotProduct, Fin.sum_univ_two]; simp; fun_prop)
    · simp only [frame, hx, mul_one_div, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [dotProduct, Fin.sum_univ_two, mul_comm]
  have hGn : ∀ x, G x ∈ Submonoid.unitSphere ℂ := fun x => by
    by_cases hx : (x.1 : ℝ) ≤ 1 / 2
    · simpa only [G, if_pos hx] using hunit x _ (hlo x hx)
    · simp only [G, if_neg hx]
      exact mul_mem (hunit x 1 (hhi x (le_of_not_ge hx)))
        (Circle.coe_inv_eq_conj (pt x).2 ▸ ((pt x).2⁻¹).2)
  let F : C(I × I, Circle) := ⟨fun x => ⟨G x, hGn x⟩, hG.subtype_mk _⟩
  let q : C(I × I, Circle) := ⟨fun x => F x / F (0, x.2),
    F.continuous.div' (F.continuous.comp (continuous_const.prodMk continuous_snd))⟩
  have hF : ∀ s, F (s, 0) = F (s, 1) := fun s => by
    refine Circle.ext ?_
    show G (s, 0) = G (s, 1)
    have : pt (s, 0) = pt (s, 1) := by simp [pt]
    simp only [G, this]
  refine not_exists_homotopy q (fun t => div_self' _) (fun s => ?_) fun t => ?_
  · show F (s, 0) / F (0, 0) = F (s, 1) / F (0, 1)
    rw [hF, hF]
  · show F (1, t) / F (0, t) = _
    rw [div_eq_iff_eq_mul]
    refine Circle.ext ?_
    rw [Circle.coe_mul]
    show G (1, t) = (Circle.exp (Real.pi - 2 * Real.pi * t) : ℂ) * G (0, t)
    have hp : pt (1, t) = pt (0, t) := by simp [pt]
    have hpi : (Circle.exp Real.pi : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, Circle.coe_mul, hpi,
      Circle.coe_inv_eq_conj]
    simp [G, hp, frame, dotProduct, Fin.sum_univ_two, show ¬ (1 : ℝ) ≤ 2⁻¹ by norm_num, mul_comm]
    simp [pt, Circle.coe_exp]
    ring_nf

/-- No continuous field of isometries is onto the line. -/
theorem not_exists_isometry {N : ℕ} (W : Circle × Circle → Matrix (Fin 2) (Fin N) ℂ)
    (hW : Continuous W) (hl : ∀ p, (W p)ᴴ * W p = 1) (hr : ∀ p, W p * (W p)ᴴ = proj p) : False := by
  obtain rfl : N = 1 := by
    have h := Matrix.trace_mul_comm ((W (1, 1))ᴴ) (W (1, 1))
    rw [hl, hr, proj_trace, Matrix.trace_one, Fintype.card_fin] at h
    exact_mod_cast h
  refine not_exists_unit_section ⟨fun p i => W p i 0, continuous_pi fun i =>
    (continuous_apply 0).comp ((continuous_apply i).comp hW), fun p => ⟨?_, ?_⟩⟩
  · have h : proj p * W p = W p := by rw [← hr, Matrix.mul_assoc, hl, Matrix.mul_one]
    funext i
    exact congrFun (congrFun h i) 0
  · exact (congrFun (congrFun (hl p) 0) 0).trans (Matrix.one_apply_eq _)

end ChernBand

end
