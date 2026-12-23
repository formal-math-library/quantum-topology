/-
The complex structure on the plane orthogonal to a non-zero vector of space.
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Complex.Basic

/-!
# Turns in the plane orthogonal to a vector

A vector `u ≠ 0` of `ℝ³` orients its orthogonal plane: a quarter turn takes `w` to
`(u / |u|) × w`.  The plane is then a complex line, and complex numbers act on it by turns
followed by dilations.

## Main definitions

* `SmoothEulerStructure.Locus.cross a b`: the cross product.
* `SmoothEulerStructure.Locus.turn u c w`: the action of `c` on `w`.
* `SmoothEulerStructure.Locus.planePart u w`: the orthogonal projection to the plane.
* `SmoothEulerStructure.Locus.ratio u e w`: the complex number that takes `e` to `w`.

## Main results

* `SmoothEulerStructure.Locus.turn_turn`: it is an action.
* `SmoothEulerStructure.Locus.turn_ratio`: `ratio` inverts it.
-/

open scoped RealInnerProductSpace
open Set

noncomputable section

namespace SmoothEulerStructure.Locus

variable {u e w : EuclideanSpace ℝ (Fin 3)}

/-- The cross product of two vectors of space. -/
def cross (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)

theorem continuous_cross : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
    cross p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp only [cross_apply] <;> simp <;> fun_prop

@[simp] theorem cross_add (a b b' : EuclideanSpace ℝ (Fin 3)) :
    cross a (b + b') = cross a b + cross a b' := by
  ext i
  simp [cross]

@[simp] theorem cross_smul (a b : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    cross a (r • b) = r • cross a b := by
  ext i
  simp [cross]

theorem inner_cross_left (a b : EuclideanSpace ℝ (Fin 3)) : ⟪a, cross a b⟫ = 0 := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three, cross_apply]
  ring

theorem inner_cross_right (a b : EuclideanSpace ℝ (Fin 3)) : ⟪b, cross a b⟫ = 0 := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three, cross_apply]
  ring

/-- Two quarter turns reverse a vector of the plane. -/
theorem cross_cross (h : ⟪u, w⟫ = 0) : cross u (cross u w) = -(‖u‖ ^ 2) • w := by
  simp [PiLp.inner_apply, Fin.sum_univ_three] at h
  have hn : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  rw [hn]
  ext i
  fin_cases i <;> simp [cross, cross_apply]
  · linear_combination (u 0) * h
  · linear_combination (u 1) * h
  · linear_combination (u 2) * h

theorem norm_cross (h : ⟪u, w⟫ = 0) : ‖cross u w‖ = ‖u‖ * ‖w‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  simp only [mul_pow, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  simp [PiLp.inner_apply, Fin.sum_univ_three, cross, cross_apply] at h ⊢
  linear_combination -(w 0 * u 0 + w 1 * u 1 + w 2 * u 2) * h

/-- The action of a complex number on the plane orthogonal to `u`. -/
def turn (u : EuclideanSpace ℝ (Fin 3)) (c : ℂ) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  c.re • w + (c.im * ‖u‖⁻¹) • cross u w

@[simp] theorem turn_one (u w : EuclideanSpace ℝ (Fin 3)) : turn u 1 w = w := by simp [turn]

@[simp] theorem turn_zero (u w : EuclideanSpace ℝ (Fin 3)) : turn u 0 w = 0 := by simp [turn]

theorem turn_add (u : EuclideanSpace ℝ (Fin 3)) (c d : ℂ) (w : EuclideanSpace ℝ (Fin 3)) :
    turn u (c + d) w = turn u c w + turn u d w := by
  simp only [turn, Complex.add_re, Complex.add_im, add_mul, add_smul]
  abel

theorem turn_ofReal_mul (u : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (c : ℂ)
    (w : EuclideanSpace ℝ (Fin 3)) : turn u ((r : ℂ) * c) w = r • turn u c w := by
  simp [turn, smul_add, smul_smul, mul_assoc]

/-- The plane is kept by the action. -/
theorem inner_turn (h : ⟪u, w⟫ = 0) (c : ℂ) : ⟪u, turn u c w⟫ = 0 := by
  simp [turn, inner_add_right, inner_smul_right, h, inner_cross_left]

/-- The action is multiplicative. -/
theorem turn_turn (hu : u ≠ 0) (h : ⟪u, w⟫ = 0) (c d : ℂ) :
    turn u c (turn u d w) = turn u (c * d) w := by
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hk : c.im * ‖u‖⁻¹ * (d.im * ‖u‖⁻¹ * -(‖u‖ ^ 2)) = -(c.im * d.im) := by
    field_simp
  simp only [turn, cross_add, cross_smul, cross_cross h, smul_add, smul_smul]
  rw [hk, Complex.mul_re, Complex.mul_im, sub_eq_add_neg, add_smul, neg_smul, add_mul, add_smul]
  match_scalars <;> ring

/-- A non-zero number takes non-zero vectors of the plane to non-zero vectors. -/
theorem turn_ne_zero (hu : u ≠ 0) (h : ⟪u, w⟫ = 0) (hw : w ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    turn u c w ≠ 0 := fun e => by
  have := turn_turn hu h c⁻¹ c
  rw [e, inv_mul_cancel₀ hc, turn_one] at this
  simp [turn, cross] at this
  exact hw this.symm

theorem continuous_turn_apply :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℂ × EuclideanSpace ℝ (Fin 3) =>
      turn p.1 p.2.1 p.2.2) {p | p.1 ≠ 0} := by
  refine ContinuousOn.add (by fun_prop) (ContinuousOn.smul (ContinuousOn.mul (by fun_prop)
    (ContinuousOn.inv₀ (by fun_prop) fun p hp => norm_ne_zero_iff.2 hp)) ?_)
  exact (continuous_cross.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    ).continuousOn

variable {X : Type*} [TopologicalSpace X] {s : Set X}

theorem continuousOn_turn {U W : X → EuclideanSpace ℝ (Fin 3)} {c : X → ℂ}
    (hU : ContinuousOn U s) (hc : ContinuousOn c s) (hW : ContinuousOn W s)
    (h0 : ∀ x ∈ s, U x ≠ 0) : ContinuousOn (fun x => turn (U x) (c x) (W x)) s :=
  continuous_turn_apply.comp (hU.prodMk (hc.prodMk hW)) h0

/-- The orthogonal projection to the plane orthogonal to `u`. -/
def planePart (u w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  w - (⟪u, w⟫ / ‖u‖ ^ 2) • u

theorem inner_planePart (hu : u ≠ 0) (w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, planePart u w⟫ = 0 := by
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  rw [planePart, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hn, sub_self]

theorem planePart_eq_self (h : ⟪u, w⟫ = 0) : planePart u w = w := by simp [planePart, h]

theorem continuousOn_planePart {U W : X → EuclideanSpace ℝ (Fin 3)} (hU : ContinuousOn U s)
    (hW : ContinuousOn W s) (h0 : ∀ x ∈ s, U x ≠ 0) :
    ContinuousOn (fun x => planePart (U x) (W x)) s :=
  hW.sub (((hU.inner hW).div (hU.norm.pow 2) fun x hx =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 x hx))).smul hU)

/-- Vectors independent with `u` are those with non-zero projection. -/
theorem linearIndependent_iff_planePart (hu : u ≠ 0) :
    LinearIndependent ℝ ![u, w] ↔ planePart u w ≠ 0 := by
  rw [LinearIndependent.pair_iff' hu]
  refine ⟨fun h e => h _ (sub_eq_zero.1 e).symm, fun h a ha => h ?_⟩
  subst ha
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  rw [planePart, inner_smul_right, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hn,
    sub_self]

/-- The complex number that takes `e` to `w`. -/
def ratio (u e w : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨⟪e, w⟫ / ‖e‖ ^ 2, ⟪cross u e, w⟫ / (‖u‖ * ‖e‖ ^ 2)⟩

theorem continuousOn_ratio {U F W : X → EuclideanSpace ℝ (Fin 3)} (hU : ContinuousOn U s)
    (hF : ContinuousOn F s) (hW : ContinuousOn W s) (h0 : ∀ x ∈ s, U x ≠ 0)
    (h1 : ∀ x ∈ s, F x ≠ 0) : ContinuousOn (fun x => ratio (U x) (F x) (W x)) s := by
  have hre : ContinuousOn (fun x => ⟪F x, W x⟫ / ‖F x‖ ^ 2) s :=
    (hF.inner hW).div (hF.norm.pow 2) fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.2 (h1 x hx))
  have him : ContinuousOn (fun x => ⟪cross (U x) (F x), W x⟫ / (‖U x‖ * ‖F x‖ ^ 2)) s :=
    (((continuous_cross.comp_continuousOn (hU.prodMk hF))).inner hW).div
      (hU.norm.mul (hF.norm.pow 2)) fun x hx => mul_ne_zero (norm_ne_zero_iff.2 (h0 x hx))
        (pow_ne_zero 2 (norm_ne_zero_iff.2 (h1 x hx)))
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hre.prodMk him)

/-- A vector of the plane is its ratio to `e` acting on `e`. -/
theorem turn_ratio (hu : u ≠ 0) (he : e ≠ 0) (h : ⟪u, e⟫ = 0) (hw : ⟪u, w⟫ = 0) :
    turn u (ratio u e w) e = w := by
  set c := cross u e with hc
  have hnc : ‖c‖ = ‖u‖ * ‖e‖ := norm_cross h
  have hcne : c ≠ 0 := norm_ne_zero_iff.1 (hnc ▸ mul_ne_zero (norm_ne_zero_iff.2 hu)
    (norm_ne_zero_iff.2 he))
  have hon : Pairwise fun i j : Fin 3 => ⟪(![u, e, c]) i, (![u, e, c]) j⟫ = 0 := by
    intro i j hij
    have h1 : ⟪e, u⟫ = 0 := by rw [real_inner_comm]; exact h
    have h2 : ⟪cross u e, u⟫ = 0 := by rw [real_inner_comm]; exact inner_cross_left u e
    have h3 : ⟪cross u e, e⟫ = 0 := by rw [real_inner_comm]; exact inner_cross_right u e
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simp [hc, h, h1, h2, h3, inner_cross_left, inner_cross_right]
  have hne : ∀ i, (![u, e, c]) i ≠ 0 := fun i => by fin_cases i <;> assumption
  set b := basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_of_ne_zero_of_inner_eq_zero hne hon) (by simp) with hb
  have hbc : ⇑b = ![u, e, c] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hdiff : ∀ i, ⟪b i, turn u (ratio u e w) e - w⟫ = 0 := by
    intro i
    rw [hbc]
    fin_cases i
    · simp [inner_sub_right, inner_turn h, hw]
    · simp [turn, ratio, inner_sub_right, inner_add_right, inner_smul_right, inner_cross_right]
      field_simp
      ring
    · have hce : ⟪c, e⟫ = 0 := by rw [real_inner_comm]; exact inner_cross_right u e
      have := norm_ne_zero_iff.2 hu
      have := norm_ne_zero_iff.2 he
      simp [turn, ratio, inner_sub_right, inner_add_right, inner_smul_right, hce, ← hc, hnc]
      field_simp
      ring
  exact sub_eq_zero.1 (InnerProductSpace.ext_inner_left_basis (𝕜 := ℝ) b fun i => (hdiff i).trans (inner_zero_right _).symm)

theorem ratio_ne_zero (hu : u ≠ 0) (he : e ≠ 0) (h : ⟪u, e⟫ = 0) (hw : ⟪u, w⟫ = 0) (h0 : w ≠ 0) :
    ratio u e w ≠ 0 := fun z => h0 <| by
  rw [← turn_ratio hu he h hw, z, turn_zero]

end SmoothEulerStructure.Locus
