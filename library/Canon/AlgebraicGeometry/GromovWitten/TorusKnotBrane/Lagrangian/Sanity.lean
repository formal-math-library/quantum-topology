import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane.Lagrangian
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.BraneRotation
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.BraneTangent
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.Lemmas.Supplements.TorusKnotBrane.CoordinatePlane
import Canon.Lemmas.Supplements.TorusKnotBrane.Maslov
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the brane of a torus knot
-/

noncomputable section

namespace GromovWitten.TorusKnotBrane.LagrangianSanity

open Complex ComplexConjugate FurtherNotions.TorusKnotBrane Supplements.TorusKnotBrane

/-! ### The conifold and the cotangent bundle -/

/-- In the coordinates `z₁, …, z₄` the map is `(X, Y) ↦ (X / |X|, -|X| Y)`. -/
theorem toCotangent_coordinates (X Y : Fin 4 → ℝ) :
    let z : Fin 4 → ℂ := fun i => X i + Y i * I
    toCotangent ![z 0 + I * z 1, -z 2 - I * z 3, z 0 - I * z 1, z 2 - I * z 3] =
      (((√(∑ i, X i ^ 2))⁻¹ : ℂ) • !₂[X 0 + X 1 * I, X 2 + X 3 * I],
        (-√(∑ i, X i ^ 2) : ℂ) • !₂[Y 0 + Y 1 * I, Y 2 + Y 3 * I]) := by
  intro z
  have hX : (!₂[(z 0 + I * z 1 + conj (z 0 - I * z 1)) / 2,
      (conj (z 2 - I * z 3) - (-z 2 - I * z 3)) / 2] : EuclideanSpace ℂ (Fin 2)) =
      !₂[X 0 + X 1 * I, X 2 + X 3 * I] := by
    ext i
    fin_cases i <;> refine Complex.ext ?_ ?_ <;> simp [z] <;> ring
  have hY : (!₂[(z 0 + I * z 1 - conj (z 0 - I * z 1)) / (2 * I),
      -(conj (z 2 - I * z 3) + (-z 2 - I * z 3)) / (2 * I)] : EuclideanSpace ℂ (Fin 2)) =
      !₂[Y 0 + Y 1 * I, Y 2 + Y 3 * I] := by
    ext i
    fin_cases i <;> refine Complex.ext ?_ ?_ <;> simp [z, div_eq_mul_inv] <;> ring
  have hn : ‖(!₂[X 0 + X 1 * I, X 2 + X 3 * I] : EuclideanSpace ℂ (Fin 2))‖ =
      √(∑ i, X i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_four, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_add_mul_I]
    ring
  simp only [toCotangent, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hX, hY, hn]

theorem norm_pair (a b : ℂ) : ‖(!₂[a, b] : EuclideanSpace ℂ (Fin 2))‖ = √(‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  simp [EuclideanSpace.norm_eq]

/-- On the conifold both real parts of a point have the norm of the point. -/
theorem norm_parts {p : Fin 4 → ℂ} (hp : p 0 * p 2 = p 1 * p 3) :
    ‖p 0 + conj (p 2)‖ ^ 2 + ‖p 1 - conj (p 3)‖ ^ 2 = ∑ i, ‖p i‖ ^ 2 ∧
    ‖p 0 - conj (p 2)‖ ^ 2 + ‖p 1 + conj (p 3)‖ ^ 2 = ∑ i, ‖p i‖ ^ 2 := by
  have h := congrArg re hp
  simp only [mul_re] at h
  simp only [← normSq_eq_norm_sq, normSq_apply, Fin.sum_univ_four]
  constructor <;> simp <;> linarith

/-- The map to the cotangent bundle on the conifold. -/
theorem toCotangent_of_conifold {p : Fin 4 → ℂ} (hp : p 0 * p 2 = p 1 * p 3) :
    toCotangent p =
      (((√(∑ i, ‖p i‖ ^ 2))⁻¹ : ℂ) • !₂[p 0 + conj (p 2), -(p 1 - conj (p 3))],
      (√(∑ i, ‖p i‖ ^ 2) / 4 : ℂ) • !₂[I * (p 0 - conj (p 2)), -(I * (p 1 + conj (p 3)))]) := by
  rw [toCotangent_eq, (norm_parts hp).1]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp <;> ring

/-- The length of the covector. -/
theorem norm_toCotangent_snd {p : Fin 4 → ℂ} (hp : p 0 * p 2 = p 1 * p 3) :
    ‖(toCotangent p).2‖ = (∑ i, ‖p i‖ ^ 2) / 4 := by
  rw [toCotangent_of_conifold hp, norm_smul, norm_pair]
  simp only [norm_neg, norm_mul, norm_I, one_mul, (norm_parts hp).2, norm_div, norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_mul_eq_mul_div, Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  simp

/-- The inverse `(u, v) ↦ (√|v| u, -v / √|v|)`. -/
def fromCotangent (q : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) : Fin 4 → ℂ :=
  let X := (√‖q.2‖ : ℂ) • q.1
  let Y := -(√‖q.2‖ : ℂ)⁻¹ • q.2
  ![X 0 + I * Y 0, -(X 1 + I * Y 1), conj (X 0) + I * conj (Y 0), conj (X 1) + I * conj (Y 1)]

/-- The map is a bijection from the conifold `xz = yw` without its vertex onto the cotangent bundle
of the three-sphere without its zero section. -/
theorem bijOn_toCotangent :
    Set.BijOn toCotangent {p | p 0 * p 2 = p 1 * p 3 ∧ p ≠ 0}
      {q | ‖q.1‖ = 1 ∧ (inner ℂ q.1 q.2).re = 0 ∧ q.2 ≠ 0} := by
  have hpos {p : Fin 4 → ℂ} (hp : p ≠ 0) : 0 < ∑ i, ‖p i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
    exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ i, by
      have : p i ≠ 0 := hi
      positivity⟩
  have hright {q : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)}
      (hq : ‖q.1‖ = 1 ∧ (inner ℂ q.1 q.2).re = 0 ∧ q.2 ≠ 0) :
      toCotangent (fromCotangent q) = q := by
    have h1 : (√‖q.2‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (norm_pos_iff.2 hq.2.2)).ne'
    have hX : (!₂[(fromCotangent q 0 + conj (fromCotangent q 2)) / 2,
        (conj (fromCotangent q 3) - fromCotangent q 1) / 2] : EuclideanSpace ℂ (Fin 2)) =
        (√‖q.2‖ : ℂ) • q.1 := by
      ext i
      fin_cases i <;> simp [fromCotangent] <;> ring
    have hY : (!₂[(fromCotangent q 0 - conj (fromCotangent q 2)) / (2 * I),
        -(conj (fromCotangent q 3) + fromCotangent q 1) / (2 * I)] : EuclideanSpace ℂ (Fin 2)) =
        -(√‖q.2‖ : ℂ)⁻¹ • q.2 := by
      ext i
      fin_cases i <;> simp [fromCotangent] <;> field_simp <;> ring
    have hn : ‖(√‖q.2‖ : ℂ) • q.1‖ = √‖q.2‖ := by
      rw [norm_smul, hq.1, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simp only [toCotangent, hX, hY, hn, smul_smul, inv_mul_cancel₀ h1, one_smul, neg_mul_neg,
      mul_inv_cancel₀ h1, Prod.mk.eta]
  refine Set.InvOn.bijOn (f' := fromCotangent) ⟨?_, ?_⟩ ?_ ?_
  · rintro p ⟨hp, h0⟩
    have h1 : √‖(toCotangent p).2‖ = √(∑ i, ‖p i‖ ^ 2) / 2 := by
      rw [norm_toCotangent_snd hp, Real.sqrt_div (hpos h0).le]
      congr 1
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    have h2 : (√(∑ i, ‖p i‖ ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (hpos h0)).ne'
    simp only [fromCotangent, h1]
    rw [toCotangent_of_conifold hp]
    ext i
    fin_cases i <;> simp [conj_ofNat] <;> field_simp <;> ring_nf <;> simp <;> ring
  · exact fun q hq => hright hq
  · rintro p ⟨hp, h0⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [toCotangent_of_conifold hp, norm_smul, norm_pair, norm_neg, (norm_parts hp).1]
      rw [norm_inv, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact inv_mul_cancel₀ (Real.sqrt_pos.2 (hpos h0)).ne'
    · rw [toCotangent_of_conifold hp, ← ofReal_inv, ← ofReal_ofNat, ← ofReal_div,
        re_inner_smul_smul]
      refine mul_eq_zero_of_right _ ?_
      have h := congrArg im hp
      simp at h ⊢
      linarith
    · rw [← norm_ne_zero_iff, norm_toCotangent_snd hp]
      have := hpos h0
      positivity
  · intro q hq
    refine ⟨?_, fun h0 => ?_⟩
    · have h1 : √‖q.2‖ ≠ 0 := (Real.sqrt_pos.2 (norm_pos_iff.2 hq.2.2)).ne'
      have h2 : √‖q.2‖ ^ 2 = ‖q.2‖ := Real.sq_sqrt (norm_nonneg _)
      have e1 : normSq (q.1 0) + normSq (q.1 1) = 1 := by
        rw [normSq_eq_norm_sq, normSq_eq_norm_sq, ← Fin.sum_univ_two (fun i => ‖q.1 i‖ ^ 2),
          ← EuclideanSpace.norm_sq_eq, hq.1, one_pow]
      have e2 : normSq (q.2 0) + normSq (q.2 1) = (√‖q.2‖ ^ 2) ^ 2 := by
        rw [normSq_eq_norm_sq, normSq_eq_norm_sq, ← Fin.sum_univ_two (fun i => ‖q.2 i‖ ^ 2),
          ← EuclideanSpace.norm_sq_eq, h2]
      have e3 := hq.2.1
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, add_re, mul_re, conj_re,
        conj_im, normSq_apply] at e1 e2 e3
      refine Complex.ext ?_ ?_
      · simp [fromCotangent, -ofReal_inv, ← ofReal_inv]
        field_simp
        linear_combination √‖q.2‖ ^ 4 * e1 - e2
      · simp [fromCotangent, -ofReal_inv, ← ofReal_inv]
        field_simp
        linear_combination -2 * √‖q.2‖ ^ 2 * e3
    · have h1 := congrArg Prod.fst (hright hq)
      rw [h0] at h1
      have h2 := hq.1
      have h3 : (!₂[0, 0] : EuclideanSpace ℂ (Fin 2)) = 0 := by ext i; fin_cases i <;> rfl
      simp [← h1, toCotangent, h3] at h2

/-- The map is a symplectomorphism up to the factor two: along a path in the conifold the canonical
form `v du` is half of the form `½ Im ∑ p̄ᵢ dpᵢ`, whose derivative is the symplectic form. -/
theorem canonicalForm_toCotangent {p : ℝ → Fin 4 → ℂ} {p' : Fin 4 → ℂ} {t : ℝ}
    (hp : HasDerivAt p p' t) (h : ∀ s, p s 0 * p s 2 = p s 1 * p s 3) (h0 : p t ≠ 0) :
    (inner ℂ (toCotangent (p t)).2 (deriv (fun s => (toCotangent (p s)).1) t)).re =
      (∑ i, (conj (p t i) * p' i).im) / 2 / 2 := by
  have hi (i : Fin 4) : HasDerivAt (fun s => p s i) (p' i) t := hasDerivAt_pi.1 hp i
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have hpos : 0 < ∑ i, ‖p t i‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ => by positivity) ⟨j, Finset.mem_univ j, by
      have : p t j ≠ 0 := hj
      positivity⟩
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt (fun s => (√(∑ i, ‖p s i‖ ^ 2))⁻¹) d t := by
    have h1 : DifferentiableAt ℝ (fun s => ∑ i, ‖p s i‖ ^ 2) t :=
      DifferentiableAt.fun_sum fun i _ => (hi i).differentiableAt.norm_sq ℂ
    exact ⟨_, ((h1.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').hasDerivAt⟩
  have h2 : HasDerivAt (fun s => (!₂[p s 0 + conj (p s 2), -(p s 1 - conj (p s 3))] :
      EuclideanSpace ℂ (Fin 2))) !₂[p' 0 + conj (p' 2), -(p' 1 - conj (p' 3))] t := by
    have h3 : HasDerivAt (fun s => ![p s 0 + conj (p s 2), -(p s 1 - conj (p s 3))])
        ![p' 0 + conj (p' 2), -(p' 1 - conj (p' 3))] t := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact (hi 0).add (hi 2).star
      · exact ((hi 1).sub (hi 3).star).neg
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm :
      (Fin 2 → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2)).hasFDerivAt.comp_hasDerivAt t h3
  have h4 := (hd.smul h2).deriv
  have h5 := congrArg im (((hi 0).mul (hi 2)).unique
    ((((hi 1).mul (hi 3))).congr_of_eventuallyEq (.of_forall h)))
  have h6 := congrArg im (h t)
  have h7 : (fun s => (toCotangent (p s)).1) = fun s => (√(∑ i, ‖p s i‖ ^ 2))⁻¹ •
      (!₂[p s 0 + conj (p s 2), -(p s 1 - conj (p s 3))] : EuclideanSpace ℂ (Fin 2)) := by
    funext s
    rw [toCotangent_of_conifold (h s), ← ofReal_inv]
    rfl
  have hN : √(∑ i, ‖p t i‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [h7]
  erw [h4]
  rw [toCotangent_of_conifold (h t), ← ofReal_ofNat, ← ofReal_div]
  generalize √(∑ i, ‖p t i‖ ^ 2) = N at *
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_four]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, RCLike.inner_apply, map_mul, conj_ofReal,
    real_smul, Matrix.cons_val_zero, Matrix.cons_val_one] at h5 h6 ⊢
  simp [-ofReal_div, -ofReal_inv] at h5 h6 ⊢
  field_simp
  linear_combination -4 * h5 - 8 * N * d * h6

/-! ### The radial map -/

/-- The radial map stretches `(y, z)` by a positive factor and adds `ε²` to its squared length. -/
theorem radialMap_eq (ε : ℝ) {p : Fin 4 → ℂ} (hp : p 1 ≠ 0 ∨ p 2 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ radialMap ε p = ![p 0, r * p 1, r * p 2, p 3] ∧
      ‖radialMap ε p 1‖ ^ 2 + ‖radialMap ε p 2‖ ^ 2 = ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2 + ε ^ 2 := by
  have h : 0 < ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2 := by
    rcases hp with h | h <;> positivity
  refine ⟨√(‖p 1‖ ^ 2 + ‖p 2‖ ^ 2 + ε ^ 2) / √(‖p 1‖ ^ 2 + ‖p 2‖ ^ 2), by positivity, rfl, ?_⟩
  simp only [radialMap, Matrix.cons_val_one, Matrix.cons_val, norm_mul, norm_real, norm_div,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt h.le,
    Real.sq_sqrt (by positivity : 0 ≤ ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2 + ε ^ 2)]
  field_simp

/-- The radial map changes the form `Im (ȳ dy + z̄ dz)` by `ε²` times the connection form of the
bundle over the projective line, whose derivative is twice the form of the projective line. -/
theorem canonicalForm_radialMap (ε : ℝ) {p : ℝ → Fin 4 → ℂ} {p' : Fin 4 → ℂ} {t : ℝ}
    (hp : HasDerivAt p p' t) (h0 : p t 1 ≠ 0 ∨ p t 2 ≠ 0) :
    (∑ i, conj (radialMap ε (p t) i) * deriv (fun s => radialMap ε (p s)) t i).im =
      (∑ i, conj (p t i) * p' i).im + ε ^ 2 * (conj (p t 1) * p' 1 + conj (p t 2) * p' 2).im /
        (‖p t 1‖ ^ 2 + ‖p t 2‖ ^ 2) := by
  have hi (i : Fin 4) : HasDerivAt (fun s => p s i) (p' i) t := hasDerivAt_pi.1 hp i
  have hN : 0 < ‖p t 1‖ ^ 2 + ‖p t 2‖ ^ 2 := by rcases h0 with h | h <;> positivity
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt (fun s => √(‖p s 1‖ ^ 2 + ‖p s 2‖ ^ 2 + ε ^ 2) /
      √(‖p s 1‖ ^ 2 + ‖p s 2‖ ^ 2)) d t := by
    have h1 : DifferentiableAt ℝ (fun s => ‖p s 1‖ ^ 2 + ‖p s 2‖ ^ 2) t :=
      ((hi 1).differentiableAt.norm_sq ℂ).add ((hi 2).differentiableAt.norm_sq ℂ)
    exact ⟨_, (((h1.add_const _).sqrt (by positivity)).div (h1.sqrt hN.ne')
      (Real.sqrt_pos.2 hN).ne').hasDerivAt⟩
  set r := √(‖p t 1‖ ^ 2 + ‖p t 2‖ ^ 2 + ε ^ 2) / √(‖p t 1‖ ^ 2 + ‖p t 2‖ ^ 2) with hr
  have hr2 : r ^ 2 = 1 + ε ^ 2 / (‖p t 1‖ ^ 2 + ‖p t 2‖ ^ 2) := by
    rw [hr, div_pow, Real.sq_sqrt hN.le, Real.sq_sqrt (by positivity)]
    field_simp
  have h2 : HasDerivAt (fun s => radialMap ε (p s))
      ![p' 0, d * p t 1 + r * p' 1, d * p t 2 + r * p' 2, p' 3] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hi 0
    · exact hd.ofReal_comp.mul (hi 1)
    · exact hd.ofReal_comp.mul (hi 2)
    · exact hi 3
  have h3 : radialMap ε (p t) = ![p t 0, r * p t 1, r * p t 2, p t 3] := rfl
  rw [h2.deriv, h3, mul_div_right_comm, ← sub_eq_iff_eq_add'.2 hr2]
  simp [Fin.sum_univ_four]
  ring

/-! ### The translated conormal bundle -/

/-- The translated conormal bundle of a path of cotangent vectors contains the path. -/
theorem mem_shiftedConormal {γ : ℝ → EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)}
    (h : ∀ t, (inner ℂ (γ t).1 (γ t).2).re = 0) (t : ℝ) : γ t ∈ shiftedConormal γ :=
  ⟨t, rfl, h t, by simp⟩

/-- The translated conormal bundle is Lagrangian: the canonical form `v du` on it is the pullback of
a form on the path. -/
theorem canonicalForm_shiftedConormal
    {γ q : ℝ → EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)} {θ : ℝ → ℝ} {t : ℝ}
    (hγ : Function.Injective fun s => (γ s).1) (hd : Differentiable ℝ fun s => (γ s).1)
    (hθ : DifferentiableAt ℝ θ t) (hq : ∀ s, q s ∈ shiftedConormal γ)
    (hu : ∀ s, (q s).1 = (γ (θ s)).1) :
    (inner ℂ (q t).2 (deriv (fun s => (q s).1) t)).re =
      (inner ℂ (γ (θ t)).2 (deriv (fun s => (γ s).1) (θ t))).re * deriv θ t := by
  obtain ⟨s, hs, -, h⟩ := hq t
  obtain rfl : θ t = s := hγ ((hu t).symm.trans hs)
  have h1 : deriv (fun s => (q s).1) t = deriv θ t • deriv (fun s => (γ s).1) (θ t) := by
    simp only [hu]
    exact ((hd (θ t)).hasDerivAt.scomp t hθ.hasDerivAt).deriv
  rw [inner_sub_left, sub_re, sub_eq_zero] at h
  rw [h1, ← h, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, mul_comm]
  exact re_mul_ofReal _ _

/-- The great circle `u₃ = u₄ = 0`, lifted to covectors of length `a` along it: the translated
conormal bundle. -/
theorem shiftedConormal_circle (a : ℝ) :
    shiftedConormal (fun t => (!₂[exp (t * I), 0], !₂[a * I * exp (t * I), 0])) =
      {q | ‖q.1 0‖ = 1 ∧ q.1 1 = 0 ∧ q.2 0 = a * I * q.1 0} := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => (!₂[exp (t * I), 0] : EuclideanSpace ℂ (Fin 2)))
      !₂[I * exp (t * I), 0] t := by
    have h1 : HasDerivAt (fun t : ℝ => (t * I : ℂ)) I t := by
      simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const I
    have h2 : HasDerivAt (fun t : ℝ => ![exp (t * I), 0]) ![I * exp (t * I), 0] t := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa [mul_comm] using h1.cexp
      · exact hasDerivAt_const _ _
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm :
      (Fin 2 → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2)).hasFDerivAt.comp_hasDerivAt t h2
  ext ⟨u, v⟩
  have key (t : ℝ) : (v 0 * conj (exp (t * I))).re = 0 ∧
      (I * exp (t * I) * conj (v 0 - a * I * exp (t * I))).re = 0 ↔
      v 0 = a * I * exp (t * I) := by
    have h1 : exp (t * I) * conj (exp (t * I)) = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow, ofReal_one]
    have h2 : I * exp (t * I) * conj (v 0 - a * I * exp (t * I)) =
        I * conj (v 0 * conj (exp (t * I))) - a := by
      simp only [map_sub, map_mul, conj_ofReal, conj_I, conj_conj]
      linear_combination -a * h1 + a * exp (t * I) * conj (exp (t * I)) * I_mul_I
    have h3 : v 0 = v 0 * conj (exp (t * I)) * exp (t * I) := by linear_combination -v 0 * h1
    rw [h2]
    constructor
    · rintro ⟨h4, h5⟩
      rw [h3]
      congr 1
      refine Complex.ext (by simpa using h4) ?_
      simpa [sub_eq_zero, add_comm] using h5
    · intro h4
      rw [h4, mul_assoc _ (exp _), h1]
      simp
  simp only [shiftedConormal, (hd _).deriv, Set.mem_ofPred_eq, PiLp.inner_apply, Fin.sum_univ_two]
  constructor
  · rintro ⟨t, rfl, h⟩
    have := (key t).1 (by simpa using h)
    simpa [norm_exp_ofReal_mul_I] using this
  · rintro ⟨h1, h2, h3⟩
    have h4 : exp (arg (u 0) * I) = u 0 := by simpa [h1] using norm_mul_exp_arg_mul_I (u 0)
    refine ⟨arg (u 0), ?_, ?_⟩
    · ext i
      fin_cases i
      · exact h4.symm
      · exact h2
    · have := (key (arg (u 0))).2 (by rw [h4]; exact h3)
      simpa [h2, h4] using this

/-- The conormal bundle of the great circle of the real points of the sphere consists of the
imaginary covectors. -/
theorem shiftedConormal_realCircle :
    shiftedConormal (fun t => (!₂[(Real.cos t : ℂ), (Real.sin t : ℂ)], 0)) =
      {q | ‖q.1‖ = 1 ∧ (∀ i, (q.1 i).im = 0) ∧ ∀ i, (q.2 i).re = 0} := by
  have hd (t : ℝ) : HasDerivAt
      (fun t : ℝ => (!₂[(Real.cos t : ℂ), (Real.sin t : ℂ)] : EuclideanSpace ℂ (Fin 2)))
      !₂[((-Real.sin t : ℝ) : ℂ), (Real.cos t : ℂ)] t := by
    have h : HasDerivAt (fun t : ℝ => ![(Real.cos t : ℂ), (Real.sin t : ℂ)])
        ![((-Real.sin t : ℝ) : ℂ), (Real.cos t : ℂ)] t := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact (Real.hasDerivAt_cos t).ofReal_comp
      · exact (Real.hasDerivAt_sin t).ofReal_comp
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm :
      (Fin 2 → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2)).hasFDerivAt.comp_hasDerivAt t h
  ext ⟨u, v⟩
  simp only [shiftedConormal, (hd _).deriv, Set.mem_ofPred_eq, PiLp.inner_apply, Fin.sum_univ_two]
  constructor
  · rintro ⟨t, rfl, h1, h2⟩
    simp [-ofReal_cos, -ofReal_sin] at h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [EuclideanSpace.norm_eq]
      simp [-ofReal_cos, -ofReal_sin]
    · intro i
      fin_cases i <;> simp [-ofReal_cos, -ofReal_sin]
    · intro i
      fin_cases i
      · change (v 0).re = 0
        linear_combination Real.cos t * h1 - Real.sin t * h2 - (v 0).re * Real.sin_sq_add_cos_sq t
      · change (v 1).re = 0
        linear_combination Real.sin t * h1 + Real.cos t * h2 - (v 1).re * Real.sin_sq_add_cos_sq t
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨z, hr, hi⟩ : ∃ z : ℂ, z.re = (u 0).re ∧ z.im = (u 1).re :=
      ⟨⟨(u 0).re, (u 1).re⟩, rfl, rfl⟩
    have h4 : ‖z‖ = 1 := by
      have h5 := h1
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h5
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, ← h5]
      simp [← normSq_eq_norm_sq, normSq_apply, h2, hr, hi]
    have h5 := norm_mul_cos_arg z
    have h6 := norm_mul_sin_arg z
    rw [h4, one_mul] at h5 h6
    refine ⟨arg z, ?_, ?_, ?_⟩
    · ext i
      fin_cases i
      · exact Complex.ext (by simp [h5, hr, -ofReal_cos]) (by simp [h2, -ofReal_cos])
      · exact Complex.ext (by simp [h6, hi, -ofReal_sin]) (by simp [h2, -ofReal_sin])
    · simp [h2, h3]
    · simp [h3, -ofReal_cos, -ofReal_sin]

/-! ### The lift of the knot -/

/-- The image of a point of the resolved conifold `xs = wt`, `ys = zt` with `t ≠ 0`. -/
theorem cotangentPoint_div (ε : ℝ) {x y z w s t : ℂ} (ht : t ≠ 0) (h1 : x * s = w * t)
    (h2 : y * s = z * t) :
    cotangentPoint ε ![x, y, s / t] = toCotangent (radialMap ε ![x, y, z, w]) := by
  rw [cotangentPoint, eq_div_of_mul_eq ht h1.symm, eq_div_of_mul_eq ht h2.symm]
  simp [mul_div_assoc]

/-- The coverings of the disc. -/
theorem discMap_pow (P Q μ : ℕ) (t : ℂ) : discMap P Q μ t = discMap P Q 1 (t ^ μ) := by
  simp [discMap, ← pow_mul, mul_comm]

/-- The lift of the knot: its points `f(θ)` and the covectors `g(θ)`. -/
theorem cotangentPoint_discMap (P Q : ℕ) (ε θ : ℝ) :
    cotangentPoint ε (discMap P Q 1 (exp (θ * I))) =
      (((√(2 + ε ^ 2))⁻¹ : ℂ) • !₂[exp (Q * θ * I), -(√(1 + ε ^ 2) * exp (P * θ * I))],
        (√(2 + ε ^ 2) / 4 : ℂ) •
          !₂[I * exp (Q * θ * I), -(I * (√(1 + ε ^ 2) * exp (P * θ * I)))]) := by
  obtain ⟨hA, hB, hs⟩ := base_discMap P Q ε θ
  refine Prod.ext ?_ ?_
  · rw [cotangentPoint_discMap_fst, ofReal_inv]
  · rw [cotangentPoint_eq, baseNorm_eq (R := 1) (a := Q * θ) (b := P * θ) one_pos
      (by simpa using hA) (by simpa using hB), one_mul, hs]
    refine congrArg ((√(2 + ε ^ 2) / 4 : ℂ) • ·) ?_
    ext i
    fin_cases i <;> simp [discMap, ← exp_nat_mul, mul_assoc]

/-- For coprime `P` and `Q` the lifted path is the intersection of the curve `x ^ P = y ^ Q`,
`z = w = 0` with the bundle of the covectors of length `1 / 2`. -/
theorem exists_eq_discMap_iff {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (h : P.Coprime Q) {x y : ℂ} :
    (∃ θ : ℝ, ![x, y, 0] = discMap P Q 1 (exp (θ * I))) ↔
      x ^ P = y ^ Q ∧ ‖(toCotangent ![x, y, 0, 0]).2‖ = 1 / 2 := by
  rw [norm_toCotangent_snd (by simp)]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    norm_zero]
  constructor
  · rintro ⟨θ, hθ⟩
    have h0 : x = exp (θ * I) ^ Q := by simpa [discMap] using congrFun hθ 0
    have h1 : y = exp (θ * I) ^ P := by simpa [discMap] using congrFun hθ 1
    rw [h0, h1, ← pow_mul, ← pow_mul, mul_comm Q, norm_pow, norm_pow, norm_exp_ofReal_mul_I]
    norm_num
  · rintro ⟨h1, h2⟩
    have h3 : ‖x‖ ^ P = ‖y‖ ^ Q := by rw [← norm_pow, h1, norm_pow]
    have hx : ‖x‖ = 1 := by
      rcases lt_trichotomy ‖x‖ 1 with hlt | heq | hgt
      · have h4 : ‖y‖ < 1 := by
          by_contra h5
          exact (pow_lt_one₀ (norm_nonneg x) hlt hP.ne').not_ge
            (h3 ▸ one_le_pow₀ (not_lt.1 h5))
        nlinarith [norm_nonneg x, norm_nonneg y]
      · exact heq
      · have h4 : 1 < ‖y‖ := by
          by_contra h5
          exact (one_lt_pow₀ hgt hP.ne').not_ge (h3 ▸ pow_le_one₀ (norm_nonneg y) (not_lt.1 h5))
        nlinarith
    have hy : ‖y‖ = 1 := by
      rw [hx, one_pow] at h3
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg y) hQ.ne').1 h3.symm
    have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (hx ▸ one_ne_zero)
    have hy0 : y ≠ 0 := norm_ne_zero_iff.1 (hy ▸ one_ne_zero)
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h
    set t : ℂ := x ^ b * y ^ a with ht
    have ht1 : ‖t‖ = 1 := by rw [ht, norm_mul, norm_zpow, norm_zpow, hx, hy]; simp
    have hexp : exp (arg t * I) = t := by simpa [ht1] using norm_mul_exp_arg_mul_I t
    have h1' : x ^ (P : ℤ) = y ^ (Q : ℤ) := by exact_mod_cast h1
    refine ⟨arg t, ?_⟩
    rw [hexp]
    ext i
    fin_cases i
    · have : t ^ (Q : ℤ) = x := by
        rw [ht, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm a, zpow_mul y, ← h1', ← zpow_mul,
          ← zpow_add₀ hx0, mul_comm (P : ℤ), add_comm, hab, zpow_one]
      simpa [discMap] using this.symm
    · have : t ^ (P : ℤ) = y := by
        rw [ht, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm b, zpow_mul x, h1', ← zpow_mul,
          ← zpow_add₀ hy0, mul_comm (Q : ℤ), add_comm, hab, zpow_one]
      simpa [discMap] using this.symm
    · simp [discMap]

/-! ### The brane -/

/-- The printed equations of the brane: the base point `f(θ)` and a covector whose difference from
`g(θ)` is orthogonal to the velocity of the knot. -/
theorem mem_brane_iff_inner {P Q : ℕ} {ε : ℝ} {p : Fin 3 → ℂ} (hp : p 1 ≠ 0) :
    p ∈ brane P Q ε ↔ ∃ θ : ℝ,
      (cotangentPoint ε p).1 =
        ((√(2 + ε ^ 2))⁻¹ : ℂ) • !₂[exp (Q * θ * I), -(√(1 + ε ^ 2) * exp (P * θ * I))] ∧
      (inner ℂ ((cotangentPoint ε p).2 - (√(2 + ε ^ 2) / 4 : ℂ) •
          !₂[I * exp (Q * θ * I), -(I * (√(1 + ε ^ 2) * exp (P * θ * I)))])
        !₂[Q * I * exp (Q * θ * I), -(√(1 + ε ^ 2) * (P * I * exp (P * θ * I)))]).re = 0 := by
  have h : ((√(2 + ε ^ 2))⁻¹ : ℝ) ≠ 0 := by positivity
  simp only [brane, shiftedConormal, Set.mem_ofPred_eq, hp, ne_eq, not_false_eq_true, true_and,
    re_inner_cotangentPoint, deriv_cotangentPoint_discMap, inner_smul_right, re_ofReal_mul,
    mul_eq_zero, h, false_or]
  simp only [cotangentPoint_discMap]

/-- **The equations of the brane** in the coordinates `x`, `y`, `ζ`, where the radial map multiplies
`y` and `z = yζ` by `r`.  The base point is a multiple of a point of the knot, and the covector has
the same pairing with the velocity of the knot as the lifted path. -/
theorem mem_brane_iff_equations {P Q : ℕ} {ε r : ℝ} {x y ζ : ℂ} (hy : y ≠ 0) (hr : 0 < r)
    (h : r ^ 2 * (‖y‖ ^ 2 + ‖y * ζ‖ ^ 2) = ‖y‖ ^ 2 + ‖y * ζ‖ ^ 2 + ε ^ 2) :
    ![x, y, ζ] ∈ brane P Q ε ↔ ∃ R θ : ℝ, 0 < R ∧
      x + r * conj (y * ζ) = R * exp (Q * θ * I) ∧
      r * y - conj (x * ζ) = R * √(1 + ε ^ 2) * exp (P * θ * I) ∧
      Q * (‖x‖ ^ 2 - ‖r * (y * ζ)‖ ^ 2) + P * (‖r * y‖ ^ 2 - ‖x * ζ‖ ^ 2) =
        Q + P * (1 + ε ^ 2) := by
  have hN : 0 < ‖y‖ ^ 2 + ‖y * ζ‖ ^ 2 := by positivity
  have hs : stretch ε ![x, y, ζ] = r := by
    rw [stretch, div_eq_iff (Real.sqrt_pos.2 (by simpa using hN)).ne', Real.sqrt_eq_iff_eq_sq
      (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    simpa using h.symm
  rw [mem_brane_iff, baseFst, baseSnd, hs]
  simp [hy, mul_assoc]

/-- The brane meets the surface `ζ = 0` in the lifted path. -/
theorem mem_brane_zero_iff {P Q : ℕ} (hQ : 0 < Q) {ε : ℝ} {x y : ℂ} :
    ![x, y, 0] ∈ brane P Q ε ↔ ∃ θ : ℝ, ![x, y, 0] = discMap P Q 1 (exp (θ * I)) := by
  refine ⟨fun h => ?_, fun ⟨θ, hθ⟩ => hθ ▸ discMap_mem_brane P Q ε θ⟩
  obtain ⟨h0, R, θ, hR, hA, hB, hD⟩ := mem_brane_iff.1 h
  have hy : 0 < ‖y‖ := norm_pos_iff.2 h0
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hs : stretch ε ![x, y, 0] = √(‖y‖ ^ 2 + ε ^ 2) / ‖y‖ := by
    simp [stretch, Real.sqrt_sq hy.le]
  have hs2 : ‖(stretch ε ![x, y, 0] : ℂ) * y‖ ^ 2 = ‖y‖ ^ 2 + ε ^ 2 := by
    rw [hs, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ hy.ne', Real.sq_sqrt (by positivity)]
  have he : √(1 + ε ^ 2) ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have he0 : (√(1 + ε ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hn (k : ℕ) : ‖exp (k * θ * I)‖ = 1 := by exact_mod_cast norm_exp_ofReal_mul_I (k * θ)
  have hA' : x = R * exp (Q * θ * I) := by simpa [baseFst] using hA
  have hB' : stretch ε ![x, y, 0] * y = R * (√(1 + ε ^ 2) * exp (P * θ * I)) := by
    simpa [baseSnd] using hB
  have hx2 : ‖x‖ ^ 2 = R ^ 2 := by
    rw [hA', norm_mul, hn, mul_one, norm_real, Real.norm_eq_abs, sq_abs]
  have hy2 : ‖(stretch ε ![x, y, 0] : ℂ) * y‖ ^ 2 = R ^ 2 * (1 + ε ^ 2) := by
    rw [hB', norm_mul, norm_mul, hn, mul_one, norm_real, norm_real, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, he]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, norm_zero,
    zero_pow two_ne_zero, sub_zero, hx2, hy2] at hD
  have hR1 : R = 1 := by
    have h1 : (R ^ 2 - 1) * (Q + P * (1 + ε ^ 2)) = 0 := by linear_combination hD
    have h2 : R ^ 2 = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (by positivity))
    exact (pow_eq_one_iff_of_nonneg hR.le two_ne_zero).1 h2
  have hy1 : ‖y‖ = 1 := by
    rw [hy2, hR1, one_pow, one_mul, add_left_inj] at hs2
    exact (pow_eq_one_iff_of_nonneg hy.le two_ne_zero).1 hs2.symm
  refine ⟨θ, ?_⟩
  rw [hs, hy1, one_pow, div_one, hR1, ofReal_one, one_mul] at hB'
  rw [hR1, ofReal_one, one_mul] at hA'
  rw [hA', mul_left_cancel₀ he0 hB']
  simp [discMap, ← exp_nat_mul, mul_assoc]

/-- The resolved conifold has no points of the brane over `t = 0`, where `x = y = 0`. -/
theorem notMem_of_t_eq_zero {P Q : ℕ} (hQ : 0 < Q) (ε : ℝ) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    toCotangent (radialMap ε ![0, 0, z, w]) ∉
      shiftedConormal fun θ => cotangentPoint ε (discMap P Q 1 (exp (θ * I))) := by
  rintro ⟨θ, hu, -, hd⟩
  set p := radialMap ε ![0, 0, z, w] with hp
  have h0 : p 0 = 0 := rfl
  have h1 : p 1 = 0 := by simp [hp, radialMap]
  have hp2 : p 2 ≠ 0 := by
    have h2 : √(‖z‖ ^ 2 + ε ^ 2) / √(‖z‖ ^ 2) ≠ 0 := by positivity
    simpa [hp, radialMap, hz] using h2
  have hN : 0 < ∑ i, ‖p i‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ => by positivity) ⟨2, Finset.mem_univ _, by positivity⟩
  have hv : (toCotangent p).2 = (-(∑ i, ‖p i‖ ^ 2 : ℝ) / 4 * I : ℂ) • (toCotangent p).1 := by
    have h2 : (√(∑ i, ‖p i‖ ^ 2) : ℂ) ^ 2 = (∑ i, ‖p i‖ ^ 2 : ℝ) := by
      exact_mod_cast Real.sq_sqrt hN.le
    have h3 : (√(∑ i, ‖p i‖ ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hN).ne'
    rw [toCotangent_of_conifold (by simp [h0, h1]), ← h2, smul_smul, h0, h1]
    ext i
    fin_cases i <;> simp <;> field_simp
  have hg : (cotangentPoint ε (discMap P Q 1 (exp (θ * I)))).2 =
      ((2 + ε ^ 2) / 4 * I : ℂ) • (cotangentPoint ε (discMap P Q 1 (exp (θ * I)))).1 := by
    have h2 : (√(2 + ε ^ 2) : ℂ) ^ 2 = 2 + ε ^ 2 := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2 + ε ^ 2)
    have h3 : (√(2 + ε ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    rw [cotangentPoint_discMap, ← h2, smul_smul]
    ext i
    fin_cases i <;> simp <;> field_simp
  have hn (k : ℕ) : normSq (exp (k * θ * I)) = 1 := by
    have : ‖exp (k * θ * I)‖ = 1 := by exact_mod_cast norm_exp_ofReal_mul_I (k * θ)
    rw [normSq_eq_norm_sq, this, one_pow]
  rw [hv, hu, hg, ← sub_smul, inner_smul_left, deriv_cotangentPoint_discMap,
    cotangentPoint_discMap_fst] at hd
  have hi : inner ℂ ((((√(2 + ε ^ 2))⁻¹ : ℝ) : ℂ) •
        (!₂[exp (Q * θ * I), -(√(1 + ε ^ 2) * exp (P * θ * I))] : EuclideanSpace ℂ (Fin 2)))
      ((((√(2 + ε ^ 2))⁻¹ : ℝ) : ℂ) •
        !₂[Q * I * exp (Q * θ * I), -(√(1 + ε ^ 2) * (P * I * exp (P * θ * I)))]) =
      ((2 + ε ^ 2)⁻¹ * (Q + P * (1 + ε ^ 2)) : ℝ) * I := by
    have h2 : (√(2 + ε ^ 2))⁻¹ ^ 2 = (2 + ε ^ 2)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
    have h3 : √(1 + ε ^ 2) ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
    have hQ' := mul_conj (exp (Q * θ * I))
    have hP' := mul_conj (exp (P * θ * I))
    rw [hn, ofReal_one] at hQ' hP'
    rw [inner_smul_left, inner_smul_right, conj_ofReal, PiLp.inner_apply, Fin.sum_univ_two,
      ← h2, ← h3]
    generalize (√(2 + ε ^ 2))⁻¹ = c
    simp
    linear_combination c ^ 2 * I * (Q * hQ' + √(1 + ε ^ 2) ^ 2 * P * hP')
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h4 : 0 < ((∑ i, ‖p i‖ ^ 2) + (2 + ε ^ 2)) / 4 * ((2 + ε ^ 2)⁻¹ * (Q + P * (1 + ε ^ 2))) := by
    positivity
  have h5 (a b c : ℝ) : (conj (-a / 4 * I - b / 4 * I : ℂ) * (c * I)).re = -((a + b) / 4 * c) := by
    rw [show (-a / 4 * I - b / 4 * I : ℂ) = (-((a + b) / 4) : ℝ) * I by push_cast; ring, map_mul,
      conj_ofReal, conj_I, mul_mul_mul_comm, neg_mul, I_mul_I, neg_neg, mul_one, ← ofReal_mul,
      ofReal_re, neg_mul]
  rw [hi, show (2 + ε ^ 2 : ℂ) = (2 + ε ^ 2 : ℝ) by push_cast; rfl, h5] at hd
  exact h4.ne' (neg_eq_zero.1 hd)

/-- The brane is the preimage of the translated conormal bundle in the whole resolved conifold
`xs = wt`, `ys = zt`, as far as the radial map is defined. -/
theorem mem_brane_iff_of_resolved {P Q : ℕ} (hQ : 0 < Q) (ε : ℝ) {x y z w s t : ℂ}
    (h1 : x * s = w * t) (h2 : y * s = z * t) (hst : s ≠ 0 ∨ t ≠ 0) (h0 : y ≠ 0 ∨ z ≠ 0) :
    toCotangent (radialMap ε ![x, y, z, w]) ∈
        shiftedConormal (fun θ => cotangentPoint ε (discMap P Q 1 (exp (θ * I)))) ↔
      t ≠ 0 ∧ ![x, y, s / t] ∈ brane P Q ε := by
  by_cases ht : t = 0
  · have hs : s ≠ 0 := hst.resolve_right (not_not.2 ht)
    have hx : x = 0 := by simpa [ht, hs] using h1
    have hy : y = 0 := by simpa [ht, hs] using h2
    subst hx hy
    simpa [ht] using notMem_of_t_eq_zero hQ ε (h0.resolve_left (not_not.2 rfl)) w
  · have hy : y ≠ 0 := by
      rintro rfl
      exact h0.elim (· rfl) (· (by simpa [ht, eq_comm] using h2))
    rw [← cotangentPoint_div ε ht h1 h2]
    exact ⟨fun h => ⟨ht, hy, h⟩, fun h => h.2.2⟩

/-- The brane keeps the image in the conifold away from the ball of radius `ε`. -/
theorem lt_norm_of_mem_brane {P Q : ℕ} {ε : ℝ} {p : Fin 3 → ℂ} (hp : p ∈ brane P Q ε) :
    let q := radialMap ε ![p 0, p 1, p 1 * p 2, p 0 * p 2]
    ε ^ 2 < ‖q 1‖ ^ 2 + ‖q 2‖ ^ 2 := by
  intro q
  obtain ⟨-, -, -, h⟩ := radialMap_eq ε (p := ![p 0, p 1, p 1 * p 2, p 0 * p 2]) (.inl hp.1)
  rw [h]
  have h1 : 0 < ‖p 1‖ ^ 2 := by
    have := hp.1
    positivity
  simp only [Matrix.cons_val_one, Matrix.cons_val]
  linarith [sq_nonneg ‖p 1 * p 2‖]

/-- The pairing of a covector with a rotation of the two planes. -/
theorem re_inner_toCotangent (a b : ℝ) {q : Fin 4 → ℂ} (hq : q 0 * q 2 = q 1 * q 3) (h0 : q ≠ 0) :
    (inner ℂ (toCotangent q).2
      !₂[a * I * (toCotangent q).1 0, b * I * (toCotangent q).1 1]).re =
      (a * (‖q 0‖ ^ 2 - ‖q 2‖ ^ 2) + b * (‖q 1‖ ^ 2 - ‖q 3‖ ^ 2)) / 4 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have hN : √(∑ i, ‖q i‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (Finset.sum_pos' (fun _ _ => by positivity)
    ⟨i, Finset.mem_univ i, by have : q i ≠ 0 := hi; positivity⟩)).ne'
  rw [toCotangent_of_conifold hq, ← ofReal_inv, ← ofReal_ofNat, ← ofReal_div]
  generalize √(∑ i, ‖q i‖ ^ 2) = s at hN
  simp only [← normSq_eq_norm_sq, normSq_apply, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, PiLp.smul_apply, smul_eq_mul, map_mul, conj_ofReal]
  simp [-ofReal_div, -ofReal_inv]
  field_simp
  ring

/-- The velocity of the knot is a rotation of the two planes, and its pairing with the lift is
positive. -/
theorem lift_velocity (P Q : ℕ) (ε θ : ℝ) :
    deriv (fun t : ℝ => (cotangentPoint ε (discMap P Q 1 (exp (t * I)))).1) θ =
      !₂[(Q : ℝ) * I * (cotangentPoint ε (discMap P Q 1 (exp (θ * I)))).1 0,
        (P : ℝ) * I * (cotangentPoint ε (discMap P Q 1 (exp (θ * I)))).1 1] ∧
    ‖(cotangentPoint ε (discMap P Q 1 (exp (θ * I)))).1‖ = 1 ∧
    (inner ℂ (cotangentPoint ε (discMap P Q 1 (exp (θ * I)))).2
      (deriv (fun t : ℝ => (cotangentPoint ε (discMap P Q 1 (exp (t * I)))).1) θ)).re =
      (Q + P * (1 + ε ^ 2)) / 4 := by
  have hn (k : ℕ) : ‖exp (k * θ * I)‖ = 1 := by exact_mod_cast norm_exp_ofReal_mul_I (k * θ)
  have hv : deriv (fun t : ℝ => (cotangentPoint ε (discMap P Q 1 (exp (t * I)))).1) θ =
      !₂[(Q : ℝ) * I * (cotangentPoint ε (discMap P Q 1 (exp (θ * I)))).1 0,
        (P : ℝ) * I * (cotangentPoint ε (discMap P Q 1 (exp (θ * I)))).1 1] := by
    rw [deriv_cotangentPoint_discMap, cotangentPoint_discMap_fst]
    ext i
    fin_cases i <;> simp <;> ring
  set q : Fin 4 → ℂ := ![exp (Q * θ * I), √(1 + ε ^ 2) * exp (P * θ * I), 0, 0] with hq
  have hg : cotangentPoint ε (discMap P Q 1 (exp (θ * I))) = toCotangent q := by
    rw [cotangentPoint]
    congr 1
    simp [radialMap, discMap, hq, ← exp_nat_mul, ← mul_assoc, hn]
  have hc : q 0 * q 2 = q 1 * q 3 := by simp [hq]
  have h0 : q ≠ 0 := fun e => exp_ne_zero (Q * θ * I) (congrFun e 0)
  refine ⟨hv, hg ▸ (bijOn_toCotangent.mapsTo ⟨hc, h0⟩).1, ?_⟩
  rw [hv, hg, re_inner_toCotangent Q P hc h0]
  simp [hq, hn, Real.sq_sqrt (show 0 ≤ 1 + ε ^ 2 by positivity)]

/-- For `Q < P` the translated conormal bundle has no points over the ball of radius `ε`. -/
theorem lt_norm_of_toCotangent_mem {P Q : ℕ} (hQ : 0 < Q) (h : Q < P) {ε : ℝ} {p : Fin 4 → ℂ}
    (hp : p 0 * p 2 = p 1 * p 3) (h0 : p ≠ 0) (hm : toCotangent p ∈
      shiftedConormal fun θ => cotangentPoint ε (discMap P Q 1 (exp (θ * I)))) :
    p 1 ≠ 0 ∧ ε ^ 2 < ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2 := by
  obtain ⟨θ, hu, -, hd⟩ := hm
  beta_reduce at hu hd
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have hN : 0 < ∑ i, ‖p i‖ ^ 2 := Finset.sum_pos' (fun _ _ => by positivity)
    ⟨i, Finset.mem_univ i, by have : p i ≠ 0 := hi; positivity⟩
  have hn (k : ℕ) : ‖exp (k * θ * I)‖ = 1 := by exact_mod_cast norm_exp_ofReal_mul_I (k * θ)
  have hE : √(1 + ε ^ 2) ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hE2 : √(2 + ε ^ 2) ^ 2 = 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨hv, -, hg⟩ := lift_velocity P Q ε θ
  have hD : Q * (‖p 0‖ ^ 2 - ‖p 2‖ ^ 2) + P * (‖p 1‖ ^ 2 - ‖p 3‖ ^ 2) =
      Q + P * (1 + ε ^ 2) := by
    rw [inner_sub_left, sub_re, hg, hv, ← hu, re_inner_toCotangent Q P hp h0] at hd
    linarith
  have hA : ‖p 0 + conj (p 2)‖ ^ 2 * (2 + ε ^ 2) = ∑ i, ‖p i‖ ^ 2 ∧
      ‖p 1 - conj (p 3)‖ ^ 2 * (2 + ε ^ 2) = (∑ i, ‖p i‖ ^ 2) * (1 + ε ^ 2) := by
    have h1 (i : Fin 2) := congrArg (fun u : EuclideanSpace ℂ (Fin 2) => ‖u i‖ ^ 2) hu
    have h2 := h1 0
    have h3 := h1 1
    rw [toCotangent_of_conifold hp, cotangentPoint_discMap_fst] at h2 h3
    simp [mul_pow, hn, hE, hE2, Real.sq_sqrt hN.le, abs_of_nonneg (Real.sqrt_nonneg _)] at h2 h3
    rw [norm_sub_rev] at h3
    constructor
    · field_simp at h2
      linarith
    · field_simp at h3
      linarith
  obtain ⟨-, hB⟩ := norm_parts hp
  have hi := congrArg im hp
  have hm : (‖p 0‖ ^ 2 - ‖p 2‖ ^ 2) ^ 2 =
      ‖p 0 + conj (p 2)‖ ^ 2 * ‖p 0 - conj (p 2)‖ ^ 2 - 4 * (p 0 * p 2).im ^ 2 := by
    simp only [← normSq_eq_norm_sq, normSq_apply]
    simp
    ring
  have hn : (‖p 1‖ ^ 2 - ‖p 3‖ ^ 2) ^ 2 =
      ‖p 1 - conj (p 3)‖ ^ 2 * ‖p 1 + conj (p 3)‖ ^ 2 - 4 * (p 1 * p 3).im ^ 2 := by
    simp only [← normSq_eq_norm_sq, normSq_apply]
    simp
    ring
  have hS : ∑ i, ‖p i‖ ^ 2 = ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2 + ‖p 3‖ ^ 2 :=
    Fin.sum_univ_four _
  have hP' : (Q : ℝ) < P := by exact_mod_cast h
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hlt : ε ^ 2 < ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2 := by
    generalize ‖p 0 + conj (p 2)‖ ^ 2 = X₁ at *
    generalize ‖p 1 - conj (p 3)‖ ^ 2 = X₂ at *
    generalize ‖p 0 - conj (p 2)‖ ^ 2 = Y₁ at *
    generalize ‖p 1 + conj (p 3)‖ ^ 2 = Y₂ at *
    generalize ∑ i, ‖p i‖ ^ 2 = N at *
    set m := ‖p 0‖ ^ 2 - ‖p 2‖ ^ 2 with hm'
    set n := ‖p 1‖ ^ 2 - ‖p 3‖ ^ 2 with hn'
    obtain ⟨E, hE'⟩ : ∃ E : ℝ, E = 1 + ε ^ 2 := ⟨_, rfl⟩
    have hE1 : 0 < E := by rw [hE']; positivity
    have hC : (1 + E) * (E * m ^ 2 + n ^ 2) ≤ E * N ^ 2 := by
      have h3 : (1 + E) * (E * m ^ 2 + n ^ 2) =
          E * N ^ 2 - 4 * (1 + E) ^ 2 * (p 0 * p 2).im ^ 2 := by
        rw [hm, hn, ← hi]
        have h4 := hA.1
        have h5 := hA.2
        rw [show 2 + ε ^ 2 = 1 + E by rw [hE']; ring] at h4 h5
        rw [← hE'] at h5
        linear_combination E * Y₁ * h4 + Y₂ * h5 + E * N * hB
      rw [h3]
      have : 0 ≤ 4 * (1 + E) ^ 2 * (p 0 * p 2).im ^ 2 := by positivity
      linarith
    set W : ℝ := Q ^ 2 + E * P ^ 2 with hW
    have hW0 : 0 < W := by positivity
    have key : (2 * (E * P - Q) * Q + W) * m + (2 * (E * P - Q) * P - W) * n ≤ W * N := by
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
      refine le_of_mul_le_mul_left ?_ hE1
      have h6 : E * ((2 * (E * P - Q) * Q + W) * m + (2 * (E * P - Q) * P - W) * n) ^ 2 +
          ((2 * (E * P - Q) * Q + W) * n - E * (2 * (E * P - Q) * P - W) * m) ^ 2 =
          W ^ 2 * ((1 + E) * (E * m ^ 2 + n ^ 2)) := by
        rw [hW]
        ring
      calc _ ≤ W ^ 2 * ((1 + E) * (E * m ^ 2 + n ^ 2)) :=
            h6 ▸ le_add_of_nonneg_right (sq_nonneg _)
        _ ≤ W ^ 2 * (E * N ^ 2) := mul_le_mul_of_nonneg_left hC (sq_nonneg W)
        _ = E * (W * N) ^ 2 := by ring
    have h7 : 0 < W * (N - m + n - 2 * ε ^ 2) := by
      have h8 : 0 < E * ((P - Q) * (P + Q)) := by
        have := sub_pos.2 hP'
        positivity
      rw [← hE'] at hD
      have h9 : ε ^ 2 = E - 1 := by rw [hE']; ring
      have h11 : 2 * (E * P - Q) * (Q * m + P * n) - 2 * W * (E - 1) =
          2 * (E * ((P - Q) * (P + Q))) := by
        rw [hD, hW]
        ring
      rw [h9]
      linarith
    have h10 := pos_of_mul_pos_right h7 hW0.le
    rw [hS, hm', hn'] at h10
    linarith
  refine ⟨fun h1 => ?_, hlt⟩
  rw [h1, norm_zero] at hD hlt
  rcases mul_eq_zero.1 (hp.trans (by rw [h1, zero_mul])) with h2 | h2
  · rw [h2, norm_zero] at hD
    have h3 : 0 ≤ Q * ‖p 2‖ ^ 2 + P * ‖p 3‖ ^ 2 := by positivity
    have h4 : 0 < Q + P * (1 + ε ^ 2) := by positivity
    linarith
  · rw [h2, norm_zero] at hlt
    linarith [sq_nonneg ε]

/-- **For `Q < P` the brane is the whole translated conormal bundle** of the lifted knot: each of
its covectors is the image of one point of the brane. -/
theorem bijOn_cotangentPoint {P Q : ℕ} (hQ : 0 < Q) (h : Q < P) (ε : ℝ) :
    Set.BijOn (cotangentPoint ε) (brane P Q ε)
      (shiftedConormal fun θ => cotangentPoint ε (discMap P Q 1 (exp (θ * I)))) := by
  refine ⟨fun p hp => hp.2, fun p hp q hq hpq => ?_, fun u hu => ?_⟩
  · obtain ⟨r, hr, hpr, hpn⟩ :=
      radialMap_eq ε (p := ![p 0, p 1, p 1 * p 2, p 0 * p 2]) (.inl hp.1)
    obtain ⟨s, hs, hqs, hqn⟩ :=
      radialMap_eq ε (p := ![q 0, q 1, q 1 * q 2, q 0 * q 2]) (.inl hq.1)
    have h1 {p : Fin 3 → ℂ} {r : ℝ} (hr : 0 < r) (hp : p 1 ≠ 0) :
        ![p 0, r * p 1, r * (p 1 * p 2), p 0 * p 2] ∈
          {p : Fin 4 → ℂ | p 0 * p 2 = p 1 * p 3 ∧ p ≠ 0} := by
      refine ⟨by simp; ring, fun e => ?_⟩
      exact mul_ne_zero (ofReal_ne_zero.2 hr.ne') hp (congrFun e 1)
    have h2 : radialMap ε ![p 0, p 1, p 1 * p 2, p 0 * p 2] =
        radialMap ε ![q 0, q 1, q 1 * q 2, q 0 * q 2] :=
      bijOn_toCotangent.injOn (hpr ▸ h1 hr hp.1) (hqs ▸ h1 hs hq.1) hpq
    have h3 := hpr.symm.trans (h2.trans hqs)
    have hM : 0 < ‖p 1‖ ^ 2 := by
      have := hp.1
      positivity
    have hrs : r = s := by
      rw [h2, hqn] at hpn
      have h4 := hqn
      rw [← h2, hpr] at h4
      rw [hqs] at hqn
      simp [mul_pow, abs_of_pos hr, abs_of_pos hs] at hpn h4 hqn
      refine (sq_eq_sq₀ hr.le hs.le).1 (mul_right_cancel₀
        (by positivity : ‖p 1‖ ^ 2 + ‖p 1‖ ^ 2 * ‖p 2‖ ^ 2 ≠ 0) ?_)
      linear_combination h4 - hqn + s ^ 2 * hpn
    have e1 : p 1 = q 1 := by
      have := congrFun h3 1
      simpa [hrs, hs.ne'] using this
    have e2 : p 2 = q 2 := by
      have := congrFun h3 2
      simpa [hrs, hs.ne', e1, hq.1] using this
    exact funext fun i => by fin_cases i; exacts [congrFun h3 0, e1, e2]
  · obtain ⟨θ, h1, h2, h3⟩ := id hu
    beta_reduce at h1 h3
    obtain ⟨hv, hn, hg⟩ := lift_velocity P Q ε θ
    have h4 : u.2 ≠ 0 := by
      intro h5
      rw [h5, zero_sub, inner_neg_left, neg_re, hg] at h3
      have : (0 : ℝ) < Q := by exact_mod_cast hQ
      have : 0 < (Q + P * (1 + ε ^ 2)) / 4 := by positivity
      linarith
    obtain ⟨p, ⟨hp, h0⟩, rfl⟩ := bijOn_toCotangent.surjOn ⟨h1 ▸ hn, h2, h4⟩
    obtain ⟨h5, h6⟩ := lt_norm_of_toCotangent_mem hQ h hp h0 hu
    set M := ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2 with hM
    have h7 : 0 < M - ε ^ 2 := sub_pos.2 h6
    have h8 : 0 < M := h6.trans_le' (sq_nonneg ε)
    have h9 : 0 < √(M - ε ^ 2) / √M := by positivity
    have h10 : cotangentPoint ε ![p 0, (√(M - ε ^ 2) / √M : ℝ) * p 1, p 2 / p 1] =
        toCotangent p := by
      have h11 : ‖(√(M - ε ^ 2) / √M : ℝ) * p 1‖ ^ 2 + ‖(√(M - ε ^ 2) / √M : ℝ) * p 2‖ ^ 2 =
          M - ε ^ 2 := by
        simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos h9, mul_pow, ← mul_add, ← hM,
          div_pow, Real.sq_sqrt h7.le, Real.sq_sqrt h8.le]
        exact div_mul_cancel₀ _ h8.ne'
      have h12 : √M / √(M - ε ^ 2) * (√(M - ε ^ 2) / √M) = 1 := by
        field_simp
      rw [cotangentPoint]
      congr 1
      have h13 : (√(M - ε ^ 2) / √M : ℝ) * p 1 * (p 2 / p 1) = (√(M - ε ^ 2) / √M : ℝ) * p 2 := by
        field_simp
      have h14 : p 0 * (p 2 / p 1) = p 3 := by
        rw [← mul_div_assoc, hp, mul_div_cancel_left₀ _ h5]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h13, h14, radialMap,
        h11, sub_add_cancel, ← mul_assoc, ← ofReal_mul, h12, ofReal_one, one_mul]
      exact funext fun i => by fin_cases i <;> rfl
    exact ⟨_, ⟨mul_ne_zero (ofReal_ne_zero.2 h9.ne') h5, h10 ▸ hu⟩, h10⟩

/-- Points of the brane with real coordinates. -/
theorem mem_brane_of_real {P Q : ℕ} {ε e r z τ : ℝ} (he : 0 < e) (he2 : e ^ 2 = 1 + ε ^ 2)
    (hr : 0 < r) (hτ : 0 < τ) (hD : r ^ 2 * ((Q - P * z ^ 2) * (1 - e * z) ^ 2 +
      (P - Q * z ^ 2) * (e + z) ^ 2) = Q + P * (1 + ε ^ 2))
    (hN : (1 - τ ^ 2) * ((1 + z ^ 2) * (r * (e + z)) ^ 2) = ε ^ 2) (hz : e + z ≠ 0) :
    ![((r * (1 - e * z) : ℝ) : ℂ), ((r * (e + z) * τ : ℝ) : ℂ), (z : ℂ)] ∈ brane P Q ε := by
  have h1 : √(1 + ε ^ 2) = e := by rw [← he2, Real.sqrt_sq he.le]
  have h2 : ‖1 - (e : ℂ) * conj (z : ℂ)‖ ^ 2 = (1 - e * z) ^ 2 := by
    rw [show 1 - (e : ℂ) * conj (z : ℂ) = (1 - e * z : ℝ) by simp, norm_real, Real.norm_eq_abs,
      sq_abs]
  have h3 : ‖(e : ℂ) + conj (z : ℂ)‖ = |e + z| := by
    rw [show (e : ℂ) + conj (z : ℂ) = (e + z : ℝ) by simp, norm_real, Real.norm_eq_abs]
  have h4 : 0 < (1 + z ^ 2) * (r * (e + z)) ^ 2 := by positivity
  have h := mem_brane_of_eq (P := P) (Q := Q) (ε := ε) (ζ := z) hr
    (by rw [h1, h2, h3, sq_abs, norm_real, Real.norm_eq_abs, sq_abs, hD])
    (by
      rw [h1, h3, norm_real, Real.norm_eq_abs, sq_abs, mul_pow r, sq_abs, ← mul_pow, ← hN]
      nlinarith [mul_pos h4 (pow_pos hτ 2)])
  rw [h1, h3, norm_real, Real.norm_eq_abs, sq_abs, mul_pow r, sq_abs, ← mul_pow, ← hN,
    mul_div_cancel_right₀ _ h4.ne', sub_sub_cancel, Real.sqrt_sq hτ.le, conj_ofReal] at h
  exact_mod_cast h

/-- Points of branes away from the surface `ζ = 0`. -/
theorem mem_brane_examples :
    ![17 / 5, 4 / 5, -3 / 4] ∈ brane 4 3 (√5 / 2) ∧ ![33 / 5, 3 / 5, -4 / 3] ∈ brane 1 2 √3 := by
  constructor
  · have h := mem_brane_of_real (P := 4) (Q := 3) (ε := √5 / 2) (e := 3 / 2) (r := 8 / 5)
      (z := -3 / 4) (τ := 2 / 3) (by norm_num) (by norm_num [div_pow]) (by norm_num) (by norm_num)
      (by norm_num [div_pow]) (by norm_num [div_pow]) (by norm_num)
    convert h using 1
    ext i
    fin_cases i <;> simp <;> norm_num
  · have h := mem_brane_of_real (P := 1) (Q := 2) (ε := √3) (e := 2) (r := 9 / 5) (z := -4 / 3)
      (τ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    convert h using 1
    ext i
    fin_cases i <;> simp <;> norm_num

/-- The circle acts with the weights `-Q` on `z = yζ` and `-P` on `w = xζ`. -/
theorem rotation_mul (P Q : ℕ) (c : Circle) (p : Fin 3 → ℂ) :
    rotation P Q c p 1 * rotation P Q c p 2 = (c : ℂ) ^ (-Q : ℤ) * (p 1 * p 2) ∧
      rotation P Q c p 0 * rotation P Q c p 2 = (c : ℂ) ^ (-P : ℤ) * (p 0 * p 2) := by
  simp only [rotation, smul_mul_smul_comm, ← zpow_add]
  simp [Circle.smul_def]

/-- The brane is invariant under the circle. -/
theorem rotation_mem_brane_iff {P Q : ℕ} {ε : ℝ} (c : Circle) {p : Fin 3 → ℂ} :
    rotation P Q c p ∈ brane P Q ε ↔ p ∈ brane P Q ε := by
  have h : rotation P Q c⁻¹ (rotation P Q c p) = p := funext fun i => by
    rw [rotation, rotation, smul_smul, ← mul_zpow, inv_mul_cancel, one_zpow, one_smul]
  exact ⟨fun hp => h ▸ rotation_mem_brane c⁻¹ hp, rotation_mem_brane c⟩

/-- The Kähler form `ω + ε² ω_(ℙ¹)` of the resolved conifold at a point of the chart, on which
`z = yζ` and `w = xζ`. -/
def kahlerForm (ε : ℝ) (p v w : Fin 3 → ℂ) : ℝ :=
  (conj (v 0) * w 0 + conj (v 1) * w 1 + conj (v 1 * p 2 + p 1 * v 2) * (w 1 * p 2 + p 1 * w 2) +
    conj (v 0 * p 2 + p 0 * v 2) * (w 0 * p 2 + p 0 * w 2)).im +
    ε ^ 2 * (conj (v 2) * w 2).im / (1 + ‖p 2‖ ^ 2) ^ 2

/-- The brane is Lagrangian where the disc meets it: its tangent space has dimension three, and
the Kähler form vanishes on it. -/
theorem isLagrangian_brane {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (ε : ℝ) :
    let T : Submodule ℝ (Fin 3 → ℂ) := .span ℝ (tangentConeAt ℝ (brane P Q ε) ![1, 1, 0])
    Module.finrank ℝ T = 3 ∧ ∀ v ∈ T, ∀ w ∈ T, kahlerForm ε ![1, 1, 0] v w = 0 := by
  change Module.finrank ℝ (braneTangent P Q ε ![1, 1, 0]) = 3 ∧
    ∀ v ∈ braneTangent P Q ε ![1, 1, 0], ∀ w ∈ braneTangent P Q ε ![1, 1, 0], _
  obtain ⟨κ₀, hκ₀, κ₁, hκ₁, h⟩ := exists_mem_braneTangent_iff hP hQ ε
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hκ : κ₁ = κ₀ * (2 + ε ^ 2) := by
    obtain ⟨v, hv, hv2⟩ := exists_mem_tangentConeAt hQ ε (1 + I) (P := P)
    obtain ⟨e1, e2, e3⟩ := equations_of_mem_tangentConeAt hQ hv
    obtain ⟨f1, f2, f3⟩ := (h v).1 (Submodule.subset_span hv)
    have he : √(1 + ε ^ 2) ≠ 0 := by positivity
    rw [hv2] at e1 e3 f1 f2 f3
    simp at e1 e3 f1 f2 f3
    refine mul_left_cancel₀ he ?_
    linear_combination √(1 + ε ^ 2) * f3 + e3 + κ₀ * e1 + (1 + ε ^ 2) * f1 - f2
  constructor
  · let L : braneTangent P Q ε ![1, 1, 0] →ₗ[ℝ] ℂ × ℝ :=
      { toFun := fun v => (v.1 2, (v.1 0).im)
        map_add' := fun v w => by simp
        map_smul' := fun c v => by simp }
    have hL : Function.Bijective L := by
      refine ⟨?_, ?_⟩
      · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        rintro ⟨v, hv⟩ h0
        obtain ⟨f1, f2, f3⟩ := (h v).1 hv
        have h2 : v 2 = 0 := congrArg Prod.fst h0
        have h3 : (v 0).im = 0 := congrArg Prod.snd h0
        simp [h2, h3, hκ₀.ne', hQ.ne'] at f1 f2 f3
        refine Subtype.ext (funext fun i => ?_)
        fin_cases i
        · exact Complex.ext f1 h3
        · exact Complex.ext f2 f3
        · exact h2
      · rintro ⟨c, b⟩
        refine ⟨⟨![⟨-P * c.re / κ₀, b⟩, ⟨Q * c.re / κ₀, (P * b - κ₁ * c.im) / Q⟩, c],
          (h _).2 ⟨?_, ?_, ?_⟩⟩, ?_⟩
        · simp
          field_simp
        · simp
          field_simp
        · simp
          field_simp
          ring
        · simp [L]
    simp [(LinearEquiv.ofBijective L hL).finrank_eq, finrank_real_complex]
  · intro v hv w hw
    obtain ⟨e1, e2, e3⟩ := (h v).1 hv
    obtain ⟨f1, f2, f3⟩ := (h w).1 hw
    rw [hκ] at e3 f3
    simp [kahlerForm]
    refine mul_left_cancel₀ hκ₀.ne' ?_
    linear_combination (w 0).im * e1 + (w 1).im * e2 - (v 0).im * f1 - (v 1).im * f2 +
      (v 2).re * f3 - (w 2).re * e3

/-- **The brane is Lagrangian** at each of its points: its tangent space has dimension three, and the
Kähler form vanishes on it. -/
theorem isLagrangian_brane_of_mem {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {ε : ℝ} {p : Fin 3 → ℂ}
    (hp : p ∈ brane P Q ε) : Module.finrank ℝ (braneTangent P Q ε p) = 3 ∧
      ∀ v ∈ braneTangent P Q ε p, ∀ w ∈ braneTangent P Q ε p, kahlerForm ε p v w = 0 :=
  ⟨finrank_braneTangent hP hQ hp, fun _ hv _ hw => kahlerForm_eq_zero hP hQ hp hv hw⟩

/-- **The Maslov index of the brane is zero**: along a loop in it, a continuous phase `φ` of the
square of the volume form `dx ∧ dy ∧ dζ` on bases of the tangent spaces returns to its first
value. -/
theorem maslovIndex_brane {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {ε : ℝ} {p : ℝ → Fin 3 → ℂ}
    (hp : ∀ t, p t ∈ brane P Q ε) (h01 : p 1 = p 0) {v : ℝ → Fin 3 → Fin 3 → ℂ}
    (hv : ∀ t i, v t i ∈ braneTangent P Q ε (p t)) (hi : ∀ t, LinearIndependent ℝ (v t))
    {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : ∀ t, (Matrix.of (v t)).det ^ 2 = ‖(Matrix.of (v t)).det‖ ^ 2 * exp (φ t * I)) :
    φ 1 = φ 0 :=
  phase_eq_of_loop hP hQ hp h01 hv hi hφ h

/-- The brane meets the surface `x = 0` exactly if `Q < P (1 + ε²)`. -/
theorem exists_mem_brane_fst_zero_iff {P Q : ℕ} (hQ : 0 < Q) (ε : ℝ) :
    (∃ p ∈ brane P Q ε, p 0 = 0) ↔ Q < P * (1 + ε ^ 2) :=
  exists_mem_brane_fst_eq_zero_iff hQ

end GromovWitten.TorusKnotBrane.LagrangianSanity

end
