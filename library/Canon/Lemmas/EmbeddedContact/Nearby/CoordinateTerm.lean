/-
Equations of Cauchy-Riemann type on a punctured surface in coordinates.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.DerivativeBound
import Canon.Lemmas.EmbeddedContact.Nearby.OnlySolution
import Canon.Lemmas.FloerApplications.Taubes.Surface.Area
import Canon.Lemmas.FloerApplications.Taubes.Surface.LocalSolution

/-!
# Small terms of first order in coordinates

On a punctured surface with a vector field `Y` without zeros we consider the equations
`df(Y) + i df(i Y) = R (z, f(z), df(Y), df(i Y))`.  In a coordinate they are equations
`∂f / ∂s + i ∂f / ∂t = H (z, f, ∂f / ∂s, ∂f / ∂t)` in the plane, where the slope of `H` in the
derivatives is small.  So their solutions are bounded and Hölder continuous with their derivatives.

## Main definitions

* `EmbeddedContact.turnJet w q`: derivatives along two other vectors.
* `EmbeddedContact.coordinateTerm Ψ b R`: the term `H`.

## Main results

* `EmbeddedContact.discJet_comp`: the partial derivatives in a coordinate.
* `EmbeddedContact.IsFullTerm.isSmallTerm`: the bounds of `H`.
* `EmbeddedContact.exists_forall_norm_discJet_comp_le`: the bounds of solutions.
-/

universe u

open Complex FarFloer.Taubes FloerAnalysis MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {Y : v.Domain → ℂ} {Ψ : ℂ → v.Domain} {b : ℂ → ℂ}
  {Ω : Set ℂ} {K ε : ℝ} {R : v.Domain → ℂ × ℂ × ℂ → ℂ} {f : v.Domain → ℂ} {ζ : ℂ}

/-- The value and the two derivatives `q` of a function, for two orthogonal vectors that are turned
and stretched by `w`. -/
def turnJet (w : ℂ) (q : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (q.1, w.re • q.2.1 + w.im • q.2.2, w.re • q.2.2 - w.im • q.2.1)

/-- Turning twice. -/
theorem turnJet_turnJet (w w' : ℂ) (q : ℂ × ℂ × ℂ) :
    turnJet w (turnJet w' q) = turnJet (w * w') q := by
  simp only [turnJet, mul_re, mul_im, Prod.mk.injEq, true_and]
  constructor <;> module

/-- Turning by one. -/
theorem turnJet_one (q : ℂ × ℂ × ℂ) : turnJet 1 q = q := by simp [turnJet]

/-- The jet zero. -/
theorem turnJet_zero (w : ℂ) : turnJet w 0 = 0 := by simp [turnJet]

/-- Turning the difference of two jets. -/
theorem turnJet_sub (w : ℂ) (q q' : ℂ × ℂ × ℂ) :
    turnJet w (q - q') = turnJet w q - turnJet w q' := by
  simp only [turnJet, Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk, Prod.mk.injEq, true_and]
  constructor <;> module

/-- The operator in a coordinate, for jets. -/
theorem turnJet_add_I_mul (w : ℂ) (q : ℂ × ℂ × ℂ) :
    (turnJet w q).2.1 + I * (turnJet w q).2.2 = conj w * (q.2.1 + I * q.2.2) := by
  simp only [turnJet, real_smul]
  conv_rhs => rw [← re_add_im w]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  linear_combination w.im * q.2.2 * I_mul_I

/-- The size of the derivatives along other vectors. -/
theorem norm_turnJet_snd_le (w : ℂ) (q : ℂ × ℂ × ℂ) : ‖(turnJet w q).2‖ ≤ 2 * ‖w‖ * ‖q.2‖ := by
  have h (r : ℝ) (hr : |r| ≤ ‖w‖) (z : ℂ) (hz : ‖z‖ ≤ ‖q.2‖) : ‖r • z‖ ≤ ‖w‖ * ‖q.2‖ := by
    rw [norm_smul]
    exact mul_le_mul hr hz (norm_nonneg _) (norm_nonneg _)
  have h1 := h _ (abs_re_le_norm w)
  have h2 := h _ (abs_im_le_norm w)
  exact max_le
    ((norm_add_le _ _).trans (by linarith [h1 _ (norm_fst_le q.2), h2 _ (norm_snd_le q.2)]))
    ((norm_sub_le _ _).trans (by linarith [h1 _ (norm_snd_le q.2), h2 _ (norm_fst_le q.2)]))

/-- The size of a turned jet. -/
theorem norm_turnJet_le (w : ℂ) (q : ℂ × ℂ × ℂ) : ‖turnJet w q‖ ≤ (1 + 2 * ‖w‖) * ‖q‖ := by
  have h1 := norm_nonneg q
  have h2 : 0 ≤ ‖w‖ * ‖q‖ := by positivity
  refine max_le ((norm_fst_le q).trans (by linarith)) ((norm_turnJet_snd_le w q).trans ?_)
  have h3 := mul_le_mul_of_nonneg_left (norm_snd_le q) (norm_nonneg w)
  linarith

/-- Turning depends continuously on the jet and on the turn. -/
theorem norm_turnJet_sub_le (w w' : ℂ) (q q' : ℂ × ℂ × ℂ) :
    ‖turnJet w q - turnJet w' q'‖ ≤ (1 + 2 * ‖w‖) * ‖q - q'‖ + 2 * ‖w - w'‖ * ‖q'‖ := by
  have h : turnJet w q - turnJet w' q' = turnJet w (q - q') + (0, (turnJet (w - w') q').2) := by
    simp only [turnJet, Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk, Prod.mk_add_mk, add_zero,
      Prod.mk.injEq, true_and, sub_re, sub_im]
    constructor <;> module
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add (norm_turnJet_le _ _) ?_)
  exact max_le (norm_zero.trans_le (by positivity)) ((norm_turnJet_snd_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le q') (by positivity)))

/-- A real linear map at a complex multiple. -/
theorem map_mul_eq_re_smul_add (L : ℂ →L[ℝ] ℂ) (w y : ℂ) :
    L (w * y) = w.re • L y + w.im • L (I * y) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  conv_lhs => rw [← re_add_im w]
  simp only [real_smul]
  ring

/-- The jet of a function in a coordinate. -/
theorem discJet_comp (h : IsCoordinate v Y Ψ b Ω) (hζ : ζ ∈ Ω)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Ψ ζ)) :
    discJet (f ∘ Ψ) ζ = turnJet (conj (b ζ)) (fieldJet Y f (Ψ ζ)) := by
  have h1 := (hf.hasMFDerivAt.comp ζ ((h.contMDiffOn.contMDiffAt
    (h.isOpen.mem_nhds hζ)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Ψ ζ) := ⟨_, rfl⟩
  have h2 (w : ℂ) : fderiv ℝ (f ∘ Ψ) ζ w = L (w * (conj (b ζ) * Y (Ψ ζ))) := by
    rw [← h.mfderiv_apply hζ, ← mfderiv_eq_fderiv, hL]
    exact DFunLike.congr_fun h1 w
  have h4 : fieldJet Y f (Ψ ζ) = (f (Ψ ζ), L (Y (Ψ ζ)), L (I * Y (Ψ ζ))) := by
    rw [hL]
    rfl
  rw [h4, discJet, turnJet, h2, h2, one_mul, ← mul_assoc, map_mul_eq_re_smul_add L (conj (b ζ)),
    map_mul_eq_re_smul_add L (I * conj (b ζ))]
  simp [sub_eq_neg_add, add_comm]

/-- The jet of a function on the surface in terms of a coordinate. -/
theorem fieldJet_comp (h : IsCoordinate v Y Ψ b Ω) (hζ : ζ ∈ Ω)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Ψ ζ)) :
    fieldJet Y f (Ψ ζ) = turnJet (conj (b ζ))⁻¹ (discJet (f ∘ Ψ) ζ) := by
  rw [discJet_comp h hζ hf, turnJet_turnJet,
    inv_mul_cancel₀ ((map_ne_zero conj).2 (h.ne_zero hζ)), turnJet_one]

/-- The equation of the term `R` in a coordinate, for the partial derivatives. -/
def coordinateTerm (Ψ : ℂ → v.Domain) (b : ℂ → ℂ) (R : v.Domain → ℂ × ℂ × ℂ → ℂ)
    (x : (ℝ × ℝ) × ℂ × ℂ × ℂ) : ℂ :=
  let ζ := equivRealProdCLM.symm x.1
  b ζ * R (Ψ ζ) (turnJet (conj (b ζ))⁻¹ x.2)

/-- Solutions in a coordinate. -/
theorem IsTermSolution.dbar_eq (hf : IsTermSolution v Y R f) (h : IsCoordinate v Y Ψ b Ω)
    (hζ : ζ ∈ Ω) (hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Ψ ζ)) :
    fderiv ℝ (f ∘ Ψ) ζ 1 + I * fderiv ℝ (f ∘ Ψ) ζ I =
      coordinateTerm Ψ b R (equivRealProdCLM ζ, discJet (f ∘ Ψ) ζ) := by
  have h0 : conj (b ζ) ≠ 0 := (map_ne_zero conj).2 (h.ne_zero hζ)
  rw [h.operator_eq (T := 0) hζ hd, hf.operator_eq _ (h.mem_interior hζ), discJet_comp h hζ hd,
    coordinateTerm]
  simp only [ContinuousLinearEquiv.symm_apply_apply, turnJet_turnJet, inv_mul_cancel₀ h0,
    turnJet_one]
  simp

/-- Terms with larger bounds. -/
theorem IsFullTerm.mono {K' : ℝ} (h : IsFullTerm v Y K ε R) (hK : K ≤ K') :
    IsFullTerm v Y K' ε R where
  contMDiffOn := h.contMDiffOn
  norm_fderiv_le z q hz := (h.norm_fderiv_le z q hz).trans hK
  norm_fderiv_snd_le := h.norm_fderiv_snd_le
  norm_mfderiv_le z q hz := by
    have h1 : K * (1 + ‖q‖) ≤ K' * (1 + ‖q‖) := by gcongr
    exact ⟨(h.norm_mfderiv_le z q hz).1.trans h1, (h.norm_mfderiv_le z q hz).2.trans h1⟩

/-- The bound for the slope is not negative. -/
theorem IsFullTerm.slope_nonneg (h : IsFullTerm v Y K ε R) {z : v.Domain} (hz : z ∈ v.interior) :
    0 ≤ ε := by
  have := (norm_nonneg _).trans (h.norm_fderiv_snd_le z 0 (1, 0) hz)
  simpa using this

/-- The term in a coordinate, as a function on the plane. -/
theorem IsFullTerm.contDiffOn_comp (hR : IsFullTerm v Y K ε R) (h : IsCoordinate v Y Ψ b Ω) :
    ContDiffOn ℝ ∞ (fun x : ℂ × ℂ × ℂ × ℂ => R (Ψ x.1) x.2) (Ω ×ˢ univ) := by
  refine contMDiffOn_iff_contDiffOn.1 (hR.contMDiffOn.comp (t := v.interior ×ˢ univ)
    (g := fun x : v.Domain × ℂ × ℂ × ℂ => R x.1 x.2) (f := fun x : ℂ × ℂ × ℂ × ℂ => (Ψ x.1, x.2))
    ((h.contMDiffOn.comp contDiff_fst.contMDiff.contMDiffOn fun x hx => hx.1).prodMk
      contDiff_snd.contMDiff.contMDiffOn) fun x hx => ⟨h.mem_interior hx.1, mem_univ _⟩)

/-- The derivatives of the term in a coordinate. -/
theorem IsFullTerm.norm_fderiv_comp_le [T1Space v.Domain] (hR : IsFullTerm v Y K ε R)
    (h : IsCoordinate v Y Ψ b Ω) {x : ℂ × ℂ × ℂ × ℂ} (hx : x.1 ∈ Ω) (u : ℂ) (q : ℂ × ℂ × ℂ) :
    ‖fderiv ℝ (fun x : ℂ × ℂ × ℂ × ℂ => R (Ψ x.1) x.2) x (u, q)‖ ≤
      2 * K * ‖b x.1‖ * ‖u‖ * (1 + ‖x.2‖) + ‖fderiv ℝ (R (Ψ x.1)) x.2 q‖ := by
  have h1 : HasFDerivAt (fun x : ℂ × ℂ × ℂ × ℂ => R (Ψ x.1) x.2) _ x :=
    (((hR.contDiffOn_comp h).contDiffAt ((h.isOpen.prod isOpen_univ).mem_nhds
      ⟨hx, mem_univ _⟩)).differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ (fun x : ℂ × ℂ × ℂ × ℂ => R (Ψ x.1) x.2) x
  have h2 : HasFDerivAt (R (Ψ x.1)) (D.comp (.inr ℝ ℂ (ℂ × ℂ × ℂ))) x.2 :=
    HasFDerivAt.comp (f := fun q => (x.1, q)) x.2 h1 (hasFDerivAt_prodMk_right x.1 x.2)
  have h3 : HasFDerivAt (fun ζ => R (Ψ ζ) x.2) (D.comp (.inl ℝ ℂ (ℂ × ℂ × ℂ))) x.1 :=
    HasFDerivAt.comp (f := fun ζ => (ζ, x.2)) x.1 h1 (hasFDerivAt_prodMk_left x.1 x.2)
  have h4 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => R z x.2) (Ψ x.1) :=
    ((hR.contMDiffOn.contMDiffAt ((isOpen_punctured.prod isOpen_univ).mem_nhds
      ⟨h.mem_interior hx, mem_univ x.2⟩)).comp (Ψ x.1)
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have h5 := (h4.hasMFDerivAt.comp x.1 ((h.contMDiffOn.contMDiffAt
    (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => R z x.2) (Ψ x.1) :=
    ⟨_, rfl⟩
  have h6 : D (u, 0) = L (u * (conj (b x.1) * Y (Ψ x.1))) := by
    rw [← h.mfderiv_apply hx, hL]
    have h7 := h3.fderiv
    rw [← mfderiv_eq_fderiv] at h7
    exact (DFunLike.congr_fun h7 u).symm.trans (DFunLike.congr_fun h5 u)
  have h7 : (u, q) = (u, 0) + (0, q) := by simp
  rw [h7, map_add, h2.fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  obtain ⟨h8, h9⟩ := hR.norm_mfderiv_le (Ψ x.1) x.2 (h.mem_interior hx)
  rw [← hL] at h8 h9
  rw [h6, ← mul_assoc, map_mul_eq_re_smul_add]
  have h10 : ‖u * conj (b x.1)‖ = ‖b x.1‖ * ‖u‖ := by rw [norm_mul, RCLike.norm_conj, mul_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h11 := mul_le_mul ((abs_re_le_norm _).trans_eq h10) h8 (norm_nonneg _) (by positivity)
  have h12 := mul_le_mul ((abs_im_le_norm _).trans_eq h10) h9 (norm_nonneg _) (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

/-- The term at a point is smooth. -/
theorem IsFullTerm.contDiff (hR : IsFullTerm v Y K ε R) {z : v.Domain} (hz : z ∈ v.interior) :
    ContDiff ℝ ∞ (R z) := by
  rw [← contDiffOn_univ, ← contMDiffOn_iff_contDiffOn]
  exact hR.contMDiffOn.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun q _ => ⟨hz, mem_univ q⟩

/-- A term at a point is Lipschitz continuous. -/
theorem IsFullTerm.norm_sub_le (hR : IsFullTerm v Y K ε R) {z : v.Domain} (hz : z ∈ v.interior)
    (q q' : ℂ × ℂ × ℂ) : ‖R z q - R z q'‖ ≤ K * ‖q - q'‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun q _ => (hR.contDiff hz).differentiable (by simp) q) (fun q _ => hR.norm_fderiv_le z q hz)
    (mem_univ q') (mem_univ q)

/-- The size of a term. -/
theorem IsFullTerm.norm_le (hR : IsFullTerm v Y K ε R) {z : v.Domain} (hz : z ∈ v.interior)
    (q : ℂ × ℂ × ℂ) : ‖R z q‖ ≤ ‖R z 0‖ + K * ‖q‖ := by
  have h := hR.norm_sub_le hz q 0
  rw [sub_zero] at h
  linarith [norm_le_norm_add_norm_sub' (R z q) (R z 0)]

/-- The term in a coordinate is small. -/
theorem IsFullTerm.isSmallTerm [T1Space v.Domain] (hR : IsFullTerm v Y K ε R)
    (h : IsCoordinate v Y Ψ b Ω) {K₁ : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (hK₁ : 0 ≤ K₁)
    (hb : ∀ ζ ∈ Ω, ‖b ζ‖ ≤ K₁ ∧ ‖(b ζ)⁻¹‖ ≤ K₁ ∧ ‖fderiv ℝ b ζ‖ ≤ K₁)
    (h0 : ∀ ζ ∈ Ω, ‖R (Ψ ζ) 0‖ ≤ K) :
    IsSmallTerm (equivRealProdCLM.symm ⁻¹' Ω) (16 * K * (1 + K₁) ^ 4) (2 * ε)
      (coordinateTerm Ψ b R) := by
  set w : ℂ → ℂ := fun ζ => (conj (b ζ))⁻¹ with hw
  set e := equivRealProdCLM.symm with he
  have hc (ζ : ℂ) (hζ : ζ ∈ Ω) : conj (b ζ) ≠ 0 := (map_ne_zero conj).2 (h.ne_zero hζ)
  have hws : ContDiffOn ℝ ∞ w Ω := (conjCLE.contDiff.comp_contDiffOn h.contDiffOn).inv hc
  have hR' := hR.contDiffOn_comp h
  have hbe : ContDiffOn ℝ ∞ (fun x : (ℝ × ℝ) × ℂ × ℂ × ℂ => b (e x.1)) ((e ⁻¹' Ω) ×ˢ univ) :=
    h.contDiffOn.comp (e.contDiff.comp contDiff_fst).contDiffOn fun x hx => hx.1
  have hwe : ContDiffOn ℝ ∞ (fun x : (ℝ × ℝ) × ℂ × ℂ × ℂ => w (e x.1)) ((e ⁻¹' Ω) ×ˢ univ) :=
    hws.comp (e.contDiff.comp contDiff_fst).contDiffOn fun x hx => hx.1
  have hre : ContDiffOn ℝ ∞ (fun x : (ℝ × ℝ) × ℂ × ℂ × ℂ => (w (e x.1)).re) ((e ⁻¹' Ω) ×ˢ univ) :=
    reCLM.contDiff.comp_contDiffOn hwe
  have him : ContDiffOn ℝ ∞ (fun x : (ℝ × ℝ) × ℂ × ℂ × ℂ => (w (e x.1)).im) ((e ⁻¹' Ω) ×ˢ univ) :=
    imCLM.contDiff.comp_contDiffOn hwe
  have hT : ContDiffOn ℝ ∞ (fun x : (ℝ × ℝ) × ℂ × ℂ × ℂ => turnJet (w (e x.1)) x.2)
      ((e ⁻¹' Ω) ×ˢ univ) := by
    have k1 : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℂ × ℂ × ℂ => x.2.1 := by fun_prop
    have k2 : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℂ × ℂ × ℂ => x.2.2.1 := by fun_prop
    have k3 : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℂ × ℂ × ℂ => x.2.2.2 := by fun_prop
    exact k1.contDiffOn.prodMk (((hre.smul k2.contDiffOn).add (him.smul k3.contDiffOn)).prodMk
      ((hre.smul k3.contDiffOn).sub (him.smul k2.contDiffOn)))
  -- the derivative
  have key (x : (ℝ × ℝ) × ℂ × ℂ × ℂ) (hx : e x.1 ∈ Ω) (y : (ℝ × ℝ) × ℂ × ℂ × ℂ) :
      ∃ (u : ℂ) (q : ℂ × ℂ × ℂ), u = fderiv ℝ w (e x.1) (e y.1) ∧
        q = turnJet (w (e x.1)) y.2 + (0, (turnJet u x.2).2) ∧
        fderiv ℝ (coordinateTerm Ψ b R) x y = b (e x.1) *
          fderiv ℝ (fun x : ℂ × ℂ × ℂ × ℂ => R (Ψ x.1) x.2) (e x.1, turnJet (w (e x.1)) x.2)
            (e y.1, q) + fderiv ℝ b (e x.1) (e y.1) * R (Ψ (e x.1)) (turnJet (w (e x.1)) x.2) := by
    have d1 : HasFDerivAt (fun x : (ℝ × ℝ) × ℂ × ℂ × ℂ => e x.1)
        (e.toContinuousLinearMap.comp (.fst ℝ (ℝ × ℝ) (ℂ × ℂ × ℂ))) x :=
      (e.toContinuousLinearMap.comp (.fst ℝ (ℝ × ℝ) (ℂ × ℂ × ℂ))).hasFDerivAt
    have db := ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.comp x d1
    have dw := ((hws.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.comp x d1
    have dre := reCLM.hasFDerivAt.comp x dw
    have dim := imCLM.hasFDerivAt.comp x dw
    have d2 : HasFDerivAt (fun x : (ℝ × ℝ) × ℂ × ℂ × ℂ => x.2) (.snd ℝ (ℝ × ℝ) (ℂ × ℂ × ℂ)) x :=
      hasFDerivAt_snd
    have d3 := d2.snd
    have dT := d2.fst.prodMk (((dre.smul d3.fst).add (dim.smul d3.snd)).prodMk
      ((dre.smul d3.snd).sub (dim.smul d3.fst)))
    have dR := ((hR'.contDiffAt ((h.isOpen.prod isOpen_univ).mem_nhds
      (x := (e x.1, turnJet (w (e x.1)) x.2)) ⟨hx, mem_univ _⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp (f := fun x : (ℝ × ℝ) × ℂ × ℂ × ℂ =>
          (e x.1, turnJet (w (e x.1)) x.2)) x (d1.prodMk dT)
    have dH := db.mul dR
    refine ⟨_, _, rfl, rfl, (DFunLike.congr_fun dH.fderiv y).trans ?_⟩
    simp only [turnJet, Function.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearEquiv.coe_coe, reCLM_apply, imCLM_apply,
      smul_eq_mul, Prod.mk_add_mk, add_zero]
    refine congrArg₂ (· + ·) (congrArg (b (e x.1) * ·) (congrArg _ ?_)) (mul_comm _ _)
    simp only [Prod.mk.injEq, true_and]
    constructor <;> module
  have hwb (ζ : ℂ) (hζ : ζ ∈ Ω) : ‖b ζ‖ * ‖w ζ‖ = 1 := by
    rw [hw, norm_inv, RCLike.norm_conj, mul_inv_cancel₀ (norm_ne_zero_iff.2 (h.ne_zero hζ))]
  refine ⟨by positivity, by positivity, hbe.mul (hR'.comp
    ((e.contDiff.comp contDiff_fst).contDiffOn.prodMk hT) fun x hx => ⟨hx.1, mem_univ _⟩),
    fun x hx P => ?_, fun x hx y => ?_⟩
  · obtain ⟨u, q, hu, hq, k1⟩ := key x hx (0, 0, P)
    have k2 : u = 0 := by simp [hu]
    have k3 : q = (0, (turnJet (w (e x.1)) (0, P)).2) := by
      rw [hq, k2]
      simp [turnJet]
    have k4 := hR.norm_fderiv_comp_le h (x := (e x.1, turnJet (w (e x.1)) x.2)) hx 0 q
    have k5 := hR.norm_fderiv_snd_le (Ψ (e x.1)) (turnJet (w (e x.1)) x.2)
      (turnJet (w (e x.1)) (0, P)).2 (h.mem_interior hx)
    rw [← k3] at k5
    have k6 := norm_turnJet_snd_le (w (e x.1)) (0, P)
    rw [show ((0, 0, P) : (ℝ × ℝ) × ℂ × ℂ × ℂ).1 = 0 from rfl, map_zero, map_zero, zero_mul,
      add_zero] at k1
    rw [norm_zero, mul_zero, zero_mul, zero_add] at k4
    rw [k1, norm_mul]
    calc ‖b (e x.1)‖ * _ ≤ ‖b (e x.1)‖ * (ε * (2 * ‖w (e x.1)‖ * ‖P‖)) := by
          gcongr
          exact k4.trans (k5.trans (mul_le_mul_of_nonneg_left k6 hε))
      _ = 2 * ε * (‖b (e x.1)‖ * ‖w (e x.1)‖) * ‖P‖ := by ring
      _ = 2 * ε * ‖P‖ := by rw [hwb _ hx, mul_one]
  · obtain ⟨u, q, hu, hq, k1⟩ := key x hx y
    obtain ⟨b1, b2, b3⟩ := hb _ hx
    have k2 : ‖u‖ ≤ K₁ ^ 3 * ‖e y.1‖ := by
      have l1 : HasFDerivAt w _ (e x.1) := (hasFDerivAt_inv' (𝕜 := ℝ) (hc _ hx)).comp (e x.1)
        (conjCLE.hasFDerivAt.comp (e x.1) ((h.contDiffOn.contDiffAt
          (h.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)
      rw [hu, l1.fderiv]
      have l2 := (fderiv ℝ b (e x.1)).le_of_opNorm_le b3 (e y.1)
      rw [norm_inv] at b2
      suffices ‖b (e x.1)‖⁻¹ * ‖fderiv ℝ b (e x.1) (e y.1)‖ * ‖b (e x.1)‖⁻¹ ≤ K₁ ^ 3 * ‖e y.1‖ by
        simpa using this
      calc _ ≤ K₁ * (K₁ * ‖e y.1‖) * K₁ := by gcongr
        _ = _ := by ring
    have k3 : ‖e y.1‖ ≤ 2 * ‖y.1‖ := by
      have l1 : e y.1 = y.1.1 + y.1.2 * I := equivRealProdCLM_symm_apply y.1
      rw [l1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, norm_real, two_mul]
      exact add_le_add (norm_fst_le _) (norm_snd_le _)
    have k4 : ‖w (e x.1)‖ ≤ K₁ := by
      rw [hw, norm_inv, RCLike.norm_conj, ← norm_inv]
      exact b2
    set Q := turnJet (w (e x.1)) x.2
    have k5 : ‖Q‖ ≤ (1 + 2 * K₁) * ‖x.2‖ := (norm_turnJet_le _ _).trans (by gcongr)
    have k6 : ‖q‖ ≤ (1 + 2 * K₁) * ‖y.2‖ + 2 * (K₁ ^ 3 * ‖e y.1‖) * ‖x.2‖ := by
      rw [hq]
      refine (norm_add_le _ _).trans (add_le_add ((norm_turnJet_le _ _).trans (by gcongr)) ?_)
      refine (max_le ((norm_zero (E := ℂ)).trans_le (by positivity)) le_rfl).trans
        ((norm_turnJet_snd_le u x.2).trans ?_)
      gcongr
      exact norm_snd_le _
    have k7 := hR.norm_fderiv_comp_le h (x := (e x.1, Q)) hx (e y.1) q
    have k8 := (fderiv ℝ (R (Ψ (e x.1))) Q).le_of_opNorm_le
      (hR.norm_fderiv_le _ Q (h.mem_interior hx)) q
    have k9 := (hR.norm_le (h.mem_interior hx) Q).trans (add_le_add (h0 _ hx) le_rfl)
    have k10 := (fderiv ℝ b (e x.1)).le_of_opNorm_le b3 (e y.1)
    rw [k1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have k11 : 1 + ‖Q‖ ≤ 2 * (1 + K₁) * (1 + ‖x.2‖) := by nlinarith [norm_nonneg x.2]
    have k12 : ‖q‖ ≤ 2 * (1 + K₁) * ‖y.2‖ + 2 * (K₁ ^ 3 * ‖e y.1‖) * (1 + ‖x.2‖) :=
      k6.trans (by gcongr <;> linarith)
    have k13 : 4 * K₁ ^ 2 * (1 + K₁) + 2 * K₁ ^ 4 + 2 * K₁ * (1 + K₁) ≤ 8 * (1 + K₁) ^ 4 := by
      nlinarith [pow_nonneg hK₁ 2, pow_nonneg hK₁ 3, pow_nonneg hK₁ 4]
    have k14 : 2 * K₁ * (1 + K₁) ≤ 16 * (1 + K₁) ^ 4 := by
      nlinarith [pow_nonneg hK₁ 2, pow_nonneg hK₁ 3, pow_nonneg hK₁ 4]
    calc _ ≤ K₁ * (2 * K * K₁ * ‖e y.1‖ * (1 + ‖Q‖) + K * ‖q‖) +
          K₁ * ‖e y.1‖ * (K * (1 + ‖Q‖)) := by
          gcongr
          · refine k7.trans (add_le_add ?_ k8)
            gcongr
          · linarith
      _ ≤ K₁ * (2 * K * K₁ * ‖e y.1‖ * (2 * (1 + K₁) * (1 + ‖x.2‖)) +
            K * (2 * (1 + K₁) * ‖y.2‖ + 2 * (K₁ ^ 3 * ‖e y.1‖) * (1 + ‖x.2‖))) +
          K₁ * ‖e y.1‖ * (K * (2 * (1 + K₁) * (1 + ‖x.2‖))) := by gcongr
      _ = K * (4 * K₁ ^ 2 * (1 + K₁) + 2 * K₁ ^ 4 + 2 * K₁ * (1 + K₁)) *
            (‖e y.1‖ * (1 + ‖x.2‖)) + K * (2 * K₁ * (1 + K₁)) * ‖y.2‖ := by ring
      _ ≤ K * (8 * (1 + K₁) ^ 4) * (2 * ‖y.1‖ * (1 + ‖x.2‖)) +
            K * (16 * (1 + K₁) ^ 4) * ‖y.2‖ := by gcongr
      _ = _ := by ring

/-- The term in a smaller disc is small. -/
theorem IsFullTerm.exists_isSmallTerm [T1Space v.Domain] (hR : IsFullTerm v Y K ε R) {K₁ ρ : ℝ}
    (hρ : 0 < ρ) (h : IsCoordinate v Y Ψ b (ball 0 ρ))
    (hb : ∀ ζ ∈ ball (0 : ℂ) ρ, ‖b ζ‖ ≤ K₁ ∧ ‖(b ζ)⁻¹‖ ≤ K₁ ∧ ‖fderiv ℝ b ζ‖ ≤ K₁) :
    ∃ K' : ℝ, IsSmallTerm (equivRealProdCLM.symm ⁻¹' ball 0 (ρ / 2)) K' (2 * ε)
      (coordinateTerm Ψ b R) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have h1 : ball (0 : ℂ) (ρ / 2) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
  have h2 : closedBall (0 : ℂ) (ρ / 2) ⊆ ball 0 ρ := closedBall_subset_ball (by linarith)
  have h3 : ContinuousOn (fun ζ => R (Ψ ζ) 0) (closedBall (0 : ℂ) (ρ / 2)) :=
    (hR.contDiffOn_comp h).continuousOn.comp (f := fun ζ => (ζ, (0 : ℂ × ℂ × ℂ)))
      (by fun_prop) fun ζ hζ => ⟨h2 hζ, mem_univ _⟩
  obtain ⟨K₂, hK₂⟩ := (isCompact_closedBall (0 : ℂ) (ρ / 2)).exists_bound_of_continuousOn h3
  exact ⟨_, (hR.mono ((le_abs_self K).trans (le_max_left |K| K₂))).isSmallTerm
    (h.mono isOpen_ball h1) (le_max_of_le_left (abs_nonneg K))
    (hR.slope_nonneg (h.mem_interior h0)) ((norm_nonneg _).trans (hb 0 h0).1)
    (fun ζ hζ => hb ζ (h1 hζ))
    fun ζ hζ => (hK₂ ζ (ball_subset_closedBall hζ)).trans (le_max_right _ _)⟩

/-- **Solutions in a coordinate disc** are bounded and Hölder continuous with their derivatives. -/
theorem exists_forall_norm_discJet_comp_le [T1Space v.Domain] (Y : v.Domain → ℂ) :
    ∃ ε₀ > 0, ∀ K K₁ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ψ : ℂ → v.Domain} {b : ℂ → ℂ},
      IsCoordinate v Y Ψ b (ball 0 ρ) →
      (∀ ζ ∈ ball (0 : ℂ) ρ, ‖b ζ‖ ≤ K₁ ∧ ‖(b ζ)⁻¹‖ ≤ K₁ ∧ ‖fderiv ℝ b ζ‖ ≤ K₁) →
      ∀ {R : v.Domain → ℂ × ℂ × ℂ → ℂ} {ε : ℝ}, IsFullTerm v Y K ε R → ε ≤ ε₀ →
        (∀ ζ ∈ ball (0 : ℂ) ρ, ‖R (Ψ ζ) 0‖ ≤ K) →
        ∀ {f : v.Domain → ℂ} {N : ℝ}, IsTermSolution v Y R f → 0 ≤ N →
          eLpNorm (discJet (f ∘ Ψ)) 2 (MeasureTheory.volume.restrict (ball 0 ρ)) ≤
            ENNReal.ofReal N →
          ∀ z ∈ ball (0 : ℂ) (ρ / 4), ‖discJet (f ∘ Ψ) z‖ ≤ C * (1 + N) ∧
            ∀ w ∈ ball (0 : ℂ) (ρ / 4), ‖discJet (f ∘ Ψ) z - discJet (f ∘ Ψ) w‖ ≤
              C * (1 + N) * ‖z - w‖ ^ (1 / 3 : ℝ) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_forall_norm_discJet_sub_le
  refine ⟨ε₀ / 2, by positivity, fun K K₁ ρ hρ => ?_⟩
  obtain ⟨C, hC, h⟩ := h (16 * K * (1 + K₁) ^ 4) ρ hρ
  refine ⟨C, hC, fun {Ψ b} hΨ hb {R ε} hR hε hR0 {f N} hf hN hfN => ?_⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hK : 0 ≤ K := (norm_nonneg _).trans (hR0 0 h0)
  have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hb 0 h0).1
  have hε' := hR.slope_nonneg (hΨ.mem_interior h0)
  refine h (hΨ.isOpen.preimage equivRealProdCLM.symm.continuous)
    (hR.isSmallTerm hΨ hK hε' hK₁ hb hR0) (by linarith) (fun ζ hζ => by
      rwa [mem_preimage, ContinuousLinearEquiv.symm_apply_apply])
    (fun z hz => ?_) hN (hΨ.contDiffOn_comp hf.contMDiffOn) hfN
    fun ζ hζ => hf.dbar_eq hΨ hζ ((hf.contMDiffOn.contMDiffAt
      (isOpen_punctured.mem_nhds (hΨ.mem_interior hζ))).mdifferentiableAt (by simp))
  rw [coordinateTerm, turnJet_zero, norm_mul]
  have h1 : K₁ ≤ 16 * (1 + K₁) ^ 4 := by
    nlinarith [pow_nonneg hK₁ 2, pow_nonneg hK₁ 3, pow_nonneg hK₁ 4]
  calc _ ≤ K₁ * K := mul_le_mul (hb _ hz).1 (hR0 _ hz) (norm_nonneg _) hK₁
    _ ≤ 16 * (1 + K₁) ^ 4 * K := by gcongr
    _ = _ := by ring

end EmbeddedContact
