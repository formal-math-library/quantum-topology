/-
Isothermal coordinates depending smoothly on a parameter.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.SmallPeriodic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Isothermal coordinates with a parameter

Let `μ` be a smooth complex function on an open subset of `ℝ × ℂ` of modulus less than one at a
point `p₀`.  Near `p₀` there is a smooth `f` with `∂f/∂z̄ = μ ∂f/∂z` and `∂f/∂z ≠ 0` for which
`(t, z) ↦ (t, f (t, z))` is a diffeomorphism onto an open set: for every parameter `t` the map
`f (t, ·)` is an isothermal coordinate for the Beltrami coefficient `μ (t, ·)`, and it depends
smoothly on all the variables.

## Main results

* `FloerAnalysis.Beltrami.fderiv_zero_apply`: the derivative along `ℂ` by `dzAt` and `dbarAt`.
* `FloerAnalysis.Beltrami.exists_isothermal`: isothermal coordinates with a parameter.
-/

open scoped Real Topology ComplexConjugate
open Filter

noncomputable section

namespace FloerAnalysis.Beltrami

/-- The derivative `∂f/∂z` of a function of a parameter and a complex variable. -/
def dzAt (f : ℝ × ℂ → ℂ) (p : ℝ × ℂ) : ℂ :=
  (fderiv ℝ f p (0, 1) - Complex.I * fderiv ℝ f p (0, Complex.I)) / 2

/-- The derivative `∂f/∂z̄` of a function of a parameter and a complex variable. -/
def dbarAt (f : ℝ × ℂ → ℂ) (p : ℝ × ℂ) : ℂ :=
  (fderiv ℝ f p (0, 1) + Complex.I * fderiv ℝ f p (0, Complex.I)) / 2

/-- A real-linear map on a plane by its values on the two basis vectors in complex form. -/
theorem map_plane_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] ℂ) (a b : E)
    (ζ : ℂ) :
    L (ζ.re • a + ζ.im • b) =
      (L a - Complex.I * L b) / 2 * ζ + (L a + Complex.I * L b) / 2 * conj ζ := by
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  apply Complex.ext <;>
    simp <;> ring

/-- The derivative along `ℂ` is given by the two Wirtinger derivatives. -/
theorem fderiv_zero_apply (f : ℝ × ℂ → ℂ) (p : ℝ × ℂ) (ζ : ℂ) :
    fderiv ℝ f p (0, ζ) = dzAt f p * ζ + dbarAt f p * conj ζ := by
  have h : ((0 : ℝ), ζ) = ζ.re • ((0 : ℝ), (1 : ℂ)) + ζ.im • ((0 : ℝ), Complex.I) :=
    Prod.ext (by simp) (Complex.ext (by simp) (by simp))
  rw [h]
  exact map_plane_eq (fderiv ℝ f p : (ℝ × ℂ) →ₗ[ℝ] ℂ) (0, 1) (0, Complex.I) ζ

/-- A map `ζ ↦ A ζ + B conj ζ` with `|B| < |A|` has trivial kernel. -/
theorem eq_zero_of_add_conj_eq_zero {A B ζ : ℂ} (hAB : ‖B‖ < ‖A‖) (h : A * ζ + B * conj ζ = 0) :
    ζ = 0 := by
  by_contra hne
  have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_conj] at h1
  exact absurd (mul_right_cancel₀ (norm_ne_zero_iff.2 hne) h1) hAB.ne'

/-- The change of coordinates `(t, z) ↦ (t, z + a conj z)`, with values in `ℝ³`. -/
def straighten (a : ℂ) : (ℝ × ℂ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℂ,
    Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ +
      a • ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))),
    Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ +
      a • ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))]

/-- The complex coordinate `x 1 + i x 2` on `ℝ³`. -/
def planeCoord : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj 2)

/-- The inverse of the change of coordinates. -/
def unstraighten (a : ℂ) : (Fin 3 → ℝ) →L[ℝ] ℝ × ℂ :=
  (ContinuousLinearMap.proj 0).prod
    ((1 - (‖a‖ : ℂ) ^ 2)⁻¹ • (planeCoord - a • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp planeCoord))

/-- The complex coordinate of the straightened point. -/
theorem planeCoord_straighten (a : ℂ) (p : ℝ × ℂ) :
    planeCoord (straighten a p) = p.2 + a * conj p.2 := by
  apply Complex.ext <;> simp [planeCoord, straighten]

/-- The inverse undoes the change of coordinates. -/
theorem unstraighten_straighten {a : ℂ} (ha : ‖a‖ < 1) (p : ℝ × ℂ) :
    unstraighten a (straighten a p) = p := by
  have hne : (1 - (‖a‖ : ℂ) ^ 2) ≠ 0 := by
    intro h
    have h2 : (1 : ℝ) - ‖a‖ ^ 2 = 0 := by exact_mod_cast h
    nlinarith [norm_nonneg a]
  refine Prod.ext (by simp [unstraighten, straighten]) ?_
  show (1 - (‖a‖ : ℂ) ^ 2)⁻¹ *
    (planeCoord (straighten a p) - a * conj (planeCoord (straighten a p))) = p.2
  rw [planeCoord_straighten, inv_mul_eq_iff_eq_mul₀ hne, map_add, map_mul, Complex.conj_conj,
    ← Complex.mul_conj' a]
  ring

/-- A smooth function of modulus less than one at a point extends to a smooth function of modulus
less than one everywhere that agrees with it near the point. -/
theorem exists_global_extension {μ : ℝ × ℂ → ℂ} {O : Set (ℝ × ℂ)} (hO : IsOpen O)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) μ O) {p₀ : ℝ × ℂ} (hp₀ : p₀ ∈ O) (h1 : ‖μ p₀‖ < 1) :
    ∃ μ' : ℝ × ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) μ' ∧ (∀ p, ‖μ' p‖ < 1) ∧ μ' =ᶠ[𝓝 p₀] μ := by
  have hO' : O ∩ {p | ‖μ p‖ < 1} ∈ 𝓝 p₀ := inter_mem (hO.mem_nhds hp₀)
    ((hμ.continuousOn.continuousAt (hO.mem_nhds hp₀)).norm.preimage_mem_nhds (Iio_mem_nhds h1))
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hO'
  let b : ContDiffBump p₀ := ⟨ε / 2, ε, by positivity, by linarith⟩
  refine ⟨fun p => b p • μ p, ?_, fun p => ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p ∈ Metric.closedBall p₀ ε
    · exact b.contDiffAt.smul (hμ.contDiffAt (hO.mem_nhds (hball hp).1))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hp] with q hq
      rw [b.zero_of_le_dist (le_of_lt (not_le.1 fun h => hq (Metric.mem_closedBall.2 h))),
        zero_smul]
  · rcases lt_or_ge (dist p p₀) ε with hp | hp
    · rw [norm_smul, Real.norm_of_nonneg b.nonneg]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) b.le_one)
        (hball (Metric.mem_closedBall.2 hp.le)).2
    · simp only
      rw [b.zero_of_le_dist hp, zero_smul, norm_zero]
      exact one_pos
  · filter_upwards [Metric.closedBall_mem_nhds p₀ (show 0 < ε / 2 by positivity)] with p hp
    rw [b.one_of_mem_closedBall hp, one_smul]

/-- **A local solution of the Beltrami equation with a parameter.** -/
theorem exists_local_solution {μ : ℝ × ℂ → ℂ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ)
    (h1 : ∀ p, ‖μ p‖ < 1) (p₀ : ℝ × ℂ) :
    ∃ f : ℝ × ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∀ᶠ p in 𝓝 p₀, dbarAt f p = μ p * dzAt f p ∧ dzAt f p ≠ 0 := by
  set a := μ p₀ with ha
  have ha1 : ‖a‖ < 1 := h1 p₀
  have hden : ∀ q, 1 - μ q * conj a ≠ 0 := by
    intro q h
    have h2 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_mul, Complex.norm_conj] at h2
    nlinarith [h1 q, norm_nonneg (μ q), norm_nonneg a]
  set q : (Fin 3 → ℝ) → ℝ × ℂ := fun x => p₀ + unstraighten a x with hq
  set ν : (Fin 3 → ℝ) → ℂ := fun x => (μ (q x) - a) / (1 - μ (q x) * conj a) with hνdef
  have hqs : ContDiff ℝ (⊤ : ℕ∞) q := contDiff_const.add (unstraighten a).contDiff
  have hν : ContDiff ℝ (⊤ : ℕ∞) ν := by
    simp only [hνdef, div_eq_mul_inv]
    exact ((hμ.comp hqs).sub contDiff_const).mul
      ((contDiff_const.sub ((hμ.comp hqs).mul contDiff_const)).inv fun x => hden _)
  have hν0 : ν 0 = 0 := by simp [hνdef, hq, ha]
  obtain ⟨r, u, hr, hup, hus, hsmall, hgerm⟩ := exists_small_periodic hν hν0
  obtain ⟨g, hg, hgeq⟩ :=
    exists_periodic_solution (i := (1 : Fin 3)) (j := 2) (by decide) hup hus hsmall
  set Φ : ℝ × ℂ → (Fin 3 → ℝ) := fun p => straighten a (r⁻¹ • (p - p₀)) with hΦ
  refine ⟨g ∘ Φ, hg.comp ((straighten a).contDiff.comp
    ((contDiff_id.sub contDiff_const).const_smul _)), ?_⟩
  have hΦd : ∀ p, HasFDerivAt Φ (r⁻¹ • straighten a) p := fun p => by
    have h := ((r⁻¹ • straighten a).hasFDerivAt (x := p - p₀)).comp p
      ((hasFDerivAt_id p).sub_const p₀)
    refine (h.congr_fderiv (ContinuousLinearMap.comp_id _)).congr_of_eventuallyEq
      (Eventually.of_forall fun p' => ?_)
    simp [hΦ]
  have hlim : Tendsto Φ (𝓝 p₀) (𝓝 0) := by
    have hc : Continuous Φ := by rw [hΦ]; fun_prop
    simpa [hΦ] using hc.tendsto p₀
  filter_upwards [hlim.eventually hgerm] with p hp
  have hqp : q (r • Φ p) = p := by
    rw [hq, hΦ]
    simp only
    rw [← map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, unstraighten_straighten ha1]
    abel
  set A := dz 1 2 g (Φ p) with hA
  have hA0 : A ≠ 0 := (hgeq (Φ p)).2
  have hB : dbar 1 2 g (Φ p) = ν (r • Φ p) * A := by rw [(hgeq (Φ p)).1, hp]
  have hD : ∀ ζ : ℂ, fderiv ℝ (g ∘ Φ) p (0, ζ) =
      (r⁻¹ : ℝ) • (A * (ζ + a * conj ζ) + ν (r • Φ p) * A * conj (ζ + a * conj ζ)) := by
    intro ζ
    rw [fderiv_comp p (hg.differentiable (by simp) _) (hΦd p).differentiableAt, (hΦd p).fderiv,
      ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, map_smul]
    congr 1
    have hs : straighten a (0, ζ) = (ζ + a * conj ζ).re • Pi.single (1 : Fin 3) (1 : ℝ) +
        (ζ + a * conj ζ).im • Pi.single (2 : Fin 3) (1 : ℝ) := by
      funext k
      fin_cases k <;> simp [straighten]
    rw [hs, ← hB]
    exact map_plane_eq (fderiv ℝ g (Φ p) : (Fin 3 → ℝ) →ₗ[ℝ] ℂ) _ _ _
  have hνval : ν (r • Φ p) = (μ p - a) / (1 - μ p * conj a) := by
    simp only [hνdef]
    rw [hqp]
  set c := ν (r • Φ p) with hc
  clear_value c A
  have hdz : dzAt (g ∘ Φ) p = (r⁻¹ : ℝ) * (A * (1 + c * conj a)) := by
    rw [dzAt, hD, hD]
    simp only [Complex.real_smul, map_add, map_mul, map_one, Complex.conj_I,
      map_neg, neg_neg]
    linear_combination (-((r⁻¹ : ℝ) : ℂ) / 2 * A * (1 - a - c + c * conj a)) * Complex.I_mul_I
  have hdbar : dbarAt (g ∘ Φ) p = (r⁻¹ : ℝ) * (A * (a + c)) := by
    rw [dbarAt, hD, hD]
    simp only [Complex.real_smul, map_add, map_mul, map_one, Complex.conj_I,
      map_neg, neg_neg]
    linear_combination (((r⁻¹ : ℝ) : ℂ) / 2 * A * (1 - a - c + c * conj a)) * Complex.I_mul_I
  have hne := hden p
  refine ⟨?_, ?_⟩
  · rw [hdz, hdbar, hνval]
    field_simp
    ring
  · rw [hdz]
    refine mul_ne_zero (by simp [hr.ne']) (mul_ne_zero hA0 ?_)
    have h3 : 1 + c * conj a = (1 - a * conj a) / (1 - μ p * conj a) := by
      rw [hνval]
      field_simp
      ring
    rw [h3]
    refine div_ne_zero (fun h => ?_) hne
    have h4 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_mul, Complex.norm_conj] at h4
    nlinarith [norm_nonneg a]

/-- **Isothermal coordinates with a parameter.** -/
theorem exists_isothermal {μ : ℝ × ℂ → ℂ} {O : Set (ℝ × ℂ)} (hO : IsOpen O)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) μ O) {p₀ : ℝ × ℂ} (hp₀ : p₀ ∈ O) (h1 : ‖μ p₀‖ < 1) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℂ) (ℝ × ℂ), p₀ ∈ e.source ∧ e.source ⊆ O ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e e.source ∧ ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target ∧
      ∀ p ∈ e.source, (e p).1 = p.1 ∧ ‖μ p‖ < 1 ∧ dzAt (fun q => (e q).2) p ≠ 0 ∧
        dbarAt (fun q => (e q).2) p = μ p * dzAt (fun q => (e q).2) p := by
  obtain ⟨μ', hμ', hb, heq⟩ := exists_global_extension hO hμ hp₀ h1
  obtain ⟨f, hf, hev⟩ := exists_local_solution hμ' hb p₀
  obtain ⟨W, hWsub, hWo, hp₀W⟩ :=
    mem_nhds_iff.1 (inter_mem (hO.mem_nhds hp₀) (inter_mem heq hev))
  set F : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, f p) with hF
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_fst.prodMk hf
  have hFd : ∀ p ∈ W, ∃ F' : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ,
      HasFDerivAt F (F' : (ℝ × ℂ) →L[ℝ] ℝ × ℂ) p := by
    intro p hp
    obtain ⟨-, -, hd1, hd2⟩ := hWsub hp
    have hd := hasFDerivAt_fst.prodMk ((hf.differentiable (by simp)) p).hasFDerivAt
    set L := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (fderiv ℝ f p)
    have hinj : Function.Injective L := by
      refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
      obtain ⟨s, ζ⟩ := v
      have hs : s = 0 := congrArg Prod.fst hv
      subst hs
      have hz : fderiv ℝ f p (0, ζ) = 0 := congrArg Prod.snd hv
      rw [fderiv_zero_apply] at hz
      have hlt : ‖dbarAt f p‖ < ‖dzAt f p‖ := by
        rw [hd1, norm_mul]
        exact mul_lt_of_lt_one_left (norm_pos_iff.2 hd2) (hb p)
      rw [eq_zero_of_add_conj_eq_zero hlt hz, Prod.mk_zero_zero]
    exact ⟨(LinearEquiv.ofInjectiveEndo (L : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) hinj).toContinuousLinearEquiv,
      hd⟩
  obtain ⟨F', hF'⟩ := hFd p₀ hp₀W
  let e₀ := hFs.contDiffAt.toOpenPartialHomeomorph F hF' (by simp)
  have he₀ : (e₀ : ℝ × ℂ → ℝ × ℂ) = F :=
    hFs.contDiffAt.toOpenPartialHomeomorph_coe hF' (by simp)
  refine ⟨e₀.restrOpen W hWo, ⟨hFs.contDiffAt.mem_toOpenPartialHomeomorph_source hF' (by simp),
    hp₀W⟩, fun p hp => (hWsub hp.2).1, ?_, fun y hy => ?_, fun p hp => ?_⟩
  · show ContDiffOn ℝ (⊤ : ℕ∞) e₀ _
    rw [he₀]
    exact hFs.contDiffOn
  · obtain ⟨G, hG⟩ := hFd _ ((e₀.restrOpen W hWo).map_target hy).2
    refine ((e₀.restrOpen W hWo).contDiffAt_symm hy (f₀' := G) ?_ ?_).contDiffWithinAt
    · show HasFDerivAt e₀ _ _
      rw [he₀]
      exact hG
    · show ContDiffAt ℝ _ e₀ _
      rw [he₀]
      exact hFs.contDiffAt
  · have h2 : (fun q => ((e₀.restrOpen W hWo) q).2) = f := by
      show (fun q => (e₀ q).2) = f
      rw [he₀]
    obtain ⟨-, hμeq, hd1, hd2⟩ := hWsub hp.2
    have hμp : μ' p = μ p := hμeq
    refine ⟨?_, hμp ▸ hb p, by rw [h2]; exact hd2, by rw [h2, hd1, hμp]⟩
    show (e₀ p).1 = p.1
    rw [he₀]

end FloerAnalysis.Beltrami
