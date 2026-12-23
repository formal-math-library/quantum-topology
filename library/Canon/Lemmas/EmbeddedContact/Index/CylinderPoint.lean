/-
Complex coordinates near the cylinder over a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Index.OrbitTube
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# Complex coordinates near the cylinder over a closed orbit

Coordinates `(θ, w)` near a closed orbit give coordinates `(ξ, w)` near the cylinder over the orbit:
the height is the logarithm of `|ξ|` and the angle the argument of `ξ`.

## Main definitions

* `EmbeddedContact.cylinderPoint Ψ (ξ, w)`: the point with these coordinates.

## Main results

* `EmbeddedContact.IsOrbitTube.exists_volume_cylinderDeriv`: they are positive on the cylinder.
* `EmbeddedContact.IsOrbitTube.exists_openPartialHomeomorph`: they are coordinates near the
  cylinder.
-/

open Filter Function Manifold3 Module Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace EmbeddedContact

/-- An alternating form on two complex lines. -/
theorem alternating_complex (f : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ) (a b c b' c' : ℂ) :
    f ![(a, 0), (a * Complex.I, 0), (b, c), (b', c')] =
      Complex.normSq a * (c.re * c'.im - c.im * c'.re) *
        f ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] := by
  let e : Basis (Fin 4) ℝ (ℂ × ℂ) :=
    (Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv
  have he : ⇑e = ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] := by
    rw [Basis.coe_reindex, Equiv.comp_symm_eq]
    funext i
    rcases i with i | i <;> fin_cases i <;> simp <;> rfl
  have h2 : e.det ![(a, 0), (a * Complex.I, 0), (b, c), (b', c')] =
      Complex.normSq a * (c.re * c'.im - c.im * c'.re) := by
    have e0 : finSumFinEquiv.symm (0 : Fin (2 + 2)) = Sum.inl 0 := rfl
    have e1 : finSumFinEquiv.symm (1 : Fin (2 + 2)) = Sum.inl 1 := rfl
    have e2 : finSumFinEquiv.symm (2 : Fin (2 + 2)) = Sum.inr 0 := rfl
    have e3 : finSumFinEquiv.symm (3 : Fin (2 + 2)) = Sum.inr 1 := rfl
    have h3 : e.toMatrix ![(a, 0), (a * Complex.I, 0), (b, c), (b', c')] =
        !![a.re, -a.im, b.re, b'.re; a.im, a.re, b.im, b'.im; 0, 0, c.re, c'.re;
          0, 0, c.im, c'.im] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Basis.toMatrix_apply, e, e0, e1, e2, e3]
    rw [Basis.det_apply, h3]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Complex.normSq_apply,
      show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl]
    ring
  rw [← he]
  refine (congrArg (fun g : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ =>
    g ![(a, 0), (a * Complex.I, 0), (b, c), (b', c')]) (f.eq_smul_basis_det e)).trans ?_
  show f e * e.det _ = _
  rw [h2, mul_comm]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {Ψ : ℝ × ℂ → M}

/-- The point with the logarithmic coordinate `z` along the cylinder over a closed orbit and the
coordinate `w` across it. -/
def logPoint (Ψ : ℝ × ℂ → M) (q : ℂ × ℂ) : ℝ × M :=
  (q.1.re, Ψ (q.1.im / (2 * π), q.2))

/-- The point with the coordinate `ξ` along the cylinder over a closed orbit and the coordinate `w`
across it. -/
def cylinderPoint (Ψ : ℝ × ℂ → M) (q : ℂ × ℂ) : ℝ × M :=
  logPoint Ψ (Complex.log q.1, q.2)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The logarithmic coordinate counts up to multiples of `2 π i`. -/
theorem logPoint_eq_of_exp_eq (hΨ : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) {z z' : ℂ}
    (h : Complex.exp z = Complex.exp z') (w : ℂ) : logPoint Ψ (z, w) = logPoint Ψ (z', w) := by
  obtain ⟨n, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : Periodic (fun θ => Ψ (θ, w)) 1 := fun θ => hΨ θ w
  refine Prod.ext (by simp [logPoint]) ?_
  have h2 : (z' + n * (2 * π * Complex.I)).im / (2 * π) = z'.im / (2 * π) + n * 1 := by
    have := Real.pi_ne_zero
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero]
    field_simp
  show Ψ ((z' + n * (2 * π * Complex.I)).im / (2 * π), w) = Ψ (z'.im / (2 * π), w)
  rw [h2]
  exact h1.int_mul n _

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem cylinderPoint_exp (hΨ : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) (z w : ℂ) :
    cylinderPoint Ψ (Complex.exp z, w) = logPoint Ψ (z, w) :=
  logPoint_eq_of_exp_eq hΨ (Complex.exp_log (Complex.exp_ne_zero z)) w

/-- The derivative in the logarithmic coordinates. -/
def logPointDeriv (Ψ : ℝ × ℂ → M) (q : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    ((Ends.modelDeriv Ψ (q.1.im / (2 * π), q.2)).comp
      (((2 * π)⁻¹ • Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
        (ContinuousLinearMap.snd ℝ ℂ ℂ)))

theorem hasMFDerivAt_logPoint (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) (q : ℂ × ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (logPoint Ψ) q (logPointDeriv Ψ q) := by
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) q :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => (q.1.im / (2 * π), q.2))
      (((2 * π)⁻¹ • Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
        (ContinuousLinearMap.snd ℝ ℂ ℂ)) q := by
    refine (((2 * π)⁻¹ • Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
        (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun q => ?_)
    simp [div_eq_inv_mul]
  exact h1.hasMFDerivAt.prodMk
    ((hΨ.mdifferentiable (by simp) _).hasMFDerivAt.comp q h2.hasMFDerivAt)

/-- The derivative in the coordinates along the cylinder. -/
def cylinderDeriv (Ψ : ℝ × ℂ → M) (q : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  (logPointDeriv Ψ (Complex.log q.1, q.2)).comp
    ((q.1⁻¹ • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Near a point the coordinates are the logarithmic ones after a branch of the logarithm. -/
theorem cylinderPoint_eventuallyEq (hΨ : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) {q : ℂ × ℂ}
    (hq : q.1 ≠ 0) : cylinderPoint Ψ =ᶠ[𝓝 q]
      logPoint Ψ ∘ fun p : ℂ × ℂ => (Complex.log (p.1 / q.1) + Complex.log q.1, p.2) := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne hq] with p hp
  refine logPoint_eq_of_exp_eq hΨ ?_ p.2
  rw [Complex.exp_add, Complex.exp_log (div_ne_zero hp hq), Complex.exp_log hq, Complex.exp_log hp,
    div_mul_cancel₀ _ hq]

theorem hasMFDerivAt_cylinderPoint (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ)
    (hΨ1 : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (cylinderPoint Ψ) q (cylinderDeriv Ψ q) := by
  have h1 : HasDerivAt (fun x => Complex.log (x / q.1) + Complex.log q.1) q.1⁻¹ q.1 := by
    have h2 : q.1 / q.1 ∈ Complex.slitPlane := by
      rw [div_self hq]
      exact Complex.one_mem_slitPlane
    simpa [div_self hq] using
      (((hasDerivAt_id q.1).div_const q.1).clog h2).add_const (Complex.log q.1)
  have h2 : HasFDerivAt (fun p : ℂ × ℂ => (Complex.log (p.1 / q.1) + Complex.log q.1, p.2))
      ((q.1⁻¹ • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)) q := by
    refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
    exact h1.complexToReal_fderiv.comp q hasFDerivAt_fst
  have h3 := hasMFDerivAt_logPoint hΨ (Complex.log (q.1 / q.1) + Complex.log q.1, q.2)
  refine ((h3.comp q h2.hasMFDerivAt).congr_of_eventuallyEq (cylinderPoint_eventuallyEq hΨ1 hq))
    |>.congr_mfderiv ?_
  rw [cylinderDeriv, div_self hq, Complex.log_one, zero_add]
  rfl

theorem contMDiffAt_cylinderPoint (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ)
    (hΨ1 : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (cylinderPoint Ψ) q := by
  have h1 : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (logPoint Ψ) := by
    have h2 : ContDiff ℝ ∞ fun q : ℂ × ℂ => (q.1.im / (2 * π), q.2) :=
      ((Complex.imCLM.contDiff.comp contDiff_fst).div_const _).prodMk contDiff_snd
    exact (Complex.reCLM.contDiff.comp contDiff_fst).contMDiff.prodMk (hΨ.comp h2.contMDiff)
  have h2 : ContDiffAt ℝ ∞
      (fun p : ℂ × ℂ => (Complex.log (p.1 / q.1) + Complex.log q.1, p.2)) q := by
    have h3 : q.1 / q.1 ∈ Complex.slitPlane := by
      rw [div_self hq]
      exact Complex.one_mem_slitPlane
    exact (((Complex.contDiffAt_log h3).restrict_scalars ℝ).comp q
      (contDiffAt_fst.div_const q.1)).add contDiffAt_const |>.prodMk contDiffAt_snd
  exact ((h1 _).comp q h2.contMDiffAt).congr_of_eventuallyEq (cylinderPoint_eventuallyEq hΨ1 hq)

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {γ : ℝ → M} {T : ℝ}

/-- The logarithmic coordinates are positive on the cylinder over the orbit. -/
theorem IsOrbitTube.volume_logPointDeriv_pos (h : IsOrbitTube α γ T Ψ) (z : ℂ) :
    0 < volume α (logPoint Ψ (z, 0)).2 ![logPointDeriv Ψ (z, 0) (1, 0),
      logPointDeriv Ψ (z, 0) (Complex.I, 0), logPointDeriv Ψ (z, 0) (0, 1),
      logPointDeriv Ψ (z, 0) (0, Complex.I)] := by
  let θ := z.im / (2 * π)
  let D := Ends.modelDeriv Ψ (θ, 0)
  have hL (h k : ℂ) : logPointDeriv Ψ (z, 0) (h, k) = (h.re, D ((2 * π)⁻¹ * h.im, k)) := rfl
  have e1 : logPointDeriv Ψ (z, 0) (1, 0) = (1, 0) := by
    rw [hL, Complex.one_im, mul_zero, Complex.one_re]
    exact Prod.ext rfl (_root_.map_zero D)
  have e2 : logPointDeriv Ψ (z, 0) (Complex.I, 0) = (0, (2 * π)⁻¹ • D (1, 0)) := by
    have h4 : (((2 * π)⁻¹ * Complex.I.im, 0) : ℝ × ℂ) = (2 * π)⁻¹ • (1, 0) := by simp
    rw [hL, h4, map_smul, Complex.I_re]
  have e3 (k : ℂ) : logPointDeriv Ψ (z, 0) (0, k) = (0, D (0, k)) := by
    rw [hL, Complex.zero_im, mul_zero, Complex.zero_re]
  have hpos := h.volume_pos θ
  rw [e1, e2, e3, e3, volume_line]
  rw [volume_line] at hpos
  let η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ :=
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) (Ψ (θ, 0))
  exact lt_of_lt_of_eq (mul_pos (inv_pos.2 Real.two_pi_pos) hpos) (η.vecCons_smul _ _ _).symm

/-- The volume of four vectors in the coordinates along the cylinder, the first two in a complex
line. -/
theorem IsOrbitTube.exists_volume_cylinderDeriv (h : IsOrbitTube α γ T Ψ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    ∃ r > 0, ∀ a b c b' c' : ℂ, volume α (cylinderPoint Ψ (ξ, 0)).2 ![cylinderDeriv Ψ (ξ, 0) (a, 0),
      cylinderDeriv Ψ (ξ, 0) (a * Complex.I, 0), cylinderDeriv Ψ (ξ, 0) (b, c),
      cylinderDeriv Ψ (ξ, 0) (b', c')] =
        r * (Complex.normSq a * (c.re * c'.im - c.im * c'.re)) := by
  let L := logPointDeriv Ψ (Complex.log ξ, 0)
  let x := (cylinderPoint Ψ (ξ, 0)).2
  let f : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ := (volumeForm α x).toAlternatingMap.compLinearMap L.toLinearMap
  have hf (p q r s : ℂ × ℂ) : f ![p, q, r, s] = volume α x ![L p, L q, L r, L s] := by
    refine (volumeForm_apply x _).trans (congrArg (volume α x) (funext fun i => ?_))
    fin_cases i <;> rfl
  have hL (b c : ℂ) : cylinderDeriv Ψ (ξ, 0) (b, c) = L (ξ⁻¹ * b, c) := rfl
  refine ⟨Complex.normSq ξ⁻¹ * volume α x ![L (1, 0), L (Complex.I, 0), L (0, 1), L (0, Complex.I)],
    mul_pos (Complex.normSq_pos.2 (inv_ne_zero hξ)) (h.volume_logPointDeriv_pos _),
    fun a b c b' c' => ?_⟩
  have h1 := alternating_complex f (ξ⁻¹ * a) (ξ⁻¹ * b) c (ξ⁻¹ * b') c'
  rw [hf, hf, Complex.normSq_mul] at h1
  rw [hL, hL, hL, hL, ← mul_assoc, h1]
  ring

/-- The coordinates along the cylinder are a local diffeomorphism near it. -/
theorem IsOrbitTube.isLocalDiffeomorphAt (h : IsOrbitTube α γ T Ψ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (cylinderPoint Ψ) (ξ, 0) := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [continuous_fst.continuousAt.eventually_ne hξ] with q hq
    exact contMDiffAt_cylinderPoint h.contMDiff h.map_add_one hq
  · obtain ⟨r, hr, h1⟩ := h.exists_volume_cylinderDeriv hξ
    rw [(hasMFDerivAt_cylinderPoint h.contMDiff h.map_add_one hξ).mfderiv]
    let L : ℂ × ℂ →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) := cylinderDeriv Ψ (ξ, 0)
    have h2 (w : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) (i : Fin 4) (hi : w i = 0) :
        volume α (cylinderPoint Ψ (ξ, 0)).2 w = 0 :=
      (volumeForm_apply _ w).symm.trans ((volumeForm α _).map_coord_zero i hi)
    have h3 : Injective L := (injective_iff_map_eq_zero L).2 fun p hp => by
      have hc : p.2 = 0 := by
        have h4 := h1 1 p.1 p.2 0 (Complex.I * p.2)
        rw [h2 _ 2 hp] at h4
        have h5 : Complex.normSq p.2 = 0 := by
          have h6 := (mul_eq_zero.1 h4.symm).resolve_left hr.ne'
          simpa [Complex.normSq_apply] using h6
        exact Complex.normSq_eq_zero.1 h5
      have hb : p.1 = 0 := by
        have h4 := h1 p.1 0 1 0 Complex.I
        rw [h2 _ 0 (hc ▸ hp : L (p.1, 0) = 0)] at h4
        have h6 := (mul_eq_zero.1 h4.symm).resolve_left hr.ne'
        exact Complex.normSq_eq_zero.1 (by simpa using h6)
      exact Prod.ext hb hc
    have h4 : Bijective L := ⟨h3, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Complex.finrank_real_complex])).1 h3⟩
    exact h4

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Positive factors of the coordinate along the cylinder translate it. -/
theorem cylinderPoint_smul {r : ℝ} (hr : 0 < r) {ξ : ℂ} (hξ : ξ ≠ 0) (w : ℂ) :
    cylinderPoint Ψ (r * ξ, w) =
      (Real.log r + (cylinderPoint Ψ (ξ, w)).1, (cylinderPoint Ψ (ξ, w)).2) := by
  simp only [cylinderPoint, logPoint, Complex.log_re, Complex.log_im, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.arg_real_mul _ hr,
    Real.log_mul hr.ne' (norm_ne_zero_iff.2 hξ)]

/-- **Coordinates near the cylinder** over a closed orbit. -/
theorem IsOrbitTube.exists_openPartialHomeomorph [T2Space M] (h : IsOrbitTube α γ T Ψ)
    (hγ : IsReebOrbit α γ T) :
    ∃ (ρ : ℝ) (e : OpenPartialHomeomorph (ℂ × ℂ) (ℝ × M)) (N : Set M), 0 < ρ ∧
      ⇑e = cylinderPoint Ψ ∧ e.source = {q | q.1 ≠ 0 ∧ ‖q.2‖ < ρ} ∧ IsOpen N ∧ range γ ⊆ N ∧
      univ ×ˢ N ⊆ e.target := by
  let F := cylinderPoint Ψ
  have hF1 (q : ℂ × ℂ) : (F q).1 = Real.log ‖q.1‖ := Complex.log_re _
  have hsphere {ξ : ℂ} (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) : ξ ≠ 0 :=
    ne_zero_of_mem_unit_sphere ⟨ξ, hξ⟩
  -- injective on the circle, so near it
  have hinj : InjOn F (Metric.sphere (0 : ℂ) 1 ×ˢ {0}) := by
    rintro ⟨ξ, w⟩ ⟨hξ, rfl⟩ ⟨ξ', w'⟩ ⟨hξ', rfl⟩ he
    have h1 : γ (T * ((Complex.log ξ).im / (2 * π))) = γ (T * ((Complex.log ξ').im / (2 * π))) := by
      rw [← h.map_zero, ← h.map_zero]
      exact congrArg Prod.snd he
    have h2 : (Complex.log ξ).im / (2 * π) - (Complex.log ξ').im / (2 * π) =
        (Complex.arg ξ - Complex.arg ξ') / (2 * π) := by
      rw [Complex.log_im, Complex.log_im, sub_div]
    have h3 : |Complex.arg ξ - Complex.arg ξ'| < 2 * π := abs_lt.2
      ⟨by linarith [Complex.neg_pi_lt_arg ξ, Complex.arg_le_pi ξ'],
        by linarith [Complex.neg_pi_lt_arg ξ', Complex.arg_le_pi ξ]⟩
    have h4 := eq_of_isReebOrbit hγ h1 (by
      rw [← mul_sub, h2, abs_mul, abs_of_pos hγ.1, abs_div, abs_of_pos Real.two_pi_pos]
      exact mul_lt_of_lt_one_right hγ.1 ((div_lt_one Real.two_pi_pos).2 h3))
    have h5 : Complex.arg ξ = Complex.arg ξ' := by
      rw [← Complex.log_im, ← Complex.log_im]
      exact (div_left_inj' Real.two_pi_pos.ne').1 (mul_left_cancel₀ hγ.1.ne' h4)
    exact congrArg (·, 0) (Complex.ext_norm_arg
      ((mem_sphere_zero_iff_norm.1 hξ).trans (mem_sphere_zero_iff_norm.1 hξ').symm) h5)
  obtain ⟨t, ht, hinj⟩ := hinj.exists_mem_nhdsSet ((isCompact_sphere _ _).prod isCompact_singleton)
    (fun q hq => (contMDiffAt_cylinderPoint h.contMDiff h.map_add_one (hsphere hq.1)).continuousAt)
    (by
      rintro ⟨ξ, w⟩ ⟨hξ, rfl⟩
      exact (h.isLocalDiffeomorphAt (hsphere hξ)).exists_injOn)
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ ξ ∈ Metric.sphere (0 : ℂ) 1, (ξ, w) ∈ t ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F (ξ, w) :=
    (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually fun ξ hξ => by
      have h2 : Tendsto (Prod.swap : ℂ × ℂ → ℂ × ℂ) (𝓝 (0, ξ)) (𝓝 (ξ, 0)) :=
        continuous_swap.tendsto (0, ξ)
      obtain ⟨Φ, hx, hΦ⟩ := h.isLocalDiffeomorphAt (hsphere hξ)
      filter_upwards [h2 (mem_nhdsSet_iff_forall.1 ht (ξ, 0) ⟨hξ, rfl⟩),
        h2 (Φ.open_source.mem_nhds hx)] with q hq hq'
      exact ⟨hq, Φ, hq', hΦ⟩
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  let S : Set (ℂ × ℂ) := {q | q.1 ≠ 0 ∧ ‖q.2‖ < ρ}
  have hS : IsOpen S := (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hunit {ξ : ℂ} (hξ : ξ ≠ 0) : (‖ξ‖⁻¹ : ℝ) * ξ ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]
  have hscale {ξ : ℂ} (hξ : ξ ≠ 0) (w : ℂ) := cylinderPoint_smul (Ψ := Ψ)
    (inv_pos.2 (norm_pos_iff.2 hξ)) hξ w
  have hinjS : InjOn F S := by
    rintro ⟨ξ, w⟩ ⟨hξ, hw⟩ ⟨ξ', w'⟩ ⟨hξ', hw'⟩ he
    have h3 : ‖ξ‖ = ‖ξ'‖ := Real.log_injOn_pos (norm_pos_iff.2 hξ) (norm_pos_iff.2 hξ')
      ((hF1 _).symm.trans ((congrArg Prod.fst he).trans (hF1 _)))
    have h4 : F ((‖ξ‖⁻¹ : ℝ) * ξ, w) = F ((‖ξ'‖⁻¹ : ℝ) * ξ', w') := by
      refine (hscale hξ w).trans (Eq.trans ?_ (hscale hξ' w').symm)
      rw [h3]
      exact congrArg (fun q : ℝ × M => (Real.log ‖ξ'‖⁻¹ + q.1, q.2)) he
    have h5 := hinj (h2 w (mem_ball_zero_iff.2 hw) _ (hunit hξ)).1
      (h2 w' (mem_ball_zero_iff.2 hw') _ (hunit hξ')).1 h4
    obtain ⟨h6, h7⟩ := Prod.ext_iff.1 h5
    have h8 : ((‖ξ'‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 hξ'))
    exact Prod.ext (mul_left_cancel₀ h8 (by rwa [← h3] at h6 ⊢)) h7
  have hmap (q : ℂ × ℂ) (hq : q ∈ S) : map F (𝓝 q) = 𝓝 (F q) := by
    have hr := inv_pos.2 (norm_pos_iff.2 hq.1)
    let s : ℂ × ℂ ≃ₜ ℂ × ℂ := (Homeomorph.mulLeft₀ ((‖q.1‖⁻¹ : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.2 hr.ne')).prodCongr (Homeomorph.refl ℂ)
    let τ : ℝ × M ≃ₜ ℝ × M := (Homeomorph.addLeft (Real.log ‖q.1‖⁻¹)).prodCongr (Homeomorph.refl M)
    have h3 : F ∘ s =ᶠ[𝓝 q] τ ∘ F := by
      filter_upwards [continuous_fst.continuousAt.eventually_ne hq.1] with p hp
      exact cylinderPoint_smul hr hp p.2
    have h4 : map F (𝓝 (s q)) = 𝓝 (F (s q)) :=
      (h2 q.2 (mem_ball_zero_iff.2 hq.2) _ (hunit hq.1)).2.map_nhds_eq'
    have h5 : map τ (map F (𝓝 q)) = map τ (𝓝 (F q)) := by
      rw [map_map, ← map_congr h3, ← map_map, s.map_nhds_eq, h4, τ.map_nhds_eq]
      exact congrArg 𝓝 h3.self_of_nhds
    exact map_injective τ.injective h5
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinjS.toPartialEquiv F S)
    (fun q hq => (contMDiffAt_cylinderPoint h.contMDiff h.map_add_one
      hq.1).continuousAt.continuousWithinAt) (IsOpenMap.of_nhds_le fun q => by
        have h3 : map (S.domRestrict F) (𝓝 q) = map F (map Subtype.val (𝓝 q)) := map_map.symm
        exact (h3.trans ((congrArg (map F) (hS.isOpenEmbedding_subtypeVal.map_nhds_eq q)).trans
          (hmap q q.2))).ge) hS
  refine ⟨ρ, e, (fun x => ((0 : ℝ), x)) ⁻¹' e.target, hρ, rfl, rfl,
    e.open_target.preimage (by fun_prop), ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨(Complex.exp ((2 * π * (t / T) : ℝ) * Complex.I), 0), ⟨Complex.exp_ne_zero _, by simpa⟩,
      (cylinderPoint_exp h.map_add_one _ 0).trans (Prod.ext ?_ ?_)⟩
    · exact (Complex.re_ofReal_mul _ _).trans (by simp)
    · show Ψ (((2 * π * (t / T) : ℝ) * Complex.I : ℂ).im / (2 * π), 0) = γ t
      have := hγ.1.ne'
      have := Real.pi_ne_zero
      rw [h.map_zero, Complex.im_ofReal_mul, Complex.I_im]
      congr 1
      field_simp
  · rintro ⟨s, x⟩ ⟨-, ⟨ξ, w⟩, ⟨hξ, hw⟩, he⟩
    have hs : (Real.exp s : ℂ) * ξ ≠ 0 := mul_ne_zero (by simp) hξ
    refine ⟨(Real.exp s * ξ, w), ⟨hs, hw⟩, (cylinderPoint_smul (Real.exp_pos s) hξ w).trans ?_⟩
    rw [show cylinderPoint Ψ (ξ, w) = (0, x) from he, Real.log_exp, add_zero]

end EmbeddedContact
