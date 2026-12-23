/-
Tubes of a link of three-space along given framing fields.
-/
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Knot.TubeShrink

/-!
# Tubes along framing fields

A link of three-space with a nowhere tangent periodic field along each component has a tube
whose direction `1` is that field, and all its thinnings give the components the linking numbers
with small push-offs along the fields.  A smooth map of `ℝ × ℂ` about a component whose
direction `1` is a positive multiple of the field modulo the tangent lies, on small positive
real disc coordinates, on the side of the direction `1` of that tube.

## Main results

* `Knot.Tube.exists_along_fields`.
* `Knot.Tube.exists_pos_forall_re_pos`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot

namespace Tube

variable {n : ℕ}

/-- **A tube along given fields.** -/
theorem exists_along_fields (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {u : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hup : ∀ i, Function.Periodic (u i) (2 * Real.pi))
    (hut : ∀ i t (c : ℝ), u i t ≠ c • deriv (L i) t) {k : Fin n → ℤ}
    (hlk : ∀ i, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      k i = curveLinkingNumber (L i) fun t => L i t + ε • u i t) :
    ∃ T : Tube L,
      (∀ (r : ℝ) (hr : r ≠ 0), 0 < r → ∀ i,
        ((T.scale r hr).toSphere.corePair i).sphereLinkingNumber 0 1 = k i) ∧
      ∀ i t, ∃ κ : ℝ, 0 < κ ∧ fderiv ℝ (T i) (t, 0) (0, 1) = κ • u i t := by
  classical
  choose ε₁ hε₁ hlk using hlk
  have hγ : ∀ i, ContDiff ℝ ∞ (L i) := fun i => L.contDiff i
  have hγ' : ∀ i, ContDiff ℝ ∞ (deriv (L i)) := fun i => (contDiff_infty_iff_deriv.1 (hγ i)).2
  let v : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t =>
    NormalFrame.crossRight (u i t) (deriv (L i) t)
  have hv : ∀ i, ContDiff ℝ ∞ (v i) := fun i => by
    have h1 : ∀ j, ContDiff ℝ ∞ fun t => deriv (L i) t j := fun j =>
      (contDiff_euclidean.1 (hγ' i)) j
    have h2 : ∀ j, ContDiff ℝ ∞ fun t => u i t j := fun j => (contDiff_euclidean.1 (hu i)) j
    refine contDiff_euclidean.2 fun j => ?_
    have e : (fun t => v i t j) = fun t => crossProduct (fun a => deriv (L i) t a)
        (fun a => u i t a) j :=
      funext fun t => congrFun (NormalFrame.equiv_crossRight (u i t) (deriv (L i) t)) j
    rw [e]
    fin_cases j <;> simp [cross_apply] <;> fun_prop
  have hvp : ∀ i, Function.Periodic (v i) (2 * Real.pi) := fun i t => by
    have h2 := deriv_comp_add_const (L i) (2 * Real.pi) t
    rw [show (fun x => L i (x + 2 * Real.pi)) = L i from funext (L.periodic i)] at h2
    simp only [v, hup i t, ← h2]
  let Φ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i p =>
    L i p.1 + p.2.re • u i p.1 + p.2.im • v i p.1
  have hΦ : ∀ i, ContDiff ℝ ∞ (Φ i) := fun i => (((hγ i).comp contDiff_fst).add
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul ((hu i).comp contDiff_fst))).add
    ((Complex.imCLM.contDiff.comp contDiff_snd).smul ((hv i).comp contDiff_fst))
  have hD : ∀ i (t a : ℝ) (w : ℂ),
      fderiv ℝ (Φ i) (t, 0) (a, w) = a • deriv (L i) t + w.re • u i t + w.im • v i t := by
    intro i t a w
    have hf : HasFDerivAt (Prod.fst : ℝ × ℂ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℂ) (t, 0) :=
      hasFDerivAt_fst
    have h1 := (((hγ i).differentiable (by simp)) t).hasDerivAt.hasFDerivAt.comp
      ((t, 0) : ℝ × ℂ) hf
    have h2 := ((Complex.reCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hasFDerivAt_snd).smul
      ((((hu i).differentiable (by simp)) t).hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hf))
    have h3 := ((Complex.imCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hasFDerivAt_snd).smul
      ((((hv i).differentiable (by simp)) t).hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hf))
    rw [show fderiv ℝ (Φ i) (t, 0) = _ from ((h1.add h2).add h3).fderiv]
    simp
  have hne : ∀ i t, deriv (L i) t ≠ 0 := fun i t => L.deriv_ne_zero i t
  have hinv : ∀ i t, ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (Φ i) (t, 0) := by
    intro i t
    have hinj : Function.Injective (fderiv ℝ (Φ i) (t, 0)) := by
      refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
      rw [← Prod.mk.eta (p := p), hD] at hp
      obtain ⟨h1, h2, h3⟩ :=
        NormalFrame.eq_zero_of_combination_eq_zero (hne i t) (hut i t) hp
      exact Prod.ext h1 (Complex.ext h2 h3)
    refine ⟨(LinearMap.linearEquivOfInjective
      (fderiv ℝ (Φ i) (t, 0) : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hinj ?_)
        |>.toContinuousLinearEquiv, ContinuousLinearMap.ext fun p => rfl⟩
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > (0 : ℝ), ∀ i, δ ≤ ε₁ i :=
    ((Filter.eventually_all.2 fun i =>
      Filter.mem_of_superset (Ioo_mem_nhdsGT (hε₁ i)) fun x hx => hx.2.le).and
        self_mem_nhdsWithin).exists.imp fun δ h => ⟨h.2, h.1⟩
  obtain ⟨R, hR, hRδ, T, hT⟩ := Tube.exists_eq_comp_univBall L Φ hΦ
    (fun i t z => by simp only [Φ, L.periodic i t, hup i t, hvp i t]) (fun i t => by simp [Φ])
    hinv hδ
  refine ⟨T, fun r hr hr0 i => ?_, fun i t => ⟨R, hR, ?_⟩⟩
  · set ρ : ℝ := R * (√(1 + r ^ 2))⁻¹ * r with hρ
    have hρ0 : 0 < ρ := by positivity
    have hρ1 : ρ < ε₁ i := by
      have h1 : r < √(1 + r ^ 2) := (Real.lt_sqrt hr0.le).2 (by linarith)
      calc ρ = R * ((√(1 + r ^ 2))⁻¹ * r) := by rw [hρ]; ring
        _ < R * 1 := by
          refine mul_lt_mul_of_pos_left ?_ hR
          rw [inv_mul_lt_iff₀ (by positivity), mul_one]
          exact h1
        _ ≤ ε₁ i := by rw [mul_one]; exact hRδ.trans (hδε i)
    have hb : OpenPartialHomeomorph.univBall (0 : ℂ) R ((r : ℂ) * 1) = (ρ : ℂ) := by
      rw [Kirby.univBall_zero_apply hR, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      push_cast [hρ]
      ring
    rw [show (T.scale r hr).toSphere.corePair i = ((T.scale r hr).corePair i).toSphere from
        Link.ext fun _ _ => rfl, Link.sphereLinkingNumber_toSphere,
      Link.linkingNumber_of_ne _ (by decide : (0 : Fin 2) ≠ 1), hlk i ρ ⟨hρ0, hρ1⟩,
      curveLinkingNumber]
    congr 3
    · exact funext fun t => Tube.corePair_zero _ i t
    · funext t
      rw [Tube.corePair_one]
      show T i (t, (r : ℂ) * 1) = _
      rw [hT, hb]
      simp [Φ]
  · have hfun : T i = Φ i ∘ fun q : ℝ × ℂ => (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2) :=
      funext (hT i)
    have hin : HasFDerivAt
        (fun q : ℝ × ℂ => (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((R • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (t, 0) :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_univBall_zero hR).comp (t, 0) hasFDerivAt_snd)
    have hout : HasFDerivAt (Φ i) (fderiv ℝ (Φ i) (t, 0))
        (t, OpenPartialHomeomorph.univBall (0 : ℂ) R (0 : ℂ)) := by
      rw [OpenPartialHomeomorph.univBall_apply_zero]
      exact (((hΦ i).differentiable (by simp)) _).hasFDerivAt
    rw [hfun, (hout.comp ((t, 0) : ℝ × ℂ) hin).fderiv]
    simp [hD]

/-- **The side of the direction `1`.**  A smooth map about a component whose direction `1` is, up
to a positive factor and a tangent vector, that of the tube lies on that side of the tube on
small positive real disc coordinates. -/
theorem exists_pos_forall_re_pos {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Tube L)
    (i : Fin n) {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hTu : ∀ t, ∃ κ : ℝ, 0 < κ ∧ fderiv ℝ (T i) (t, 0) (0, 1) = κ • u t)
    {G₀ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hG₀ : ContDiff ℝ ∞ G₀)
    (hper : ∀ t w, ‖w‖ ≤ 1 → G₀ (t + 2 * Real.pi, w) = G₀ (t, w))
    (hcore : ∀ t, G₀ (t, 0) = L i t)
    (hdir : ∀ t, ∃ c d : ℝ, 0 < c ∧ fderiv ℝ G₀ (t, 0) (0, 1) = c • u t + d • deriv (L i) t) :
    ∃ δ₀ > (0 : ℝ), ∀ s ∈ Ioc 0 δ₀, ∀ t, ∃ p, T i p = G₀ (t, (s : ℂ)) ∧ 0 < p.2.re := by
  have h1 : ∀ w, ‖radialShrink 1 w‖ ≤ 1 := fun w => by
    have h := mul_normSq_radialShrink_lt zero_le_one w
    rw [one_mul, Complex.normSq_eq_norm_sq] at h
    exact ((sq_lt_one_iff₀ (norm_nonneg _)).1 h).le
  -- a radius at which the map stays in the tube
  obtain ⟨ε, hε, hεT⟩ := ThinTube.exists_pos_forall_mem
    (Φ := fun p : ℝ × ℂ => G₀ (p.1, radialShrink 1 p.2))
    (hG₀.continuous.comp (continuous_fst.prodMk
      (contDiff_radialShrink (g := fun _ : ℝ × ℂ => (1 : ℝ)) contDiff_const contDiff_snd
        fun _ => zero_le_one).continuous))
    (fun t x => hper t _ (h1 x)) (T.isOpenMap i).isOpen_range
    (fun t => ⟨(t, 0), by simp [T.core, hcore]⟩)
  -- the shrunk map factors through the tube
  set S : ℝ := 1 + (ε ^ 2)⁻¹ with hS
  have hS0 : 0 ≤ S := by positivity
  set Φ : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, radialShrink S p.2) with hΦ
  have hΦs : ContDiff ℝ ∞ Φ :=
    contDiff_fst.prodMk (contDiff_radialShrink contDiff_const contDiff_snd fun _ => hS0)
  have hf : ContDiff ℝ ∞ fun p => G₀ (Φ p) := hG₀.comp hΦs
  have hnorm : ∀ w, ‖radialShrink S w‖ ≤ 1 ∧
      ∃ w', ‖w'‖ < ε ∧ radialShrink 1 w' = radialShrink S w := fun w => by
    set x := radialShrink S w with hx
    have h := mul_normSq_radialShrink_lt hS0 w
    rw [← hx, Complex.normSq_eq_norm_sq, hS, add_mul, one_mul] at h
    have h2 : 0 ≤ (ε ^ 2)⁻¹ * ‖x‖ ^ 2 := by positivity
    have hlt : ‖x‖ ^ 2 < 1 := by linarith
    refine ⟨((sq_lt_one_iff₀ (norm_nonneg _)).1 hlt).le, radialGrow 1 x, ?_, ?_⟩
    · have hq : 0 < 1 - ‖x‖ ^ 2 := by linarith
      rw [radialGrow, one_mul, Complex.normSq_eq_norm_sq, norm_smul, norm_inv,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_lt_iff₀ (Real.sqrt_pos.2 hq)]
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt hq.le]
      have h3 : (ε ^ 2)⁻¹ * ‖x‖ ^ 2 < 1 - ‖x‖ ^ 2 := by linarith
      rwa [inv_mul_lt_iff₀ (by positivity), mul_comm] at h3
    · have hq : 0 < 1 - ‖x‖ ^ 2 := by linarith
      have hs : √(1 - ‖x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
      simp only [radialShrink, radialGrow, one_mul, Complex.normSq_eq_norm_sq, norm_smul,
        norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), smul_smul, mul_pow, inv_pow,
        Real.sq_sqrt hq.le]
      rw [show 1 + (1 - ‖x‖ ^ 2)⁻¹ * ‖x‖ ^ 2 = (1 - ‖x‖ ^ 2)⁻¹ by field_simp; ring,
        Real.sqrt_inv, inv_inv, mul_inv_cancel₀ hs, one_smul]
  have hrange : ∀ p, G₀ (Φ p) ∈ Set.range (T i) := fun p => by
    obtain ⟨w', hw', e⟩ := (hnorm p.2).2
    show G₀ (p.1, radialShrink S p.2) ∈ _
    rw [← e]
    exact hεT p.1 w' hw'
  obtain ⟨G, hGc, hTG, hG0, hGper⟩ := T.exists_continuous_lift i hf.continuous hrange
    (fun t w => hper t _ (hnorm w).1) (fun t => by simp [hΦ, hcore, T.core])
  have hTG' : (fun p => T i (G p)) = fun p => G₀ (Φ p) := funext hTG
  have hGs : ContDiff ℝ ∞ G := T.contDiff_of_apply_comp i hGc (hTG' ▸ hf.contMDiff)
  -- its derivative in the direction `1` points to the positive side
  have hTs : ContDiff ℝ ∞ (T i) := contMDiff_iff_contDiff.1 (T.contMDiff_self i)
  have hφ : Continuous fun p : ℝ × ℂ => (fderiv ℝ G p (0, 1)).2.re :=
    Complex.continuous_re.comp (continuous_snd.comp
      ((hGs.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hφ0 : ∀ t, 0 < (fderiv ℝ G (t, 0) (0, 1)).2.re := fun t => by
    obtain ⟨κ, hκ, hκu⟩ := hTu t
    obtain ⟨c, d, hc, hcd⟩ := hdir t
    have e1 : fderiv ℝ (T i) (t, 0) (1, 0) = deriv (L i) t := by
      have h := ((hTs.differentiable (by simp) (t, 0)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
      rw [show T i ∘ (fun x => (id x, (0 : ℂ))) = L i from funext (T.core i)] at h
      exact h.deriv.symm
    have hΦd : HasFDerivAt Φ (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (t, 0) := by
      have hs : DifferentiableAt ℝ (fun w : ℂ => (√(1 + S * Complex.normSq w))⁻¹) 0 :=
        (((differentiableAt_const _).add ((differentiableAt_const _).mul
          ((contDiff_normSq.differentiable (by simp)) 0))).sqrt (by simp)).inv (by simp)
      have hd : HasFDerivAt (radialShrink S) (ContinuousLinearMap.id ℝ ℂ) (0 : ℂ) := by
        refine (hs.hasFDerivAt.smul (hasFDerivAt_id 0)).congr_fderiv ?_
        simp
      have hd' : HasFDerivAt (fun p : ℝ × ℂ => radialShrink S p.2)
          ((ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
        HasFDerivAt.comp (g := radialShrink S) (f := fun p : ℝ × ℂ => p.2) ((t, 0) : ℝ × ℂ) hd
          hasFDerivAt_snd
      refine (hasFDerivAt_fst.prodMk hd').congr_fderiv ?_
      simp
    have e2 : (fderiv ℝ (T i) (t, 0)) (fderiv ℝ G (t, 0) (0, 1)) =
        fderiv ℝ G₀ (t, 0) (0, 1) := by
      have hl := ((hTs.differentiable (by simp) (G (t, 0))).hasFDerivAt).comp ((t, 0) : ℝ × ℂ)
        (hGs.differentiable (by simp) (t, 0)).hasFDerivAt
      have hr := ((hG₀.differentiable (by simp) (Φ (t, 0))).hasFDerivAt).comp ((t, 0) : ℝ × ℂ) hΦd
      have h := congrArg (fun A : ℝ × ℂ →L[ℝ] _ => A (0, 1))
        ((hl.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => (hTG p).symm)).unique hr)
      simpa [hG0, hΦ] using h
    have e3 : fderiv ℝ G (t, 0) (0, 1) = (d, ((c / κ : ℝ) : ℂ)) := by
      refine (show Function.Injective (fderiv ℝ (T i) (t, 0)) by
        rw [← mfderiv_eq_fderiv]; exact T.mfderiv_self_injective i (t, 0)) ?_
      rw [e2, hcd, show ((d, ((c / κ : ℝ) : ℂ)) : ℝ × ℂ) =
          d • ((1 : ℝ), (0 : ℂ)) + (c / κ) • ((0 : ℝ), (1 : ℂ)) by simp [Prod.smul_mk],
        map_add, map_smul, map_smul, e1, hκu, smul_smul, div_mul_cancel₀ _ hκ.ne', add_comm]
    rw [e3, Complex.ofReal_re]
    exact div_pos hc hκ
  have hφp : ∀ t w, (fderiv ℝ G (t + 2 * Real.pi, w) (0, 1)).2.re =
      (fderiv ℝ G (t, w) (0, 1)).2.re := fun t w => by
    have e : (fun p : ℝ × ℂ => G (p + (2 * Real.pi, 0))) = fun p => G p + (2 * Real.pi, 0) :=
      funext fun p => by
        rw [show p + (2 * Real.pi, (0 : ℂ)) = (p.1 + 2 * Real.pi, p.2) from
          Prod.ext rfl (add_zero p.2), hGper]
        exact Prod.ext rfl (add_zero (G p).2).symm
    have h := congrArg (fun f => fderiv ℝ f (t, w)) e
    simp only [fderiv_comp_add_right, fderiv_add_const] at h
    simpa using congrArg (fun A : ℝ × ℂ →L[ℝ] ℝ × ℂ => (A (0, 1)).2.re) h
  obtain ⟨η, hη, hηpos⟩ := ThinTube.exists_pos_forall_mem hφ hφp (isOpen_Ioi (a := (0 : ℝ))) hφ0
  have hpos : ∀ t, ∀ s ∈ Ioo (0 : ℝ) η, 0 < (G (t, (s : ℂ))).2.re := by
    intro t s hs
    have hder : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (G (t, (y : ℂ))).2.re)
        ((fderiv ℝ G (t, (x : ℂ)) (0, 1)).2.re) x := fun x => by
      have h := ((hGs.differentiable (by simp) (t, (x : ℂ))).hasFDerivAt).comp_hasDerivAt x
        ((hasDerivAt_const x t).prodMk Complex.ofRealCLM.hasDerivAt)
      exact (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt x h
    have hmono : StrictMonoOn (fun y : ℝ => (G (t, (y : ℂ))).2.re) (Icc 0 s) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun x _ => (hder x).continuousAt.continuousWithinAt) fun x hx => by
        rw [(hder x).deriv]
        rw [interior_Icc] at hx
        exact hηpos _ _ (by
          rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]
          exact hx.2.trans hs.2)
    have h := hmono (left_mem_Icc.2 hs.1.le) (right_mem_Icc.2 hs.1.le) hs.1
    simpa [hG0] using h
  -- undo the shrinking on the real axis
  obtain ⟨δ₀, hδ₀, hδη⟩ : ∃ δ₀ > (0 : ℝ), ∀ s ∈ Ioc 0 δ₀,
      S * s ^ 2 < 1 ∧ (√(1 - S * s ^ 2))⁻¹ * s < η := by
    have hc : ContinuousAt (fun s : ℝ => (√(1 - S * s ^ 2))⁻¹ * s) 0 :=
      (ContinuousAt.inv₀ (by fun_prop) (by simp)).mul continuousAt_id
    have h0 : ∀ᶠ s : ℝ in nhds 0, S * s ^ 2 < 1 ∧ (√(1 - S * s ^ 2))⁻¹ * s < η :=
      (((continuous_const.mul (continuous_pow 2)).continuousAt (x := (0 : ℝ))).eventually_lt
        continuousAt_const (by simp)).and (hc.eventually_lt continuousAt_const (by simpa using hη))
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 h0
    exact ⟨δ / 2, by positivity, fun s hs => hδs (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      linarith [hs.2])⟩
  refine ⟨δ₀, hδ₀, fun s hs t => ?_⟩
  obtain ⟨hS1, hsη⟩ := hδη s hs
  set y := (√(1 - S * s ^ 2))⁻¹ * s with hy
  have hq : 0 < √(1 - S * s ^ 2) := Real.sqrt_pos.2 (by linarith)
  refine ⟨G (t, (y : ℂ)), (hTG _).trans ?_, hpos t y ⟨mul_pos (inv_pos.2 hq) hs.1, hsη⟩⟩
  have hsq : √(1 + S * Complex.normSq (y : ℂ)) = (√(1 - S * s ^ 2))⁻¹ := by
    rw [← Real.sqrt_inv, Complex.normSq_ofReal, hy]
    congr 1
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - S * s ^ 2 by linarith)
    rw [show (√(1 - S * s ^ 2))⁻¹ * s * ((√(1 - S * s ^ 2))⁻¹ * s) =
      (√(1 - S * s ^ 2) ^ 2)⁻¹ * s ^ 2 by ring, this]
    have hne : 1 - S * s ^ 2 ≠ 0 := by linarith
    field_simp
    ring
  simp only [hΦ, radialShrink, hsq, inv_inv, Complex.real_smul]
  rw [hy]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hq.ne'), one_mul]

end Tube

end Knot

end
