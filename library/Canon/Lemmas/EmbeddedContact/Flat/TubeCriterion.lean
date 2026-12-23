/-
Coordinates near closed Reeb orbits which are moved along the Reeb flow.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LinearisedFlow
import Canon.Lemmas.EmbeddedContact.Flat.Basic
import Canon.Lemmas.EmbeddedContact.Stable.Contact
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn

/-!
# Criteria for coordinates near closed Reeb orbits

Coordinates `(t, z)` near a closed Reeb orbit in which the contact form is `(x dy - y dx) / 2` on
the planes `t = const` put it into the form `(1 - H) dt + (x dy - y dx) / 2`.  One gets them from
other coordinates by moving the points along the Reeb flow.

## Main results

* `EmbeddedContact.Flat.extDeriv_modelDeriv`: the exterior derivative of a one-form in coordinates.
* `EmbeddedContact.Flat.contactCovector_flow`: coordinates which are moved along the Reeb flow.
* `EmbeddedContact.Flat.exists_isContactTube_of_plane`: the criterion.
-/

open Complex Filter Topology Set Manifold3 FarFloer.Taubes
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

open Ends (modelDeriv contactCovector_apply)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

section Pullback

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → M}

/-- The one-form in coordinates. -/
private theorem exists_pullback (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hG : ContMDiff 𝓘(ℝ, V) (𝓡 3) ∞ G) : ∃ β : V → V [⋀^Fin 1]→L[ℝ] ℝ, ContDiff ℝ ∞ β ∧
      (∀ p v, β p ![v] = contactCovector α (G p) (modelDeriv G p v)) ∧ ∀ p v w,
        Manifold.extDeriv (𝓡 3) α (G p) ![modelDeriv G p v, modelDeriv G p w] =
          Manifold.extDeriv 𝓘(ℝ, V) (M := V) β p ![v, w] := by
  refine ⟨Manifold.pullback 𝓘(ℝ, V) (𝓡 3) G α, (Manifold.isSmoothForm_self_iff _).1
    (hα.pullback hG), fun p v => congrArg (α (G p)) (funext fun i => by fin_cases i; rfl),
    fun p v w => ?_⟩
  rw [Manifold.extDeriv_pullback hα hG]
  refine congrArg (Manifold.extDeriv (𝓡 3) α (G p)) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The coefficients of a smooth one-form in coordinates are smooth. -/
theorem contDiff_contactCovector (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hG : ContMDiff 𝓘(ℝ, V) (𝓡 3) ∞ G) (v : V) :
    ContDiff ℝ ∞ fun p => contactCovector α (G p) (modelDeriv G p v) := by
  obtain ⟨β, hβ, h1, -⟩ := exists_pullback hα hG
  simp only [← h1]
  exact (ContinuousAlternatingMap.apply ℝ V ℝ ![v]).contDiff.comp hβ

/-- **The exterior derivative of a one-form in coordinates.** -/
theorem extDeriv_modelDeriv (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hG : ContMDiff 𝓘(ℝ, V) (𝓡 3) ∞ G) (p v w : V) :
    Manifold.extDeriv (𝓡 3) α (G p) ![modelDeriv G p v, modelDeriv G p w] =
      fderiv ℝ (fun q => contactCovector α (G q) (modelDeriv G q w)) p v -
        fderiv ℝ (fun q => contactCovector α (G q) (modelDeriv G q v)) p w := by
  obtain ⟨β, hβ, h1, h2⟩ := exists_pullback hα hG
  simp only [h2, ← h1]
  exact Manifold.extDeriv_oneForm_apply (hβ.differentiable (by simp) p) v w

omit [IsManifold (𝓡 3) ∞ M] in
/-- The chain rule. -/
theorem modelDeriv_comp {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {h : V' → V}
    {h' : V' →L[ℝ] V} {p : V'} (hG : MDifferentiableAt 𝓘(ℝ, V) (𝓡 3) G (h p))
    (hh : HasFDerivAt h h' p) (v : V') :
    modelDeriv (fun q => G (h q)) p v = modelDeriv G (h p) (h' v) :=
  DFunLike.congr_fun (HasMFDerivAt.comp p hG.hasMFDerivAt hh.hasMFDerivAt).mfderiv v

/-- **Coordinates which are moved along the Reeb flow.** -/
theorem contactCovector_flow (hα : IsContactForm o α) {φ : ℝ → M → M} (hφ : IsReebFlow α φ)
    (hG : ContMDiff 𝓘(ℝ, V) (𝓡 3) ∞ G) {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (p v : V) :
    contactCovector α (φ (g p) (G p)) (modelDeriv (fun q => φ (g q) (G q)) p v) =
      fderiv ℝ g p v + contactCovector α (G p) (modelDeriv G p v) := by
  let F : ℝ × V → M := fun z => φ z.1 (G z.2)
  have hF : ContMDiff 𝓘(ℝ, ℝ × V) (𝓡 3) ∞ F :=
    hφ.1.comp (ContMDiff.prodMk (ContDiff.contMDiff contDiff_fst)
      (hG.comp (ContDiff.contMDiff contDiff_snd)))
  have hFd (z : ℝ × V) : MDifferentiableAt 𝓘(ℝ, ℝ × V) (𝓡 3) F z :=
    (hF z).mdifferentiableAt (by simp)
  have hFR (z : ℝ × V) : modelDeriv F z (1, 0) = reebVector α (F z) :=
    (modelDeriv_comp (p := z.1) (hFd z) (hasFDerivAt_prodMk_left z.1 z.2) 1).symm.trans
      ((Reeb.existsUnique_isReebVector hα _).unique ((hφ.2.2 (G z.2)).2 z.1)
        (isReebVector_reebVector hα _))
  have h1 : contactCovector α (F (g p, p)) (modelDeriv F (g p, p) (0, v)) =
      contactCovector α (G p) (modelDeriv G p v) := by
    let h (z : ℝ × ℝ) : ℝ × V := (z.1, p + z.2 • v)
    have hh (z : ℝ × ℝ) : HasFDerivAt h ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v)) z :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.smul_const v).const_add p)
    have h1 (z w : ℝ × ℝ) : modelDeriv (fun z => F (h z)) z w =
        modelDeriv F (h z) (w.1, w.2 • v) := modelDeriv_comp (hFd _) (hh z) w
    have h2 := Ends.contactCovector_variation (T := 1) hα
      (hF.comp (ContDiff.contMDiff (f := h) (by fun_prop))) (fun z => by
        rw [one_smul]
        exact (h1 z (1, 0)).trans (by simp [hFR])) (g p)
    have h3 (s : ℝ) : h (s, 0) = (s, p) := by simp [h]
    have h4 : (fun q => F (0, q)) = G := funext fun q => hφ.2.1 (G q)
    have h5 := modelDeriv_comp (hFd (0, p)) (hasFDerivAt_prodMk_right 0 p) v
    rw [h4] at h5
    simp only [Function.comp_def, h1, h3, one_smul] at h2
    exact h2.trans (by rw [h5]; exact congrArg (fun x => contactCovector α x _) (hφ.2.1 (G p)))
  have h2 := modelDeriv_comp (h := fun q => (g q, q)) (p := p) (hFd (g p, p))
    ((hg.differentiable (by simp) p).hasFDerivAt.prodMk (hasFDerivAt_id p)) v
  have h3 : (fderiv ℝ g p v, v) = fderiv ℝ g p v • ((1 : ℝ), (0 : V)) + (0, v) := by simp
  refine (congrArg (contactCovector α (F (g p, p))) (h2.trans
    (congrArg (modelDeriv F (g p, p)) h3))).trans ?_
  rw [map_add, map_smul, hFR, map_add, map_smul, h1, contactCovector_apply,
    (isReebVector_reebVector hα _).1, smul_eq_mul, mul_one]

end Pullback

private theorem exists_sub_mem_Ico {T : ℝ} (hT : 0 < T) (r : ℝ) :
    ∃ m : ℤ, r - m * T ∈ Ico 0 T := by
  obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ico hT r 0
  exact ⟨m, by simpa using hm⟩

/-- The points of a closed curve. -/
private theorem exists_eq_add {X : Type*} {γ : ℝ → X} {T : ℝ} (hT : 0 < T) (hγ : InjOn γ (Ico 0 T))
    (hp : Function.Periodic γ T) {s s' : ℝ} (h : γ s = γ s') : ∃ k : ℤ, s' = s + k * T := by
  obtain ⟨m, hm⟩ := exists_sub_mem_Ico hT s
  obtain ⟨m', hm'⟩ := exists_sub_mem_Ico hT s'
  have h2 := hγ hm hm' (by rw [hp.sub_int_mul_eq, hp.sub_int_mul_eq, h])
  exact ⟨m' - m, by push_cast; linarith⟩

/-- Coordinates near a closed curve which are injective near each of its points are injective near
the curve, up to the period. -/
theorem eventually_eq_of_apply_eq {X : Type*} [TopologicalSpace X] [T2Space X] {γ : ℝ → X}
    {T : ℝ} (hT : 0 < T) (hγ : InjOn γ (Ico 0 T)) {Ψ : ℝ × ℂ → X} (hΨ : Continuous Ψ)
    (hp : ∀ t z, Ψ (t + T, z) = Ψ (t, z)) (h0 : ∀ t, Ψ (t, 0) = γ t)
    (hU : ∀ t, ∃ U ∈ 𝓝 (t, (0 : ℂ)), InjOn Ψ U) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 0, ∀ s s' : ℝ, Ψ (s, w.1) = Ψ (s', w.2) →
      w.1 = w.2 ∧ ∃ k : ℤ, s' = s + k * T := by
  have hγp : Function.Periodic γ T := fun t => by rw [← h0, hp, h0]
  have hp' (t : ℝ) (z : ℂ) (k : ℤ) : Ψ (t - k * T, z) = Ψ (t, z) :=
    (show Function.Periodic (fun t => Ψ (t, z)) T from fun t => hp t z).sub_int_mul_eq k
  have h1 : ∀ᶠ w : ℂ × ℂ in 𝓝 0, ∀ s ∈ Icc 0 T ×ˢ Icc 0 T, Ψ (s.1, w.1) = Ψ (s.2, w.2) →
      w.1 = w.2 ∧ ∃ k : ℤ, s.2 = s.1 + k * T := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun s _ => ?_
    by_cases hs : γ s.1 = γ s.2
    · obtain ⟨k, hk⟩ := exists_eq_add hT hγ hγp hs
      obtain ⟨U, hU, hi⟩ := hU s.1
      have h2 : Tendsto (fun z : (ℂ × ℂ) × ℝ × ℝ => (z.2.1, z.1.1)) (𝓝 (0, s)) (𝓝 (s.1, 0)) :=
        Continuous.tendsto' (by fun_prop) _ _ rfl
      have h3 : Tendsto (fun z : (ℂ × ℂ) × ℝ × ℝ => (z.2.2 - k * T, z.1.2)) (𝓝 (0, s))
          (𝓝 (s.1, 0)) := Continuous.tendsto' (by fun_prop) _ _ (by simp [hk])
      filter_upwards [h2 hU, h3 hU] with z hz hz' h4
      have h5 := hi hz hz' (h4.trans (hp' _ _ k).symm)
      exact ⟨congrArg Prod.snd h5, k, by linarith [congrArg Prod.fst h5]⟩
    · have h2 : Tendsto (fun z : (ℂ × ℂ) × ℝ × ℝ => Ψ (z.2.1, z.1.1)) (𝓝 (0, s)) (𝓝 (γ s.1)) :=
        Continuous.tendsto' (by fun_prop) _ _ (h0 s.1)
      have h3 : Tendsto (fun z : (ℂ × ℂ) × ℝ × ℝ => Ψ (z.2.2, z.1.2)) (𝓝 (0, s)) (𝓝 (γ s.2)) :=
        Continuous.tendsto' (by fun_prop) _ _ (h0 s.2)
      filter_upwards [(h2.prodMk_nhds h3) (isClosed_diagonal.isOpen_compl.mem_nhds hs)]
        with z hz h4 using absurd h4 hz
  filter_upwards [h1] with w hw s s' h
  obtain ⟨m, hm⟩ := exists_sub_mem_Ico hT s
  obtain ⟨m', hm'⟩ := exists_sub_mem_Ico hT s'
  obtain ⟨h3, k, hk⟩ := hw (_, _) ⟨Ico_subset_Icc_self hm, Ico_subset_Icc_self hm'⟩
    (by rw [hp', hp', h])
  exact ⟨h3, k + m' - m, by push_cast; linarith⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of periodic coordinates is periodic. -/
theorem modelDeriv_add {Ψ : ℝ × ℂ → M} (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) {T : ℝ}
    (hp : ∀ t z, Ψ (t + T, z) = Ψ (t, z)) (t : ℝ) (z : ℂ) (v : ℝ × ℂ) :
    modelDeriv Ψ (t + T, z) v = modelDeriv Ψ (t, z) v := by
  have h1 := modelDeriv_comp (h := fun q : ℝ × ℂ => (q.1 + T, q.2)) (p := (t, z))
    ((hΨ _).mdifferentiableAt (by simp)) ((hasFDerivAt_fst.add_const T).prodMk hasFDerivAt_snd) v
  rw [show (fun q : ℝ × ℂ => Ψ (q.1 + T, q.2)) = Ψ from funext fun q => hp q.1 q.2] at h1
  exact h1.symm

/-- **Coordinates near a closed orbit** in which the form is the standard one on the planes. -/
theorem exists_isContactTube_of_plane [T2Space M] (hα : IsContactForm o α) {γ : ℝ → M} {T : ℝ}
    (hγ : IsReebOrbit α γ T) {Ψ : ℝ × ℂ → M} (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ)
    (hp : ∀ t z, Ψ (t + T, z) = Ψ (t, z)) (h0 : ∀ t, Ψ (t, 0) = γ t) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ (p : ℝ × ℂ) (v : ℂ), ‖p.2‖ < ρ →
      contactCovector α (Ψ p) (modelDeriv Ψ p (0, v)) = ⟪I * p.2, v⟫ / 2) :
    ∃ ρ', IsContactTube α T ρ' Ψ
      fun p => 1 - contactCovector α (Ψ p) (modelDeriv Ψ p (1, 0)) := by
  have hΨd (p : ℝ × ℂ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p :=
    (hΨ p).mdifferentiableAt (by simp)
  -- the Reeb vector on the orbit
  have hR (t : ℝ) : IsReebVector α (Ψ (t, 0)) (modelDeriv Ψ (t, 0) (1, 0)) := by
    have h1 := modelDeriv_comp (h := fun t => (t, (0 : ℂ))) (hΨd (t, 0))
      (hasFDerivAt_prodMk_left t 0) 1
    rw [show (fun t => Ψ (t, 0)) = γ from funext h0] at h1
    have h2 : IsReebVector α (γ t) (modelDeriv γ t 1) := hγ.2.1.2 t
    rw [h1, ← h0] at h2
    exact h2
  -- the derivative of the form on the planes
  have hd (t : ℝ) (w : ℂ) (u : ℝ × ℂ) : fderiv ℝ (fun q => contactCovector α (Ψ q)
      (modelDeriv Ψ q (0, w))) (t, 0) u = ⟪I * u.2, w⟫ / 2 := by
    have h1 : (fun q => contactCovector α (Ψ q) (modelDeriv Ψ q (0, w))) =ᶠ[𝓝 (t, 0)]
        fun q => ⟪I * q.2, w⟫ / 2 := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (show ‖((t, 0) : ℝ × ℂ).2‖ < ρ by simpa using hρ)] with q hq using h q w hq
    let L : ℝ × ℂ →L[ℝ] ℝ := (2⁻¹ : ℝ) • (innerSL ℝ w).comp
      ((ContinuousLinearMap.mul ℝ ℂ I).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
    have h2 (q : ℝ × ℂ) : ⟪I * q.2, w⟫ / 2 = L q := by
      rw [real_inner_comm, div_eq_inv_mul]
      rfl
    rw [h1.fderiv_eq, funext h2, L.fderiv, h2]
  have hi (t : ℝ) : Function.Injective (modelDeriv Ψ (t, 0)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : v = v.1 • (1, 0) + (0, v.2) := by simp
    have h2 : v.1 = 0 := by
      have h2 := congrArg (contactCovector α (Ψ (t, 0))) hv
      rw [h1, map_add, map_smul, map_add, map_smul, contactCovector_apply, (hR t).1,
        h _ _ (by simpa using hρ)] at h2
      simpa using h2
    have h3 := extDeriv_modelDeriv hα.1 hΨ (t, 0) (0, v.2) (0, I * v.2)
    rw [hd, hd, show ((0 : ℝ), v.2) = v from Prod.ext h2.symm rfl, hv] at h3
    have h4 : I * (I * v.2) = -v.2 := by rw [← mul_assoc, I_mul_I, neg_one_mul]
    have h5 := (ContinuousAlternatingMap.map_coord_zero (Manifold.extDeriv (𝓡 3) α (Ψ (t, 0)))
      (m := ![0, modelDeriv Ψ (t, 0) (0, I * v.2)]) 0 rfl).symm.trans h3
    rw [h4, inner_neg_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_mul,
      norm_I, one_mul] at h5
    have h6 : ‖v.2‖ ^ 2 = 0 := by linarith
    exact Prod.ext h2 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6))
  have hU (t : ℝ) : ∃ U ∈ 𝓝 (t, (0 : ℂ)), InjOn Ψ U := by
    have h1 : Function.Bijective (modelDeriv Ψ (t, 0)) := ⟨hi t,
      ((modelDeriv Ψ (t, 0)).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp)).1 (hi t)⟩
    exact (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall hΨ) h1).exists_injOn
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1
    (eventually_eq_of_apply_eq hγ.1 hγ.2.2.2 hΨ.continuous hp h0 hU)
  refine ⟨min ρ r, lt_min hρ hr, hΨ.contMDiffOn, fun p q hp' hq' => ?_,
    contDiff_const.sub (contDiff_contactCovector hα.1 hΨ _), fun t z => ?_, fun p v hp' => ?_,
    fun t => ?_, fun t => ?_⟩
  · refine ⟨fun h1 => hr' (y := (p.2, q.2)) ?_ p.1 q.1 h1, ?_⟩
    · rw [dist_zero_right, Prod.norm_def, max_lt_iff]
      exact ⟨hp'.trans_le (min_le_right _ _), hq'.trans_le (min_le_right _ _)⟩
    · rintro ⟨h1, k, hk⟩
      have h2 := (show Function.Periodic (fun t => Ψ (t, p.2)) T from
        fun t => hp t p.2).int_mul k p.1
      exact h2.symm.trans (congrArg Ψ (Prod.ext hk.symm h1))
  · rw [modelDeriv_add hΨ hp, hp]
  · have h1 : v = v.1 • (1, 0) + (0, v.2) := by simp
    have h2 : contactCovector α (Ψ p) (modelDeriv Ψ p v) =
        v.1 * contactCovector α (Ψ p) (modelDeriv Ψ p (1, 0)) + ⟪I * p.2, v.2⟫ / 2 := by
      rw [← h p v.2 (hp'.trans_le (min_le_left _ _)), ← smul_eq_mul, ← map_smul, ← map_smul,
        ← map_add, ← map_add, ← h1]
    refine (contactCovector_apply (Ψ p) (modelDeriv Ψ p v)).symm.trans (h2.trans ?_)
    ring
  · rw [contactCovector_apply, (hR t).1, sub_self]
  · set a := fun p => contactCovector α (Ψ p) (modelDeriv Ψ p (1, 0)) with ha
    have h1 : HasFDerivAt a (fderiv ℝ a (t, 0)) (t, 0) :=
      ((contDiff_contactCovector hα.1 hΨ _).differentiable (by simp) _).hasFDerivAt
    rw [fderiv_const_sub, neg_eq_zero]
    have h2 : fderiv ℝ a (t, 0) (1, 0) = 0 := by
      have h2 := h1.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
      refine h2.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => ?_))
      exact (contactCovector_apply _ _).trans (hR s).1
    have h3 (v : ℂ) : fderiv ℝ a (t, 0) (0, v) = 0 := by
      have h3 := ((hR t).2 _).symm.trans (extDeriv_modelDeriv hα.1 hΨ (t, 0) (1, 0) (0, v))
      rw [hd] at h3
      simpa using h3
    refine ContinuousLinearMap.ext fun v => ?_
    rw [show v = v.1 • (1, 0) + (0, v.2) by simp, map_add, map_smul, h2, h3]
    simp

end EmbeddedContact.Flat
