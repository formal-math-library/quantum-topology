/-
The tube swept out by equivariant lifts of constant fields.
-/
import Canon.Lemmas.CassonGordon.Section.Lift
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A tube around regular zeros

Let `s` be an equivariant complex function whose differential is onto on the compact set
`‖s‖ ≤ 2`.  The flows of the lifts `Y z` of the constants, followed for time one from the zeros,
give an equivariant trivialisation of `‖s‖ < 1` over the unit disc.  The flows for all `z` are
the flow of one field on `N × ℂ`, which gives smoothness in `z`.

## Main results

* `Manifold.eq_add_smul_of_hasDerivAt`: a curve with constant velocity near a segment.
* `Manifold.exists_constant_lift_flow`: the flow on `N × ℂ`.
* `Manifold.exists_tube_of_regular`: the tube.
-/

open scoped Manifold ContDiff Topology Bundle
open Set Filter Function Bundle Metric

noncomputable section

namespace Manifold

/-- A curve whose velocity is the constant `v` while its graph stays in an open set runs along
the segment as long as the graph of the segment stays in that set. -/
theorem eq_add_smul_of_hasDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℝ → V} (hu : Continuous u) {O : Set (ℝ × V)} (hO : IsOpen O) {v : V}
    (hd : ∀ t, (t, u t) ∈ O → HasDerivAt u v t) {r : ℝ}
    (hseg : ∀ t ∈ uIcc 0 r, (t, u 0 + t • v) ∈ O) : u r = u 0 + r • v := by
  set S : Set ℝ := {t | u t = u 0 + t • v} with hS
  have hSc : IsClosed S := isClosed_eq hu (by fun_prop)
  have hnhds : ∀ t ∈ uIcc 0 r, t ∈ S → S ∈ 𝓝 t := by
    intro t ht htS
    have hmem : (t, u t) ∈ O := htS.symm ▸ hseg t ht
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((continuous_id.prodMk hu).continuousAt.eventually (hO.mem_nhds hmem))
    have hd' : ∀ q ∈ ball t ε, HasDerivAt (fun q => u q - q • v) 0 q := by
      intro q hq
      have h := (hd q (hball q hq)).sub ((hasDerivAt_id q).smul_const v)
      simp only [one_smul, sub_self] at h
      exact h
    refine mem_of_superset (ball_mem_nhds t hε) fun q hq => ?_
    have h := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
      (fun q hq => (hd' q hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (hd' q hq).deriv) hq (mem_ball_self hε)
    show u q = u 0 + q • v
    rw [sub_eq_iff_eq_add] at h
    rw [h, show u t = u 0 + t • v from htS]
    abel
  have h0 : (0 : ℝ) ∈ S := by simp [hS]
  have hsub : uIcc 0 r ⊆ interior S := by
    refine isPreconnected_uIcc.subset_of_closure_inter_subset isOpen_interior
      ⟨0, left_mem_uIcc, mem_interior_iff_mem_nhds.2 (hnhds 0 left_mem_uIcc h0)⟩ ?_
    rintro t ⟨ht, htI⟩
    exact mem_interior_iff_mem_nhds.2
      (hnhds t htI (closure_minimal interior_subset hSc ht))
  exact interior_subset (s := S) (hsub right_mem_uIcc)

variable {G : Type*} [CommGroup G] [Fintype G] (χ : G →* Circle)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MulAction G N]

/-- **The flow of the lifts of the constants.**  On `N × ℂ` there is a flow which keeps the second
coordinate, commutes with the action and moves the value of `s` with the second coordinate as
velocity while the value and the coordinate are small. -/
theorem exists_constant_lift_flow (hsm : ∀ g : G, ContMDiff I I ∞ (g • · : N → N)) {s : N → ℂ}
    (hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ s) (hseq : ∀ (g : G) y, s (g • y) = χ g * s y)
    (hQ : IsCompact {y | ‖s y‖ ≤ 2}) (hreg : ∀ y, ‖s y‖ ≤ 2 → Surjective (mfderiv I 𝓘(ℝ, ℂ) s y)) :
    ∃ Φ : ℂ → ℝ → N → N,
      (∀ t, ContMDiff (I.prod 𝓘(ℝ, ℂ)) I ∞ fun p : N × ℂ => Φ p.2 t p.1) ∧
      (∀ z y, Φ z 0 y = y) ∧ (∀ z a b y, Φ z (a + b) y = Φ z a (Φ z b y)) ∧
      (∀ (g : G) z t y, g • Φ z t y = Φ (χ g * z) t (g • y)) ∧
      ∀ z r y, ‖z‖ ≤ 2 → (∀ t ∈ uIcc 0 r, ‖s y + t • z‖ < 2) → s (Φ z r y) = s y + r • z := by
  have hQinv : ∀ (g : G), ∀ y ∈ {y | ‖s y‖ ≤ 2}, g • y ∈ {y | ‖s y‖ ≤ 2} := by
    intro g y hy
    show ‖s (g • y)‖ ≤ 2
    rw [hseq, norm_mul, Circle.norm_coe, one_mul]
    exact hy
  obtain ⟨Y₁, Y₂, K, hK, hY₁, hY₂, hY0, hYs, hYeq⟩ :=
    exists_equivariant_lift χ hsm hs hseq hQ hQinv fun y hy => hreg y hy
  -- the field on the product
  let σ : ℂ → ℝ := fun z => Real.smoothTransition (10 - ‖z‖ ^ 2)
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hσ1 : ∀ z : ℂ, ‖z‖ ≤ 2 → σ z = 1 := fun z hz =>
    Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg z])
  let Y : N × ℂ → E := fun p => p.2.re • (Y₁ p.1 : E) + p.2.im • (Y₂ p.1 : E)
  let V : (p : N × ℂ) → TangentSpace (I.prod 𝓘(ℝ, ℂ)) p := fun p => ((σ p.2 • Y p, (0 : ℂ)) : E × ℂ)
  have hVsm : ContMDiff (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)).tangent ∞
      (fun p => (⟨p, V p⟩ : TangentBundle (I.prod 𝓘(ℝ, ℂ)) (N × ℂ))) := by
    have hpair : ∀ {W : (x : N) → TangentSpace I x},
        ContMDiff I I.tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle I N)) →
        ContMDiff (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)).tangent ∞
          (fun p : N × ℂ => (⟨p, ((W p.1 : E), (0 : ℂ))⟩ :
            TangentBundle (I.prod 𝓘(ℝ, ℂ)) (N × ℂ))) := by
      intro W hW
      exact (contMDiff_equivTangentBundleProd_symm (I := I) (M := N) (I' := 𝓘(ℝ, ℂ)) (M' := ℂ)).comp
        ((hW.comp contMDiff_fst).prodMk
          ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℂ) (M := ℂ))).comp contMDiff_snd))
    have hc : ∀ L : ℂ →L[ℝ] ℝ,
        ContMDiff (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ fun p : N × ℂ => σ p.2 * L p.2 := fun L =>
      (hσ.mul L.contDiff).contMDiff.comp contMDiff_snd
    have h := ((hc Complex.reCLM).smul_section (hpair hY₁)).add_section
      ((hc Complex.imCLM).smul_section (hpair hY₂))
    convert h using 1
    funext p
    refine congrArg (TotalSpace.mk p) ?_
    show ((σ p.2 • (p.2.re • (Y₁ p.1 : E) + p.2.im • (Y₂ p.1 : E)), (0 : ℂ)) : E × ℂ) =
      (σ p.2 * p.2.re) • ((Y₁ p.1 : E), (0 : ℂ)) + (σ p.2 * p.2.im) • ((Y₂ p.1 : E), (0 : ℂ))
    rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_zero, add_zero, smul_add,
      smul_smul, smul_smul]
    rfl
  obtain ⟨Θ, hΘsm, hΘ0, hΘc, hΘadd, -, -, hΘu⟩ := exists_contMDiff_flow hVsm
    (hK.prod (isCompact_closedBall (0 : ℂ) 4))
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun p hp => by
      by_cases h1 : p.1 ∈ K
      · have h2 : ¬ ‖p.2‖ ≤ 4 := fun h => hp ⟨h1, mem_closedBall_zero_iff.2 h⟩
        have h3 : σ p.2 = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg p.2])
        exact Prod.ext (by show σ p.2 • Y p = 0; rw [h3, zero_smul]) rfl
      · refine Prod.ext ?_ rfl
        show σ p.2 • Y p = 0
        have e1 : (Y₁ p.1 : E) = 0 := (hY0 p.1 h1).1
        have e2 : (Y₂ p.1 : E) = 0 := (hY0 p.1 h1).2
        have e3 : Y p = 0 := by simp only [Y, e1, e2, smul_zero, add_zero]; rfl
        rw [e3]
        exact smul_zero _
  have hsnd : ∀ t p, (Θ t p).2 = p.2 := by
    intro t p
    have hd : ∀ q, HasDerivAt (fun q => (Θ q p).2) (0 : ℂ) q := by
      intro q
      have h := (hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ, ℂ)) (Θ q p)).comp q (hΘc p q)
      exact hasDerivAt_iff_hasFDerivAt.2
        ((hasMFDerivAt_iff_hasFDerivAt.1 h).congr_fderiv (ContinuousLinearMap.ext_ring (by
          show ((1 : ℝ) • (V (Θ q p) : E × ℂ)).2 = (1 : ℝ) • (0 : ℂ)
          rw [one_smul, smul_zero])))
    have h := is_const_of_deriv_eq_zero (fun q => (hd q).differentiableAt) (fun q => (hd q).deriv)
      t 0
    rw [h, hΘ0]
  have hfst : ∀ t p, Θ t p = ((Θ t p).1, p.2) := fun t p => Prod.ext rfl (hsnd t p)
  refine ⟨fun z t y => (Θ t (y, z)).1, fun t => ?_, fun z y => by simp only [hΘ0],
    fun z a b y => ?_, fun g z t y => ?_, fun z r y hz hseg => ?_⟩
  · exact (contMDiff_fst.comp (hΘsm.comp (contMDiff_const.prodMk contMDiff_id)) :
      ContMDiff (I.prod 𝓘(ℝ, ℂ)) I ∞ fun p : N × ℂ => (Θ t p).1)
  · simp only [hΘadd, ← hfst]
  · -- equivariance, by uniqueness of integral curves
    let ψ : N × ℂ → N × ℂ := Prod.map (g • ·) (ContinuousLinearMap.mul ℝ ℂ (χ g : ℂ))
    have hψ1 : ∀ q : N × ℂ, MDifferentiableAt I I (g • · : N → N) q.1 := fun q =>
      (hsm g).mdifferentiableAt (by simp)
    have hψ2 : ∀ q : N × ℂ, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (ContinuousLinearMap.mul ℝ ℂ (χ g : ℂ)) q.2 := fun q =>
      (ContinuousLinearMap.hasMFDerivAt _).mdifferentiableAt
    have hψV : ∀ q, mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) ψ q (V q) = V (ψ q) := by
      intro q
      rw [mfderiv_prodMap (hψ1 q) (hψ2 q)]
      refine Prod.ext ?_ ?_
      · let L : E →L[ℝ] E := mfderiv I I (g • · : N → N) q.1
        show L (σ q.2 • Y q) = σ ((χ g : ℂ) * q.2) • Y (g • q.1, (χ g : ℂ) * q.2)
        rw [L.map_smul, show σ ((χ g : ℂ) * q.2) = σ q.2 by simp [σ, Circle.norm_coe]]
        exact congrArg _ (hYeq g q.1 q.2)
      · show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ContinuousLinearMap.mul ℝ ℂ (χ g : ℂ)) q.2 : ℂ →L[ℝ] ℂ) 0 = 0
        exact map_zero _
    have hγ : IsMIntegralCurve (fun t => ψ (Θ t (y, z))) V := by
      intro q
      have h := ((hψ1 _).prodMap' (hψ2 _)).hasMFDerivAt.comp q (hΘc (y, z) q)
      refine h.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      show mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) ψ (Θ q (y, z))
        ((1 : ℝ) • V (Θ q (y, z))) = (1 : ℝ) • V (ψ (Θ q (y, z)))
      rw [one_smul, one_smul, hψV]
    have h := hΘu _ (-(|t| + 1)) (|t| + 1) ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      (hγ.isMIntegralCurveOn _) t (abs_lt.1 (lt_add_one |t|))
    simp only [hΘ0] at h
    exact congrArg Prod.fst h
  · -- the value along the flow
    let u : ℝ → ℂ := fun t => s (Θ t (y, z)).1
    have hd : ∀ t, (t, u t) ∈ Prod.snd ⁻¹' ball (0 : ℂ) 2 → HasDerivAt u z t := by
      intro t ht
      have h := ((hs.mdifferentiableAt (by simp)).hasMFDerivAt.comp _
        (hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ, ℂ)) (Θ t (y, z)))).comp t (hΘc (y, z) t)
      refine hasDerivAt_iff_hasFDerivAt.2
        ((hasMFDerivAt_iff_hasFDerivAt.1 h).congr_fderiv (ContinuousLinearMap.ext_ring ?_))
      show (mfderiv I 𝓘(ℝ, ℂ) s (Θ t (y, z)).1 : E →L[ℝ] ℂ)
        (((1 : ℝ) • (V (Θ t (y, z)) : E × ℂ)).1) = (1 : ℝ) • z
      rw [one_smul, one_smul]
      show (mfderiv I 𝓘(ℝ, ℂ) s (Θ t (y, z)).1 : E →L[ℝ] ℂ) (σ _ • Y _) = z
      rw [hsnd, hσ1 z hz, one_smul]
      show (mfderiv I 𝓘(ℝ, ℂ) s (Θ t (y, z)).1 : E →L[ℝ] ℂ)
        ((Θ t (y, z)).2.re • (Y₁ _ : E) + (Θ t (y, z)).2.im • (Y₂ _ : E)) = z
      rw [hsnd]
      exact hYs _ (mem_ball_zero_iff.1 ht).le z
    have hu : Continuous u := hs.continuous.comp (continuous_fst.comp
      (hΘsm.comp (contMDiff_id.prodMk contMDiff_const)).continuous)
    have h := eq_add_smul_of_hasDerivAt hu (isOpen_ball.preimage continuous_snd) hd (r := r) (fun t ht => by
      simpa [u, hΘ0] using hseg t ht)
    simpa [u, hΘ0] using h

/-- **The tube around regular zeros.** -/
theorem exists_tube_of_regular (hsm : ∀ g : G, ContMDiff I I ∞ (g • · : N → N)) {s : N → ℂ}
    (hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ s) (hseq : ∀ (g : G) y, s (g • y) = χ g * s y)
    (hQ : IsCompact {y | ‖s y‖ ≤ 2}) (hreg : ∀ y, ‖s y‖ ≤ 2 → Surjective (mfderiv I 𝓘(ℝ, ℂ) s y)) :
    ∃ (τ : N × ℂ → N) (pr : N → N), ContMDiff (I.prod 𝓘(ℝ, ℂ)) I ∞ τ ∧ ContMDiff I I ∞ pr ∧
      (∀ x z, s x = 0 → ‖z‖ < 1 → s (τ (x, z)) = z ∧ pr (τ (x, z)) = x) ∧
      (∀ y, ‖s y‖ < 1 → s (pr y) = 0 ∧ τ (pr y, s y) = y) ∧
      ∀ (g : G) x z, g • τ (x, z) = τ (g • x, χ g * z) := by
  obtain ⟨Φ, hΦ, hΦ0, hΦadd, hΦeq, hΦs⟩ := exists_constant_lift_flow χ hsm hs hseq hQ hreg
  have hτs : ∀ x z, s x = 0 → ‖z‖ < 1 → s (Φ z 1 x) = z := by
    intro x z hx hz
    rw [hΦs z 1 x (by linarith) fun t ht => ?_, hx, one_smul, zero_add]
    rw [uIcc_of_le zero_le_one] at ht
    rw [hx, zero_add, norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg z]
  refine ⟨fun p => Φ p.2 1 p.1, fun y => Φ (s y) (-1) y, hΦ 1,
    (hΦ (-1)).comp (contMDiff_id.prodMk hs), fun x z hx hz => ⟨hτs x z hx hz, ?_⟩,
    fun y hy => ⟨?_, ?_⟩, fun g x z => hΦeq g z 1 x⟩
  · show Φ (s (Φ z 1 x)) (-1) (Φ z 1 x) = x
    rw [hτs x z hx hz, ← hΦadd, neg_add_cancel, hΦ0]
  · show s (Φ (s y) (-1) y) = 0
    rw [hΦs _ (-1) y (by linarith) fun t ht => ?_, neg_smul, one_smul, add_neg_cancel]
    rw [uIcc_of_ge (by norm_num)] at ht
    have e : s y + t • s y = (1 + t) • s y := by rw [add_smul, one_smul]
    rw [e, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
    nlinarith [ht.2, norm_nonneg (s y)]
  · show Φ (s y) 1 (Φ (s y) (-1) y) = y
    rw [← hΦadd, add_neg_cancel, hΦ0]

end Manifold
