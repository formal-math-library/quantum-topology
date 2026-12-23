/-
Maps near a given one come from small functions.
-/
import Canon.Lemmas.BareCurves.MapFamily.FibreCoordinates

/-!
# Maps near a given one come from small functions

When the tangent spaces along a map `u` of a surface with boundary are a summand of a trivial
bundle, each map near `u` with the same boundary condition is `F · (z ·)` for one small function `z`
with values in the summand, and `z` is real at the boundary.

## Main results

* `BareCurves.IsAddition.eventually_real`: small functions are real at the boundary when they give
  points of the submanifold.
* `BareCurves.IsAddition.exists_function`: **the maps near `u` come from small functions**.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {L : Set X} {T : X → Set E} {u : S → X} {n : ℕ}
  {I : S → E →L[ℝ] E} {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E}
  {F : S → (Fin n → ℂ) → X} {ρ : ℝ}

/-- **Equations of the submanifold**, for the points that small functions give. -/
theorem IsAddition.exists_equations [FiniteDimensional ℝ E] (hF : IsAddition L u a b F ρ)
    (hL : IsFlatSet L T) {p₀ : S} (hp : u p₀ ∈ L) :
    ∃ g : S → (Fin n → ℂ) → E, ∀ᶠ q : S × (Fin n → ℂ) in 𝓝 (p₀, 0),
      ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, E) ∞
        (fun q : S × (Fin n → ℂ) => g q.1 q.2) q ∧ (F q.1 q.2 ∈ L ↔ g q.1 q.2 = 0) ∧
      (F q.1 q.2 ∈ L → ∀ ζ, fibreDeriv F q.1 q.2 ζ ∈ T (F q.1 q.2) ↔
        fderiv ℝ (g q.1) q.2 ζ = 0) := by
  obtain ⟨c, hc, hxc, V, hV⟩ := hL _ hp
  obtain ⟨V', hV'⟩ := V.exists_isCompl
  let π : E →L[ℝ] E := (V'.projection V hV'.symm).toContinuousLinearMap
  have hπ (e : E) : π e = 0 ↔ e ∈ V := Submodule.projection_apply_eq_zero_iff hV'.symm
  have h0 : (p₀, (0 : Fin n → ℂ)).2 ∈ ball (0 : Fin n → ℂ) ρ := mem_ball_self hF.pos
  have hFc := (hF.contMDiffAt (p := p₀) h0).continuousAt
  rw [ContinuousAt, hF.apply_zero] at hFc
  have hcs := contMDiffOn_of_mem_maximalAtlas hc
  refine ⟨fun p z => π (c (F p z) - c (u p₀)), ?_⟩
  filter_upwards [hFc.eventually hV, hFc.eventually (c.open_source.eventually_mem hxc),
    (isOpen_ball.preimage continuous_snd).mem_nhds (show (p₀, (0 : Fin n → ℂ)) ∈ _ from h0)]
    with q h1 h2 h3
  have h4 := hF.contMDiffAt (p := q.1) h3
  have h5 := hcs.contMDiffAt (c.open_source.mem_nhds h2)
  refine ⟨π.contDiff.contMDiff.contMDiffAt.comp q ((h5.comp q h4).sub contMDiffAt_const),
    h1.1.trans (hπ _).symm, fun h6 ζ => (h1.2 h6 _).trans ((hπ _).symm.trans ?_)⟩
  have h7 := mdifferentiableAt_fibre (h4.mdifferentiableAt (by simp))
  have h8 := ((h5.mdifferentiableAt (by simp)).hasMFDerivAt.comp q.2 h7.hasMFDerivAt).hasFDerivAt
  have h9 := π.hasFDerivAt.comp q.2 (h8.sub_const (c (u p₀)))
  exact (congrArg (fun L : (Fin n → ℂ) →L[ℝ] E => L ζ = 0) h9.fderiv).symm.to_iff

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The projection to the summand keeps real vectors real, at the boundary. -/
theorem IsTangentSummand.im_proj_eq_zero {R : S → Set E} (h : IsTangentSummand u I R a b) {p : S}
    (hp : p ∈ (𝓡∂ 2).boundary S) {z : Fin n → ℂ} (hz : ∀ k, (z k).im = 0) (k : Fin n) :
    (a p (b p z) k).im = 0 :=
  h.im_eq_zero p hp _ (h.mem p hp z hz) k

/-- The real part of a vector of the summand is in the summand, at the boundary. -/
theorem IsTangentSummand.proj_re {R : S → Set E} (h : IsTangentSummand u I R a b) {p : S}
    (hp : p ∈ (𝓡∂ 2).boundary S) {z : Fin n → ℂ} (hz : a p (b p z) = z) :
    a p (b p fun k => ((z k).re : ℂ)) = fun k => ((z k).re : ℂ) := by
  have h1 := h.im_proj_eq_zero hp (z := fun k => ((z k).re : ℂ)) fun k => Complex.ofReal_im _
  have h2 := h.im_proj_eq_zero hp (z := fun k => ((z k).im : ℂ)) fun k => Complex.ofReal_im _
  have h3 : z = (fun k => ((z k).re : ℂ)) + Complex.I • fun k => ((z k).im : ℂ) :=
    funext fun k => by simpa [mul_comm] using (Complex.re_add_im (z k)).symm
  have h4 : a p (b p z) = a p (b p fun k => ((z k).re : ℂ)) +
      Complex.I • a p (b p fun k => ((z k).im : ℂ)) := by
    conv_lhs => rw [h3, map_add, map_add, h.map_smul, h.map_structure]
  refine funext fun k => Complex.ext ?_ ((h1 k).trans (Complex.ofReal_im _).symm)
  have h5 := congrArg Complex.re (congrFun (hz.symm.trans h4) k)
  simpa [h2 k] using h5.symm

/-- **Small functions near a boundary point** are real if they give points of the submanifold, and
then the real vectors are those that give tangent vectors of it. -/
theorem IsAddition.eventually_real [IsManifold (𝓡∂ 2) ∞ S] [FiniteDimensional ℝ E]
    (hF : IsAddition L u a b F ρ) (h : IsTangentSummand u I (fun p => T (u p)) a b)
    (hL : IsFlatSet L T) {p₀ : S} (hp : p₀ ∈ (𝓡∂ 2).boundary S) (hp' : u p₀ ∈ L)
    (hT : ∀ e, ∃! t : E × E, t.1 ∈ T (u p₀) ∧ t.2 ∈ T (u p₀) ∧ t.1 + I p₀ t.2 = e) :
    ∀ᶠ x : (Fin n → ℂ) × S in 𝓝 (0, p₀), x.2 ∈ (𝓡∂ 2).boundary S →
      (a x.2 (b x.2 x.1) = x.1 → F x.2 x.1 ∈ L → ∀ k, (x.1 k).im = 0) ∧
      ((∀ k, (x.1 k).im = 0) → ∀ ζ, a x.2 (b x.2 ζ) = ζ →
        (fibreDeriv F x.2 x.1 ζ ∈ T (F x.2 x.1) ↔ ∀ k, (ζ k).im = 0)) := by
  obtain ⟨g, hg⟩ := hF.exists_equations hL hp'
  let G (p : S) (z : Fin n → ℂ) : E × (Fin n → ℂ) := (g p z, z - a p (b p z))
  let ι : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
    .pi fun k => (Complex.I • Complex.ofRealCLM).comp (.proj k)
  have hG {q : S × (Fin n → ℂ)} (hq : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, E) ∞
      (fun q : S × (Fin n → ℂ) => g q.1 q.2) q) : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ))
        𝓘(ℝ, E × (Fin n → ℂ)) ∞ (fun q : S × (Fin n → ℂ) => G q.1 q.2) q :=
    hq.prodMk_space (contMDiffAt_snd.sub
      (((h.contMDiff_comp.comp contMDiff_fst).clm_apply contMDiff_snd) q))
  have hg' {q : S × (Fin n → ℂ)} (hq : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, E) ∞
      (fun q : S × (Fin n → ℂ) => g q.1 q.2) q) : HasFDerivAt (g q.1) (fderiv ℝ (g q.1) q.2) q.2 :=
    (mdifferentiableAt_fibre (hq.mdifferentiableAt (by simp))).differentiableAt.hasFDerivAt
  have hG' {q : S × (Fin n → ℂ)} (hq : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, E) ∞
      (fun q : S × (Fin n → ℂ) => g q.1 q.2) q) (ζ : Fin n → ℂ) :
      fderiv ℝ (G q.1) q.2 ζ = (fderiv ℝ (g q.1) q.2 ζ, ζ - a q.1 (b q.1 ζ)) :=
    congrArg (fun L : (Fin n → ℂ) →L[ℝ] E × (Fin n → ℂ) => L ζ) ((hg' hq).prodMk
      ((hasFDerivAt_id q.2).sub ((a q.1).comp (b q.1)).hasFDerivAt)).fderiv
  have hg0 := hg.self_of_nhds
  have hinj : Function.Injective ((fderiv ℝ (G p₀) 0).comp ι) := by
    refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((hG' hg0.1 (ι s)).symm.trans hs)
    let s' : Fin n → ℂ := fun k => s k
    have h3 : ι s = Complex.I • s' := rfl
    have h4 : b p₀ (ι s) ∈ T (u p₀) := by
      have h5 := (hg0.2.2 (by rwa [hF.apply_zero]) (ι s)).2 h1
      rwa [fibreDeriv, (hF.hasMFDerivAt p₀).mfderiv, hF.apply_zero] at h5
    have h5 : b p₀ s' ∈ T (u p₀) := h.mem p₀ hp s' fun k => Complex.ofReal_im _
    have h6 : (0 : E) ∈ T (u p₀) := by simpa using h.mem p₀ hp 0 fun k => Complex.zero_im
    rw [h3, h.map_smul] at h4
    have h7 : b p₀ s' = 0 := (congrArg Prod.snd ((hT (I p₀ (b p₀ s'))).unique
      (y₁ := (I p₀ (b p₀ s'), 0)) (y₂ := (0, b p₀ s')) ⟨h4, h6, by simp⟩ ⟨h6, h5, by simp⟩)).symm
    rw [sub_eq_zero, h3, h.map_smul, h7, map_zero, map_zero] at h2
    exact funext fun k => by simpa [s'] using congrFun h2 k
  obtain ⟨K, hK, hK'⟩ := LinearMap.exists_antilipschitzWith
    ((fderiv ℝ (G p₀) 0).comp ι).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
  obtain ⟨r, hr, h1⟩ := exists_approximatesLinearOn (hG hg0.1) (c := (2 * K)⁻¹) (by positivity)
  have h2 : ∀ᶠ q : S × (Fin n → ℂ) in 𝓝 (p₀, 0),
      Function.Injective ((fderiv ℝ (G q.1) q.2).comp ι) :=
    ((continuousAt_fderiv_fibre (hG hg0.1)).clm_comp continuousAt_const).eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)
  let re (z : Fin n → ℂ) : Fin n → ℂ := fun k => ((z k).re : ℂ)
  have hre (z : Fin n → ℂ) : z = re z + ι fun k => (z k).im :=
    funext fun k => by simpa [re, ι, mul_comm] using (Complex.re_add_im (z k)).symm
  have hs : Tendsto (fun x : (Fin n → ℂ) × S => (x.2, x.1)) (𝓝 (0, p₀)) (𝓝 (p₀, 0)) :=
    continuous_swap.tendsto _
  have hs' : Tendsto (fun x : (Fin n → ℂ) × S => (x.2, re x.1)) (𝓝 (0, p₀)) (𝓝 (p₀, 0)) := by
    have h3 : Continuous fun x : (Fin n → ℂ) × S => (x.2, re x.1) := by fun_prop
    have h4 := h3.tendsto (0, p₀)
    have h5 : re 0 = 0 := funext fun k => Complex.ofReal_zero
    rwa [h5] at h4
  have hr' : {q : S × (Fin n → ℂ) | q.2 ∈ ball 0 (min r ρ)} ∈ 𝓝 (p₀, (0 : Fin n → ℂ)) :=
    (isOpen_ball.preimage continuous_snd).mem_nhds (mem_ball_self (lt_min hr hF.pos))
  filter_upwards [hs.eventually hg.eventually_nhds, hs'.eventually hg, hs.eventually h2,
    (continuous_snd.tendsto ((0 : Fin n → ℂ), p₀)).eventually h1, hs hr', hs' hr']
    with ⟨z, p⟩ h3 h4 h5 h6 h7 h8 hpS
  refine ⟨fun hz hzL k => ?_, fun hz ζ hζ => ?_⟩
  · have h9 : F p (re z) ∈ L := hF.mem p hpS _ (ball_subset_ball (min_le_right _ _) h8)
      fun k => Complex.ofReal_im _
    have h10 : G p z = G p (re z) := by
      refine Prod.ext ((h3.self_of_nhds.2.1.1 hzL).trans (h4.2.1.1 h9).symm) ?_
      change z - a p (b p z) = re z - a p (b p (re z))
      rw [show a p (b p z) = z from hz, h.proj_re hpS hz, sub_self, sub_self]
    have h11 := h6 z (ball_subset_ball (min_le_left _ _) h7) (re z)
      (ball_subset_ball (min_le_left _ _) h8)
    set s : Fin n → ℝ := fun k => (z k).im
    rw [h10, sub_self, zero_sub, norm_neg, sub_eq_iff_eq_add'.2 (hre z)] at h11
    have h12 : ‖s‖ ≤ K * ‖fderiv ℝ (G p₀) 0 (ι s)‖ :=
      ((fderiv ℝ (G p₀) 0).comp ι).bound_of_antilipschitz hK' s
    have h13 : ‖ι s‖ ≤ ‖s‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => by
      simpa [ι] using norm_le_pi_norm s k
    have h14 : ‖s‖ ≤ 2⁻¹ * ‖s‖ := by
      refine h12.trans ((mul_le_mul_of_nonneg_left (h11.trans (mul_le_mul_of_nonneg_left h13
        (by positivity))) (by positivity)).trans_eq ?_)
      push_cast
      field_simp
    exact congrFun (norm_le_zero_iff.1 (by linarith)) k
  · have h9 (ξ : Fin n → ℂ) (hξ : ∀ k, (ξ k).im = 0) : fderiv ℝ (g p) z ξ = 0 := by
      have h10 : HasDerivAt (fun t : ℝ => z + t • ξ) ξ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add z
      have h11 : z + (0 : ℝ) • ξ = z := by simp
      have h12 := (h11.symm ▸ hg' h3.self_of_nhds.1 :
        HasFDerivAt (g p) (fderiv ℝ (g p) z) (z + (0 : ℝ) • ξ)).comp_hasDerivAt (0 : ℝ) h10
      have h13 : Tendsto (fun t : ℝ => (p, z + t • ξ)) (𝓝 0) (𝓝 (p, z)) := by
        have h14 : Continuous fun t : ℝ => (p, z + t • ξ) := by fun_prop
        simpa using h14.tendsto 0
      refine h12.unique ((hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq ?_)
      filter_upwards [h13.eventually h3, ((continuous_snd.tendsto (p, z)).comp h13).eventually
        (isOpen_ball.mem_nhds h7)] with t h14 h15
      exact h14.2.1.1 (hF.mem p hpS _ (ball_subset_ball (min_le_right _ _) h15) fun k => by
        simpa [hξ k] using hz k)
    have hzL : F p z ∈ L := hF.mem p hpS z (ball_subset_ball (min_le_right _ _) h7) hz
    refine (h3.self_of_nhds.2.2 hzL ζ).trans ⟨fun h10 k => ?_, h9 ζ⟩
    have h11 : fderiv ℝ (G p) z (ι fun k => (ζ k).im) = 0 := by
      refine (hG' h3.self_of_nhds.1 _).trans ?_
      rw [← sub_eq_iff_eq_add'.2 (hre ζ), map_sub, map_sub, map_sub, hζ, h.proj_re hpS hζ, sub_self]
      exact Prod.ext ((congrArg₂ (· - ·) h10 (h9 _ fun k => Complex.ofReal_im _)).trans
        (sub_self 0)) rfl
    exact congrFun ((injective_iff_map_eq_zero _).1 h5 _ h11) k

/-- **The maps near a given one come from small functions.** -/
theorem IsAddition.exists_function [BorderedRiemannSurface S] [CompactSpace S]
    [FiniteDimensional ℝ E] (hF : IsAddition L u a b F ρ)
    (h : IsTangentSummand u I (fun p => T (u p)) a b) (hL : IsFlatSet L T)
    (hb : MapsTo u ((𝓡∂ 2).boundary S) L)
    (hT : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ e, ∃! t : E × E, t.1 ∈ T (u p) ∧ t.2 ∈ T (u p) ∧
      t.1 + I p t.2 = e) :
    ∃ r > 0, r ≤ ρ ∧
      (∀ p, ∀ z ∈ ball (0 : Fin n → ℂ) r, ∀ z' ∈ ball (0 : Fin n → ℂ) r, a p (b p z) = z →
        a p (b p z') = z' → F p z = F p z' → z = z') ∧
      (∀ p ∈ (𝓡∂ 2).boundary S, ∀ z ∈ ball (0 : Fin n → ℂ) r, (∀ k, (z k).im = 0) →
        ∀ ζ, a p (b p ζ) = ζ → (fibreDeriv F p z ζ ∈ T (F p z) ↔ ∀ k, (ζ k).im = 0)) ∧
      ∀ z₀ : C(S, Fin n → ℂ), ‖z₀‖ < r → (∀ p, a p (b p (z₀ p)) = z₀ p) → ∀ ε > 0,
        ∃ D ∈ 𝓝ˢ (range fun p => (p, F p (z₀ p))), ∀ w, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w →
          MapsTo w ((𝓡∂ 2).boundary S) L → (∀ p, (p, w p) ∈ D) →
            ∃ z : C(S, Fin n → ℂ), ⇑z ∈ realFunctions S n ∧ ‖z - z₀‖ < ε ∧
              ∀ p, a p (b p (z p)) = z p ∧ F p (z p) = w p := by
  have h1 : ∀ᶠ x : (Fin n → ℂ) × (Fin n → ℂ) in 𝓝 (0, 0), ∀ p ∈ (univ : Set S),
      a p (b p x.1) = x.1 → a p (b p x.2) = x.2 → F p x.1 = F p x.2 → x.1 = x.2 :=
    isCompact_univ.eventually_forall_of_forall_eventually fun p _ =>
      hF.eventually_eq_of_eq h (q₀ := (p, 0)) (mem_ball_self hF.pos) (by simp)
  have h2 : ∀ᶠ z : Fin n → ℂ in 𝓝 0, ∀ p ∈ (𝓡∂ 2).boundary S, p ∈ (𝓡∂ 2).boundary S →
      (a p (b p z) = z → F p z ∈ L → ∀ k, (z k).im = 0) ∧
      ((∀ k, (z k).im = 0) → ∀ ζ, a p (b p ζ) = ζ →
        (fibreDeriv F p z ζ ∈ T (F p z) ↔ ∀ k, (ζ k).im = 0)) :=
    ((𝓡∂ 2).isClosed_boundary (M := S) (n := 1)
      (by simp)).isCompact.eventually_forall_of_forall_eventually fun p hp =>
        hF.eventually_real h hL hp (hb hp) (hT p hp)
  obtain ⟨r₁, hr₁, h3⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨r₂, hr₂, h4⟩ := Metric.eventually_nhds_iff_ball.1 h2
  set r := min ρ (min r₁ r₂)
  have hr : 0 < r := lt_min hF.pos (lt_min hr₁ hr₂)
  have hrρ : ball (0 : Fin n → ℂ) r ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have hrr : ball (0 : Fin n → ℂ) r ⊆ ball 0 r₂ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have h5 (p : S) (z : Fin n → ℂ) (hz : z ∈ ball (0 : Fin n → ℂ) r) (z' : Fin n → ℂ)
      (hz' : z' ∈ ball (0 : Fin n → ℂ) r) : a p (b p z) = z → a p (b p z') = z' →
        F p z = F p z' → z = z' := by
    refine h3 (z, z') ?_ p (mem_univ p)
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz,
      ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz'⟩
  refine ⟨r, hr, min_le_left _ _, h5, fun p hp z hz => (h4 z (hrr hz) p hp hp).2,
    fun z₀ hz₀ hz₀' ε hε => ?_⟩
  have hδ : 0 < min ε (r - ‖z₀‖) := lt_min hε (sub_pos.2 hz₀)
  refine ⟨{x | ∃ z ∈ ball (z₀ x.1) (min ε (r - ‖z₀‖)), a x.1 (b x.1 z) = z ∧ F x.1 z = x.2},
    mem_nhdsSet_iff_forall.2 ?_, fun w hw hwL hwD => ?_⟩
  · rintro _ ⟨p, rfl⟩
    have h6 : z₀ p ∈ ball (0 : Fin n → ℂ) ρ :=
      hrρ (mem_ball_zero_iff.2 ((z₀.norm_coe_le_norm p).trans_lt hz₀))
    filter_upwards [hF.eventually_exists_eq h (q₀ := (p, z₀ p)) h6 (hz₀' p) (half_pos hδ),
      ((z₀.continuous.comp continuous_fst).tendsto (p, F p (z₀ p))).eventually
        (ball_mem_nhds _ (half_pos hδ))] with x ⟨z, hz, hz'⟩ hx
    refine ⟨z, ?_, hz'⟩
    have h7 := dist_triangle_right z (z₀ x.1) (z₀ p)
    exact h7.trans_lt ((add_lt_add hz hx).trans_eq (add_halves _))
  · choose z hz hz' hzw using hwD
    have hball {x y : Fin n → ℂ} {s : ℝ} (hs : s ≤ r - ‖y‖) (hx : x ∈ ball y s) :
        x ∈ ball (0 : Fin n → ℂ) r :=
      ball_subset_ball' (by rwa [dist_zero_right, ← le_sub_iff_add_le]) hx
    have h6 (p : S) : z p ∈ ball (0 : Fin n → ℂ) r :=
      hball ((min_le_right _ _).trans (sub_le_sub_left (z₀.norm_coe_le_norm p) r)) (hz p)
    have h7 : Continuous z := by
      refine continuous_iff_continuousAt.2 fun p => Metric.tendsto_nhds.2 fun η hη => ?_
      have h8 : 0 < min η (r - ‖z p‖) := lt_min hη (sub_pos.2 (mem_ball_zero_iff.1 (h6 p)))
      have h9 : Tendsto (fun q => (q, w q)) (𝓝 p) (𝓝 (p, F p (z p))) := by
        rw [hzw]
        exact (continuous_id.prodMk hw.continuous).tendsto p
      filter_upwards [h9.eventually (hF.eventually_exists_eq h (q₀ := (p, z p)) (hrρ (h6 p)) (hz' p)
        h8)] with q ⟨z', hq, hq', hqw⟩
      rw [h5 q _ (h6 q) z' (hball (min_le_right _ _) hq) (hz' q) hq' ((hzw q).trans hqw.symm)]
      exact hq.trans_le (min_le_left _ _)
    have h8 := hF.contMDiff_of_contMDiff h h7 (fun p => hrρ (h6 p)) hz'
      (by simpa only [hzw] using hw)
    refine ⟨⟨z, h7⟩, ⟨h8, fun p hp => (h4 _ (hrr (h6 p)) p hp hp).1 (hz' p) ?_⟩, ?_,
      fun p => ⟨hz' p, hzw p⟩⟩
    · exact (hzw p).symm ▸ hwL hp
    · exact (ContinuousMap.norm_lt_iff _ hε).2 fun p =>
        (mem_ball_iff_norm.1 (hz p)).trans_le (min_le_left _ _)

end BareCurves
