/-
Convergence with all derivatives, and families of forms applied to families of functions.
-/
import Canon.Lemmas.Analysis.SmoothDualFamily
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Convergence with all derivatives

A sequence of real functions converges with all derivatives when each iterated derivative
converges locally uniformly.  Forms that converge with all derivatives in a parameter on each
function, applied to functions that converge with all derivatives, converge with all derivatives.

## Main definitions and results

* `SmoothFamily.TendstoJets`: convergence with all derivatives.
* `SmoothFamily.eventually_norm_iteratedFDeriv_comp_sub_lt`: substitution of a smooth map.
* `SmoothFamily.tendstoJets_apply_family`: forms applied to functions.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace SmoothFamily

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {f g : ℕ → T → ℝ} {f₀ g₀ : T → ℝ}

/-- Every iterated derivative converges locally uniformly. -/
def TendstoJets (f : ℕ → T → ℝ) (f₀ : T → ℝ) : Prop :=
  ∀ i : ℕ, TendstoLocallyUniformly (fun j => iteratedFDeriv ℝ i (f j)) (iteratedFDeriv ℝ i f₀) atTop

/-- Convergence with all derivatives by bounds near each point. -/
theorem tendstoJets_iff :
    TendstoJets f f₀ ↔ ∀ (i : ℕ) (x₀ : T), ∀ ε > 0, ∃ U ∈ 𝓝 x₀, ∀ᶠ j in atTop, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ i (f j) x - iteratedFDeriv ℝ i f₀ x‖ < ε := by
  simp only [TendstoJets, Metric.tendstoLocallyUniformly_iff, dist_comm (iteratedFDeriv ℝ _ f₀ _),
    dist_eq_norm]
  exact forall_congr' fun i => ⟨fun h x ε hε => h ε hε x, fun h ε hε x => h x ε hε⟩

/-- The derivatives converge uniformly on compact sets. -/
theorem TendstoJets.eventually_norm_sub_lt [FiniteDimensional ℝ T] (h : TendstoJets f f₀)
    {C : Set T} (hC : IsCompact C) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ i ≤ N, ∀ x ∈ C,
      ‖iteratedFDeriv ℝ i (f j) x - iteratedFDeriv ℝ i f₀ x‖ < ε := by
  have h1 : ∀ i, ∀ᶠ j in atTop, ∀ x ∈ C,
      ‖iteratedFDeriv ℝ i (f j) x - iteratedFDeriv ℝ i f₀ x‖ < ε := fun i => by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      (tendstoLocallyUniformly_iff_forall_isCompact.1 (h i) C hC) ε hε] with j hj x hx
    rw [← dist_eq_norm, dist_comm]
    exact hj x hx
  filter_upwards [(Finset.eventually_all (Finset.range (N + 1))).2 fun i _ => h1 i]
    with j hj i hi
  exact hj i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- Sums converge. -/
theorem TendstoJets.sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → T → ℝ} {F₀ : ι → T → ℝ}
    (hF : ∀ a ∈ s, ∀ j, ContDiff ℝ ∞ (F a j)) (hF₀ : ∀ a ∈ s, ContDiff ℝ ∞ (F₀ a))
    (h : ∀ a ∈ s, TendstoJets (F a) (F₀ a)) :
    TendstoJets (fun j x => ∑ a ∈ s, F a j x) fun x => ∑ a ∈ s, F₀ a x := by
  refine tendstoJets_iff.2 fun i x₀ ε hε => ?_
  choose! U hU hev using fun a (ha : a ∈ s) =>
    tendstoJets_iff.1 (h a ha) i x₀ (ε / (s.card + 1)) (by positivity)
  refine ⟨⋂ a ∈ s, U a, (biInter_finset_mem s).2 hU, ?_⟩
  filter_upwards [(Finset.eventually_all s).2 hev] with j hj x hx
  have hi : (i : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  rw [iteratedFDeriv_fun_sum_apply fun a ha => ((hF a ha j).of_le hi).contDiffAt,
    iteratedFDeriv_fun_sum_apply fun a ha => ((hF₀ a ha).of_le hi).contDiffAt,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum fun a ha =>
    (hj a ha x (mem_iInter₂.1 hx a ha)).le).trans_lt ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-- Substitution of a smooth map, for convergence along that map near a point. -/
theorem eventually_norm_iteratedFDeriv_comp_sub_lt (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hf₀ : ContDiff ℝ ∞ f₀) {G : P → T} (hG : ContDiff ℝ ∞ G) {x₀ : P}
    (h : ∀ l : ℕ, ∀ δ > 0, ∃ U ∈ 𝓝 x₀, ∀ᶠ j in atTop, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ l (f j) (G x) - iteratedFDeriv ℝ l f₀ (G x)‖ < δ) (i : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ U ∈ 𝓝 x₀, ∀ᶠ j in atTop, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ i (fun x => f j (G x)) x - iteratedFDeriv ℝ i (fun x => f₀ (G x)) x‖ <
        ε := by
  let D : ℝ := ∑ l ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ l G x₀‖ + 2
  have hl : ∀ l : ℕ, (l : ℕ∞ω) ≤ ∞ := fun l => by exact_mod_cast le_top
  have hD2 : 2 ≤ D := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  let δ : ℝ := ε / (2 * ((i.factorial : ℝ) * D ^ i))
  have hδ : 0 < δ := by positivity
  choose U hU hev using fun l => h l δ hδ
  have hGb : ∀ᶠ x in 𝓝 x₀, ∀ l ∈ Finset.range (i + 1),
      ‖iteratedFDeriv ℝ l G x‖ ≤ D ∧ x ∈ U l := by
    refine (Finset.eventually_all _).2 fun l hl' =>
      (((hG.continuous_iteratedFDeriv (hl l)).norm.tendsto x₀).eventually
        (eventually_le_nhds ?_)).and (hU l)
    have : ‖iteratedFDeriv ℝ l G x₀‖ ≤ D - 2 := by
      simp only [D, add_sub_cancel_right]
      exact Finset.single_le_sum (f := fun l => ‖iteratedFDeriv ℝ l G x₀‖)
        (fun _ _ => norm_nonneg _) hl'
    linarith
  refine ⟨_, hGb, ?_⟩
  filter_upwards [(Finset.eventually_all (Finset.range (i + 1))).2 fun l _ => hev l] with j hj x hx
  have e := iteratedFDeriv_sub_apply (((hf j).comp hG).contDiffAt.of_le (hl i) : ContDiffAt ℝ i _ x)
    ((hf₀.comp hG).contDiffAt.of_le (hl i))
  have h' := norm_iteratedFDeriv_comp_le (g := f j - f₀) (f := G) ((hf j).sub hf₀) hG (hl i) x
    (C := δ) (D := D) (fun l hl' => by
      have hm := Finset.mem_range.2 (Nat.lt_succ_of_le hl')
      rw [iteratedFDeriv_sub_apply ((hf j).contDiffAt.of_le (hl l))
        (hf₀.contDiffAt.of_le (hl l))]
      exact (hj l hm _ (hx l hm).2).le)
    fun l h1 hl' => ((hx l (Finset.mem_range.2 (Nat.lt_succ_of_le hl'))).1).trans
      (le_self_pow₀ (by linarith) (by omega))
  show ‖iteratedFDeriv ℝ i (f j ∘ G) x - iteratedFDeriv ℝ i (f₀ ∘ G) x‖ < ε
  rw [← e]
  refine lt_of_le_of_lt h' ?_
  simp only [δ]
  rw [show (i.factorial : ℝ) * (ε / (2 * ((i.factorial : ℝ) * D ^ i))) * D ^ i = ε / 2 by
    field_simp]
  linarith

/-- Directional derivatives converge. -/
theorem TendstoJets.fderiv_apply (h : TendstoJets f f₀) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hf₀ : ContDiff ℝ ∞ f₀) (v : T) :
    TendstoJets (fun j x => fderiv ℝ (f j) x v) fun x => fderiv ℝ f₀ x v := by
  refine tendstoJets_iff.2 fun i x₀ ε hε => ?_
  obtain ⟨U, hU, hev⟩ := tendstoJets_iff.1 h (i + 1) x₀ (ε / (‖v‖ + 1)) (by positivity)
  refine ⟨U, hU, hev.mono fun j hj x hx => ?_⟩
  have hd : ∀ {u : T → ℝ}, ContDiff ℝ ∞ u → DifferentiableAt ℝ (iteratedFDeriv ℝ i u) x :=
    fun hu => ((hu.iteratedFDeriv_right (m := ∞) (by exact_mod_cast le_top)).differentiable
      (by simp)) x
  have hn : ‖fderiv ℝ (iteratedFDeriv ℝ i (f j)) x - fderiv ℝ (iteratedFDeriv ℝ i f₀) x‖ =
      ‖iteratedFDeriv ℝ (i + 1) (f j) x - iteratedFDeriv ℝ (i + 1) f₀ x‖ := by
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      Function.comp_apply]
    exact (by
      rw [← LinearIsometryEquiv.norm_map
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => T) ℝ).symm]
      exact congrArg norm (LinearIsometryEquiv.map_sub _ _ _))
  rw [← fderiv_iteratedFDeriv_apply (hf j), ← fderiv_iteratedFDeriv_apply hf₀,
    ← _root_.sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ v).trans_lt ?_
  rw [hn]
  refine (mul_le_mul_of_nonneg_right (hj x hx).le (norm_nonneg v)).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg v]

/-- Continuous multilinear forms are bounded by their values on a basis. -/
theorem exists_norm_sub_le_basis [FiniteDimensional ℝ T] (i : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ F G : ContinuousMultilinearMap ℝ (fun _ : Fin i => T) ℝ,
      ‖F - G‖ ≤ K * ‖fun v : Fin i → Fin (Module.finrank ℝ T) =>
        F (fun l => Module.finBasis ℝ T (v l)) - G (fun l => Module.finBasis ℝ T (v l))‖ := by
  let b := Module.finBasis ℝ T
  let Φ : ContinuousMultilinearMap ℝ (fun _ : Fin i => T) ℝ →ₗ[ℝ]
      (Fin i → Fin (Module.finrank ℝ T)) → ℝ :=
    { toFun := fun F v => F fun l => b (v l)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective Φ := fun F G he => by
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    exact Module.Basis.ext_multilinear (fun _ => b) fun v => congrFun he v
  have hfd : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin i => T) ℝ) :=
    FiniteDimensional.of_injective Φ hinj
  obtain ⟨K, hK, hKΦ⟩ := Φ.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨K, NNReal.coe_pos.2 hK, fun F G => ?_⟩
  have h := hKΦ.le_mul_dist F G
  rw [dist_eq_norm, dist_eq_norm] at h
  exact h

/-- It suffices that the values of the derivatives converge. -/
theorem tendstoJets_of_apply [FiniteDimensional ℝ T]
    (h : ∀ (i : ℕ) (m : Fin i → T), TendstoLocallyUniformly
      (fun j x => iteratedFDeriv ℝ i (f j) x m) (fun x => iteratedFDeriv ℝ i f₀ x m) atTop) :
    TendstoJets f f₀ := by
  refine tendstoJets_iff.2 fun i x₀ ε hε => ?_
  obtain ⟨K, hK, hb⟩ := exists_norm_sub_le_basis (T := T) i
  choose U hU hev using fun v : Fin i → Fin (Module.finrank ℝ T) =>
    Metric.tendstoLocallyUniformly_iff.1 (h i fun l => Module.finBasis ℝ T (v l)) (ε / K)
      (div_pos hε hK) x₀
  refine ⟨⋂ v, U v, iInter_mem.2 hU, ?_⟩
  filter_upwards [eventually_all.2 hev] with j hj x hx
  refine (hb _ _).trans_lt ?_
  rw [← lt_div_iff₀' hK, pi_norm_lt_iff (div_pos hε hK)]
  intro v
  rw [← dist_eq_norm, dist_comm]
  exact hj v x (mem_iInter.1 hx v)

/-- The derivatives of the slices of a smooth function are continuous in both variables. -/
theorem continuous_iteratedFDeriv_slice {S : T × P → ℝ} (hS : ContDiff ℝ ∞ S) (i : ℕ) :
    Continuous fun p : T × P => iteratedFDeriv ℝ i (fun y => S (p.1, y)) p.2 := by
  have e : ∀ p : T × P, iteratedFDeriv ℝ i (fun y => S (p.1, y)) p.2 =
      ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin i => ContinuousLinearMap.inr ℝ T P) (iteratedFDeriv ℝ i S p) := by
    rintro ⟨σ, x⟩
    have e' : (fun y => S (σ, y)) =
        (fun z => S ((σ, 0) + z)) ∘ ContinuousLinearMap.inr ℝ T P := by
      funext y; simp
    have hS' : ContDiff ℝ ∞ fun z : T × P => S ((σ, 0) + z) :=
      hS.comp (contDiff_const.add contDiff_id)
    rw [e', (ContinuousLinearMap.inr ℝ T P).iteratedFDeriv_comp_right (n := ∞) hS' x
      (by exact_mod_cast le_top), iteratedFDeriv_comp_add_left']
    simp
  simp only [e]
  exact (ContinuousLinearMap.continuous _).comp
    (hS.continuous_iteratedFDeriv (m := i) (WithTop.coe_le_coe.2 le_top))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {χ : X → ℝ}
  [FiniteDimensional ℝ T] [FiniteDimensional ℝ X]

/-- The values of the forms on the functions converge locally uniformly. -/
theorem tendstoLocallyUniformly_apply_family (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {Λ : ℕ → T → (X → ℝ) → ℝ} {Λ₀ : T → (X → ℝ) → ℝ}
    (hΛ : ∀ j, IsSmoothDualFamily χ (Λ j)) (hΛ₀ : IsSmoothDualFamily χ Λ₀)
    (hlim : ∀ h, ContDiff ℝ ∞ h → TendstoJets (fun j τ => Λ j τ h) fun τ => Λ₀ τ h)
    {S : ℕ → T × X → ℝ} {S₀ : T × X → ℝ} (hS : ∀ j, ContDiff ℝ ∞ (S j)) (hS₀ : ContDiff ℝ ∞ S₀)
    (hSlim : TendstoJets S S₀) :
    TendstoLocallyUniformly (fun j τ => Λ j τ fun x => S j (τ, x))
      (fun τ => Λ₀ τ fun x => S₀ (τ, x)) atTop := by
  refine Metric.tendstoLocallyUniformly_iff.2 fun ε hε τ₀ => ?_
  let B := Metric.closedBall τ₀ (1 : ℝ)
  have hB : IsCompact B := isCompact_closedBall τ₀ 1
  have hsl : ∀ {u : T × X → ℝ}, ContDiff ℝ ∞ u → ∀ σ, ContDiff ℝ ∞ fun x => u (σ, x) :=
    fun hu σ => hu.comp (contDiff_const.prodMk contDiff_id)
  have hunif : ∀ h, ContDiff ℝ ∞ h →
      TendstoUniformlyOn (fun j τ => Λ j τ h) (fun τ => Λ₀ τ h) atTop B := fun h hh => by
    refine Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_
    filter_upwards [(hlim h hh).eventually_norm_sub_lt hB 0 hη] with j hj τ hτ
    have h' := hj 0 le_rfl τ hτ
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, ← dist_eq_norm, LinearIsometryEquiv.dist_map] at h'
    rwa [dist_comm]
  -- a common order
  obtain ⟨N, K, hK, hb⟩ := JetBoundedForm.exists_uniform_bound
    (H := fun q : ℕ × B => Λ q.1 q.2) hχ hc
    (fun q => ((hΛ q.1).isSmoothDual q.2).map_add) (fun q => ((hΛ q.1).isSmoothDual q.2).map_smul)
    (fun q => (hΛ q.1).apply_cutoff q.2) (fun q => ((hΛ q.1).isSmoothDual q.2).exists_bound)
    fun h hh => by
      obtain ⟨J, hJ⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hunif h hh) 1 one_pos)
      obtain ⟨c₀, hc₀⟩ := hB.exists_bound_of_continuousOn
        (hΛ₀.contDiff_apply h hh).continuous.continuousOn
      choose c hcj using fun j => hB.exists_bound_of_continuousOn
        ((hΛ j).contDiff_apply h hh).continuous.continuousOn
      have hc0 : ∀ a, 0 ≤ c a := fun a =>
        (norm_nonneg _).trans (hcj a τ₀ (Metric.mem_closedBall_self zero_le_one))
      refine ⟨|c₀| + 1 + ∑ j ∈ Finset.range J, c j, fun ⟨j, τ, hτ⟩ => ?_⟩
      rcases lt_or_ge j J with hj | hj
      · calc |Λ j τ h| ≤ c j := hcj j τ hτ
          _ ≤ ∑ j ∈ Finset.range J, c j :=
            Finset.single_le_sum (fun a _ => hc0 a) (Finset.mem_range.2 hj)
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
      · have h1 := hJ j hj τ hτ
        rw [Real.dist_eq, abs_sub_comm] at h1
        have h2 : |Λ₀ τ h| ≤ |c₀| := (hc₀ τ hτ).trans (le_abs_self _)
        have h3 := abs_sub_abs_le_abs_sub (Λ j τ h) (Λ₀ τ h)
        have h4 : 0 ≤ ∑ j ∈ Finset.range J, c j := Finset.sum_nonneg fun a _ => hc0 a
        show |Λ j τ h| ≤ _
        linarith
  let η : ℝ := ε / (4 * (K + 1))
  have hη : 0 < η := by positivity
  have hKη : K * η ≤ ε / 4 := by
    simp only [η]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hnear : ∀ τ ∈ B, ∀ j, ∀ {u u' : X → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ u' →
      (∀ i ≤ N, ∀ x ∈ tsupport χ, ‖iteratedFDeriv ℝ i u x - iteratedFDeriv ℝ i u' x‖ ≤ η) →
        |Λ j τ u - Λ j τ u'| ≤ ε / 4 := fun τ hτ j u u' hu hu' hd => by
    have hm := ((hΛ j).isSmoothDual τ).map_add _ _ hu' (hu.sub hu')
    rw [show (u' + fun x => u x - u' x) = u from add_sub_cancel u' u] at hm
    rw [hm, add_sub_cancel_left]
    refine (hb (j, ⟨τ, hτ⟩) _ (hu.sub hu') η hη.le fun i hi x hx => ?_).trans hKη
    rw [fun_iteratedFDeriv_sub_apply (hu.contDiffAt.of_le (by exact_mod_cast le_top))
      (hu'.contDiffAt.of_le (by exact_mod_cast le_top))]
    exact hd i hi x hx
  -- the slices of the limit near the point
  have h1 : ∀ᶠ σ in 𝓝 τ₀, ∀ i ∈ Finset.range (N + 1), ∀ x ∈ tsupport χ,
      ‖iteratedFDeriv ℝ i (fun y => S₀ (σ, y)) x - iteratedFDeriv ℝ i (fun y => S₀ (τ₀, y)) x‖ ≤
        η := by
    refine (Finset.eventually_all _).2 fun i _ => hc.eventually_forall_of_forall_eventually
      fun x _ => ?_
    have hcd : Continuous fun p : T × X => ‖iteratedFDeriv ℝ i (fun y => S₀ (p.1, y)) p.2 -
        iteratedFDeriv ℝ i (fun y => S₀ (τ₀, y)) p.2‖ :=
      ((continuous_iteratedFDeriv_slice hS₀ i).sub ((continuous_iteratedFDeriv_slice hS₀ i).comp
        (continuous_const.prodMk continuous_snd))).norm
    exact (hcd.tendsto (τ₀, x)).eventually (Iic_mem_nhds (by simp [hη]))
  have h2 : ∀ᶠ σ in 𝓝 τ₀, |(Λ₀ σ fun x => S₀ (σ, x)) - Λ₀ τ₀ fun x => S₀ (τ₀, x)| < ε / 8 := by
    have hct : Continuous fun σ : T => Λ₀ σ fun x => S₀ (σ, x) :=
      (hΛ₀.continuous_apply_family hχ hc hS₀).comp (continuous_id.prodMk continuous_id)
    filter_upwards [(hct.tendsto τ₀).eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 8))]
      with σ hσ
    exact hσ
  have h3 : ∀ᶠ σ in 𝓝 τ₀, |(Λ₀ σ fun x => S₀ (τ₀, x)) - Λ₀ τ₀ fun x => S₀ (τ₀, x)| < ε / 8 := by
    filter_upwards [((hΛ₀.contDiff_apply _ (hsl hS₀ τ₀)).continuous.tendsto τ₀).eventually
      (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 8))] with σ hσ
    exact hσ
  refine ⟨_, ((h1.and h2).and h3).and (Metric.closedBall_mem_nhds τ₀ one_pos), ?_⟩
  filter_upwards [hSlim.eventually_norm_sub_lt (hB.prod hc) N hη,
    Metric.tendstoUniformlyOn_iff.1 (hunif _ (hsl hS₀ τ₀)) (ε / 4) (by linarith)] with j hj hjΛ τ hτ
  obtain ⟨⟨⟨hσ, hτ2⟩, hτ3⟩, hτB⟩ := hτ
  have hA := hnear τ hτB j (hsl (hS j) τ) (hsl hS₀ τ) fun i hi x hx => by
    have hi' : (i : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    rw [← iteratedFDeriv_sub_apply ((hsl (hS j) τ).contDiffAt.of_le hi')
      ((hsl hS₀ τ).contDiffAt.of_le hi')]
    refine (JetBoundedForm.norm_iteratedFDeriv_slice_le ((hS j).sub hS₀) τ x i).trans ?_
    rw [fun_iteratedFDeriv_sub_apply ((hS j).contDiffAt.of_le hi') (hS₀.contDiffAt.of_le hi')]
    exact (hj i hi (τ, x) ⟨hτB, hx⟩).le
  have hB' := hnear τ hτB j (hsl hS₀ τ) (hsl hS₀ τ₀) fun i hi x hx =>
    hσ i (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) x hx
  have hC := hjΛ τ hτB
  rw [Real.dist_eq] at hC ⊢
  rw [abs_le] at hA hB'
  rw [abs_lt] at hτ2 hτ3 hC ⊢
  constructor <;> linarith

/-- **Forms applied to functions converge with all derivatives.** -/
theorem tendstoJets_apply_family (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {Λ : ℕ → T → (X → ℝ) → ℝ} {Λ₀ : T → (X → ℝ) → ℝ}
    (hΛ : ∀ j, IsSmoothDualFamily χ (Λ j)) (hΛ₀ : IsSmoothDualFamily χ Λ₀)
    (hlim : ∀ h, ContDiff ℝ ∞ h → TendstoJets (fun j τ => Λ j τ h) fun τ => Λ₀ τ h)
    {S : ℕ → T × X → ℝ} {S₀ : T × X → ℝ} (hS : ∀ j, ContDiff ℝ ∞ (S j)) (hS₀ : ContDiff ℝ ∞ S₀)
    (hSlim : TendstoJets S S₀) :
    TendstoJets (fun j τ => Λ j τ fun x => S j (τ, x)) fun τ => Λ₀ τ fun x => S₀ (τ, x) := by
  have hdiag : ∀ {L : T → (X → ℝ) → ℝ}, IsSmoothDualFamily χ L → ∀ {u : T × X → ℝ},
      ContDiff ℝ ∞ u → ContDiff ℝ ∞ fun τ => L τ fun x => u (τ, x) := fun hL _ hu =>
    (hL.contDiff_apply_family hχ hc hu).comp (contDiff_id.prodMk contDiff_id)
  have hdu : ∀ {u : T × X → ℝ}, ContDiff ℝ ∞ u → ∀ v : T,
      ContDiff ℝ ∞ fun p => fderiv ℝ u p (v, 0) := fun hu _ =>
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  -- the derivative of a form on a function of the same parameter
  have hder : ∀ {L : T → (X → ℝ) → ℝ}, IsSmoothDualFamily χ L → ∀ {u : T × X → ℝ},
      ContDiff ℝ ∞ u → ∀ (v τ : T), fderiv ℝ (fun τ => L τ fun x => u (τ, x)) τ v =
        fderiv ℝ (fun τ' => L τ' fun x => u (τ, x)) τ v +
          L τ fun x => fderiv ℝ u (τ, x) (v, 0) := fun {L} hL {u} hu v τ => by
    let G : T × T → ℝ := fun q => L q.1 fun x => u (q.2, x)
    have hG : DifferentiableAt ℝ G (τ, τ) :=
      (hL.contDiff_apply_family hχ hc hu).differentiable (by simp) _
    obtain ⟨N, K, hK, hb⟩ := hL.exists_bound hχ hc (isCompact_singleton (x := τ))
    obtain ⟨φ, hφ, hd⟩ := JetBoundedForm.hasFDerivAt_apply_family hc hK
      (hL.isSmoothDual τ).map_add (hL.isSmoothDual τ).map_smul (hb τ rfl) hu τ
    have h0 := HasFDerivAt.comp (f := fun σ : T => (σ, σ)) τ hG.hasFDerivAt
      ((hasFDerivAt_id τ).prodMk (hasFDerivAt_id τ))
    have h1 := HasFDerivAt.comp (f := fun σ : T => (σ, τ)) τ hG.hasFDerivAt
      ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const τ τ))
    have h2 := HasFDerivAt.comp (f := fun σ : T => (τ, σ)) τ hG.hasFDerivAt
      ((hasFDerivAt_const τ τ).prodMk (hasFDerivAt_id τ))
    have e0 : fderiv ℝ (fun τ => L τ fun x => u (τ, x)) τ v = fderiv ℝ G (τ, τ) (v, v) :=
      congrArg (fun D : T →L[ℝ] ℝ => D v) h0.fderiv
    have e1 : fderiv ℝ (fun τ' => L τ' fun x => u (τ, x)) τ v = fderiv ℝ G (τ, τ) (v, 0) :=
      congrArg (fun D : T →L[ℝ] ℝ => D v) h1.fderiv
    have e2 : φ v = fderiv ℝ G (τ, τ) (0, v) :=
      congrArg (fun D : T →L[ℝ] ℝ => D v) (hd.unique h2)
    rw [e0, e1, ← hφ, e2, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine tendstoJets_of_apply fun i m => ?_
  induction i generalizing Λ Λ₀ S S₀ with
  | zero =>
    simpa [iteratedFDeriv_zero_apply] using
      tendstoLocallyUniformly_apply_family hχ hc hΛ hΛ₀ hlim hS hS₀ hSlim
  | succ i ih =>
    let v := m 0
    have hA := ih (fun j => (hΛ j).fderiv_apply hχ hc v) (hΛ₀.fderiv_apply hχ hc v)
      (fun h hh => (hlim h hh).fderiv_apply (fun j => (hΛ j).contDiff_apply h hh)
        (hΛ₀.contDiff_apply h hh) v) hS hS₀ hSlim (Fin.tail m)
    have hB := ih hΛ hΛ₀ hlim (fun j => hdu (hS j) v) (hdu hS₀ v)
      (hSlim.fderiv_apply hS hS₀ (v, (0 : X))) (Fin.tail m)
    have hi : (i : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have e : ∀ {L : T → (X → ℝ) → ℝ}, IsSmoothDualFamily χ L → ∀ {u : T × X → ℝ},
        ContDiff ℝ ∞ u → ∀ τ, iteratedFDeriv ℝ (i + 1) (fun τ => L τ fun x => u (τ, x)) τ m =
          iteratedFDeriv ℝ i
              (fun τ => fderiv ℝ (fun τ' => L τ' fun x => u (τ, x)) τ v) τ (Fin.tail m) +
            iteratedFDeriv ℝ i
              (fun τ => L τ fun x => fderiv ℝ u (τ, x) (v, 0)) τ (Fin.tail m) := fun hL _ hu τ => by
      rw [iteratedFDeriv_succ_apply_left, fderiv_iteratedFDeriv_apply (hdiag hL hu),
        funext fun τ => hder hL hu v τ,
        fun_iteratedFDeriv_add_apply
          ((hdiag (hL.fderiv_apply hχ hc v) hu).contDiffAt.of_le hi)
          ((hdiag hL (hdu hu v)).contDiffAt.of_le hi),
        add_apply]
    convert hA.add hB using 1
    · exact funext fun j => funext (e (hΛ j) (hS j))
    · exact funext (e hΛ₀ hS₀)

end SmoothFamily
