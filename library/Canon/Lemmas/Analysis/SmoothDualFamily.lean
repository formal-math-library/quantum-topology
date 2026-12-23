/-
Smooth families of distributions with compact support, applied to smooth families of functions.
-/
import Canon.Lemmas.Analysis.JetBoundedForm
import Canon.Lemmas.Analysis.SmoothDualOrder
import Canon.Lemmas.Analysis.UniformJetBound
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# Families of forms that are smooth in a parameter

Let `Λ τ` be linear forms on the smooth functions on a finite-dimensional space, each taking
smooth families to smooth functions and all blind to the complement of one compact set.  If
`τ ↦ Λ τ g` is smooth for each function `g`, then the family applied to a smooth family of
functions is smooth in both parameters together.  The forms have a common order near each
parameter, by uniform boundedness, and so do their derivatives in the parameter.

## Main results

* `SmoothFamily.IsSmoothDualFamily.exists_bound`: the common order over a compact set.
* `SmoothFamily.IsSmoothDualFamily.contDiff_apply_family`: joint smoothness.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace SmoothFamily

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- A family of forms that take smooth families to smooth functions, which do not feel the
cut-off `χ` and are smooth in the parameter on each function. -/
structure IsSmoothDualFamily (χ : X → ℝ) (Λ : T → (X → ℝ) → ℝ) : Prop where
  /-- Each form takes smooth families to smooth functions. -/
  isSmoothDual : ∀ τ, IsSmoothDual (Λ τ)
  /-- No form feels the cut-off. -/
  apply_cutoff : ∀ τ g, ContDiff ℝ ∞ g → Λ τ (fun y => χ y • g y) = Λ τ g
  /-- The value at one function is smooth in the parameter. -/
  contDiff_apply : ∀ g, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun τ => Λ τ g

variable {χ : X → ℝ} {Λ : T → (X → ℝ) → ℝ}

namespace IsSmoothDualFamily

variable (hΛ : IsSmoothDualFamily χ Λ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
include hΛ hχ hc

omit [FiniteDimensional ℝ X] in
/-- **Uniform boundedness**: over a compact set of parameters the forms have a common order. -/
theorem exists_bound {B : Set T} (hB : IsCompact B) :
    ∃ (N : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ τ ∈ B, ∀ g, ContDiff ℝ ∞ g → ∀ c : ℝ, 0 ≤ c →
      (∀ i ≤ N, ∀ x ∈ tsupport χ, ‖iteratedFDeriv ℝ i g x‖ ≤ c) → |Λ τ g| ≤ K * c := by
  obtain ⟨N, K, hK, hb⟩ := JetBoundedForm.exists_uniform_bound (H := fun τ : B => Λ τ) hχ hc
    (fun τ => (hΛ.isSmoothDual τ).map_add) (fun τ => (hΛ.isSmoothDual τ).map_smul)
    (fun τ => hΛ.apply_cutoff τ) (fun τ => (hΛ.isSmoothDual τ).exists_bound) fun g hg => by
      obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn (hΛ.contDiff_apply g hg).continuous.continuousOn
      exact ⟨C, fun τ => Real.norm_eq_abs (Λ τ g) ▸ hC τ τ.2⟩
  exact ⟨N, K, hK, fun τ hτ => hb ⟨τ, hτ⟩⟩

omit [FiniteDimensional ℝ X] in
/-- The derivatives of the forms in a direction of the parameter are again such a family. -/
theorem fderiv_apply (v : T) :
    IsSmoothDualFamily χ fun τ g => fderiv ℝ (fun τ' => Λ τ' g) τ v := by
  have hd : ∀ g, ContDiff ℝ ∞ g → Differentiable ℝ fun τ' => Λ τ' g := fun g hg =>
    (hΛ.contDiff_apply g hg).differentiable (by simp)
  have hadd : ∀ τ g g', ContDiff ℝ ∞ g → ContDiff ℝ ∞ g' →
      fderiv ℝ (fun τ' => Λ τ' (g + g')) τ v =
        fderiv ℝ (fun τ' => Λ τ' g) τ v + fderiv ℝ (fun τ' => Λ τ' g') τ v := fun τ g g' hg hg' => by
    simp [fun τ' => (hΛ.isSmoothDual τ').map_add g g' hg hg',
      fderiv_fun_add (hd g hg τ) (hd g' hg' τ)]
  have hsmul : ∀ τ (a : ℝ) g, ContDiff ℝ ∞ g →
      fderiv ℝ (fun τ' => Λ τ' (a • g)) τ v = a * fderiv ℝ (fun τ' => Λ τ' g) τ v := fun τ a g hg => by
    simp [fun τ' => (hΛ.isSmoothDual τ').map_smul a g hg, fderiv_const_mul (hd g hg τ)]
  refine ⟨fun τ => ⟨hadd τ, hsmul τ, fun m S hS => ?_⟩, fun τ g hg => ?_, fun g hg => ?_⟩
  · -- the difference quotients are bounded on each function, so their limit has finite order
    let q : ℕ → (X → ℝ) → ℝ := fun j g =>
      ((j : ℝ) + 1) * (Λ (τ + ((j : ℝ) + 1)⁻¹ • v) g - Λ τ g)
    have hlim : ∀ g, ContDiff ℝ ∞ g →
        Tendsto (fun j => q j g) atTop (𝓝 (fderiv ℝ (fun τ' => Λ τ' g) τ v)) := fun g hg => by
      refine (hd g hg τ).hasFDerivAt.lim v (c := fun j : ℕ => (j : ℝ) + 1) ?_
      exact tendsto_norm_atTop_atTop.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    obtain ⟨N, K, hK, hb⟩ := JetBoundedForm.exists_uniform_bound (H := q) hχ hc
      (fun j g g' hg hg' => by
        simp only [q, (hΛ.isSmoothDual _).map_add g g' hg hg']; ring)
      (fun j a g hg => by simp only [q, (hΛ.isSmoothDual _).map_smul a g hg]; ring)
      (fun j g hg => by simp only [q, hΛ.apply_cutoff _ g hg])
      (fun j => by
        obtain ⟨N₁, K₁, hK₁, h₁⟩ := (hΛ.isSmoothDual (τ + ((j : ℝ) + 1)⁻¹ • v)).exists_bound
        obtain ⟨N₂, K₂, hK₂, h₂⟩ := (hΛ.isSmoothDual τ).exists_bound
        refine ⟨max N₁ N₂, ((j : ℝ) + 1) * (K₁ + K₂), by positivity, fun g hg c hc0 hgb => ?_⟩
        simp only [q]
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1), mul_assoc, add_mul K₁ K₂]
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_))
          (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
        · exact h₁ g hg c hc0 fun i hi => hgb i (hi.trans (le_max_left _ _))
        · exact h₂ g hg c hc0 fun i hi => hgb i (hi.trans (le_max_right _ _)))
      fun g hg => by
        obtain ⟨C, hC⟩ := (hlim g hg).abs.bddAbove_range
        exact ⟨C, fun j => hC ⟨j, rfl⟩⟩
    exact JetBoundedForm.contDiff_apply_family
      (H := fun g => fderiv ℝ (fun τ' => Λ τ' g) τ v) hc hK (hadd τ) (hsmul τ)
      (fun g hg c hc0 hgb => le_of_tendsto (hlim g hg).abs
        (Eventually.of_forall fun j => hb j g hg c hc0 hgb)) hS
  · simp only [fun τ' => hΛ.apply_cutoff τ' g hg]
  · exact ((hΛ.contDiff_apply g hg).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

variable [FiniteDimensional ℝ T] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ P] in
/-- The family applied to a smooth family of functions is continuous in both parameters. -/
theorem continuous_apply_family {S : P × X → ℝ} (hS : ContDiff ℝ ∞ S) :
    Continuous fun q : T × P => Λ q.1 fun x => S (q.2, x) := by
  refine continuous_iff_continuousAt.2 fun ⟨τ₀, σ₀⟩ => ?_
  have hsl : ∀ σ, ContDiff ℝ ∞ fun x => S (σ, x) := fun σ =>
    hS.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨N, K, hK, hb⟩ := hΛ.exists_bound hχ hc (isCompact_closedBall τ₀ (1 : ℝ))
  -- the derivatives of the slices are continuous in both variables
  have hjet : ∀ i : ℕ, Continuous fun p : P × X =>
      iteratedFDeriv ℝ i (fun y => S (p.1, y)) p.2 := fun i => by
    have e : ∀ p : P × X, iteratedFDeriv ℝ i (fun y => S (p.1, y)) p.2 =
        ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin i => ContinuousLinearMap.inr ℝ P X) (iteratedFDeriv ℝ i S p) := by
      rintro ⟨σ, x⟩
      have e' : (fun y => S (σ, y)) =
          (fun z => S ((σ, 0) + z)) ∘ ContinuousLinearMap.inr ℝ P X := by
        funext y; simp
      have hS' : ContDiff ℝ ∞ fun z : P × X => S ((σ, 0) + z) :=
        hS.comp (contDiff_const.add contDiff_id)
      rw [e', (ContinuousLinearMap.inr ℝ P X).iteratedFDeriv_comp_right (n := ∞) hS' x
        (by exact_mod_cast le_top),
        iteratedFDeriv_comp_add_left']
      simp
    simp only [e]
    exact (ContinuousLinearMap.continuous _).comp
      (hS.continuous_iteratedFDeriv (m := i) (WithTop.coe_le_coe.2 le_top))
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ σ in 𝓝 σ₀, ∀ i ∈ Finset.range (N + 1), ∀ x ∈ tsupport χ,
      ‖iteratedFDeriv ℝ i (fun y => S (σ, y)) x - iteratedFDeriv ℝ i (fun y => S (σ₀, y)) x‖ ≤
        ε / 2 / (K + 1) := by
    refine (Finset.eventually_all _).2 fun i _ => hc.eventually_forall_of_forall_eventually
      fun x _ => ?_
    have hcd : Continuous fun p : P × X => ‖iteratedFDeriv ℝ i (fun y => S (p.1, y)) p.2 -
        iteratedFDeriv ℝ i (fun y => S (σ₀, y)) p.2‖ :=
      ((hjet i).sub ((hjet i).comp (continuous_const.prodMk continuous_snd))).norm
    exact (hcd.tendsto (σ₀, x)).eventually (Iic_mem_nhds (by simp; positivity))
  have h2 : ∀ᶠ τ in 𝓝 τ₀, dist (Λ τ fun x => S (σ₀, x)) (Λ τ₀ fun x => S (σ₀, x)) < ε / 2 :=
    ((hΛ.contDiff_apply _ (hsl σ₀)).continuous.tendsto τ₀).eventually
      (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [(h2.and (Metric.closedBall_mem_nhds τ₀ one_pos)).prod_nhds h1]
    with ⟨τ, σ⟩ ⟨⟨hτ, hτB⟩, hσ⟩
  have hn : ContDiff ℝ ∞ ((-1 : ℝ) • fun x => S (σ₀, x)) := contDiff_const.smul (hsl σ₀)
  have hd : ContDiff ℝ ∞ ((fun x => S (σ, x)) + (-1 : ℝ) • fun x => S (σ₀, x)) :=
    (hsl σ).add hn
  have hle := hb τ hτB _ hd (ε / 2 / (K + 1)) (by positivity) fun i hi x hx => by
    have hi' : (i : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    rw [iteratedFDeriv_add_apply ((hsl σ).contDiffAt.of_le hi')
      (hn.contDiffAt.of_le hi'),
      iteratedFDeriv_const_smul_apply ((hsl σ₀).contDiffAt.of_le hi'), neg_one_smul,
      ← sub_eq_add_neg]
    exact hσ i (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) x hx
  rw [(hΛ.isSmoothDual τ).map_add _ _ (hsl σ) hn,
    (hΛ.isSmoothDual τ).map_smul _ _ (hsl σ₀), neg_one_mul, ← sub_eq_add_neg] at hle
  have hK' : K * (ε / 2 / (K + 1)) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  calc dist (Λ τ fun x => S (σ, x)) (Λ τ₀ fun x => S (σ₀, x))
      ≤ dist (Λ τ fun x => S (σ, x)) (Λ τ fun x => S (σ₀, x)) +
          dist (Λ τ fun x => S (σ₀, x)) (Λ τ₀ fun x => S (σ₀, x)) := dist_triangle _ _ _
    _ < ε := by
      rw [Real.dist_eq]
      linarith [hle.trans hK', hτ]

omit [FiniteDimensional ℝ X] in
/-- **A smooth family of forms applied to a smooth family of functions** is smooth in both
parameters together. -/
theorem contDiff_apply_family {S : P × X → ℝ} (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ fun q : T × P => Λ q.1 fun x => S (q.2, x) := by
  refine contDiff_infty.2 fun m => ?_
  induction m generalizing Λ S with
  | zero => exact contDiff_zero.2 (hΛ.continuous_apply_family hχ hc hS)
  | succ m ih =>
    let S' : P → P × X → ℝ := fun w p => fderiv ℝ S p (w, 0)
    have hS' : ∀ w, ContDiff ℝ ∞ (S' w) := fun w =>
      (hS.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hsl : ∀ σ, ContDiff ℝ ∞ fun x => S (σ, x) := fun σ =>
      hS.comp (contDiff_const.prodMk contDiff_id)
    let f₁ : T → P → T →L[ℝ] ℝ := fun τ σ => fderiv ℝ (fun τ' => Λ τ' fun x => S (σ, x)) τ
    let f₂ : T → P → P →L[ℝ] ℝ := fun τ σ => fderiv ℝ (fun σ' => Λ τ fun x => S (σ', x)) σ
    have e₁ : ∀ q : T × P, HasFDerivAt (fun τ' => Λ τ' fun x => S (q.2, x)) (f₁ q.1 q.2) q.1 :=
      fun q => ((hΛ.contDiff_apply _ (hsl q.2)).differentiable (by simp) q.1).hasFDerivAt
    have e₂ : ∀ q : T × P, HasFDerivAt (fun σ' => Λ q.1 fun x => S (σ', x)) (f₂ q.1 q.2) q.2 :=
      fun q => (((hΛ.isSmoothDual q.1).contDiff_param hS).differentiable (by simp) q.2).hasFDerivAt
    have e₂' : ∀ τ σ w, f₂ τ σ w = Λ τ fun x => S' w (σ, x) := fun τ σ w => by
      obtain ⟨N, K, hK, hb⟩ := hΛ.exists_bound hχ hc (isCompact_singleton (x := τ))
      obtain ⟨φ, hφ, hd⟩ := JetBoundedForm.hasFDerivAt_apply_family hc hK
        (hΛ.isSmoothDual τ).map_add (hΛ.isSmoothDual τ).map_smul (hb τ rfl) hS σ
      rw [(e₂ (τ, σ)).unique hd, hφ]
    have c₁ : Continuous ↿f₁ := (continuous_clm_apply).2 fun v =>
      (hΛ.fderiv_apply hχ hc v).continuous_apply_family hχ hc hS
    have c₂ : Continuous ↿f₂ := (continuous_clm_apply).2 fun w =>
      (hΛ.continuous_apply_family hχ hc (hS' w)).congr fun q => (e₂' q.1 q.2 w).symm
    have hder : ∀ q : T × P, HasFDerivAt (fun q : T × P => Λ q.1 fun x => S (q.2, x))
        ((↿f₁ q).coprod (↿f₂ q)) q := fun q =>
      (hasStrictFDerivAt_uncurry_coprod (f := fun τ σ => Λ τ fun x => S (σ, x))
        (Eventually.of_forall e₁) (Eventually.of_forall e₂) c₁.continuousAt
        c₂.continuousAt).hasFDerivAt
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun q => (hder q).differentiableAt, fun hω => absurd hω (by simp), fun v => ?_⟩
    have e : (fun q => fderiv ℝ (fun q : T × P => Λ q.1 fun x => S (q.2, x)) q v) =
        fun q => fderiv ℝ (fun τ' => Λ τ' fun x => S (q.2, x)) q.1 v.1 +
          Λ q.1 fun x => S' v.2 (q.2, x) :=
      funext fun q => by
        rw [(hder q).fderiv, ContinuousLinearMap.coprod_apply]
        exact congrArg₂ (· + ·) rfl (e₂' q.1 q.2 v.2)
    rw [e]
    exact (ih (hΛ.fderiv_apply hχ hc v.1) hS).add (ih hΛ (hS' v.2))

end IsSmoothDualFamily

end SmoothFamily
