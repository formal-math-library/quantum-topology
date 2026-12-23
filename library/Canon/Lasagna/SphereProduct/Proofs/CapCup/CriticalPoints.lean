/-
Saddles and regular points of cobordisms, read off from parametrisations and equations.
-/
import Canon.Bridge.Proofs.BarNatan.CobordismValue
import Mathlib.Analysis.Calculus.Implicit

/-!
# Critical points of the time on a cobordism

Two criteria.  A parametrised piece of a cobordism on which the time has a vanishing derivative and
an indefinite, non-degenerate second derivative is a saddle.  Where a cobordism contains the zeros
of a function and some tangent vector of the zeros rises in time, it has no critical point.

## Main definitions

* `StatementNotions.IsOneSaddle`: a saddle is the only critical point between the ends.

## Main results

* `StatementNotions.isSaddle_of_param`: saddles from parametrised pieces;
* `StatementNotions.not_isCriticalPoint_of_zeros`: regular points from equations.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace StatementNotions

open Canon Canon.LinkCobordism

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁}

/-- The point is a saddle, and the only critical point of the cobordism between its ends. -/
structure IsOneSaddle (T : Canon.LinkCobordism L₀ L₁) (p : SpaceTime) : Prop where
  /-- The critical point is not degenerate. -/
  nondegenerate : T.IsNondegenerateCriticalPoint p
  /-- It is not a minimum. -/
  not_min : ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p
  /-- It is not a maximum. -/
  not_max : ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p
  /-- It is the only one. -/
  unique : ∀ q, T.IsCriticalPoint q → q.2 ∈ Ioo (0 : ℝ) 1 → q = p

/-- A function of a real variable with vanishing derivative and positive second derivative has no
local maximum. -/
theorem exists_gt_of_deriv_deriv_pos {g : ℝ → ℝ} (h2 : 0 < deriv (deriv g) 0) (h1 : deriv g 0 = 0)
    (hc : ContinuousAt g 0) : ∃ᶠ s in 𝓝 (0 : ℝ), g 0 < g s := by
  intro h
  have hmin := isLocalMin_of_deriv_deriv_pos h2 h1 hc
  have heq : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [h, hmin] with s hs hs'
    exact le_antisymm (not_lt.1 hs) hs'
  have := heq.deriv.deriv.eq_of_nhds
  simp at this
  exact h2.ne' this

/-- A parametrised piece of a cobordism on which the time has a vanishing derivative and an
indefinite, non-degenerate second derivative is a saddle. -/
theorem isSaddle_of_param {f : ℝ × ℝ → SpaceTime} (hf : ContDiffAt ℝ ∞ f 0)
    (hinj : Injective (fderiv ℝ f 0)) (hmem : ∀ᶠ y in 𝓝 0, f y ∈ T.carrier)
    (ht : (f 0).2 ∈ Ioo (0 : ℝ) 1) (h1 : fderiv ℝ (fun y => (f y).2) 0 = 0)
    {B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} (h2 : HasFDerivAt (fderiv ℝ fun y => (f y).2) B 0)
    (hB : Injective B) (hpos : ∃ v, 0 < B v v) (hneg : ∃ v, B v v < 0) :
    T.IsNondegenerateCriticalPoint (f 0) ∧
      ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier (f 0) ∧
      ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier (f 0) := by
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  have hp : f 0 ∈ T.carrier := hmem.self_of_nhds
  have hev1 : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ f y :=
    ((contDiffAt_infty.1 hf 1).eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have htime : ∀ v, (fderiv ℝ f 0 v).2 = 0 := fun v => by
    have h := ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp
      (0 : ℝ × ℝ) hd).fderiv
    exact (DFunLike.congr_fun (h.symm.trans h1) v)
  have hline : ∀ v : ℝ × ℝ, Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 0) := fun v =>
    Continuous.tendsto' (by fun_prop) 0 0 (zero_smul ℝ v)
  -- the tangent plane
  have hspan : tangentSpan T.carrier (f 0) = LinearMap.range (fderiv ℝ f 0).toLinearMap := by
    obtain ⟨v₀, v₁, hli, hsp, -⟩ := T.exists_curves hp
    symm
    refine Submodule.eq_of_le_of_finrank_le ?_ (le_of_eq ?_)
    · rintro _ ⟨v, rfl⟩
      have hγ : HasDerivAt (fun s : ℝ => f (s • v)) (fderiv ℝ f 0 v) 0 :=
        hd.comp_hasDerivAt_of_eq (0 : ℝ)
          (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v) (by simp)
      simpa [tangentSpan] using mem_tangentSpan_of_eventually hγ ((hline v).eventually hmem)
    · rw [hsp, ← Matrix.range_cons_cons_empty, finrank_span_eq_card hli,
        LinearMap.finrank_range_of_inj hinj]
      simp
  have hcrit : T.IsCriticalPoint (f 0) := ⟨hp, fun v hv => by
    rw [hspan] at hv
    obtain ⟨w, rfl⟩ := hv
    exact htime w⟩
  -- the time along a line
  set q : ℝ × ℝ → ℝ := fun y => (f y).2
  have hq : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ q y := hev1.mono fun y hy => hy.snd
  have hder : ∀ v : ℝ × ℝ, deriv (fun s : ℝ => q (s • v)) =ᶠ[𝓝 0]
      fun s => fderiv ℝ q (s • v) v := fun v => by
    filter_upwards [(hline v).eventually hq] with s hs
    have h0 : HasDerivAt (fun s : ℝ => s • v) v s := by
      simpa using (hasDerivAt_id s).smul_const v
    exact (hs.hasFDerivAt.comp_hasDerivAt s h0).deriv
  have hder0 : ∀ v : ℝ × ℝ, deriv (fun s : ℝ => q (s • v)) 0 = 0 := fun v => by
    rw [(hder v).eq_of_nhds, zero_smul, h1]
    rfl
  have hder2 : ∀ v : ℝ × ℝ, deriv (deriv fun s : ℝ => q (s • v)) 0 = B v v := fun v => by
    rw [(hder v).deriv_eq]
    have h3 : HasDerivAt (fun s : ℝ => fderiv ℝ q (s • v)) (B v) 0 :=
      h2.comp_hasDerivAt_of_eq (0 : ℝ)
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v) (by simp)
    simpa using (h3.clm_apply (hasDerivAt_const (0 : ℝ) v)).deriv
  have hcont : ∀ v : ℝ × ℝ, ContinuousAt (fun s : ℝ => q (s • v)) 0 := fun v => by
    have h3 : ContinuousAt q ((0 : ℝ) • v) := by
      rw [zero_smul]
      exact hq.self_of_nhds.continuousAt
    exact ContinuousAt.comp (f := fun s : ℝ => s • v) h3 (by fun_prop)
  have hto : ∀ v : ℝ × ℝ, Tendsto (fun s : ℝ => f (s • v)) (𝓝 0) (𝓝[T.carrier] (f 0)) := fun v =>
    tendsto_nhdsWithin_iff.2 ⟨hd.continuousAt.tendsto.comp (hline v), (hline v).eventually hmem⟩
  refine ⟨⟨hcrit, ht, f, hf, rfl, hinj, hmem, by rw [h2.fderiv]; exact hB⟩, fun h => ?_,
    fun h => ?_⟩
  · obtain ⟨v, hv⟩ := hneg
    refine exists_gt_of_deriv_deriv_pos (g := fun s : ℝ => -q (s • v)) ?_ ?_ (hcont v).neg
      (((hto v).eventually h).mono fun s hs => ?_)
    · rw [show deriv (fun s : ℝ => -q (s • v)) = fun s => -deriv (fun s : ℝ => q (s • v)) s from
        funext fun s => deriv.fun_neg, deriv.fun_neg, hder2]
      exact neg_pos.2 hv
    · rw [deriv.fun_neg, hder0, neg_zero]
    · rw [zero_smul]
      exact not_lt.2 (neg_le_neg hs)
  · obtain ⟨v, hv⟩ := hpos
    refine exists_gt_of_deriv_deriv_pos (g := fun s : ℝ => q (s • v)) (by rwa [hder2]) (hder0 v)
      (hcont v) (((hto v).eventually h).mono fun s hs => ?_)
    rw [zero_smul]
    exact not_lt.2 hs

/-- Where a cobordism contains the zeros of a function, moved to space-time, and some tangent vector
of the zeros rises in time, it has no critical point. -/
theorem not_isCriticalPoint_of_zeros {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [CompleteSpace Q] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {F : ℝ × Q → G} {F' : ℝ × Q →L[ℝ] G} {Φ : Q → EuclideanSpace ℝ (Fin 3)} {t : ℝ} {q : Q}
    (hF : HasStrictFDerivAt F F' (t, q)) (hsurj : F'.range = ⊤) (hΦ : DifferentiableAt ℝ Φ q)
    (h0 : F (t, q) = 0) (hmem : ∀ᶠ p in 𝓝 (t, q), F p = 0 → ((Φ p.2, p.1) : SpaceTime) ∈ T.carrier)
    {v : ℝ × Q} (hv : F' v = 0) (hv1 : v.1 ≠ 0) : ¬ T.IsCriticalPoint (Φ q, t) := by
  intro hc
  let w : F'.ker := ⟨v, hv⟩
  let γ : ℝ → ℝ × Q := fun s => hF.implicitFunction F F' hsurj (F (t, q)) (s • w)
  have hline : Tendsto (fun s : ℝ => s • w) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) 0 0 (zero_smul ℝ w)
  have hγ : HasDerivAt γ v 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    exact (hF.to_implicitFunction hsurj).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1
      (zero_smul ℝ w).symm
  have hγ0 : γ 0 = (t, q) := by
    simpa only [γ, zero_smul] using hF.implicitFunction_apply_image hsurj
  have hz : ∀ᶠ s in 𝓝 (0 : ℝ), F (γ s) = 0 := by
    have h1 := hF.map_implicitFunction_eq hsurj
    have h2 : Tendsto (fun s : ℝ => (F (t, q), s • w)) (𝓝 0) (𝓝 (F (t, q), 0)) :=
      tendsto_const_nhds.prodMk_nhds hline
    exact (h2.eventually h1).mono fun s hs => hs.trans h0
  have hΦγ : HasDerivAt (fun s => ((Φ (γ s).2, (γ s).1) : SpaceTime))
      (fderiv ℝ Φ q v.2, v.1) 0 := by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ Q).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    have h2 := (ContinuousLinearMap.snd ℝ ℝ Q).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    exact (hΦ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp [hγ0])).prodMk h1
  have hcar : ∀ᶠ s in 𝓝 (0 : ℝ), ((Φ (γ s).2, (γ s).1) : SpaceTime) ∈ T.carrier := by
    have h1 : Tendsto γ (𝓝 0) (𝓝 (t, q)) := hγ0 ▸ hγ.continuousAt.tendsto
    exact ((h1.eventually hmem).and hz).mono fun s hs => hs.1 hs.2
  have := mem_tangentSpan_of_eventually hΦγ hcar
  rw [hγ0] at this
  exact hv1 (hc.2 _ this)

end StatementNotions
