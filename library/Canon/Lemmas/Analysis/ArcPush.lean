/-
Isotopies of a vector space that slide an embedded arc along itself.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Canon.Lemmas.Analysis.ArcInverse
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sliding an embedded arc along itself

A vector field on the line with compact support in the parameter interval of an embedded arc is
carried by the arc to a vector field along the arc, which extends to a compactly supported field of
the space with support in any given open neighbourhood of the moved part of the arc.  The flow of
the extension is an isotopy which slides the arc along itself as the flow on the line does.  In
particular one diffeomorphism of the line, chosen before the arc, shrinks every arc with that
parameter interval to a given initial part of it.

## Main results

* `ArcPush.exists_isIsotopy_flow`: the flow of a compactly supported smooth field is an isotopy.
* `ArcPush.exists_isIsotopy_along`: an isotopy that follows the flow of a field on the line along
  a given arc.
* `ArcPush.exists_shrink`: the reparametrisation of the line that shrinks an interval, and the
  isotopies that follow it along the arcs.
-/

open Set Filter LipschitzFlow
open scoped Topology ContDiff NNReal

noncomputable section

namespace ArcPush

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The members of a smooth one-parameter group of maps have positive Jacobian. -/
theorem det_fderiv_pos {Θ : ℝ → E → E} (hΘ : ContDiff ℝ ∞ fun q : ℝ × E => Θ q.1 q.2)
    (h0 : ∀ x, Θ 0 x = x) (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) (s : ℝ) (p : E) :
    0 < (fderiv ℝ (Θ s) p).det := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd : ∀ t x, HasFDerivAt (Θ t) ((fderiv ℝ (fun q : ℝ × E => Θ q.1 q.2) (t, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ E)) x := fun t x =>
    ((hΘ.differentiable (by simp) (t, x)).hasFDerivAt).comp x (hasFDerivAt_prodMk_right t x)
  set g : ℝ → ℝ := fun t => (fderiv ℝ (Θ t) p).det with hg
  have hgc : Continuous g := by
    have hc : Continuous fun t : ℝ => ((fderiv ℝ (fun q : ℝ × E => Θ q.1 q.2) (t, p)).comp
        (ContinuousLinearMap.inr ℝ ℝ E)) :=
      ((hΘ.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_comp
        continuous_const
    have h := ContinuousLinearMap.continuous_det.comp hc
    refine h.congr fun t => ?_
    simp only [hg, Function.comp_apply, (hd t p).fderiv]
  have hne : ∀ t, g t ≠ 0 := by
    intro t ht
    have hid : Θ (-t) ∘ Θ t = id := funext fun x => by
      simp only [Function.comp_apply, ← hadd, neg_add_cancel, h0, id]
    have h1 := ((hd (-t) (Θ t p)).comp p (hd t p)).fderiv
    rw [hid, fderiv_id, ← (hd (-t) (Θ t p)).fderiv, ← (hd t p).fderiv] at h1
    have h2 := congrArg (fun A : E →L[ℝ] E => LinearMap.det (A : E →ₗ[ℝ] E)) h1
    simp only [ContinuousLinearMap.coe_id, LinearMap.det_id, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at h2
    change LinearMap.det (fderiv ℝ (Θ t) p : E →ₗ[ℝ] E) = 0 at ht
    simp only [ht, mul_zero] at h2
    exact one_ne_zero h2
  have hg0 : g 0 = 1 := by
    have : Θ 0 = id := funext h0
    simp only [hg, this, fderiv_id]
    exact LinearMap.det_id
  by_contra hs
  obtain ⟨t, ht⟩ := intermediate_value_univ s 0 hgc
    ⟨not_lt.1 hs, hg0.symm ▸ zero_le_one⟩
  exact hne t ht

/-- The flow of a compactly supported smooth vector field is an isotopy supported in the support
of the field. -/
theorem exists_isIsotopy_flow {v : E → E} (hv : ContDiff ℝ ∞ v) (hsupp : HasCompactSupport v) :
    ∃ Θ : ℝ → E → E, CompactFamily.IsIsotopy (tsupport v) Θ ∧
      (∀ t x, HasDerivAt (fun s => Θ s x) (v (Θ t x)) t) := by
  obtain ⟨Θ, hΘ, h0, hd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hv hsupp
  refine ⟨Θ, ⟨hΘ, h0, hsupp.isCompact, fun s p hp => hfix s p (image_eq_zero_of_notMem_tsupport hp),
    fun s => ⟨fun a b hab => ?_, fun b => ⟨Θ (-s) b, ?_⟩⟩,
    fun s p => det_fderiv_pos hΘ h0 hadd s p⟩, hd⟩
  · rw [← h0 a, ← h0 b, ← neg_add_cancel s, hadd, hadd, hab]
  · rw [← hadd, add_neg_cancel, h0]

/-- **Sliding an arc along itself.**  Let the arc `c` be embedded on `[A, B]`, let the field `β` of
the line be supported in `[a, b]`, and let `θ` be its flow, which keeps `[A, B]` to itself.  For every open set `U` that
contains the part of the arc on `[a, b]` some isotopy supported in a compact subset of `U` moves
each point `c t`, `t ∈ [A, B]`, to `c (θ s t)` at the time `s`. -/
theorem exists_isIsotopy_along {c : ℝ → E} (hc : ContDiff ℝ ∞ c) {A B a b : ℝ} (hAB : A < B)
    (hinj : InjOn c (Icc A B)) (hd : ∀ t ∈ Icc A B, deriv c t ≠ 0)
    {U : Set E} (hU : IsOpen U) (hcU : c '' Icc a b ⊆ U) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβ0 : ∀ t, t ∉ Icc a b → β t = 0) {θ : ℝ → ℝ → ℝ} (hθ0 : ∀ t, θ 0 t = t)
    (hθ : ∀ s t, HasDerivAt (fun r => θ r t) (β (θ s t)) s)
    (hθm : ∀ s, ∀ t ∈ Icc A B, θ s t ∈ Icc A B) :
    ∃ (C : Set E) (φ : ℝ → E → E), C ⊆ U ∧ CompactFamily.IsIsotopy C φ ∧
      ∀ s, ∀ t ∈ Icc A B, φ s (c t) = c (θ s t) := by
  -- a smooth parameter on a neighbourhood of the arc
  set w := B - A with hw
  have hwpos : 0 < w := by rw [hw]; linarith
  have hc₁ : ContDiff ℝ ∞ fun u => c (A + w * u) := hc.comp (by fun_prop)
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, A + w * u ∈ Icc A B := fun u hu => by
    constructor <;> nlinarith [hu.1, hu.2]
  obtain ⟨σ₁, hσ₁, hσ₁c⟩ := ArcInverse.exists_contDiff_leftInverse hc₁
    (fun u hu v hv h => by
      have := hinj (hmem u hu) (hmem v hv) h
      exact mul_left_cancel₀ hwpos.ne' (by linarith))
    (fun u hu h => hd _ (hmem u hu) (by
      have h1 : HasDerivAt (fun u => A + w * u) w u := by
        simpa using ((hasDerivAt_id u).const_mul w).const_add A
      have h2 := ((hc.differentiable (by simp) _).hasDerivAt).scomp u h1
      rw [show (fun u => c (A + w * u)) = c ∘ fun u => A + w * u from rfl, h2.deriv] at h
      exact (smul_eq_zero.1 h).resolve_left hwpos.ne'))
  set σ : E → ℝ := fun x => A + w * σ₁ x with hσdef
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.add (contDiff_const.mul hσ₁)
  have hσc : ∀ t ∈ Icc A B, σ (c t) = t := by
    intro t ht
    have hu : (t - A) / w ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht.1]) hwpos.le, (div_le_one hwpos).2 (by linarith [ht.2])⟩
    have he : A + w * ((t - A) / w) = t := by field_simp; ring
    have := hσ₁c _ hu
    rw [he] at this
    simp only [hσdef, this, he]
  -- the cut-off
  obtain ⟨O, hO, hcO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure
    ((isCompact_Icc (a := a) (b := b)).image hc.continuous) hU hcU
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := RibbonGraphB.exists_contDiff_cutoff
    ((isCompact_Icc (a := a) (b := b)).image hc.continuous) hO.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hcO)
  set V : E → E := fun x => (χ x * β (σ x)) • deriv c (σ x) with hV
  have hdc : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hc).2
  have hVs : ContDiff ℝ ∞ V := (hχ.mul (hβ.comp hσ)).smul (hdc.comp hσ)
  have hVsupp : tsupport V ⊆ closure O := closure_mono fun x hx => by
    by_contra hxO
    exact hx (by simp [hV, (hχ0 x hxO).self_of_nhds])
  have hVc : HasCompactSupport V := hOc.of_isClosed_subset (isClosed_tsupport V) hVsupp
  obtain ⟨Θ, hΘ, hΘd⟩ := exists_isIsotopy_flow hVs hVc
  refine ⟨tsupport V, Θ, hVsupp.trans hOU, hΘ, fun s t ht => ?_⟩
  obtain ⟨K, C, hK, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hVs.of_le (by simp)) hVc
  have hsol : IsSol (fun _ => V) fun r => c (θ r t) := by
    intro r
    have h1 := ((hc.differentiable (by simp) (θ r t)).hasDerivAt).scomp r (hθ r t)
    have h2 : V (c (θ r t)) = β (θ r t) • deriv c (θ r t) := by
      have hm := hθm r t ht
      simp only [hV, hσc _ hm]
      by_cases hab : θ r t ∈ Icc a b
      · rw [(hχ1 _ (mem_image_of_mem c hab)).self_of_nhds, one_mul]
      · rw [hβ0 _ hab, mul_zero]
    change HasDerivAt (c ∘ fun r => θ r t) (V (c (θ r t))) r
    rw [h2]
    exact h1
  have := (IsSol.eq_of_eq (fun _ => hK) (fun r => hΘd r (c t)) hsol (s := 0)
    (by simp [hΘ.zero, hθ0]))
  exact congrFun this s

/-- **Shrinking an arc.**  For `A < a < m ≤ e < b < B` there is a smooth function `θ` of the
line with positive derivative, the identity off `[a, b]`, with `θ e = m`, such that every arc `c` embedded on `[A, B]` is carried to itself reparametrised by
`θ` at the end of an isotopy supported in any given open set containing `c '' [a, b]`. -/
theorem exists_shrink {A B a b m e : ℝ} (hAa : A < a) (ham : a < m) (hme : m ≤ e) (heb : e < b)
    (hbB : b < B) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ (∀ t, t ∉ Icc a b → θ t = t) ∧
      θ e = m ∧ (∀ t ∈ Icc A B, θ t ∈ Icc A B) ∧
      ∀ (c : ℝ → E) (U : Set E), ContDiff ℝ ∞ c → InjOn c (Icc A B) →
        (∀ t ∈ Icc A B, deriv c t ≠ 0) → IsOpen U → c '' Icc a b ⊆ U →
        ∃ (C : Set E) (φ : ℝ → E → E), C ⊆ U ∧ CompactFamily.IsIsotopy C φ ∧
          ∀ t ∈ Icc A B, φ 1 (c t) = c (θ t) := by
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := RibbonGraphB.exists_contDiff_cutoff (E := ℝ)
    (isCompact_Icc (a := m) (b := e)) (Z := (Ioo a b)ᶜ) isOpen_Ioo.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (Icc_subset_Ioo ham heb))
  -- the field: minus a square of the cut-off, run for the time `e - m`
  set T : ℝ := e - m with hT
  set β : ℝ → ℝ := fun t => -(T * χ t ^ 2) with hβdef
  have hβ : ContDiff ℝ ∞ β := (contDiff_const.mul (hχ.pow 2)).neg
  have hβ0 : ∀ t, t ∉ Icc a b → β t = 0 := fun t ht => by
    simp [hβdef, (hχ0 t fun h => ht (Ioo_subset_Icc_self h)).self_of_nhds]
  have hβs : HasCompactSupport β := HasCompactSupport.intro isCompact_Icc hβ0
  obtain ⟨Θ, hΘ, hΘd⟩ := exists_isIsotopy_flow hβ hβs
  obtain ⟨K, C, hK, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hβ.of_le (by simp)) hβs
  have hzero : ∀ s t, β t = 0 → Θ s t = t := fun s t ht =>
    congrFun ((IsSol.eq_of_eq (fun _ => hK) (fun r => hΘd r t) (g := fun _ => t)
      (fun r => by simpa [ht] using hasDerivAt_const r t) (s := 0) (hΘ.zero t))) s
  have hcont : ∀ s, Continuous (Θ s) := fun s => (hΘ.contDiff_apply s).continuous
  have hderiv : ∀ s t, 0 < deriv (Θ s) t := fun s t => by
    have h := hΘ.det_pos s t
    rwa [← toSpanSingleton_deriv, ContinuousLinearMap.det,
      LinearMap.det_ring, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.toSpanSingleton_apply_one] at h
  have hmono : ∀ s, StrictMono (Θ s) := fun s => strictMono_of_deriv_pos (hderiv s)
  have hout : ∀ t, t ∉ Ioo a b → β t = 0 := fun t ht => by
    simp [hβdef, (hχ0 t ht).self_of_nhds]
  have hAB' : ∀ s, ∀ t ∈ Icc A B, Θ s t ∈ Icc A B := by
    intro s t ht
    have h1 : Θ s A = A := hzero s A (hout A fun h => by linarith [h.1])
    have h2 : Θ s B = B := hzero s B (hout B fun h => by linarith [h.2])
    exact ⟨h1 ▸ (hmono s).monotone ht.1, h2 ▸ (hmono s).monotone ht.2⟩
  have he : Θ 1 e = m := by
    -- the point `e` moves at the speed `T` to `m`
    set f : ℝ → ℝ := fun s => Θ s e with hf
    have hfd : ∀ s, HasDerivAt f (β (f s)) s := fun s => hΘd s e
    have hfc : Differentiable ℝ f := fun s => (hfd s).differentiableAt
    have hT0 : 0 ≤ T := by rw [hT]; linarith
    -- the linear solution
    set g : ℝ → ℝ := fun s => e - T * s with hg
    have hgd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (β (g s)) s := by
      intro s hs
      have hmem : g s ∈ Icc m e := by
        constructor <;> simp only [hg, hT] <;> nlinarith [hs.1, hs.2]
      have hv : β (g s) = -T := by simp [hβdef, (hχ1 _ hmem).self_of_nhds]
      rw [hv]
      simpa [hg] using ((hasDerivAt_id s).const_mul T).const_sub e
    have heq : EqOn f g (Icc 0 1) :=
      ODE_solution_unique (v := fun _ => β) (K := K) (fun _ => hK) hfc.continuous.continuousOn
        (fun r _ => (hfd r).hasDerivWithinAt)
        (by fun_prop) (fun r hr => (hgd r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
        (by simp [hf, hg, hΘ.zero])
    have := heq (right_mem_Icc.2 zero_le_one)
    simpa [hf, hg, hT] using this
  refine ⟨Θ 1, hΘ.contDiff_apply 1, hderiv 1, fun t ht => hzero 1 t (hβ0 t ht), he, hAB' 1,
    fun c U hc hinj hd hU hcU => ?_⟩
  obtain ⟨C, φ, hCU, hφ, hφc⟩ := exists_isIsotopy_along hc (by linarith) hinj hd hU
    hcU hβ hβ0 hΘ.zero hΘd hAB'
  exact ⟨C, φ, hCU, hφ, hφc 1⟩

end ArcPush
