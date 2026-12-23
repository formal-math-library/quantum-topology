import Canon.Analysis.Complex.MeromorphicContinuation
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section

open Filter Set Topology Metric

namespace Complex.MeromorphicContinuationSanity

/-- Agreement codiscretely within an open set gives agreement on a punctured neighbourhood of
each of its points. -/
theorem eventuallyEq_nhdsNE_of_codiscreteWithin {U : Set ℂ} (hU : IsOpen U) {x : ℂ}
    (hx : x ∈ U) {g₁ g₂ : ℂ → ℂ} (h : g₁ =ᶠ[codiscreteWithin U] g₂) : g₁ =ᶠ[𝓝[≠] x] g₂ := by
  have h' := (mem_codiscreteWithin.1 h) x hx
  rw [disjoint_principal_right] at h'
  filter_upwards [h', nhdsWithin_le_nhds (hU.mem_nhds hx)] with z hz hzU
  by_contra hne
  exact hz ⟨hzU, hne⟩

/-- Identity theorem on `ℂ`: meromorphic functions on `ℂ` agreeing on a punctured neighbourhood
of one point agree on a punctured neighbourhood of every point. -/
theorem eventuallyEq_nhdsNE_of_meromorphic {g₁ g₂ : ℂ → ℂ} (h₁ : Meromorphic g₁)
    (h₂ : Meromorphic g₂) {x : ℂ} (h : g₁ =ᶠ[𝓝[≠] x] g₂) (y : ℂ) : g₁ =ᶠ[𝓝[≠] y] g₂ := by
  have hm : Meromorphic (g₁ - g₂) := h₁.sub h₂
  have hx : meromorphicOrderAt (g₁ - g₂) x = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [h] with z hz
    simp [hz]
  have hy : meromorphicOrderAt (g₁ - g₂) y = ⊤ := by
    by_contra hy
    exact ((meromorphicOn_univ.2 hm).meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ y) (mem_univ x) hy) hx
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 hy] with z hz
  simpa [sub_eq_zero] using hz

/-- Functions in normal form on `ℂ` that agree codiscretely within a nonempty open set are
equal. -/
theorem eq_of_meromorphicNFOn_of_codiscreteWithin {U : Set ℂ} (hU : IsOpen U)
    (hne : U.Nonempty) {g₁ g₂ : ℂ → ℂ} (h₁ : MeromorphicNFOn g₁ univ)
    (h₂ : MeromorphicNFOn g₂ univ) (h : g₁ =ᶠ[codiscreteWithin U] g₂) : g₁ = g₂ := by
  obtain ⟨x, hx⟩ := hne
  have hx' := eventuallyEq_nhdsNE_of_codiscreteWithin hU hx h
  funext y
  have hy := eventuallyEq_nhdsNE_of_meromorphic (meromorphicOn_univ.1 h₁.meromorphicOn)
    (meromorphicOn_univ.1 h₂.meromorphicOn) hx' y
  exact (((h₁ (mem_univ y)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (h₂ (mem_univ y))).1 hy).eq_of_nhds

/-- The normal form on `ℂ` of a meromorphic function agreeing with `f` codiscretely within `U` is
in normal form and still agrees with `f` codiscretely within `U`. -/
theorem toMeromorphicNFOn_univ_spec {f g : ℂ → ℂ} {U : Set ℂ} (hg : Meromorphic g)
    (hgf : g =ᶠ[codiscreteWithin U] f) :
    MeromorphicNFOn (toMeromorphicNFOn g univ) univ ∧
      toMeromorphicNFOn g univ =ᶠ[codiscreteWithin U] f :=
  ⟨meromorphicNFOn_toMeromorphicNFOn g univ,
    ((toMeromorphicNFOn_eqOn_codiscrete (meromorphicOn_univ.2 hg)).filter_mono
      (codiscreteWithin_mono (subset_univ U))).symm.trans hgf⟩

/-- `s ↦ (1 - s)⁻¹` is in normal form on `ℂ` (its value `0⁻¹ = 0` at the pole `1` is the
normal-form value). -/
theorem meromorphicNFOn_one_sub_inv : MeromorphicNFOn (fun s : ℂ => (1 - s)⁻¹) univ :=
  meromorphicNFOn_fun_inv.2 (AnalyticOnNhd.meromorphicNFOn fun _ _ => by fun_prop)

/-- `s ↦ (1 - s)⁻¹` is meromorphic on `ℂ`. -/
theorem meromorphic_one_sub_inv : Meromorphic (fun s : ℂ => (1 - s)⁻¹) :=
  fun x => (meromorphicNFOn_one_sub_inv (mem_univ x)).meromorphicAt

/-- On the unit disc the geometric series sums to `(1 - s)⁻¹`. -/
theorem one_sub_inv_eventuallyEq_geom :
    (fun s : ℂ => (1 - s)⁻¹) =ᶠ[codiscreteWithin (ball 0 1)] fun s : ℂ => ∑' n : ℕ, s ^ n := by
  filter_upwards [self_mem_codiscreteWithin (ball (0 : ℂ) 1)] with s hs
  rw [tsum_geometric_of_norm_lt_one (by simpa using hs)]

/-- Test (holds here): the geometric series on the unit disc has a meromorphic continuation to
`ℂ`, although outside the disc the `tsum` is junk. -/
theorem hasMeromorphicContinuation_geom :
    HasMeromorphicContinuation (fun s : ℂ => ∑' n : ℕ, s ^ n) (ball 0 1) :=
  ⟨isOpen_ball, ⟨0, by simp⟩, ⟨_, meromorphic_one_sub_inv, one_sub_inv_eventuallyEq_geom⟩⟩

/-- Degenerate case (fails here): nothing has a continuation from the empty set, where the
continuation would not be unique. -/
theorem not_hasMeromorphicContinuation_empty (f : ℂ → ℂ) :
    ¬ HasMeromorphicContinuation f ∅ :=
  fun h => not_nonempty_empty h.nonempty

/-- Non-instance: the half-plane sign, `1` on `Re s > 0` and `0` on `Re s < 0`, is analytic on the
open set `Re s ≠ 0` but has no meromorphic continuation to `ℂ`. -/
theorem not_hasMeromorphicContinuation_halfPlaneSign :
    ¬ HasMeromorphicContinuation (fun s : ℂ => if 0 < s.re then (1 : ℂ) else 0)
      {s : ℂ | s.re ≠ 0} := by
  rintro ⟨hU, -, g, hg, hgf⟩
  have h1 : g =ᶠ[𝓝[≠] (1 : ℂ)] fun _ => (1 : ℂ) := by
    have hA := eventuallyEq_nhdsNE_of_codiscreteWithin hU (x := 1) (by simp) hgf
    have hB : ∀ᶠ s in 𝓝[≠] (1 : ℂ), 0 < s.re :=
      nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp))
    filter_upwards [hA, hB] with s hs hs'
    simp [hs, hs']
  have h2 := eventuallyEq_nhdsNE_of_meromorphic hg (Meromorphic.const (1 : ℂ)) h1 (-1)
  have hA := eventuallyEq_nhdsNE_of_codiscreteWithin hU (x := -1) (by simp) hgf
  have hB : ∀ᶠ s in 𝓝[≠] (-1 : ℂ), s.re < 0 :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_re continuous_const).mem_nhds (by simp))
  obtain ⟨s, hs2, hsA, hsB⟩ := (h2.and (hA.and hB)).exists
  have e1 : g s = 1 := hs2
  have e2 : g s = 0 := by
    rw [hsA]
    simp [not_lt.2 hsB.le]
  exact one_ne_zero (e1.symm.trans e2)

/-- Guard (existence and uniqueness): a function is the meromorphic continuation of `f` from `U`
iff it is in normal form on `ℂ` and agrees with `f` codiscretely within `U`. -/
theorem eq_meromorphicContinuation_iff {f : ℂ → ℂ} {U : Set ℂ}
    (h : HasMeromorphicContinuation f U) (g : ℂ → ℂ) :
    (MeromorphicNFOn g univ ∧ g =ᶠ[codiscreteWithin U] f) ↔
      g = meromorphicContinuation f U h := by
  have hc := toMeromorphicNFOn_univ_spec h.exists_meromorphic.choose_spec.1
    h.exists_meromorphic.choose_spec.2
  constructor
  · rintro ⟨hg, hgf⟩
    exact eq_of_meromorphicNFOn_of_codiscreteWithin h.isOpen h.nonempty hg hc.1
      (hgf.trans hc.2.symm)
  · rintro rfl
    exact hc

/-- Agreement with Mathlib's `toMeromorphicNFOn`: the continuation is the normal form on `ℂ` of
ANY meromorphic witness, not only of the chosen one. -/
theorem meromorphicContinuation_eq_toMeromorphicNFOn {f g : ℂ → ℂ} {U : Set ℂ}
    (h : HasMeromorphicContinuation f U) (hg : Meromorphic g)
    (hgf : g =ᶠ[codiscreteWithin U] f) :
    meromorphicContinuation f U h = toMeromorphicNFOn g univ :=
  ((eq_meromorphicContinuation_iff h _).1 (toMeromorphicNFOn_univ_spec hg hgf)).symm

/-- The continuation of the geometric series from the unit disc takes the value
`(1 - 2)⁻¹ = -1` at `s = 2` (the `tsum` there is the junk value `0`). -/
theorem meromorphicContinuation_geom_two :
    meromorphicContinuation (fun s : ℂ => ∑' n : ℕ, s ^ n) (ball 0 1)
      hasMeromorphicContinuation_geom 2 = -1 := by
  rw [meromorphicContinuation_eq_toMeromorphicNFOn hasMeromorphicContinuation_geom
    meromorphic_one_sub_inv one_sub_inv_eventuallyEq_geom,
    toMeromorphicNFOn_eq_self.2 meromorphicNFOn_one_sub_inv]
  norm_num

/-- Characterisation: where `f` is analytic on `U` (a convergent L-series on its half-plane), the
continuation equals `f` at every point of `U`, not only codiscretely. -/
theorem meromorphicContinuation_eqOn_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ}
    (h : HasMeromorphicContinuation f U) (hf : AnalyticOnNhd ℂ f U) :
    EqOn (meromorphicContinuation f U h) f U := by
  intro x hx
  have hc := (eq_meromorphicContinuation_iff h _).2 rfl
  have hp := eventuallyEq_nhdsNE_of_codiscreteWithin h.isOpen hx hc.2
  exact (((hc.1 (mem_univ x)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (hf x hx).meromorphicNFAt).1 hp).eq_of_nhds

end Complex.MeromorphicContinuationSanity

end

