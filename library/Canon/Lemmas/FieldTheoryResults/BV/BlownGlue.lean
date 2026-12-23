/-
Forms on blown-up pairs with smooth derivative are smooth up to exact forms.
-/
import Canon.Lemmas.FieldTheoryResults.BV.RegularForms
import Canon.Lemmas.FieldTheoryResults.BV.SphereSlice
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing local primitives on the blown-up pairs

Let a form be smooth on the blown-up pairs, with the conditions on the parts, and let its
derivative extend smoothly over the diagonal.  We show that near a compact set it differs from a
smooth form by the derivative of a form smooth on the blown-up pairs, both with the conditions.
Locally this is local exactness; two local solutions differ by a form of lower degree of the same
kind, for which the statement is known by induction and which is then cut off.

## Main definitions

* `FieldTheoryResults.BV.SplitsOn`: the conclusion.
* `FieldTheoryResults.BV.ExtendsFromCompacts`: the cut-off of a form with smooth derivative.

## Main results

* `FieldTheoryResults.BV.extendsFromCompacts_of_lt`: below the degree of the propagators.
* `FieldTheoryResults.BV.exists_splitsOn_of_tendsto`: in that degree, for integrals over small spheres
  tending to zero.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

open BVBFV

variable {n : ℕ} (P : PolarisedManifold n)

/-- Off the diagonal the form is over `O` a smooth one plus the derivative of one smooth on the
blown-up pairs, both with the conditions. -/
def SplitsOn {q : ℕ} (O : Set (P.M × P.M)) (δ : P.PairForm (q + 1)) : Prop :=
  ∃ σ, IsRegular P O σ ∧ ∃ β, IsAdmissible P O β ∧ ∀ p ∈ O, p.1 ≠ p.2 →
    δ p = σ p + Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) β p

/-- A form with smooth derivative agrees near a compact set with one defined on all pairs. -/
def ExtendsFromCompacts (q : ℕ) : Prop :=
  ∀ (V : Set (P.M × P.M)) (γ : P.PairForm q) (τ : P.PairForm (q + 1)), IsOpen V →
    IsAdmissible P V γ → IsRegular P V τ →
    (∀ p ∈ V, p.1 ≠ p.2 →
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ p = τ p) →
    ∀ K : Set (P.M × P.M), IsCompact K → K ⊆ V →
      ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧ ∃ γ' : P.PairForm q, IsAdmissible P univ γ' ∧
        ∃ τ' : P.PairForm (q + 1), IsRegular P univ τ' ∧
          (∀ p : P.M × P.M, p.1 ≠ p.2 →
            Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ' p = τ' p) ∧
          ∀ p ∈ W, p.1 ≠ p.2 → γ' p = γ p

variable {P} {q : ℕ} {O V : Set (P.M × P.M)}

/-- The derivative of a form smooth at distinct points is closed there. -/
theorem extDeriv_eq_zero_of_eq_extDeriv (hV : IsOpen V) {γ : P.PairForm q}
    {τ : P.PairForm (q + 1)} (hγ : IsAdmissible P V γ)
    (hd : ∀ p ∈ V, p.1 ≠ p.2 →
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ p = τ p) :
    ∀ p ∈ V, p.1 ≠ p.2 → Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) τ p = 0 :=
  fun p hp hne => by
    rw [← Manifold.extDeriv_congr_of_eqOn (isOpen_inter_offDiagonal hV)
      (fun y hy => hd y hy.1 hy.2) ⟨hp, hne⟩]
    exact Manifold.extDeriv_extDeriv_apply (isOpen_inter_offDiagonal hV) hγ.smooth.1 ⟨hp, hne⟩

/-- Two solutions combine. -/
theorem SplitsOn.union {δ : P.PairForm (q + 1)} {O₁ O₂ L₁ L₂ : Set (P.M × P.M)}
    (hE : ExtendsFromCompacts P q) (h₁ : SplitsOn P O₁ δ) (h₂ : SplitsOn P O₂ δ)
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hL₁ : IsCompact L₁) (hL₂ : IsCompact L₂)
    (hs₁ : L₁ ⊆ O₁) (hs₂ : L₂ ⊆ O₂) :
    ∃ O, IsOpen O ∧ L₁ ∪ L₂ ⊆ O ∧ O ⊆ O₁ ∪ O₂ ∧ SplitsOn P O δ := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  obtain ⟨σ₁, hσ₁, β₁, hβ₁, e₁⟩ := h₁
  obtain ⟨σ₂, hσ₂, β₂, hβ₂, e₂⟩ := h₂
  have hO := hO₁.inter hO₂
  obtain ⟨W₃, hW₃, hKW, hWO, γ', hγ', τ', hτ', hd', he'⟩ :=
    hE (O₁ ∩ O₂) (β₁ - β₂) (σ₂ - σ₁) hO
      ((hβ₁.mono inter_subset_left).sub (hβ₂.mono inter_subset_right))
      ((hσ₂.mono inter_subset_right).sub (hσ₁.mono inter_subset_left))
      (fun p hp hne => by
        rw [(hβ₁.smooth.1.mono (inter_subset_inter_left _ inter_subset_left)).extDeriv_sub
          (hβ₂.smooth.1.mono (inter_subset_inter_left _ inter_subset_right)) ⟨hp, hne⟩,
          Pi.sub_apply, eq_sub_of_add_eq' ((e₁ p hp.1 hne).symm.trans (e₂ p hp.2 hne))]
        abel)
      (L₁ ∩ L₂) (hL₁.inter hL₂) (inter_subset_inter hs₁ hs₂)
  obtain ⟨A, B, hA, hB, hLA, hLB, hAB⟩ := SeparatedNhds.of_isCompact_isCompact
    (hL₁.diff hW₃) (hL₂.diff hW₃) (disjoint_left.2 fun p hp hp' => hp.2 (hKW ⟨hp.1, hp'.1⟩))
  set U₁ := O₁ ∩ (A ∪ W₃)
  set U₂ := O₂ ∩ (B ∪ W₃)
  have hU₁ : IsOpen U₁ := hO₁.inter (hA.union hW₃)
  have hU₂ : IsOpen U₂ := hO₂.inter (hB.union hW₃)
  have hUW : ∀ p ∈ U₁ ∩ U₂, p ∈ W₃ := fun p hp =>
    hp.1.2.elim (fun ha => hp.2.2.elim (fun hb => absurd hb (disjoint_left.1 hAB ha)) id) id
  obtain ⟨β, hβ, hβ₁', hβ₂'⟩ := ((hβ₁.mono inter_subset_left).sub
    (hγ'.mono (subset_univ U₁))).piecewise (hβ₂.mono inter_subset_left) hU₁ hU₂
    fun p hp hne => by
      show β₁ p - γ' p = β₂ p
      rw [he' p (hUW p hp) hne, Pi.sub_apply, sub_sub_cancel]
  obtain ⟨σ, hσ, hσ₁', hσ₂'⟩ := ((hσ₁.mono inter_subset_left).add
    (hτ'.mono (subset_univ U₁))).piecewise (hσ₂.mono inter_subset_left) hU₁ hU₂
    fun p hp hne => by
      show σ₁ p + τ' p = σ₂ p
      rw [← hd' p hne, Manifold.extDeriv_congr_of_eqOn (isOpen_inter_offDiagonal hW₃)
          (fun y hy => he' y hy.1 hy.2) ⟨hUW p hp, hne⟩,
        (hβ₁.smooth.1.mono (inter_subset_inter_left _ inter_subset_left)).extDeriv_sub
          (hβ₂.smooth.1.mono (inter_subset_inter_left _ inter_subset_right))
          (x := p) ⟨hWO (hUW p hp), hne⟩]
      have h := (e₁ p hp.1.1 hne).symm.trans (e₂ p hp.2.1 hne)
      rw [eq_sub_of_add_eq' h]
      abel
  refine ⟨U₁ ∪ U₂, hU₁.union hU₂, ?_,
    union_subset_union inter_subset_left inter_subset_left, σ, hσ, β, hβ, ?_⟩
  · rintro p (hp | hp)
    · refine Or.inl ⟨hs₁ hp, ?_⟩
      by_cases hw : p ∈ W₃
      · exact Or.inr hw
      · exact Or.inl (hLA ⟨hp, hw⟩)
    · refine Or.inr ⟨hs₂ hp, ?_⟩
      by_cases hw : p ∈ W₃
      · exact Or.inr hw
      · exact Or.inl (hLB ⟨hp, hw⟩)
  · rintro p (hp | hp) hne
    · rw [hσ₁' p hp, Manifold.extDeriv_congr_of_eqOn (isOpen_inter_offDiagonal hU₁)
          (fun y hy => hβ₁' y hy.1 hy.2) ⟨hp, hne⟩,
        (hβ₁.smooth.1.mono (inter_subset_inter_left _ inter_subset_left)).extDeriv_sub
          (hγ'.smooth.1.mono (inter_subset_inter_left _ (subset_univ U₁))) ⟨hp, hne⟩,
        hd' p hne, Pi.add_apply, e₁ p hp.1 hne]
      abel
    · rw [hσ₂' p hp, Manifold.extDeriv_congr_of_eqOn (isOpen_inter_offDiagonal hU₂)
          (fun y hy => hβ₂' y hy.1) ⟨hp, hne⟩, e₂ p hp.1 hne]

/-- **Solutions near every pair of a compact set give one near the set.** -/
theorem exists_splitsOn_of_local {δ : P.PairForm (q + 1)} (hE : ExtendsFromCompacts P q)
    (h : ∀ z ∈ V, ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ V ∧ SplitsOn P O δ) {K : Set (P.M × P.M)}
    (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ O ⊆ V ∧ SplitsOn P O δ := by
  obtain ⟨O, hO, hsub, hOV, hs⟩ := hK.induction_on
    (p := fun s => ∃ O, IsOpen O ∧ closure s ⊆ O ∧ O ⊆ V ∧ SplitsOn P O δ)
    ⟨∅, isOpen_empty, by simp, empty_subset V, 0,
      ⟨fun p hp => absurd hp (notMem_empty p), ⟨fun _ _ _ _ hm => absurd hm (notMem_empty _),
        fun _ _ _ _ hm => absurd hm (notMem_empty _)⟩⟩, 0,
      (IsRegular.isAdmissible ⟨fun p hp => absurd hp (notMem_empty p),
        ⟨fun _ _ _ _ hm => absurd hm (notMem_empty _),
          fun _ _ _ _ hm => absurd hm (notMem_empty _)⟩⟩), fun p hp => absurd hp (notMem_empty p)⟩
    (fun s t hst ⟨O, hO, hsub, hOV, hs⟩ => ⟨O, hO, (closure_mono hst).trans hsub, hOV, hs⟩)
    (fun s t ⟨O₁, hO₁, hsub₁, hV₁, hs₁⟩ ⟨O₂, hO₂, hsub₂, hV₂, hs₂⟩ => by
      obtain ⟨O, hO, hsub, hOV, hs⟩ := hs₁.union hE hs₂ hO₁ hO₂ isClosed_closure.isCompact
        isClosed_closure.isCompact hsub₁ hsub₂
      exact ⟨O, hO, closure_union.trans_subset hsub, hOV.trans (union_subset hV₁ hV₂), hs⟩)
    fun z hz => by
      obtain ⟨O, hO, hzO, hOV, hs⟩ := h z (hKV hz)
      obtain ⟨t, ht, htc, htO⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds hzO)
      exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, O, hO, htc.closure_eq.trans_subset htO, hOV, hs⟩
  exact ⟨O, hO, subset_closure.trans hsub, hOV, hs⟩

/-- **A solution near every pair, given exact slices.** -/
theorem exists_splitsOn_nhd {δ : P.PairForm (q + 1)} {τ : P.PairForm (q + 2)} (hV : IsOpen V)
    (hδ : IsAdmissible P V δ) (hτ : IsRegular P V τ)
    (hd : ∀ p ∈ V, p.1 ≠ p.2 →
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) δ p = τ p)
    (hex : ∀ x₀ r r' ε, IsChartRadius P V x₀ r → ∀ (hF : RegionFit P x₀ r r' ε)
      (σ : P.PairForm (q + 1)), IsRegular P (chartBox P x₀ r ×ˢ chartBox P x₀ r) σ →
      (∀ p ∈ chartBox P x₀ r ×ˢ chartBox P x₀ r, p.1 ≠ p.2 →
        Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (δ - σ) p = 0) →
      HasExactSlices (δ - σ) hF)
    (z : P.M × P.M) (hz : z ∈ V) : ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ V ∧ SplitsOn P O δ := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  rcases ne_or_eq z.1 z.2 with hne | heq
  · have hO := isOpen_inter_offDiagonal hV
    refine ⟨_, hO, ⟨hz, hne⟩, inter_subset_left, δ,
      ⟨hδ.smooth.1, hδ.vanishes.mono inter_subset_left⟩, 0,
      IsRegular.isAdmissible ⟨Manifold.isSmoothFormOn_zero, ?_⟩, fun p _ _ => ?_⟩
    · exact vanishesOnParts_iff.2 ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
    · have h := congrFun (Manifold.extDeriv_smul (I := II) (0 : ℝ) (0 : P.PairForm q)) p
      simp only [zero_smul, Pi.zero_apply, smul_zero] at h
      rw [h, add_zero]
  obtain ⟨x, y⟩ := z
  obtain rfl : x = y := heq
  obtain ⟨r, hr⟩ := exists_isChartRadius hV hz
  obtain ⟨σ₀, hσ₀, hσ₀v, hσ₀d⟩ := hr.exists_localPrimitive hτ.smooth
    (extDeriv_eq_zero_of_eq_extDeriv hV hδ hd) hτ.vanishes
  set V' := chartBox P x r ×ˢ chartBox P x r
  have hV' : IsOpen V' := isOpen_chartBox.prod isOpen_chartBox
  have hσr : IsRegular P V' σ₀ := ⟨hσ₀, hσ₀v.vanishesOnParts⟩
  have hdiff : IsAdmissible P V' (δ - σ₀) := (hδ.mono hr.subset).sub hσr.isAdmissible
  have hclosed : ∀ p ∈ V', p.1 ≠ p.2 → Manifold.extDeriv II (δ - σ₀) p = 0 := fun p hp hne => by
    rw [(hδ.smooth.1.mono (inter_subset_inter_left _ hr.subset)).extDeriv_sub
      (hσ₀.mono inter_subset_left) ⟨hp, hne⟩, hd p (hr.subset hp) hne, hσ₀d p hp, sub_self]
  have hr' : IsChartRadius P V' x r :=
    ⟨hr.pos, hr.target, subset_rfl, hr.mem_aPart, hr.mem_bPart⟩
  obtain ⟨r', ε, hF⟩ := exists_regionFit hr.pos x
  obtain ⟨W, hW, hxW, β, hβ, hβ0, hβd⟩ := hasLocalPrimitive_of_closed hr' hF hdiff.smooth hclosed
    hdiff.vanishes (hex x r r' ε hr hF σ₀ hσr hclosed)
  refine ⟨W ∩ V', hW.inter hV', ⟨hxW, ⟨mem_extChartAt_source x, mem_ball_self hr.pos⟩,
    ⟨mem_extChartAt_source x, mem_ball_self hr.pos⟩⟩, fun p hp => hr.subset hp.2,
    σ₀, hσr.mono inter_subset_right, β, ⟨hβ.mono inter_subset_left, hβ0.mono inter_subset_left⟩,
    fun p hp hne => ?_⟩
  rw [hβd p hp.1 hne, Pi.sub_apply, add_sub_cancel]

/-- A smooth cut-off. -/
theorem exists_cutoff {K : Set (P.M × P.M)} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ f : P.M × P.M → ℝ, ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ) ∞ f ∧
      tsupport f ⊆ O ∧ ∀ z ∈ K, ∀ᶠ y in 𝓝 z, f y = 1 := by
  obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (n := (⊤ : ℕ∞)) hO.isClosed_compl hK.isClosed
    (disjoint_left.2 fun _ h h' => h (hKO h'))
  refine ⟨f, f.contMDiff, fun z hz => ?_, fun z hz => eventually_nhdsSet_iff_forall.1 h1 z hz⟩
  by_contra hzO
  exact (notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 h0 z hzO)) hz

/-- **Cutting off a solution.** -/
theorem extendsFromCompacts_succ
    (h : ∀ (V : Set (P.M × P.M)) (δ : P.PairForm (q + 1)) (τ : P.PairForm (q + 2)), IsOpen V →
      IsAdmissible P V δ → IsRegular P V τ →
      (∀ p ∈ V, p.1 ≠ p.2 →
        Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) δ p = τ p) →
      ∀ K : Set (P.M × P.M), IsCompact K → K ⊆ V →
        ∃ O, IsOpen O ∧ K ⊆ O ∧ O ⊆ V ∧ SplitsOn P O δ) :
    ExtendsFromCompacts P (q + 1) := by
  intro V γ τ hV hγ hτ hd K hK hKV
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  obtain ⟨O, hO, hKO, hOV, σ, hσ, g, hg, he⟩ := h V γ τ hV hγ hτ hd K hK hKV
  obtain ⟨f, hf, hfO, hf1⟩ := exists_cutoff hK hO hKO
  have hfs := hσ.fun_smul hf hfO
  have hfg := hg.fun_smul hO hf hfO
  set W := O ∩ interior {z | f z = 1}
  have hW : IsOpen W := hO.inter isOpen_interior
  refine ⟨W, hW, fun z hz => ⟨hKO hz, mem_interior_iff_mem_nhds.2 (hf1 z hz)⟩,
    inter_subset_left.trans hOV,
    (fun z => f z • σ z) + Manifold.extDeriv II (fun z => f z • g z),
    hfs.isAdmissible.add (hfg.extDeriv isOpen_univ), _, hfs.extDeriv isOpen_univ,
    fun p hne => ?_, fun p hp hne => ?_⟩
  · have hD := isOpen_inter_offDiagonal (P := P) (O := univ) isOpen_univ
    rw [(hfs.smooth.mono inter_subset_left).extDeriv_add (hfg.smooth.1.extDeriv hD)
        ⟨mem_univ p, hne⟩,
      Manifold.extDeriv_extDeriv_apply hD hfg.smooth.1 ⟨mem_univ p, hne⟩, add_zero]
  · have hone : ∀ y ∈ W, f y = 1 := fun y hy => interior_subset (s := {z | f z = 1}) hy.2
    rw [he p hp.1 hne, Pi.add_apply, Manifold.extDeriv_congr_of_eqOn (η' := g)
      (isOpen_inter_offDiagonal hW) (fun y hy => by rw [hone y hy.1, one_smul]) ⟨hp, hne⟩,
      hone p hp, one_smul]

/-- **In degree zero the form is smooth across the diagonal.** -/
theorem extendsFromCompacts_zero (hn : 1 ≤ n) : ExtendsFromCompacts P 0 := by
  intro V γ τ hV hγ hτ hd K hK hKV
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hloc : ∀ z ∈ V, ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ V ∧ ∃ σ : P.PairForm 0,
      IsRegular P O σ ∧ ∀ p ∈ O, p.1 ≠ p.2 → γ p = σ p := by
    intro z hz
    rcases ne_or_eq z.1 z.2 with hne | heq
    · exact ⟨_, isOpen_inter_offDiagonal hV, ⟨hz, hne⟩, inter_subset_left, γ,
        ⟨hγ.smooth.1, hγ.vanishes.mono inter_subset_left⟩, fun _ _ _ => rfl⟩
    obtain ⟨x, y⟩ := z
    obtain rfl : x = y := heq
    obtain ⟨r, hr⟩ := exists_isChartRadius hV hz
    obtain ⟨σ₀, hσ₀, hσ₀v, hσ₀d⟩ := hr.exists_localPrimitive hτ.smooth
      (extDeriv_eq_zero_of_eq_extDeriv hV hγ hd) hτ.vanishes
    set V' := chartBox P x r ×ˢ chartBox P x r
    have hσr : IsRegular P V' σ₀ := ⟨hσ₀, hσ₀v.vanishesOnParts⟩
    have hdiff : IsAdmissible P V' (γ - σ₀) := (hγ.mono hr.subset).sub hσr.isAdmissible
    have hr' : IsChartRadius P V' x r :=
      ⟨hr.pos, hr.target, subset_rfl, hr.mem_aPart, hr.mem_bPart⟩
    obtain ⟨r', ε, hF⟩ := exists_regionFit hr.pos x
    obtain ⟨W, hW, hxW, a, he, -, hWV⟩ := exists_localConst hn hr' hF hdiff.smooth
      (fun p hp hne => by
        rw [(hγ.smooth.1.mono (inter_subset_inter_left _ hr.subset)).extDeriv_sub
          (hσ₀.mono inter_subset_left) ⟨hp, hne⟩, hd p (hr.subset hp) hne, hσ₀d p hp, sub_self])
      hdiff.vanishes
    refine ⟨W, hW, hxW, hWV.trans hr.subset, _, (hσr.mono hWV).add ⟨fun p hp => ?_,
      (hdiff.vanishes.mono hWV).congr fun p hp hne => (he p hp hne).symm⟩,
      fun p hp hne => by rw [Pi.add_apply, ← he p hp hne, Pi.sub_apply, add_sub_cancel]⟩
    exact Manifold.LocalCohomology.contDiffWithinAt_chartForm
      (by rw [extChartAt_prod]; exact ⟨(hWV hp).1.1, (hWV hp).2.1⟩) contDiffWithinAt_const
  obtain ⟨O, hO, hKO, hOV, σ, hσ, he⟩ := hK.induction_on
    (p := fun s => ∃ O, IsOpen O ∧ s ⊆ O ∧ O ⊆ V ∧ ∃ σ : P.PairForm 0,
      IsRegular P O σ ∧ ∀ p ∈ O, p.1 ≠ p.2 → γ p = σ p)
    ⟨∅, isOpen_empty, subset_rfl, empty_subset V, 0, ⟨Manifold.isSmoothFormOn_zero,
      ⟨fun _ _ _ _ hm => absurd hm (notMem_empty _), fun _ _ _ _ hm => absurd hm (notMem_empty _)⟩⟩,
      fun p hp => absurd hp (notMem_empty p)⟩
    (fun s t hst ⟨O, hO, hsub, h⟩ => ⟨O, hO, hst.trans hsub, h⟩)
    (fun s t ⟨O₁, hO₁, hs₁, hV₁, σ₁, hσ₁, e₁⟩ ⟨O₂, hO₂, hs₂, hV₂, σ₂, hσ₂, e₂⟩ => by
      obtain ⟨σ, hσ, h₁, h₂⟩ := hσ₁.piecewise hσ₂ hO₁ hO₂
        fun p hp hne => (e₁ p hp.1 hne).symm.trans (e₂ p hp.2 hne)
      exact ⟨O₁ ∪ O₂, hO₁.union hO₂, union_subset_union hs₁ hs₂, union_subset hV₁ hV₂, σ, hσ,
        fun p hp hne => hp.elim (fun h => (e₁ p h hne).trans (h₁ p h).symm)
          fun h => (e₂ p h hne).trans (h₂ p h).symm⟩)
    fun z hz => by
      obtain ⟨O, hO, hzO, h⟩ := hloc z (hKV hz)
      exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO), O, hO, subset_rfl, h⟩
  obtain ⟨f, hf, hfO, hf1⟩ := exists_cutoff hK hO hKO
  have hfs := hσ.fun_smul hf hfO
  refine ⟨O ∩ interior {z | f z = 1}, hO.inter isOpen_interior,
    fun z hz => ⟨hKO hz, mem_interior_iff_mem_nhds.2 (hf1 z hz)⟩, inter_subset_left.trans hOV,
    _, hfs.isAdmissible, _, hfs.extDeriv isOpen_univ, fun _ _ => rfl, fun p hp hne => ?_⟩
  show f p • σ p = γ p
  rw [show f p = 1 from interior_subset (s := {z | f z = 1}) hp.2, one_smul, he p hp.1 hne]

/-- **Below the degree of the propagators forms with smooth derivative extend.** -/
theorem extendsFromCompacts_of_lt (hq : q < n) : ExtendsFromCompacts P q := by
  induction q with
  | zero => exact extendsFromCompacts_zero hq
  | succ q ih =>
    exact extendsFromCompacts_succ fun V δ τ hV hδ hτ hd K hK hKV =>
      exists_splitsOn_of_local (ih (by omega))
        (exists_splitsOn_nhd hV hδ hτ hd fun _ _ _ _ _ hF σ _ _ =>
          hasExactSlices_of_ne (by omega) hF (δ - σ)) hK hKV

/-- The integrals over small spheres do not see a smooth form. -/
theorem tendsto_integral_spherePair_sub_smooth (hV : IsOpen V) {δ σ : P.PairForm n} {y : P.M}
    (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) (hyV : (y, y) ∈ V)
    (hδ : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (V ∩ {z | z.1 ≠ z.2}) δ)
    (hσ : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) V σ)
    (h : Tendsto (fun s => chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y s) δ))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y s) (δ - σ)))
      (𝓝[>] 0) (𝓝 0) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set φ := extChartAt (𝓡∂ (n + 1)) y
  obtain ⟨f, hf, hfV, hf1⟩ := exists_cutoff isCompact_singleton hV (singleton_subset_iff.2 hyV)
  set γ : P.PairForm n := fun z => f z • σ z
  have hγ : Manifold.IsSmoothForm II γ :=
    ((hσ.mono fun _ hz => hz.2).fun_smul (W := univ) hf hfV).isSmoothForm
  have h2 := h.sub (tendsto_integral_spherePair_zero hγ hy)
  rw [sub_zero] at h2
  refine h2.congr' ?_
  -- the small spheres are where the cut-off is one
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ u,
      spherePair P y s u ∈ V ∧ f (spherePair P y s u) = 1 := by
    have hc : ContinuousAt (fun w => ((φ.symm w, y) : P.M × P.M)) (φ y) := by
      have hT : φ.target ∈ 𝓝 (φ y) := by
        obtain ⟨R, hR, hball⟩ := exists_closedBall_subset_interior_target hy
        exact mem_of_superset (closedBall_mem_nhds _ hR) (hball.trans interior_subset)
      exact ((continuousOn_extChartAt_symm y).continuousAt hT).prodMk continuousAt_const
    have hev := hc.tendsto.eventually (p := fun z => z ∈ V ∧ f z = 1) (by
      rw [extChartAt_to_inv]
      exact Filter.Eventually.and (hV.mem_nhds hyV) (hf1 _ rfl))
    obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    filter_upwards [Ioo_mem_nhdsGT hR] with s hs u
    exact hball _ (by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le,
        norm_eq_of_mem_sphere u, mul_one]
      exact hs.2)
  filter_upwards [eventually_contMDiff_spherePair hy, hnear] with s hs hs1
  set g := spherePair P y s
  have hA : Manifold.IsSmoothForm (𝓡 n) (Manifold.pullback (𝓡 n) II g δ) :=
    Manifold.isSmoothForm_of_forall_contDiffWithinAt fun u =>
      Manifold.contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun u' => hs.1 u')
        (hδ _ ⟨(hs1 u).1, hs.2 u⟩)
  have hpt : Manifold.pullback (𝓡 n) II g (δ - σ) =
      Manifold.pullback (𝓡 n) II g δ - Manifold.pullback (𝓡 n) II g γ := by
    rw [Manifold.pullback_sub]
    congr 1
    funext u
    ext w
    simp [Manifold.pullback_apply, γ, (hs1 u).2]
  have hadd := Manifold.integral_add_of_continuousInCharts (I := 𝓡 n)
    (Manifold.sphereOrientation n) (hA.sub (hγ.pullback hs.1)).continuousInCharts
    (hγ.pullback hs.1).continuousInCharts finrank_euclideanSpace_fin.symm
  rw [hpt, ((congrArg (Manifold.integral (𝓡 n) (Manifold.sphereOrientation n))
    (funext fun u => (sub_add_cancel (Manifold.pullback (𝓡 n) II g δ u)
      (Manifold.pullback (𝓡 n) II g γ u)).symm)).trans hadd :
    Manifold.integral (𝓡 n) (Manifold.sphereOrientation n) (Manifold.pullback (𝓡 n) II g δ) = _)]
  ring

/-- **In the degree of the propagators**, for integrals over small spheres tending to zero. -/
theorem exists_splitsOn_of_tendsto {P : PolarisedManifold (q + 1)} {V : Set (P.M × P.M)}
    {δ : P.PairForm (q + 1)} {τ : P.PairForm (q + 2)} (hV : IsOpen V)
    (hδ : IsAdmissible P V δ) (hτ : IsRegular P V τ)
    (hd : ∀ p ∈ V, p.1 ≠ p.2 →
      Manifold.extDeriv ((𝓡∂ (q + 1 + 1)).prod (𝓡∂ (q + 1 + 1))) δ p = τ p)
    (hlim : ∀ y : P.M, (𝓡∂ (q + 1 + 1)).IsInteriorPoint y → (y, y) ∈ V →
      Tendsto (fun s => chartSign P y *
        Manifold.integral (𝓡 (q + 1)) (Manifold.sphereOrientation (q + 1))
          (Manifold.pullback (𝓡 (q + 1)) ((𝓡∂ (q + 1 + 1)).prod (𝓡∂ (q + 1 + 1)))
            (spherePair P y s) δ)) (𝓝[>] 0) (𝓝 0))
    {K : Set (P.M × P.M)} (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ O ⊆ V ∧ SplitsOn P O δ := by
  refine exists_splitsOn_of_local (extendsFromCompacts_of_lt q.lt_succ_self)
    (exists_splitsOn_nhd hV hδ hτ hd fun x₀ r r' ε h hF σ hσ hc => ?_) hK hKV
  set φ := extChartAt (𝓡∂ (q + 1 + 1)) x₀
  set V' := chartBox P x₀ r ×ˢ chartBox P x₀ r
  set b₁ := φ x₀ + (r' / 2) • normalVector (q + 1)
  have hV' : IsOpen V' := isOpen_chartBox.prod isOpen_chartBox
  obtain ⟨hU, -, hb₁⟩ := hF.base_props
  have hb₁0 : 0 < b₁ 0 := by
    have h1 := interior_mono inter_subset_right hb₁
    rwa [interior_range_modelWithCornersEuclideanHalfSpace] at h1
  have hfit := hF.fit (modelCentre_mem (B := hF.base ∩ range (𝓡∂ (q + 1 + 1))) hF.ratio_pos
    (interior_subset hb₁) (u := normalVector (q + 1)) (by simp))
  rw [show (modelPair (modelCentre b₁ (normalVector (q + 1)))).1 = b₁ by
    simp [modelPair, modelCentre]] at hfit
  set y := φ.symm b₁
  have hyb : y ∈ chartBox P x₀ r := h.symm_mem hfit.1
  have hy : (𝓡∂ (q + 1 + 1)).IsInteriorPoint y := by
    refine (((𝓡∂ (q + 1 + 1)).isInteriorPoint_or_isBoundaryPoint y).resolve_right fun hb => ?_)
    have h0 := (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero
      (φ.map_target (h.target hfit.1))).1 hb
    rw [φ.right_inv (h.target hfit.1)] at h0
    exact hb₁0.ne' h0
  obtain ⟨ρ, hρ⟩ := exists_isChartRadius hV' (x₀ := y) ⟨hyb, hyb⟩
  obtain ⟨ρ', e, hF'⟩ := exists_regionFit hρ.pos y
  have hA : IsAdmissible P V' (δ - σ) := (hδ.mono h.subset).sub hσ.isAdmissible
  exact hasExactSlices_of_hasLocalPrimitive h hF (hasLocalPrimitive_of_closed hρ hF'
    hA.smooth (fun p hp => hc p (hρ.subset hp)) hA.vanishes
    (hasExactSlices_of_tendsto hy hρ hF' (tendsto_integral_spherePair_sub_smooth hV' hy
      ⟨hyb, hyb⟩ (hδ.smooth.1.mono (inter_subset_inter_left _ h.subset)) hσ.smooth
      (hlim y hy (h.subset ⟨hyb, hyb⟩)))))

end FieldTheoryResults.BV
