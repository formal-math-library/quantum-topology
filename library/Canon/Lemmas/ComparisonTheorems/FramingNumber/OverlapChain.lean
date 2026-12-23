/-
The part of a chain in one of two open sets, and integrals of forms which are exact between them.
-/
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Geometry.Manifold.InteriorSmoothing
import Canon.Lemmas.Geometry.Manifold.SingularChainMaps
import Canon.Lemmas.Geometry.Manifold.OpenRestrict
import Canon.Lemmas.Manifold.DeRhamPeriods.Chains
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Canon.Lemmas.Manifold.LocalCohomology.Contraction
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique

/-!
# Integrals of forms with a closed transition form

Two open sets `O` and `O'` cover a manifold, and a chain `c` has its boundary in `O`.  Up to a
boundary and a chain in `O` it is a chain `b` in `O'`, with boundary in the intersection.  A form
which has primitives on both sets has over `c` the integral of their difference over the boundary of
`b`; in particular this holds for a form `d (Φ(l) τ)` with a closed form `τ` on the intersection and
a function `l` which goes from zero to one between the two sets.

## Main results

* `ComparisonTheorems.FramingNumber.exists_chain_schainIntegral_eq`: a form with two primitives.
* `ComparisonTheorems.FramingNumber.exists_chain_chainIntegral_eq`: a form which is exact between the
  sets.
-/

open Set Filter TopologicalSpace SingularSubdivision
open scoped Manifold ContDiff Topology
open Manifold.DeRhamPeriods Manifold.LocalCohomology AlgebraicTopology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {k : ℕ}

/-- **A form with two primitives.**  For open sets `O` and `O'` covering the manifold, a smooth
chain `c` with boundary in a subset `S` of `O` is, up to a boundary and a chain in `O`, a smooth
chain `b` in `O'`, and the integral over `c` of a closed form with primitives `β` on `O` and `β'` on
`O'` is the integral of `β' - β` over the boundary of `b`, if the form and `β` vanish on `S`. -/
theorem exists_chain_schainIntegral_eq {O O' S : Set M} (hO : IsOpen O) (hO' : IsOpen O')
    (hcov : O ∪ O' = univ) (hS : S ⊆ O) {c : SChain M (k + 1 + 1)}
    (hc : c ∈ smoothChains I M (k + 1 + 1)) (hcS : sbdry M (k + 1) c ∈ chainsIn S (k + 1)) :
    ∃ b ∈ smoothChains I M (k + 1 + 1), b ∈ chainsIn O' (k + 1 + 1) ∧
      sbdry M (k + 1) b ∈ chainsIn (O ∩ O') (k + 1) ∧
      (∃ w, ∃ r ∈ chainsIn O (k + 1 + 1), c = b + sbdry M (k + 1 + 1) w + r) ∧
      ∀ (η : (x : M) → TangentSpace I x [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ)
        (β β' : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        Manifold.IsSmoothForm I η → Manifold.extDeriv I η = 0 →
        β ∈ smoothFormsOn (unrestricted (I := I) (M := M)) O (k + 1) →
        β' ∈ smoothFormsOn (unrestricted (I := I) (M := M)) O' (k + 1) →
        (∀ x ∈ O, Manifold.extDeriv I β x = η x) → (∀ x ∈ O', Manifold.extDeriv I β' x = η x) →
        (∀ x ∈ S, β x = 0) → (∀ x ∈ S, η x = 0) →
        schainIntegral I η c = schainIntegral I (β' - β) (sbdry M (k + 1) b) := by
  obtain ⟨D, hD, hDA, a, ha, b, hb, hab, hs⟩ := exists_small_decomposition hO hO' (c := c)
    (hcov ▸ fun σ _ => subset_univ _)
  obtain ⟨has, hbs⟩ := hs _ (isAffineStable_smoothMaps I M) hc
  set e := sbdry M (k + 1) c - sbdry M (k + 1) (D (k + 1) (sbdry M (k + 1) c)) with he
  have heS : e ∈ chainsIn S (k + 1) :=
    Submodule.sub_mem _ hcS (sbdry_mem_chainsIn (hD _ _ _ hcS))
  have hae : sbdry M (k + 1) a = e - sbdry M (k + 1) b := by
    have h := congrArg (sbdry M (k + 1)) hab
    rw [map_add, map_add, map_add, sbdry_sbdry, add_zero] at h
    exact eq_sub_of_add_eq (eq_sub_of_add_eq h.symm)
  have hbO : sbdry M (k + 1) b ∈ chainsIn (O ∩ O') (k + 1) := by
    rw [chainsIn_inter]
    refine ⟨?_, sbdry_mem_chainsIn hb⟩
    rw [show sbdry M (k + 1) b = e - sbdry M (k + 1) a by rw [hae]; abel]
    exact Submodule.sub_mem _ (chainsIn_mono hS heS) (sbdry_mem_chainsIn ha)
  refine ⟨b, hbs, hb, hbO, ⟨D _ c, a + D (k + 1) (sbdry M (k + 1) c), Submodule.add_mem _ ha
    (chainsIn_mono hS (hD _ _ _ hcS)), by rw [← add_assoc]; nth_rw 1 [hab]; abel⟩,
    fun η β β' hη hηd hβ hβ' hdβ hdβ' hβS hηS => ?_⟩
  have h1 : schainIntegral I η a = -schainIntegral I β (sbdry M (k + 1) b) := by
    rw [schainIntegral_congr ha fun y hy => (hdβ y hy).symm, schainIntegral_extDeriv hO hβ has ha,
      hae, map_sub, schainIntegral_congr heS (θ := 0) fun y hy => hβS y hy, schainIntegral_zero,
      zero_sub]
  have h2 : schainIntegral I η b = schainIntegral I β' (sbdry M (k + 1) b) := by
    rw [schainIntegral_congr hb fun y hy => (hdβ' y hy).symm,
      schainIntegral_extDeriv hO' hβ' hbs hb]
  have h3 : schainIntegral I η (sbdry M (k + 1 + 1) (D (k + 1 + 1) c)) = 0 :=
    schainIntegral_sbdry_eq_zero (P := unrestricted (I := I) (M := M)) isOpen_univ
      ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hη _, fun y _ => congrFun hηd y⟩
      (hDA _ (isAffineStable_smoothMaps I M) _ _ hc) fun σ _ => subset_univ _
  have h4 : schainIntegral I η (D (k + 1) (sbdry M (k + 1) c)) = 0 := by
    rw [schainIntegral_congr (hD _ _ _ hcS) (θ := 0) fun y hy => hηS y hy, schainIntegral_zero]
  rw [schainIntegral_sub (hO.inter hO') (smoothFormsOn_anti inter_subset_right _ hβ')
    (smoothFormsOn_anti inter_subset_left _ hβ) (sbdry_mem_smoothChains hbs) hbO]
  have h := congrArg (schainIntegral I η) hab
  rw [map_add, map_add, map_add, h1, h2, h3, h4] at h
  linarith

/-- **A form which is exact between two open sets.**  Let the open sets `O` and `O'` cover the
manifold, `τ` be a closed form on their intersection `U`, and `l` a function which is zero near the
points off `O'` and one near the points off `O`.  The integral of a form which is `d (Φ(l) τ)` on
`U` and zero off `U` over a smooth chain with boundary in a subset of `O` near which `l` is zero is
`Φ(0) - Φ(1)` times the integral of `τ` over the boundary of the part of the chain in `O'`. -/
theorem exists_chain_chainIntegral_eq {O O' U : Opens M} (hcov : (O : Set M) ∪ O' = univ)
    (hU : O ⊓ O' = U) {τ : (x : U) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hτs : Manifold.IsSmoothForm I τ) (hτd : Manifold.extDeriv I τ = 0) {S : Set M} (hS : S ⊆ O)
    {c : Manifold.SmoothSimplex I M (k + 1 + 1) →₀ ℤ}
    (hcS : sbdry M (k + 1) (Manifold.toSChain (k + 1 + 1) c) ∈ chainsIn S (k + 1))
    {l : M → ℝ} (hl : ContMDiff I 𝓘(ℝ, ℝ) ∞ l) (hl0 : ∀ x ∉ O', ∀ᶠ y in 𝓝 x, l y = 0)
    (hl1 : ∀ x ∉ O, ∀ᶠ y in 𝓝 x, l y = 1) (hlS : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, l y = 0)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {η : (x : M) → TangentSpace I x [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ} (hη : Manifold.IsSmoothForm I η)
    (hηd : Manifold.extDeriv I η = 0)
    (h : ∀ x : U, Manifold.pullback I I (Subtype.val : U → M) η x =
      Manifold.extDeriv I (fun y : U => Φ (l y) • τ y) x)
    (h0 : ∀ x ∉ U, η x = 0) :
    ∃ (b : Manifold.SmoothSimplex I O' (k + 1 + 1) →₀ ℤ)
      (z : Manifold.SmoothSimplex I U (k + 1) →₀ ℤ),
      Manifold.pushChain (contMDiff_subtype_val (I := I) (n := ∞) (U := U)) (k + 1) z =
        Manifold.pushChain (contMDiff_subtype_val (I := I) (n := ∞) (U := O')) (k + 1)
          (Manifold.chainBoundary (k + 1) b) ∧
      Manifold.chainBoundary k z = 0 ∧
      HomologousRel (O : Set M) (singularChainPush (k + 1 + 1) (Manifold.opensIncl O')
        (Manifold.toSingularChain (k + 1 + 1) b)) (Manifold.toSingularChain (k + 1 + 1) c) ∧
      Manifold.chainIntegral I η c = (Φ 0 - Φ 1) * Manifold.chainIntegral I τ z := by
  classical
  have hmem : ∀ x, x ∈ O → x ∈ O' → x ∈ U := fun x h1 h2 => hU ▸ ⟨h1, h2⟩
  -- the form on the intersection, extended by zero
  let F : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ := fun x =>
    if hx : x ∈ U then (show E [⋀^Fin (k + 1)]→L[ℝ] ℝ from τ ⟨x, hx⟩) else 0
  have hFτ : Manifold.pullback I I (Subtype.val : U → M) F = τ := funext fun x => by
    rw [Manifold.pullback_subtypeVal_apply]
    exact dif_pos x.2
  have hF : F ∈ smoothFormsOn (unrestricted (I := I) (M := M)) U (k + 1) := fun x hx => by
    have heq := Manifold.formInChartB_pullback_subtypeVal_eventuallyEq (I := I) U F ⟨x, hx⟩
    rw [hFτ] at heq
    exact ⟨(hτs.contDiffWithinAt ⟨x, hx⟩).congr_of_eventuallyEq heq.symm
      (heq.symm.self_of_nhdsWithin (mem_range_self _)), trivial⟩
  -- the primitives
  let B : ℝ → (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ := fun a x => (Φ (l x) - Φ a) • F x
  have hBU : ∀ a, B a ∈ smoothFormsOn (unrestricted (I := I) (M := M)) U (k + 1) := fun a =>
    fun_smul_mem_smoothFormsOn ((hΦ.sub contDiff_const).contMDiff.comp hl) hF
  have hB0 : ∀ a x, (∀ᶠ y in 𝓝 x, l y = a) → ∀ᶠ y in 𝓝 x, B a y = 0 := fun a x hx =>
    hx.mono fun y hy => by simp only [B, hy, sub_self, zero_smul]
  have hBd : ∀ a, ∀ x ∈ U, Manifold.extDeriv I (B a) x = η x := fun a x hx => by
    have hp : Manifold.pullback I I (Subtype.val : U → M) (B a) +
        Φ a • τ = fun y : U => Φ (l y) • τ y := funext fun y => by
      rw [Pi.add_apply, Pi.smul_apply, show Manifold.pullback I I (Subtype.val : U → M) (B a) y =
        (Φ (l y) - Φ a) • Manifold.pullback I I (Subtype.val : U → M) F y from rfl, hFτ, ← add_smul,
        sub_add_cancel]
    have hs : Manifold.IsSmoothForm I (Manifold.pullback I I (Subtype.val : U → M) (B a)) :=
      Manifold.isSmoothForm_of_forall_contDiffWithinAt fun y =>
        Manifold.contDiffWithinAt_formInChart_pullback
          (Eventually.of_forall fun z => contMDiff_subtype_val z) (hBU a y y.2).1
    have h1 := h ⟨x, hx⟩
    rw [← hp, Manifold.extDeriv_add hs (hτs.const_smul _), Manifold.extDeriv_smul, hτd, smul_zero,
      add_zero, Manifold.extDeriv_pullback_apply
        (Eventually.of_forall fun z => contMDiff_subtype_val z)
        (differentiableWithinAt_of_mem (hBU a) hx), Manifold.pullback_subtypeVal_apply,
      Manifold.pullback_subtypeVal_apply] at h1
    exact h1.symm
  have hBs : ∀ a (V : Opens M), (∀ x ∈ V, x ∉ U → ∀ᶠ y in 𝓝 x, l y = a) →
      B a ∈ smoothFormsOn (unrestricted (I := I) (M := M)) V (k + 1) ∧
        ∀ x ∈ V, Manifold.extDeriv I (B a) x = η x := fun a V hV => by
    refine ⟨mem_smoothFormsOn_of_eventuallyEq fun x hx => ?_, fun x hx => ?_⟩ <;>
      by_cases hxU : x ∈ U
    · exact ⟨B a, (hBU a x hxU).1, trivial, Eventually.of_forall fun _ => rfl⟩
    · exact ⟨0, Manifold.isSmoothForm_zero.contDiffWithinAt x, trivial, hB0 a x (hV x hx hxU)⟩
    · exact hBd a x hxU
    · rw [h0 x hxU, Manifold.extDeriv_congr_of_eventuallyEq (η' := 0) (hB0 a x (hV x hx hxU)),
        extDeriv_zero_apply]
  obtain ⟨hβ, hdβ⟩ := hBs 0 O fun x hx hxU => hl0 x fun hx' => hxU (hmem x hx hx')
  obtain ⟨hβ', hdβ'⟩ := hBs 1 O' fun x hx hxU => hl1 x fun hx' => hxU (hmem x hx' hx)
  obtain ⟨b', hbs, hbO', hbO, hbc, hint⟩ := exists_chain_schainIntegral_eq (I := I) O.isOpen
    O'.isOpen hcov hS (Manifold.toSChain_mem c) hcS
  have h1 := hint η (B 0) (B 1) hη hηd hβ hβ' hdβ hdβ'
    (fun x hx => (hB0 0 x (hlS x hx)).self_of_nhds) fun x hx => by
      rw [← hdβ x (hS hx), Manifold.extDeriv_congr_of_eventuallyEq (η' := 0) (hB0 0 x (hlS x hx)),
        extDeriv_zero_apply]
  obtain ⟨b', rfl⟩ := Manifold.exists_toSChain_eq hbs
  obtain ⟨b, rfl, -⟩ := Manifold.exists_pushChain_subtypeVal_eq (W := O') (c := b')
    fun σ hσ t => hbO' (Manifold.mem_support_toSChain hσ) (mem_range_self t)
  rw [Manifold.sbdry_toSChain] at h1 hbO
  obtain ⟨z, hz, hzb⟩ := Manifold.exists_pushChain_subtypeVal_eq (W := U)
    (c := Manifold.chainBoundary (k + 1) (Manifold.pushChain
      (contMDiff_subtype_val (I := I) (n := ∞) (U := O')) (k + 1 + 1) b)) fun σ hσ t => by
      obtain ⟨h2, h3⟩ := hbO (Manifold.mem_support_toSChain hσ) (mem_range_self t)
      exact hmem _ h2 h3
  refine ⟨b, z, hz.trans (Manifold.chainBoundary_pushChain _ _ _),
    hzb (Manifold.toSChain_injective (by
      rw [← Manifold.sbdry_toSChain, ← Manifold.sbdry_toSChain, sbdry_sbdry, map_zero])), ?_, ?_⟩
  · obtain ⟨w, r, hr, e⟩ := hbc
    refine ⟨(schainEquiv M _).symm w, (schainEquiv M _).symm r,
      smallSupp_schainEquiv_iff.1 ?_, (schainEquiv M (k + 1 + 1)).injective ?_⟩
    · rw [LinearEquiv.apply_symm_apply]
      exact smallSupp_iff_mem_chainsIn.2 hr
    · refine (schainEquiv_boundary _).trans ?_
      rw [LinearEquiv.apply_symm_apply, map_sub, map_sub, LinearEquiv.apply_symm_apply,
        Manifold.schainEquiv_toSingularChain, e,
        show Manifold.opensIncl O' = ⟨Subtype.val, _⟩ from rfl,
        ← Manifold.toSingularChain_pushChain (contMDiff_subtype_val (I := I) (n := ∞) (U := O')),
        Manifold.schainEquiv_toSingularChain]
      abel
  · rw [← Manifold.DeRhamPeriods.schainIntegral_toSChain, h1, schainIntegral_congr hbO
      (θ := (Φ 0 - Φ 1) • F) fun y _ => ?_, schainIntegral_smul, schainIntegral_toSChain, ← hz,
      Manifold.chainIntegral_pushChain, hFτ]
    rw [Pi.sub_apply, Pi.smul_apply, ← sub_smul]
    congr 1
    ring

end ComparisonTheorems.FramingNumber
