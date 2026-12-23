/-
Integrals of a closed form with primitives on two open sets.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.OverlapChain
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp

/-!
# Closed forms with primitives on two open sets

Two open sets `O` and `O'` cover a manifold, and a closed form has primitives `β` on `O` and `β'` on
`O'`.  Its integral over a cycle is the integral of `β' - β` over a cycle in the intersection, the
boundary of the part of the cycle in `O'`.

## Main results

* `ComparisonTheorems.FramingNumber.exists_chain_chainIntegral_eq_sub`.
-/

open Set Filter TopologicalSpace SingularSubdivision
open scoped Manifold ContDiff Topology
open Manifold.DeRhamPeriods Manifold.LocalCohomology AlgebraicTopology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- **A form on an open set extends** to a form on the manifold which is smooth on this set. -/
theorem exists_smoothFormsOn_pullback_eq {V : Opens M}
    {β : (x : V) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hβ : Manifold.IsSmoothForm I β) :
    ∃ F ∈ smoothFormsOn (unrestricted (I := I) (M := M)) V k,
      Manifold.pullback I I (Subtype.val : V → M) F = β ∧
      ∀ x : V, Manifold.extDeriv I F x.1 = Manifold.extDeriv I β x := by
  classical
  let F : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ := fun x =>
    if hx : x ∈ V then (show E [⋀^Fin k]→L[ℝ] ℝ from β ⟨x, hx⟩) else 0
  have hFβ : Manifold.pullback I I (Subtype.val : V → M) F = β := funext fun x => by
    rw [Manifold.pullback_subtypeVal_apply]
    exact dif_pos x.2
  have hF : F ∈ smoothFormsOn (unrestricted (I := I) (M := M)) V k := fun x hx => by
    have heq := Manifold.formInChartB_pullback_subtypeVal_eventuallyEq (I := I) V F ⟨x, hx⟩
    rw [hFβ] at heq
    exact ⟨(hβ.contDiffWithinAt ⟨x, hx⟩).congr_of_eventuallyEq heq.symm
      (heq.symm.self_of_nhdsWithin (mem_range_self _)), trivial⟩
  refine ⟨F, hF, hFβ, fun x => ?_⟩
  have h := Manifold.extDeriv_pullback_apply
    (Eventually.of_forall fun z => contMDiff_subtype_val (I := I) (n := ∞) z)
    (differentiableWithinAt_of_mem hF x.2)
  rw [hFβ, Manifold.pullback_subtypeVal_apply] at h
  exact h.symm

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- **A closed form with primitives on two open sets** which cover the manifold: its integral over a
cycle is the integral of the difference of the primitives over a cycle in the intersection. -/
theorem exists_chain_chainIntegral_eq_sub {O O' U : Opens M} (hcov : (O : Set M) ∪ O' = univ)
    (hO : U ≤ O) (hO' : U ≤ O') (hU : O ⊓ O' ≤ U)
    {c : Manifold.SmoothSimplex I M (k + 1 + 1) →₀ ℤ} (hc : Manifold.chainBoundary (k + 1) c = 0) :
    ∃ (b : Manifold.SmoothSimplex I O' (k + 1 + 1) →₀ ℤ)
      (z : Manifold.SmoothSimplex I U (k + 1) →₀ ℤ),
      Manifold.pushChain (contMDiff_subtype_val (I := I) (n := ∞) (U := U)) (k + 1) z =
        Manifold.pushChain (contMDiff_subtype_val (I := I) (n := ∞) (U := O')) (k + 1)
          (Manifold.chainBoundary (k + 1) b) ∧
      Manifold.chainBoundary k z = 0 ∧
      HomologousRel (O : Set M) (singularChainPush (k + 1 + 1) (Manifold.opensIncl O')
        (Manifold.toSingularChain (k + 1 + 1) b)) (Manifold.toSingularChain (k + 1 + 1) c) ∧
      ∀ (η : (x : M) → TangentSpace I x [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ)
        (β : (x : O) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ)
        (β' : (x : O') → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        Manifold.IsSmoothForm I η → Manifold.extDeriv I η = 0 →
        Manifold.IsSmoothForm I β → Manifold.IsSmoothForm I β' →
        Manifold.extDeriv I β = Manifold.pullback I I (Subtype.val : O → M) η →
        Manifold.extDeriv I β' = Manifold.pullback I I (Subtype.val : O' → M) η →
        Manifold.chainIntegral I η c =
          Manifold.chainIntegral I (Manifold.pullback I I (Opens.inclusion hO') β') z -
            Manifold.chainIntegral I (Manifold.pullback I I (Opens.inclusion hO) β) z := by
  have hmem (x) (h1 : x ∈ O) (h2 : x ∈ O') : x ∈ U := hU ⟨h1, h2⟩
  have hc0 : sbdry M (k + 1) (Manifold.toSChain (k + 1 + 1) c) = 0 := by
    rw [Manifold.sbdry_toSChain, hc]
    exact map_zero _
  obtain ⟨b', hbs, hbO', hbO, hbc, hint⟩ := exists_chain_schainIntegral_eq (I := I) O.isOpen
    O'.isOpen hcov (empty_subset _) (Manifold.toSChain_mem c)
      (by rw [hc0]; exact Submodule.zero_mem _)
  obtain ⟨b', rfl⟩ := Manifold.exists_toSChain_eq hbs
  obtain ⟨b, rfl, -⟩ := Manifold.exists_pushChain_subtypeVal_eq (W := O') (c := b')
    fun σ hσ t => hbO' (Manifold.mem_support_toSChain hσ) (mem_range_self t)
  rw [Manifold.sbdry_toSChain] at hint hbO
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
  · intro η β β' hη hηd hβ hβ' h h'
    obtain ⟨F, hF, hFβ, hFd⟩ := exists_smoothFormsOn_pullback_eq hβ
    obtain ⟨F', hF', hFβ', hFd'⟩ := exists_smoothFormsOn_pullback_eq hβ'
    have h1 := hint η F F' hη hηd hF hF'
      (fun x hx => (hFd ⟨x, hx⟩).trans ((congrFun h ⟨x, hx⟩).trans
        (Manifold.pullback_subtypeVal_apply _ _ _)))
      (fun x hx => (hFd' ⟨x, hx⟩).trans ((congrFun h' ⟨x, hx⟩).trans
        (Manifold.pullback_subtypeVal_apply _ _ _))) (fun x hx => hx.elim) fun x hx => hx.elim
    have hr {V : Opens M} (hV : U ≤ V) {G : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
        {γ : (x : V) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
        (hG : Manifold.pullback I I (Subtype.val : V → M) G = γ) :
        Manifold.pullback I I (Subtype.val : U → M) G =
          Manifold.pullback I I (Opens.inclusion hV) γ := by
      rw [← hG]
      exact funext fun x => (Manifold.pullback_pullback_apply
        ((contMDiff_inclusion (n := ∞) hV x).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp)) G).symm
    have hs : Manifold.pullback I I (Subtype.val : U → M) (F' - F) =
        Manifold.pullback I I (Opens.inclusion hO') β' +
          (-1 : ℝ) • Manifold.pullback I I (Opens.inclusion hO) β := by
      rw [← hr hO hFβ, ← hr hO' hFβ', neg_one_smul, ← sub_eq_add_neg]
      rfl
    rw [schainIntegral_toSChain, schainIntegral_toSChain, ← hz, Manifold.chainIntegral_pushChain,
      hs, Manifold.chainIntegral_add (hβ'.pullback (contMDiff_inclusion hO'))
        ((hβ.pullback (contMDiff_inclusion hO)).const_smul _), Manifold.chainIntegral_const_smul,
      neg_one_mul, ← sub_eq_add_neg] at h1
    exact h1

end ComparisonTheorems.FramingNumber
