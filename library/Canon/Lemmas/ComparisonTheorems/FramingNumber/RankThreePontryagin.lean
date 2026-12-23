/-
The first Pontryagin form of a real bundle of rank three represents the first Pontryagin class.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.RankThreePeriods
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Manifold.ChernWeil.GenericSections
import Canon.Lemmas.Manifold.ChernWeil.TraceForm
import Canon.Lemmas.Manifold.ChernWeil.TracelessForms
import Canon.FurtherNotions.FramingNumber.RepresentsClass
import Canon.FurtherNotions.PontryaginClass

/-!
# The first Pontryagin form of a real bundle of rank three

Chern–Weil theory for the first Pontryagin class `p₁` of a real vector bundle with the group `SO(3)`
on a manifold without boundary: the integrals of `-tr K² / 8π²` over the smooth four-cycles are the
values of `p₁`, for the curvature `K` of any connection.

## Main results

* `ComparisonTheorems.FramingNumber.representsClass_of_isRealChernWeilForm`
-/

open AlgebraicTopology Bundle ChernWeil Manifold Module Set TopologicalSpace
open scoped Manifold ContDiff Real

set_option maxSynthPendingDepth 3

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

/-- On an absolute cycle the value of a relative class depends only on its absolute class. -/
theorem evalChain_eq_of_forget_eq {X : Type} [TopologicalSpace X] {S S' : Set X} {k : ℕ}
    {z : singularChain X (k + 1)} (h0 : singularChainBoundary X (k + 1) z = 0)
    (hz : singularChainBoundary X (k + 1) z ∈ singularChainsIn X S k)
    (hz' : singularChainBoundary X (k + 1) z ∈ singularChainsIn X S' k)
    {e : relativeCohomology ℤ X ℤ S (k + 1)} {e' : relativeCohomology ℤ X ℤ S' (k + 1)}
    (h : relativeCohomology.forget ℤ X ℤ S (k + 1) e =
      relativeCohomology.forget ℤ X ℤ S' (k + 1) e') :
    relativeCohomology.evalChain ℤ ℤ z hz e = relativeCohomology.evalChain ℤ ℤ z hz' e' := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ e
  obtain ⟨φ', rfl⟩ := Submodule.Quotient.mk_surjective _ e'
  obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.eq _).1 h
  refine sub_eq_zero.1 (((cochainEval ℤ ℤ z).map_sub φ.1 φ'.1).symm.trans
    ((congrArg (cochainEval ℤ ℤ z) hψ.symm).trans ?_))
  refine (linearCombination_singularCoboundary_eq k ψ z).trans ?_
  rw [h0, map_zero]

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {ι : Type*}
  {Z : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin 3)) ι} [Z.IsContMDiff I ∞]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- On a manifold without boundary the relative smooth cycles are cycles. -/
theorem chainBoundary_eq_zero_of_boundaryless {k : ℕ} {c : SmoothSimplex I M (k + 1) →₀ ℤ}
    (hc : singularChainBoundary M (k + 1) (toSingularChain (k + 1) c) ∈
      singularChainsIn M (I.boundary M) k) : chainBoundary k c = 0 := by
  have hI : I.boundary M = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  rw [hI] at hc
  refine toSingularChain_injective k ?_
  rw [← singularChainBoundary_toSingularChain, map_zero]
  exact eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set M))) hc hc

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Two forms that differ by an exact form have the same integrals over cycles. -/
theorem chainIntegral_eq_of_sub_mem_exactForms {k : ℕ}
    {η η' : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hη : IsSmoothForm I η)
    (h : η' - η ∈ exactForms I M (k + 1)) {c : SmoothSimplex I M (k + 1) →₀ ℤ}
    (hc : chainBoundary k c = 0) : chainIntegral I η' c = chainIntegral I η c := by
  obtain ⟨β, hβ⟩ := h
  have h1 : η' = η + extDeriv I β.1 := eq_add_of_sub_eq' hβ.symm
  rw [h1, chainIntegral_add hη β.2.extDeriv, chainIntegral_extDeriv β.2, hc, map_zero, add_zero]

/-- **The first Pontryagin form represents the first Pontryagin class**, for a bundle of rank three
with the group `SO(3)` on a manifold without boundary. -/
theorem representsClass_of_isRealChernWeilForm
    (hZ : ∀ i k, ∀ x ∈ Z.baseSet i ∩ Z.baseSet k, (∀ w, ‖Z.coordChange i k x w‖ = ‖w‖) ∧
      LinearMap.det (Z.coordChange i k x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 1)
    {cov : CovariantDerivative I (EuclideanSpace ℝ (Fin 3)) Z.Fiber}
    {κ : Type*} [Fintype κ] {η : (q : ℕ) → (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : cov.IsRealChernWeilForm (MvPolynomial.C (-(1 / (8 * π ^ 2))) *
      ∑ i, ∑ j, MvPolynomial.X (i, j) * MvPolynomial.X (j, i) : MvPolynomial (κ × κ) ℝ) η)
    {e : relativeCohomology ℤ M ℤ (I.boundary M) 4}
    (he : IsFirstPontryaginClass (EuclideanSpace ℝ (Fin 3)) Z.Fiber
      (relativeCohomology.forget ℤ M ℤ (I.boundary M) 4 e)) : RepresentsClass I (η 4) e := by
  refine ⟨hη.isSmoothForm 4, fun c hc => ?_⟩
  have hc0 := chainBoundary_eq_zero_of_boundaryless hc
  obtain ⟨A, hA⟩ := exists_frameForms_trace_eq_zero (I := I) (Z := Z) fun i k x hx =>
    (hZ i k x hx).2
  obtain ⟨η', hη'⟩ : ∃ η', A.connection.IsRealChernWeilForm (MvPolynomial.C (-(1 / (8 * π ^ 2))) *
      ∑ i, ∑ j, MvPolynomial.X (i, j) * MvPolynomial.X (j, i) : MvPolynomial (κ × κ) ℝ) η' := by
    obtain ⟨-, η', h, -⟩ := CovariantDerivative.exists_isRealChernWeilClass A.contMDiff_connection
      (CovariantDerivative.isInvariantPolynomial_traceSquare (-(1 / (8 * π ^ 2))))
      fun x => (hη.2.2.1 x).some
    exact ⟨_, h⟩
  have hint := chainIntegral_eq_of_sub_mem_exactForms (hη'.isSmoothForm 4)
    (hη'.sub_mem_exactForms hη 4) hc0
  obtain ⟨s, hs, hli⟩ := exists_generic_complexSections (fun i k x hx => (hZ i k x hx).1) c
  let N : Opens M := ⟨_, ((hs 0).isOpen_setOf_linearIndependent continuous_id (hs 1)).union
    ((hs 0).isOpen_setOf_linearIndependent continuous_id (hs 2))⟩
  obtain ⟨d, rfl, hd⟩ := exists_pushChain_subtypeVal_eq (W := N) (c := c) fun σ hσ t =>
    hli σ hσ t _ (Z.mem_baseSet_at _)
  have : SigmaCompactSpace N := by
    have := I.secondCountableTopology
    have := ChartedSpace.secondCountable_of_sigmaCompact H M
    have := Manifold.locallyCompact_of_finiteDimensional (M := N) I
    infer_instance
  obtain ⟨O, e', hcO, he', hval⟩ := exists_chainIntegral_eq_neg_evalChain (J := I) (N := N) hZ hA
    hη' contMDiff_subtype_val (fun k => (hs k).comp contMDiff_subtype_val) (fun y => y.2) he
    (hd hc0)
  rw [hint, chainIntegral_pushChain, hval]
  have hd0 : singularChainBoundary N 4 (toSingularChain 4 d) = 0 := by
    rw [singularChainBoundary_toSingularChain, hd hc0, map_zero]
  let f : C(N, M) := ⟨_, continuous_subtype_val⟩
  have hz : singularChainBoundary N 4 (toSingularChain 4 d) ∈
      singularChainsIn N (f ⁻¹' I.boundary M) 3 := hd0 ▸ Submodule.zero_mem _
  have h1 := OpenCochains.evalChain_map_eq (k := 4) (mapsTo_preimage f (I.boundary M)) e hz
  have h2 : relativeCohomology.evalChain ℤ ℤ (toSingularChain 4 d) hz
      (relativeCohomology.map ℤ ℤ 4 f (mapsTo_preimage f (I.boundary M)) e) =
        relativeCohomology.evalChain ℤ ℤ (toSingularChain 4 d) hcO (-e') := by
    refine evalChain_eq_of_forget_eq hd0 hz hcO ?_
    rw [relativeCohomology.forget_map, map_neg, he', map_neg, neg_neg]
  rw [map_neg, h1] at h2
  simp only [toSingularChain_pushChain]
  exact_mod_cast h2.symm

end ComparisonTheorems.FramingNumber
