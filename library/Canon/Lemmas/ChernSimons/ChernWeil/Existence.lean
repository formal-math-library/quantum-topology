/-
Every invariant form has a Chern–Weil class on the base of a universal bundle.
-/
import Canon.Lemmas.ChernSimons.ChernWeil.Basic
import Canon.Lemmas.ChernSimons.Universal.Contractible
import Canon.Lemmas.ChernSimons.Universal.Domination
import Canon.Lemmas.ChernSimons.Universal.Existence
import Canon.Lemmas.Geometry.Manifold.ClosedFormClass

/-!
# Existence of Chern–Weil classes

The Chern–Weil form of the connection on the frames of `ℓ²` is closed, so its integrals are the
values of a real class on their orbit space.  The class pulled back by a classifying map of a
universal bundle is the Chern–Weil class, as every connection on a finite-dimensional manifold is
pulled back from the frames.

## Main results

* `ChernSimons.exists_isChernWeilClass`: the class exists.
-/

open Bundle MulOpposite AlgebraicTopology Manifold ChernSimons.Universal
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- Real cocycles of one class have the same value on a cycle. -/
theorem linearCombination_eq_of_mk_eq {X : Type} [TopologicalSpace X] {k : ℕ}
    {α β : singularCocyclesB ℝ X ℝ (k + 1)}
    (h : (Submodule.Quotient.mk α : singularCohomologyB ℝ X ℝ (k + 1)) = Submodule.Quotient.mk β)
    {z : singularChain X (k + 1)} (hz : singularChainBoundary X (k + 1) z = 0) :
    Finsupp.linearCombination ℤ α.1 z = Finsupp.linearCombination ℤ β.1 z := by
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_mk_iff.1 h)
  have h0 : Finsupp.linearCombination ℤ (singularCoboundary ℝ X ℝ k η) z = 0 := by
    rw [linearCombination_singularCoboundary_eq (R := ℝ), hz, map_zero]
  rw [hη] at h0
  rw [← sub_eq_zero, ← h0]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, mul_sub]

/-- The value of a pulled back cochain on a smooth chain. -/
theorem sum_singularCochainMap {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X]
    [ChartedSpace HX X] {k : ℕ} (γ : C(X, BG)) (α : singularCochain BG ℝ k)
    (z : SmoothSimplex IX X k →₀ ℤ) :
    (z.sum fun σ m => (m : ℝ) * singularCochainMap ℝ ℝ k γ α σ.toSingular) =
      Finsupp.linearCombination ℤ (singularCochainMap ℝ ℝ k γ α) (toSingularChain k z) := by
  rw [toSingularChain, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun σ _ => (zsmul_eq_mul _ _).symm

/-- **Chern–Weil classes exist.** -/
theorem exists_isChernWeilClass (hξ : IsUniversalPrincipalBundle G ξ)
    (pol : LieGroup.InvariantQuadraticForm I G) : ∃ w, IsChernWeilClass I G ξ pol w := by
  obtain ⟨R⟩ := exists_frameRep I G
  have hΘ₀ := isConnection_frameConnection R EllTwo
  obtain ⟨Ω, hΩs, hΩ⟩ := hΘ₀.exists_baseForm pol
  obtain ⟨α, hα⟩ := exists_cocycle_eq_chainIntegral (fun C hC => isDominatedNear_frameBase R hC)
    hΩs (extDeriv_baseForm_eq_zero hΘ₀ pol hΩs hΩ)
  let _ : MulAction G (frameBundle R EllTwo).E :=
    MulAction.compHom _ (MulEquiv.inv' G).toMonoidHom
  have hU : IsUniversalPrincipalBundle G (frameBundle R EllTwo).proj :=
    isUniversalPrincipalBundle_frameBundle R
  obtain ⟨δ, hδ⟩ := hU.exists_isClassifyingMap_of_isUniversalPrincipalBundle hξ
  refine ⟨singularCohomologyB.map ℝ ℝ 4 δ (Submodule.Quotient.mk α), ?_⟩
  intro EX HX _ _ _ _ IX X _ _ _ _ _ EP HP _ _ _ IP P _ _ hP Θ hΘ ΩX hΩX γ hγ β hβ z hz
  obtain ⟨F, hF⟩ := connectionMaps_frameBundle_nonempty (IX := IX) R hΘ
  obtain ⟨f, hf, hfF⟩ := hP.exists_baseMap (frameBundle_isSmooth R EllTwo) hF.1 hF.2.1
  rw [← pullback_baseForm_eq hΘ₀ hP hF hf hfF pol hΩ hΩX, ← chainIntegral_pushChain hf,
    hα _ (by rw [chainBoundary_pushChain, hz, map_zero]), sum_singularCochainMap]
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional IX
  let _ : MulAction G P.E := MulAction.compHom _ (MulEquiv.inv' G).toMonoidHom
  have hf' : IsPrincipalBundle.IsClassifyingMap G (frameBundle R EllTwo).proj P.proj
      ⟨f, hf.continuous⟩ := ⟨hU, P.isPrincipalBundle_inv, ⟨F, hF.1.continuous⟩,
    fun g q => hF.2.1 g⁻¹ q, fun q => (hfF q).symm⟩
  have hγ' : IsPrincipalBundle.IsClassifyingMap G (frameBundle R EllTwo).proj P.proj
      (δ.comp γ) := by
    obtain ⟨-, hp, φ, hφ, hφγ⟩ := hγ
    exact hδ.comp hp φ hφ γ hφγ
  refine Eq.trans ?_ (linearCombination_eq_of_mk_eq
    (α := singularCocycleMap ℝ ℝ 4 ⟨f, hf.continuous⟩ α) (β := singularCocycleMap ℝ ℝ 4 γ β) ?_
    (by rw [singularChainBoundary_toSingularChain, hz, map_zero]))
  · rw [toSingularChain_pushChain, linearCombination_singularChainPush]
    rfl
  · rw [← singularCohomologyB.map_mk, ← singularCohomologyB.map_mk, hβ,
      singularCohomologyB.map_eq_of_homotopic ℝ ℝ 4 (hf'.homotopic hγ')]
    exact LinearMap.congr_fun (singularCohomologyB.map_comp ℝ ℝ 4 δ γ) _

end ChernSimons
