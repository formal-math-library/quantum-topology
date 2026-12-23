/-
Duality for the twisted intersection numbers of a compact manifold with boundary.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycleHalfSpace
import Canon.Lemmas.CassonGordon.Proofs.TwistedDuality.CharacterTwist
import Canon.Lemmas.CassonGordon.Proofs.TwistedDuality.RelativeFunctional
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Homology
import Canon.Lemmas.Manifold.ModelTopology

/-!
# Duality for twisted intersection numbers

Let `W` be a compact oriented 4-manifold with boundary and a character.  A relative cocycle whose
intersection numbers with all cocycles are zero vanishes on all relative cycles, and every cycle
is dual to a relative cocycle: its value under each cocycle is their intersection number.

## Main results

* `Knot.CassonGordon.linearCombination_eq_zero_of_twistedPairing`.
* `Knot.CassonGordon.exists_twistedPairing_eq`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open scoped LaurentPolynomial Manifold
open FarTopology.CG.Anchor (twistedChainsIn)

noncomputable section

namespace Knot.CassonGordon

open IsTwistedIntersectionMatrix

variable {W : Type} [TopologicalSpace W] {m : ℕ} {a : singularCochain W (ZMod m × ℤ) 1}

/-- The conjugate of a twisted chain, as a chain on maps of the standard simplex. -/
private def conjugateChain (n : ℕ) (c : (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌ →₀ ℂ[T;T⁻¹]) :
    Canon.TwistedChains W ℂ[T;T⁻¹] n :=
  (c.mapRange conjugate conjugate_zero).mapDomain toMap

/-- The value of a cochain on a conjugate chain. -/
private theorem linearCombination_conjugateChain {n : ℕ}
    (χ : Canon.SingularSimplex W n → ℂ[T;T⁻¹])
    (c : (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌ →₀ ℂ[T;T⁻¹]) :
    Finsupp.linearCombination ℂ[T;T⁻¹] χ (conjugateChain n c) =
      conjugate (Finsupp.linearCombination ℂ[T;T⁻¹] (fun σ => conjugate (χ (toMap σ))) c) := by
  rw [conjugateChain, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by simp), Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    ← conjugateHom_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_eq_mul, smul_eq_mul, map_mul, conjugateHom_apply, conjugateHom_apply,
    conjugate_conjugate]
  rfl

/-- A function on maps of the standard simplex is given by a cochain. -/
private theorem exists_comp_ofMap_eq {n : ℕ} (χ : Canon.SingularSimplex W n → ℂ[T;T⁻¹]) :
    ∃ φ : singularCochain W ℂ[T;T⁻¹] n, (fun σ => φ (ofMap σ)) = χ :=
  ⟨fun σ => χ (toMap σ), funext fun σ => congrArg χ (toMap_ofMap σ)⟩

/-- Conjugation carries the twisted boundary to that of the twist. -/
private theorem boundary_conjugateChain (ha : a ∈ singularCocyclesB ℤ W (ZMod m × ℤ) 1) {n : ℕ}
    (c : (TopCat.toSSet.obj (TopCat.of W)) _⦋n + 1⦌ →₀ ℂ[T;T⁻¹]) :
    (characterTwist ha).boundary n (conjugateChain (n + 1) c) =
      conjugateChain n (twistedBoundary (multiplier a) (n + 1) c) := by
  classical
  refine Finsupp.ext fun τ => ?_
  have key : ∀ d : Canon.TwistedChains W ℂ[T;T⁻¹] n, d τ =
      Finsupp.linearCombination ℂ[T;T⁻¹]
        (fun σ => conjugate ((Pi.single (ofMap τ) 1 : singularCochain W ℂ[T;T⁻¹] n) (ofMap σ)))
        d := fun d => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single τ]
    · simp [← conjugateHom_apply]
    · intro σ _ hσ
      have : ofMap σ ≠ ofMap τ := fun h => hσ (by rw [← toMap_ofMap σ, h, toMap_ofMap])
      rw [Pi.single_eq_of_ne this, conjugate_zero, smul_zero]
    · intro h
      rw [Finsupp.notMem_support_iff.1 h, zero_smul]
  rw [key, key, Canon.EdgeTwist.linearCombination_boundary, linearCombination_conjugateChain,
    linearCombination_conjugateChain]
  simp only [coboundary_characterTwist, ofMap_toMap, conjugate_conjugate]
  rw [← linearCombination_twistedDifferential, twistedDifferential_monomial]

/-- Conjugation respects chains in a subset. -/
private theorem conjugateChain_mem {S : Set W} {n : ℕ}
    {c : (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌ →₀ ℂ[T;T⁻¹]} (hc : c ∈ twistedChainsIn S n) :
    conjugateChain n c ∈ Canon.twistedWithin ℂ[T;T⁻¹] S n := by
  classical
  intro τ hτ
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  rintro _ ⟨t, rfl⟩
  exact hc (Finsupp.support_mapRange hσ) t

variable [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) 1 W] {oW : Manifold.Orientation (𝓡∂ 4) W} {z : singularChain W 4}
  (hz : Manifold.IsFundamentalCycle oW z) (ha : a ∈ singularCocyclesB ℤ W (ZMod m × ℤ) 1)

/-- The chain with Laurent coefficients of a fundamental cycle. -/
private abbrev laurentChain (z : singularChain W 4) : Canon.TwistedChains W ℂ[T;T⁻¹] 4 :=
  Canon.scalarChain ℂ[T;T⁻¹] 4 (otherChainEquiv W 4 z)

include hz

omit [T2Space W] [CompactSpace W] in
/-- The boundary of a fundamental cycle lies in the boundary. -/
private theorem boundary_laurentChain :
    (Canon.EdgeTwist.trivial W ℂ[T;T⁻¹]).boundary 3 (laurentChain z) ∈
      Canon.twistedWithin ℂ[T;T⁻¹] (Canon.manifoldBoundary 4 W) 3 := by
  rw [Canon.boundary_scalarChain, ← otherChainEquiv_boundary, Canon.manifoldBoundary_eq_boundary]
  exact Canon.scalarChain_mem_within ((otherChainEquiv_mem_chainsWithin_iff _).2 hz.2.1)

/-- Capping with a fundamental cycle is acyclic. -/
private theorem isAcyclicOn (θ : Canon.EdgeTwist (Set.univ : Set W) ℂ[T;T⁻¹]) :
    (θ.capTheory (laurentChain z) isOpen_univ (boundary_laurentChain hz)).IsAcyclicOn
      Set.univ := by
  have := ChartedSpace.secondCountableTopology_of_compactSpace (𝓡∂ 4) W
  exact θ.capTheory_isAcyclicOn_univ_of_isLocalGenerator (m := 2)
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace isOpen_univ _
    fun x _ => hz.isLocalGenerator_otherChainEquiv ℂ[T;T⁻¹] x

include ha

/-- A relative cocycle whose intersection numbers with all cocycles are zero vanishes on all
relative cycles. -/
theorem linearCombination_eq_zero_of_twistedPairing {φ : singularCochain W ℂ[T;T⁻¹] 2}
    (hφ : φ ∈ twistedCocycles ((𝓡∂ 4).boundary W) a)
    (h0 : ∀ ψ, twistedCoboundary a ψ = 0 → twistedPairing a z ψ φ = 0)
    {c : (TopCat.toSSet.obj (TopCat.of W)) _⦋2⦌ →₀ ℂ[T;T⁻¹]}
    (hc : twistedBoundary (multiplier a) 2 c ∈ twistedChainsIn ((𝓡∂ 4).boundary W) 1) :
    Finsupp.linearCombination ℂ[T;T⁻¹] φ c = 0 := by
  have h := (characterTwist ha).linearCombination_eq_zero_of_cap (k := 2) (j := 1)
    (boundary_laurentChain hz) (isAcyclicOn hz _) rfl
    (χ := fun σ => conjugate (φ (ofMap σ))) (fun σ hσ => ?_)
    (funext fun σ => by rw [coboundary_characterTwist, hφ.2, Pi.zero_apply, conjugate_zero]; rfl)
    (fun ψ' hψ' => ?_) (z := conjugateChain 2 c) ?_
  · rw [linearCombination_conjugateChain] at h
    simp only [ofMap_toMap, conjugate_conjugate] at h
    rw [← conjugate_conjugate (Finsupp.linearCombination _ _ _), h, conjugate_zero]
  · rw [mem_relativeCochains_iff_forall.1 hφ.1 (ofMap σ) fun t => ?_, conjugate_zero]
    rw [toMap_ofMap, ← Canon.manifoldBoundary_eq_boundary]
    exact hσ ⟨t, rfl⟩
  · obtain ⟨ψ, rfl⟩ := exists_comp_ofMap_eq ψ'
    refine (linearCombination_cap_characterTwist ha z ψ φ).trans (h0 ψ (funext fun σ => ?_))
    rw [← ofMap_toMap σ, ← inv_coboundary_characterTwist ha, hψ']
    rfl
  · rw [boundary_conjugateChain ha, Canon.manifoldBoundary_eq_boundary]
    exact conjugateChain_mem hc

/-- Every cycle is dual to a relative cocycle. -/
theorem exists_twistedPairing_eq
    {c : (TopCat.toSSet.obj (TopCat.of W)) _⦋2⦌ →₀ ℂ[T;T⁻¹]}
    (hc : twistedBoundary (multiplier a) 2 c = 0) :
    ∃ φ ∈ twistedCocycles ((𝓡∂ 4).boundary W) a, ∀ ψ, twistedCoboundary a ψ = 0 →
      twistedPairing a z ψ φ = Finsupp.linearCombination ℂ[T;T⁻¹] ψ c := by
  let N : (Canon.SingularSimplex W 2 → ℂ[T;T⁻¹]) →ₗ[ℂ[T;T⁻¹]] ℂ[T;T⁻¹] :=
    (LinearMap.applyₗ c) ∘ₗ (Finsupp.llift ℂ[T;T⁻¹] ℂ[T;T⁻¹] ℂ[T;T⁻¹] _).toLinearMap ∘ₗ
      LinearMap.funLeft ℂ[T;T⁻¹] ℂ[T;T⁻¹] toMap
  have hN : ∀ ψ' : Canon.SingularSimplex W 2 → ℂ[T;T⁻¹],
      N ψ' = Finsupp.linearCombination ℂ[T;T⁻¹] (fun σ => ψ' (toMap σ)) c := fun ψ' => rfl
  have := Skein.isPrincipalIdealRing_laurentPolynomial ℂ
  obtain ⟨χ, hχS, hχ, hχN⟩ := (characterTwist ha).exists_linearCombination_cap_eq (k := 1) (j := 1)
    (boundary_laurentChain hz) (isAcyclicOn hz _) rfl N fun g' => by
      obtain ⟨g, rfl⟩ := exists_comp_ofMap_eq g'
      simp only [hN, inv_coboundary_characterTwist, ofMap_toMap]
      rw [← twistedDifferential_monomial, linearCombination_twistedDifferential, hc, map_zero]
  let φ : singularCochain W ℂ[T;T⁻¹] 2 := fun σ => conjugate (χ (toMap σ))
  have hφ : (fun σ => conjugate (φ (ofMap σ))) = χ := funext fun σ => by
    simp only [φ, toMap_ofMap, conjugate_conjugate]
  refine ⟨φ, ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, funext fun σ => ?_⟩,
    fun ψ hψ => ?_⟩
  · rw [← Canon.manifoldBoundary_eq_boundary] at hσ
    change conjugate (χ (toMap σ)) = 0
    rw [hχS _ (Set.range_subset_iff.2 hσ), conjugate_zero]
  · rw [← ofMap_toMap σ, ← conjugate_conjugate (twistedCoboundary a φ _),
      ← coboundary_characterTwist ha, hφ, hχ]
    exact conjugate_zero
  · rw [← linearCombination_cap_characterTwist ha, hφ, hχN _ (funext fun σ => ?_), hN]
    · simp only [ofMap_toMap]
    · rw [inv_coboundary_characterTwist, hψ]
      rfl

end Knot.CassonGordon
