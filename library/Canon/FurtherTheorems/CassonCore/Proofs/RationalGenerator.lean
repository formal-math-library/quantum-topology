/-
The core of the Casson invariant on the Johnson kernel of a closed surface: a proof.
-/
import Canon.FurtherTheorems.CassonCore.Proofs.ClosedCore
import Canon.FurtherTheorems.CassonCore.Statements

/-!
# The core of the Casson invariant as a rational generator: proof

The theorem follows from the closed half of Morita's theorem `Surface.morita_coreCassonInvariant`
and from the comparison of its homomorphism `d₁` with the homomorphisms that have the values of the
core.

## Main results

* `FurtherTheorems.CassonCore.rationalGenerator_proved`
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.CassonCore

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) {g : ℕ}

/-- **The core of the Casson invariant is a rational generator of `H¹(𝒦_g; ℤ)^{ℳ_g} ≅ ℤ`.**

Route: the closed half of Morita's theorem (`Surface.morita_coreCassonInvariant_proved`).  By the
lantern relation an invariant homomorphism is fixed by its value at the twists of genus one
(`FiniteTypeFoundations.MoritaCore.invariant_blockTwist`), so the invariant homomorphisms are
infinite cyclic (`FiniteTypeFoundations.MoritaCore.exists_closedHomomorphisms`), and every
homomorphism with the values of the core is commensurable with them
(`FurtherTheorems.CassonCore.exists_zpow_eq_zpow_of_isCassonCore`). -/
theorem rationalGenerator_proved (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) :
    Nonempty ((Surface.separatingTwistSubgroup o).conjInvariantHoms (Multiplicative ℤ) ≃*
      Multiplicative ℤ) ∧
    (∃ d₁, FiniteTypeFoundations.IsCassonCore o d₁) ∧
    ∀ d₁, FiniteTypeFoundations.IsCassonCore o d₁ →
      d₁ ∈ (Surface.separatingTwistSubgroup o).conjInvariantHoms (Multiplicative ℤ) ∧
      ∀ f ∈ (Surface.separatingTwistSubgroup o).conjInvariantHoms (Multiplicative ℤ),
        ∃ m n : ℤ, m ≠ 0 ∧ f ^ m = d₁ ^ n := by
  refine ⟨?_, exists_isCassonCore hg hS, fun _ hd =>
    ⟨mem_conjInvariantHoms_of_isCassonCore hg hS hd,
      fun _ => exists_zpow_eq_zpow_of_isCassonCore hg hS hd⟩⟩
  have := hS.connectedSpace
  obtain ⟨-, ⟨f, hf, hfgen⟩, -⟩ :=
    (Surface.morita_coreCassonInvariant_proved g hg).2 S o hS (Classical.arbitrary S)
  have hinj : Function.Injective (zpowersHom _ f) := fun m n hmn => by
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hf
    have h : m.toAdd * (f a).toAdd = n.toAdd * (f a).toAdd := by
      simpa using congrArg Multiplicative.toAdd (DFunLike.congr_fun hmn a)
    exact Multiplicative.toAdd.injective
      (mul_right_cancel₀ (fun h0 => ha (Multiplicative.toAdd.injective h0)) h)
  rw [hfgen, ← Subgroup.range_zpowersHom]
  exact ⟨(MonoidHom.ofInjective hinj).symm⟩

end FurtherTheorems.CassonCore
