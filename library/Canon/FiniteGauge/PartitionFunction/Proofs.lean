/-
Proof of the count of homomorphisms for the partition function of untwisted finite gauge theory.
-/
import Canon.FiniteGauge.PartitionFunction.Statements
import Canon.Lemmas.FiniteGauge.PartitionFunction
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.TopManifold.Closed

/-!
# The partition function as a count of homomorphisms: proof

A closed connected manifold is path connected, locally path connected and semilocally simply
connected, so its principal bundles are classified by their holonomy; the partition function
becomes a sum over the conjugacy classes of homomorphisms from the fundamental group, which the
orbit-stabiliser theorem evaluates.
-/

universe u v

namespace FiniteGauge

/-- Proof of Freed–Quinn, formula (5.14).

Route: the source computes from its (2.6), which is the definition `FiniteGauge.partitionFunction`,
and its (1.1), the classification of principal bundles over a connected base by their holonomy up to
conjugation: here `FiniteGauge.PrincipalBundleB.isIsomorphic_iff_conj` (isomorphic bundles are those
with conjugate holonomies), `FiniteGauge.PrincipalBundleB.exists_holonomy_eq` (every homomorphism is
a holonomy) and `FiniteGauge.PrincipalBundleB.card_aut` (the automorphisms of a bundle are as many
as the centraliser of its holonomy), assembled in `FiniteGauge.partitionFunction_eq_finsum_mem`. The
last two equalities of (5.14) are the orbit-stabiliser count:
`MonoidHom.finsum_inv_card_centralizer_mul_card_conj` for the sum over all homomorphisms and
`MonoidHom.finsum_mem_inv_card_centralizer` for the sum over conjugacy classes, which gives
`FiniteGauge.partitionFunction_eq_card_div_card`. Departures: the source takes for granted that a
manifold is semilocally simply connected (`ChartedSpace.semilocallySimplyConnected`), which the
classification needs, and that the set of homomorphisms is finite, which holds because the
fundamental group of a compact manifold is finitely generated
(`ChartedSpace.finite_monoidHom_fundamentalGroup`); both are stated for charted spaces, and the
charts of a closed manifold make it one (`TopManifold.IsClosedManifold.chartedSpace`). -/
theorem partitionFunction_eq_card_monoidHom_div_card_proved (Γ : Type v) [Group Γ] [Finite Γ]
    (d : ℕ) (X : Type u) [TopologicalSpace X] [ConnectedSpace X]
    (hX : TopManifold.IsClosedManifold (d + 1) X) (x : X) :
    Finite (FundamentalGroup X x →* Γ) ∧
      (∀ s : Set (FundamentalGroup X x →* Γ),
        (∀ β : FundamentalGroup X x →* Γ, ∃! r, r ∈ s ∧ ∃ g : Γ, ∀ γ, r γ = g * β γ * g⁻¹) →
          partitionFunction Γ X =
              ∑ᶠ r ∈ s, 1 / (Nat.card (Subgroup.centralizer (Set.range r)) : ℚ) ∧
            ∑ᶠ r ∈ s, 1 / (Nat.card (Subgroup.centralizer (Set.range r)) : ℚ) =
              ∑ᶠ β : FundamentalGroup X x →* Γ,
                1 / ((Nat.card (Subgroup.centralizer (Set.range β)) : ℚ) *
                  (Nat.card {β' : FundamentalGroup X x →* Γ //
                    ∃ g : Γ, ∀ γ, β' γ = g * β γ * g⁻¹} : ℚ))) ∧
      ∑ᶠ β : FundamentalGroup X x →* Γ,
          1 / ((Nat.card (Subgroup.centralizer (Set.range β)) : ℚ) *
            (Nat.card {β' : FundamentalGroup X x →* Γ //
              ∃ g : Γ, ∀ γ, β' γ = g * β γ * g⁻¹} : ℚ)) =
        1 / (Nat.card Γ : ℚ) * (Nat.card (FundamentalGroup X x →* Γ) : ℚ) ∧
      partitionFunction Γ X * (Nat.card Γ : ℚ) =
        (Nat.card (FundamentalGroup X x →* Γ) : ℚ) := by
  have : CompactSpace X := hX.compactSpace
  have : T2Space X := hX.t2Space
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X := hX.chartedSpace
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (d + 1))) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hS : SemilocallySimplyConnected X :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin (d + 1))) X
  have hcount := partitionFunction_eq_card_div_card (Γ := Γ) hS x
  have hall := MonoidHom.finsum_inv_card_centralizer_mul_card_conj
    (P := FundamentalGroup X x) (G := Γ) ℚ
  have hΓ : (Nat.card Γ : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := Γ)).ne'
  refine ⟨ChartedSpace.finite_monoidHom_fundamentalGroup (EuclideanSpace ℝ (Fin (d + 1))) X x Γ,
    fun s hs => ?_, ?_, ?_⟩
  · have hsum := partitionFunction_eq_finsum_mem hS x s hs
    exact ⟨hsum, by rw [← hsum, hcount, hall]⟩
  · rw [hall]
    field_simp
  · rw [hcount]
    field_simp

end FiniteGauge
