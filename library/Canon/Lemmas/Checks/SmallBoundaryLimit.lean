/-
The simplicial volume of a manifold with boundary as a limit of infima.
-/
import Canon.TopManifold.SmallBoundaryVolume
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The simplicial volume with small boundary as a limit

Detcherry and Kalfagianni define the simplicial volume of a manifold with boundary as the limit, for
`ε → 0`, of the infimum of the norms of the relative fundamental cycles whose boundary has norm at
most `ε`.  The library takes the supremum over all positive `ε` instead.  The limit exists and is
this supremum (`Checks.SmallBoundaryLimit.tendsto_volumeUpTo`).
-/

universe u

open AlgebraicTopology Set Filter Topology TopManifold

namespace Checks.SmallBoundaryLimit

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ)

/-- A real chain is a relative fundamental cycle for the orientation `μ`: it is a cycle modulo the
boundary and represents the image of the integral fundamental class. -/
def IsFundamentalCycle (c : (singularChainComplexB ℝ (univ : Set M)).X (n + 1)) : Prop :=
  IsCycleModulo ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c ∧
    ∃ c₀ : (singularChainComplexB ℤ (univ : Set M)).X (n + 1),
      IsCycleModulo ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c₀ ∧
      IsRelativeFundamentalClass μ
        (relativeHomology.ofChain ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _)
          (n + 1) c₀) ∧
      relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c =
        relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
          (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀)

/-- The infimum of the norms of the relative fundamental cycles with a boundary of norm at most
`ε`. -/
noncomputable def volumeUpTo (ε : ℝ) : ENNReal :=
  ⨅ (c : (singularChainComplexB ℝ (univ : Set M)).X (n + 1)) (_ : IsFundamentalCycle μ c ∧
      relativeChainNorm univ ∅ n
        (((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom c) ≤ ε),
    ENNReal.ofReal (relativeChainNorm univ ∅ (n + 1) c)

/-- The infimum grows when `ε` decreases. -/
theorem antitone_volumeUpTo : Antitone (volumeUpTo μ) := fun _ _ h =>
  iInf_mono fun _ => iInf_mono' fun hc => ⟨⟨hc.1, hc.2.trans h⟩, le_rfl⟩

/-- **The simplicial volume with small boundary is the limit of the infima.** -/
theorem tendsto_volumeUpTo :
    Tendsto (volumeUpTo μ) (𝓝[>] 0) (𝓝 (smallBoundaryVolume μ)) := by
  have h : smallBoundaryVolume μ = sSup (volumeUpTo μ '' Ioi 0) := by
    rw [sSup_image]
    exact iSup_congr fun _ => iSup_congr fun _ => iInf_congr fun _ =>
      iInf_congr_Prop and_assoc.symm fun _ => rfl
  rw [h]
  exact (antitone_volumeUpTo μ).tendsto_nhdsGT 0

end Checks.SmallBoundaryLimit
