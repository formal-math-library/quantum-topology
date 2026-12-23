/-
A weakly reducible splitting that is not reducible gives an incompressible surface.
-/
import Canon.Bridge.Proofs.CassonGordon.Recursion
import Canon.Bridge.Proofs.CassonGordon.Sides
import Canon.Bridge.Proofs.CassonGordon.Surface
import Canon.Bridge.Proofs.Waldhausen.SmoothSplitting
import Canon.Bridge.Proofs.Waldhausen.WeakReducible

/-!
# The dichotomy of Casson and Gordon

A smooth Heegaard splitting of a closed oriented three-manifold is read as a free splitting given
by a regular function; if it is weakly reducible it is reducible or a level injects and has an
essential loop.

## Main results

* `CassonGordon.exists_isClosedIncompressibleSurface_of_splitting`
* `CassonGordon.ballsIn_univ_of_splitting`
-/

open Set Topology Canon WaldhausenSphere
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [IsManifold (𝓡 3) ∞ N] {g : ℕ} {H₁ H₂ : Set N}

/-- A smooth splitting as a free splitting, with the surface as the frontier of both sides. -/
theorem exists_splittingFunction (o : Manifold.Orientation (𝓡 3) N)
    (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂) :
    ∃ k : N → ℝ, IsFreeSplitting k ∧ {x | 0 ≤ k x} = H₁ ∧ {x | k x ≤ 0} = H₂ ∧
      frontier {x | 0 ≤ k x} = {x | k x = 0} ∧ frontier {x | k x ≤ 0} = {x | k x = 0} := by
  let X : Canon.ClosedOrientedManifold 3 := { carrier := N, orientation := o.toOther }
  have : ConnectedSpace X.carrier := inferInstanceAs (ConnectedSpace N)
  obtain ⟨k, hk, -, hk₁, hk₂⟩ := exists_isFreeSplitting (M := X) h
  have hinter : {x : N | k x = 0} = H₁ ∩ H₂ := by
    rw [← hk₁, ← hk₂]
    ext x
    exact ⟨fun (hx : k x = 0) => ⟨hx.ge, hx.le⟩, fun hx => le_antisymm hx.2 hx.1⟩
  exact ⟨k, hk, hk₁, hk₂, by rw [hinter, h.inter_eq_frontier_fst, hk₁],
    by rw [hinter, h.inter_eq_frontier_snd, hk₂]⟩

/-- **Casson–Gordon.**  A weakly reducible splitting that is not reducible gives a closed
incompressible surface. -/
theorem exists_isClosedIncompressibleSurface_of_splitting (o : Manifold.Orientation (𝓡 3) N)
    (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂)
    (hw : Manifold3.IsWeaklyReducibleSplitting H₁ H₂)
    (hr : ¬Manifold3.IsReducibleSplitting H₁ H₂) :
    ∃ S : Set N, Manifold3.IsClosedIncompressibleSurface S := by
  obtain ⟨k, hk, rfl, rfl, hS₁, hS₂⟩ := exists_splittingFunction o h
  rcases isReducible_or_exists_injectsIn o hk
      (isWeaklyReducible_of_isWeaklyReducibleSplitting hk.contMDiff hk.regular hS₁ hS₂ hw) with
    hred | ⟨f, hf, hfreg, hin, γ, hγ⟩
  · exact absurd (isReducibleSplitting_of_isReducible hk.contMDiff hk.regular hS₁ hS₂ hred) hr
  · exact exists_isClosedIncompressibleSurface o.toOther hf hfreg hin hγ

/-- **Irreducibility.**  A manifold with a weakly reducible splitting that is not reducible has
all smooth spheres bounding balls. -/
theorem ballsIn_univ_of_splitting (o : Manifold.Orientation (𝓡 3) N)
    (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂)
    (hw : Manifold3.IsWeaklyReducibleSplitting H₁ H₂)
    (hr : ¬Manifold3.IsReducibleSplitting H₁ H₂) : BallsIn (univ : Set N) := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨k, hk, rfl, rfl, hS₁, hS₂⟩ := exists_splittingFunction o h
  obtain ⟨hA, hB⟩ := ballsIn_sides o h
  exact ballsIn_univ_of_isWeaklyReducible o hk
    (isWeaklyReducible_of_isWeaklyReducibleSplitting hk.contMDiff hk.regular hS₁ hS₂ hw)
    (fun hred => hr (isReducibleSplitting_of_isReducible hk.contMDiff hk.regular hS₁ hS₂ hred))
    hA hB

end CassonGordon
