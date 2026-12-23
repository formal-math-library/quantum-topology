/-
The value of the torsion on manifolds with Seifert blocks.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.Independence
import Canon.Lemmas.Gauge.SeifertLeadingTerm.BlockTorsion

/-!
# The torsion on manifolds with Seifert blocks

The torsion computed on the regular cells of the blocks is the torsion, as that does not depend on
the triangulation.  So every torsion of an irreducible flat connection with the data of a class
has the amplitude of the class as square root.

* `Manifold3.SeifertBlocks.sqrt_eq_amplitude_of_isReidemeisterTorsion`: the value.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.SeifertBlocks

open Gauge Gauge.SeifertLeadingTerm

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- **The value of the torsion.** -/
theorem sqrt_eq_amplitude_of_isReidemeisterTorsion (B : SeifertBlocks o α β a b)
    (hβ : ∀ i, 0 < β i) {A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    (hirr : A.IsIrreducible) {d : ℕ × (Fin 3 → ℕ)}
    (hd : d ∈ classes (fun i => (β i).toNat) (fun i => -α i)) (hdata : B.HasFibreData A d)
    (B' : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
    (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)) (t : ℝ)
    (ht : IsReidemeisterTorsion A B' h t) :
    Real.sqrt t = amplitude (fun i => (β i).toNat) d := by
  obtain ⟨-, -, hB', -⟩ := id ht
  obtain ⟨t', ht', he⟩ := B.exists_isReidemeisterTorsion_of_hasFibreData hβ hA hirr hd hdata hB' h
  rw [ht.eq_of_acyclic o ht', he]

end Manifold3.SeifertBlocks
