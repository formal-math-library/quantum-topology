import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoherentSmallInputs
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.ChartIntersections
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeCharts
import Canon.Lemmas.DerivedGeometry.QuasiCompactScheme.Proofs.SeparatedDiagonal

/-!
# Coherent sheaves on a scheme almost of finite type are few

A scheme almost of finite type is quasi-compact with affine diagonal, so it has a finite cover by
affine charts from which pushforwards are fully faithful and are read at the intersections, and a
coherent sheaf is glued from its values at the charts, of which there are few up to isomorphism.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.1.

## Main results

* `DerivedGeometry.Prestack.exists_small_coherentObjects_of_isSchemeAlmostFiniteType`.
-/

universe u

open CategoryTheory Simplicial Opposite
open SSet (hoObj hoFunctor)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}

/-- **Coherent sheaves on a scheme almost of finite type form a small set up to isomorphism.** -/
theorem exists_small_coherentObjects_of_isSchemeAlmostFiniteType
    (hZ : IsSchemeAlmostFiniteType Z) :
    ∃ (ι : Type u) (g : ι → (coherentSheaves Z) _⦋0⦌),
      ∀ s ∈ coherentObjects Z, ∃ i, Nonempty (hoObj (g i).1 ≅ hoObj s) := by
  obtain ⟨m, c, G, hc, hcov, -, -, hadj, hfull, hfaith, -, hread⟩ :=
    PerfectStacks.exists_affine_charts (isEquivalence_toAnimated k) Z hZ.hasAffineDiagonal hZ.1.2
  have := hfull
  have := hfaith
  exact (locallySmall_and_exists_small_coherentObjects (fun i => (hadj i).some) hc hcov
    fun i j M hM => PerfectStacks.isZero_restriction_pushforward (c := c) hc hread
      (fun i => (hadj i).some) i j M hM).2

end DerivedGeometry.Prestack

end
