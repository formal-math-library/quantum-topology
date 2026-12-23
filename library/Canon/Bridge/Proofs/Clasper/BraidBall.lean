/-
Insertions of braids and replacements of straight strands in balls are the same relation, after
Habiro, Claspers and finite type invariants of links, §5.3.
-/
import Canon.Bridge.Proofs.Clasper.BraidBallBack
import Canon.Bridge.Proofs.Clasper.BraidBallForth

/-!
# Braid insertions in the two parts of the library

`Clasper.Link.PEquivalentUpToIsotopy` inserts a braid of any shape into a cylinder,
`Canon.ProperLink.IsPkPrimeEquivalent` puts the strands of a word into the box of an embedded
ball.  Both give one relation on links in a manifold with model space `ℝ³`.

## Main results

* `Clasper.Link.pEquivalentUpToIsotopy_iff_isPkPrimeEquivalent`
-/

open scoped Manifold ContDiff

namespace Clasper.Link

variable {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {a c : ℕ} {P : Fin a × Bool → M}

/-- Two links are `P'_k`-equivalent exactly when the converted links are. -/
theorem pEquivalentUpToIsotopy_iff_isPkPrimeEquivalent {o : Manifold.Orientation J M} {k : ℕ}
    {γ γ' : Link J M P c} :
    γ.PEquivalentUpToIsotopy k γ' ↔
      γ.toProperLink.IsPkPrimeEquivalent o.toOther k γ'.toProperLink :=
  ⟨PEquivalentUpToIsotopy.isPkPrimeEquivalent, PEquivalentUpToIsotopy.of_isPkPrimeEquivalent⟩

end Clasper.Link
