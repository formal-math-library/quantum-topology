/-
`P'_2`-equivalence of links in Euclidean space keeps the linking integrals of the closed
components, after Habiro, Claspers and finite type invariants of links, §5.3.
-/
import Canon.Lemmas.Clasper.BraidInsertionLinkingIntegral
import Canon.Lemmas.Clasper.PureBraidRelated

/-!
# `P'_2`-equivalence and linking integrals

`P'_k`-equivalent links have, for `k ≥ 2`, the same linking integrals of closed components, as
the insertion of a commutator of pure braids keeps them.

## Main results

* `Clasper.Link.PEquivalentUpToIsotopy.linkingIntegral_eq`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

namespace Link

variable {a c n : ℕ} {P : Fin a × Bool → EuclideanSpace ℝ (Fin 3)}

/-- **`P'_k`-equivalence for `k ≥ 2` keeps the linking integrals** of the circle components of
links in Euclidean 3-space. -/
theorem PEquivalentUpToIsotopy.linkingIntegral_eq
    {γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c} {k : ℕ} (hk : 2 ≤ k)
    (h : γ.PEquivalentUpToIsotopy k γ') {j l : Fin c} (hjl : j ≠ l) :
    Knot.linkingIntegral (γ'.toFun j) (γ'.toFun l) =
      Knot.linkingIntegral (γ.toFun j) (γ.toFun l) := by
  obtain ⟨n, b, hb, γ₀, γ₀', he, he', hins⟩ :=
    h.exists_isRelatedByBraid (Manifold.Orientation.euclidean 3)
  rw [Knot.Link.IsotopicB.linkingIntegral_eq he'.isotopic_toLink hjl,
    Knot.Link.IsotopicB.linkingIntegral_eq he.isotopic_toLink hjl]
  exact hins.linkingIntegral_eq (by omega) hb hjl

end Link

end Clasper
