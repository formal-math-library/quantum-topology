/-
Shumakovitch's theorem on 2-torsion for split alternating links: statement.
-/
import Canon.Khovanov.LinkCohomology
import Canon.Knot.Alternating
import Canon.Knot.HopfChain
import Canon.Knot.SplitLink
import Canon.Knot.Standard
import Canon.StandardForms.SplitAlong
import Canon.StandardForms.SplitComponent
import Mathlib.GroupTheory.OrderOfElement

/-!
# Torsion of order two in the Khovanov homology of split alternating links

A split alternating link falls into non-split alternating pieces.  As soon as one of them is
neither the unknot nor a Hopf chain, the integral Khovanov homology of the link has an element of
order two.  Links are smooth links in `ℝ³` up to isotopy.

* `FurtherTheorems.KhovanovTorsion.exists_addOrderOf_eq_two_of_isSplitLink`: this theorem.
-/

open scoped Manifold

namespace FurtherTheorems.KhovanovTorsion

open StandardForms

/-- **Split alternating links have 2-torsion in Khovanov homology** (Shumakovitch), unless they
are built from unknots and Hopf chains.  Let `L` be a link that is split and alternating.

* `L` is the disjoint union of at least two links, each of them a split component of `L`, hence
  non-split, and alternating.
* `L` is no disjoint union of unknots and Hopf chains exactly when some split component of `L` is
  neither an unknot nor a Hopf chain.
* In that case some group `Kh^{i,j}(L)` over `ℤ` has an element of additive order exactly `2`.

Catalogue: qt-thm-w-part-khovanov-torsion-shumakovitch-1
Convention: smooth links in `ℝ³`, the 3-sphere without a point, stand for tame links in the 3-sphere; a sublink is given by any numbering of its components. -/
theorem exists_addOrderOf_eq_two_of_isSplitLink {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hS : L.IsSplitLink)
    (hA : L.IsAlternating) :
    (∃ (m : ℕ) (c : Fin n → Fin m), 2 ≤ m ∧ IsSplitAlong L c ∧
      ∀ k, ∃ (r : ℕ) (f : Fin r ↪ Fin n), Set.range f = c ⁻¹' {k} ∧
        IsSplitComponent L f ∧ (L.sublink f).IsAlternating) ∧
    ((¬∃ (m : ℕ) (c : Fin n → Fin m), IsSplitAlong L c ∧
        ∀ k, (∃ i, c ⁻¹' {k} = {i} ∧ (L.component i).IsUnknot) ∨
          ∃ (r : ℕ) (f : Fin r ↪ Fin n), Set.range f = c ⁻¹' {k} ∧ (L.sublink f).IsHopfChain) ↔
      ∃ (r : ℕ) (f : Fin r ↪ Fin n), IsSplitComponent L f ∧
        (∀ i, Set.range f = {i} → ¬(L.component i).IsUnknot) ∧ ¬(L.sublink f).IsHopfChain) ∧
    ((¬∃ (m : ℕ) (c : Fin n → Fin m), IsSplitAlong L c ∧
        ∀ k, (∃ i, c ⁻¹' {k} = {i} ∧ (L.component i).IsUnknot) ∨
          ∃ (r : ℕ) (f : Fin r ↪ Fin n), Set.range f = c ⁻¹' {k} ∧ (L.sublink f).IsHopfChain) →
      ∃ i j : ℤ, ∃ x : L.khovanovCohomology i j, addOrderOf x = 2) :=
  sorry

end FurtherTheorems.KhovanovTorsion
