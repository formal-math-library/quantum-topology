/-
The Casson–Gordon invariant `τ` of a slice knot vanishes: statement.
-/
import Canon.GroupTheory.Metabolizer
import Canon.Knot.CassonGordonTau
import Canon.Knot.SliceKnot
import Canon.Manifold3.LinkingPairing
import Mathlib.Algebra.IsPrimePow
import Mathlib.GroupTheory.OrderOfElement

/-!
# The Casson–Gordon invariant `τ` of a slice knot vanishes

Statement of the main theorem of Casson and Gordon for the invariant `τ` itself, a class of
hermitian forms over `ℂ(t)`, of which the signature invariants are only a part: for a slice knot
the linking form of each cyclic branched cover of prime power degree has a metabolizer such that
`τ` is zero for the characters given by linking with its elements of prime power order.
-/

open scoped Manifold ContDiff
open Metric CategoryTheory AlgebraicTopology

namespace FurtherTheorems.CassonGordonTau

open Knot

/-- **The Casson–Gordon invariant `τ` of a slice knot vanishes.**  Let `K` be a slice knot of the
3-sphere and `q` a prime power.  The `q`-fold cyclic cover `M` of the 3-sphere branched along `K`
exists, and on every model of it the first homology is finite, with a symmetric nonsingular
linking pairing `l`, which has a metabolizer `L` such that the following holds.  For every prime
power `s` and every `x ∈ L` of order `s`, linking with `x` is a character `χ` of `H₁(M; ℤ)` with
values in `ℤ/s`, and its Casson–Gordon invariant `τ(K, χ)` is zero.  This invariant lies in the
Witt group of hermitian forms over `ℂ(t)` tensored with `ℚ`: take a compact oriented 4-manifold
whose boundary is a number of copies of the 0-surgery of `M` along the lift of `K`, and over which
the character extends; subtract the class of its ordinary intersection form from that of the
twisted one, and divide by the number of copies.

Catalogue: qt-thm-w-part-casson-gordon-slice-1
Convention: smooth models of the branched cover; the finite first homology is its own torsion group, carrying the linking pairing; `ℤ/s` lies in `ℚ/ℤ` by `j ↦ j / s`; every 4-manifold and every number of copies give the same `τ`, which is read from one such choice. -/
theorem exists_isMetabolizer_hasZeroCassonGordonTau_of_isSlice
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hK : IsSlice K)
    (q : ℕ) (hq : IsPrimePow q) :
    (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSmoothCyclicBranchedCover q K o p) ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSmoothCyclicBranchedCover q K o p →
      Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) ∧
      ∃ l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+
          AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCircle (1 : ℚ),
        Manifold3.IsLinkingPairing o l ∧ (∀ x y, l x y = l y x) ∧ Function.Bijective l ∧
        ∃ L, AddMonoidHom.IsMetabolizer l L ∧
          ∀ s : ℕ, IsPrimePow s → ∀ x ∈ L, addOrderOf x = s →
            ∃ χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) →+ ZMod s,
              (∀ y, l x y = (((χ y.1).val / s : ℚ) : AddCircle (1 : ℚ))) ∧
                HasZeroCassonGordonTau K o p χ := sorry

end FurtherTheorems.CassonGordonTau
