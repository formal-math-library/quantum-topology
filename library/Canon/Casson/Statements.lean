/-
Casson's theorem on the existence and uniqueness of the Casson invariant of oriented integral
homology 3-spheres, and the behaviour of the invariant under reversal of orientation.
-/
import Canon.Casson.Basic
import Canon.Manifold3.ConnectedSum
import Canon.Manifold3.Rokhlin

/-!
# The Casson invariant: statements

* `Casson.existsUnique_invariant`: there is exactly one Casson invariant, that is, exactly one
  integer-valued invariant of oriented integral homology 3-spheres that vanishes on the 3-sphere
  and satisfies Casson's surgery formula.
* `Casson.invariant_additive_and_rokhlin`: a Casson invariant is additive under oriented connected
  sum, and its class modulo `2` is the Rokhlin invariant.
* `Casson.invariant_neg_orientation`: the Casson invariant changes sign when the orientation is
  reversed.
-/

open scoped Manifold ContDiff LaurentPolynomial

namespace Casson

/-- **Casson's theorem** (Meilhan, Theorem 2.1 (1), (2)).  There is exactly one Casson invariant:
exactly one function `lam` assigning an integer to every oriented integral homology 3-sphere which
is invariant under orientation-preserving diffeomorphisms, vanishes on the 3-sphere and satisfies
Casson's surgery formula.  The formula says that `2 * (lam N - lam N') = Δ''(1)` whenever `N` and
`N'` are obtained from an oriented integral homology sphere by oriented Dehn surgery along a knot
`K` with the coefficients `1/(n + 1)` and `1/n`, read in a zero-framed tubular neighbourhood of
`K`, and `Δ` is the Alexander polynomial of `K` normalised by `Δ(T⁻¹) = Δ(T)` and `Δ(1) = 1`.

Catalogue: qt-thm-existence-and-uniqueness-of-the-casson-invariant
First proved or stated (we believe): Casson (1985), MSRI lectures. -/
theorem existsUnique_invariant :
    ∃! lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
        Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ,
      IsCassonInvariant lam := sorry

/-- **Additivity of the Casson invariant and its reduction modulo 2** (Meilhan, Theorem 2.1 (3),
(4)).  Let `lam` be a Casson invariant: a function assigning an integer to every oriented integral
homology 3-sphere, invariant under orientation-preserving diffeomorphisms, which vanishes on the
3-sphere and satisfies Casson's surgery formula.  Then, first, whenever `M` and `N` are oriented
integral homology spheres and an oriented 3-manifold `P` is an oriented connected sum of `M` and
`N`, the manifold `P` is an integral homology sphere and the value of `lam` on `P` is the sum of
its values on `M` and `N`.  Second, for every oriented integral homology sphere `M`, the Rokhlin
invariant of `M` is the class modulo `2` of the value of `lam` on `M`: a class `c` is the Rokhlin
invariant modulo `2` of `M`, the class of one eighth of the signature of a smooth compact spin
4-manifold with boundary `M`, if and only if `c` is the class of the value of `lam` on `M`.  So
such a 4-manifold exists, and each of them gives the class of `lam`.

Catalogue: qt-thm-casson-invariant-is-additive-and-lifts-the-rochlin-invariant
First proved or stated (we believe): Casson (1985), MSRI lectures. -/
theorem invariant_additive_and_rokhlin
    (lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
      Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ)
    (hlam : IsCassonInvariant lam) :
    (∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        (oM : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
        (N : Type) [TopologicalSpace N] [T2Space N]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
        (oN : Manifold.Orientation (𝓡 3) N) (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N)
        (P : Type) [TopologicalSpace P] [T2Space P]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
        (oP : Manifold.Orientation (𝓡 3) P),
        Manifold3.IsConnectedSum oM oN oP →
          ∃ hP : Manifold3.IsIntegralHomologySphere (𝓡 3) P,
            lam P oP hP = lam M oM hM + lam N oN hN) ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
        (c : ZMod 2), Manifold3.IsRokhlinInvariantMod2 o c ↔ c = (lam M o hM : ZMod 2) := sorry

/-- **The Casson invariant under reversal of orientation** (Akbulut–McCarthy).  The Casson
invariant exists, and it changes sign when the orientation is reversed: for every function `lam`
that is a Casson invariant, every integral homology 3-sphere `M` and all orientations `o` and `o'`
of `M` that are opposite to each other, the value of `lam` on `M` with the orientation `o'` is the
negative of its value on `M` with the orientation `o`.  That `o'` is the opposite of `o` is said
through the identity map of `M`: it reverses orientation from `o` to `o'`.

Catalogue: qt-prop-casson-invariant-changes-sign-under-orientation-reversal
First proved or stated (we believe): Casson (1985), MSRI lectures. -/
theorem invariant_neg_orientation :
    (∃ lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
        Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ,
        IsCassonInvariant lam) ∧
      ∀ lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
        Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ,
        IsCassonInvariant lam →
          ∀ (M : Type) [TopologicalSpace M] [T2Space M]
            [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
            (o o' : Manifold.Orientation (𝓡 3) M)
            (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M),
            o.Reverses o' id → lam M o' hM = -lam M o hM := sorry

end Casson
