/-
Topological invariance of the elements `Ω_n` of Le, Murakami and Ohtsuki.
-/
import Canon.LMO.Invariant
import Canon.Kirby.Surgery
import Canon.Knot.Morse
import Canon.Manifold.OrientedHomeomorphic

/-!
# Topological invariance of `Ω_n`

The element `Ω_n(L)` of a framed link `L` depends only on the oriented 3-manifold obtained by
surgery on `L`.
-/

open scoped Manifold ContDiff

namespace LMO

/-- **Theorem of Le, Murakami and Ohtsuki.** Let `n` be a positive integer. The element `Ω_n` of
a framed link in the 3-sphere is computed from a Morse representative in `ℝ³`, and the statement
has two parts.

1. Every framed link in the 3-sphere, with any number of components, is isotopic, framings
   included, to the image of a Morse framed link of `ℝ³`.
2. Let `L` and `L'` be framed links in the 3-sphere, with any numbers of components, whose
   surgeries give the closed oriented 3-manifolds `M` and `M'`, and let some homeomorphism of `M`
   onto `M'` preserve the orientations. Then all Morse representatives `L₀` of `L` and `L₀'` of
   `L'` have one element:

   `[ι_n(Ž(U₊))]^(-σ₊(L₀)) · [ι_n(Ž(U₋))]^(-σ₋(L₀)) · [ι_n(Ž(L₀))] = `
   `[ι_n(Ž(U₊))]^(-σ₊(L₀')) · [ι_n(Ž(U₋))]^(-σ₋(L₀')) · [ι_n(Ž(L₀'))]`

   in the algebra `A(∅)/D_{>n}` of trivalent graphs under disjoint union modulo the graphs of
   degree greater than `n`.

With `L' = L` this says that `Ω_n(L)` does not depend on the representative; in general that it
is an invariant `Ω_n(M)` of the oriented manifold, whatever surgery presentation is chosen.

Catalogue: qt-thm-n-m-is-a-topological-invariant-of-the-surgered-3-manifold
Convention: `Ω_n` of a link in the 3-sphere is computed from its Morse representatives in `ℝ³`, where the Kontsevich integral is defined, and one is stated to exist; an isotopy may relabel or reverse components; the manifolds are smooth, the homeomorphism only continuous and orientation preserving.
First proved or stated (we believe): Le, Murakami, Ohtsuki (1998), On a universal perturbative invariant of 3-manifolds. -/
theorem omega_eq_of_homeomorphPreserves (n : ℕ) (hn : 0 < n) :
    (∀ (k : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
      ∃ L₀ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k,
        L₀.toLink.IsMorse ∧ L.IsotopicB L₀.toSphere) ∧
    ∀ (k k' : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
      (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k')
      (L₀ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
      (L₀' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k'),
      L₀.toLink.IsMorse → L₀'.toLink.IsMorse → L.IsotopicB L₀.toSphere →
      L'.IsotopicB L₀'.toSphere →
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        (o : Manifold.Orientation (𝓡 3) M)
        (M' : Type) [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
        (o' : Manifold.Orientation (𝓡 3) M'),
        Kirby.IsSurgery L M o → Kirby.IsSurgery L' M' o' →
        (∃ f : M ≃ₜ M', o.HomeomorphPreserves o' f) → omega n L₀ = omega n L₀' :=
  sorry

end LMO
