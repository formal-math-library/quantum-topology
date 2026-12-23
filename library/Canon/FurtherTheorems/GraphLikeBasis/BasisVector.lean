/-
The vectors of the graph-like bases, for handlebodies that are products round a lollipop tree.
-/
import Canon.FurtherTheorems.GraphLikeBasis
import Canon.FurtherTheorems.GraphLikeBasis.PlanarProduct

/-!
# The vectors of the graph-like bases

A handlebody is the product of a disc with holes and an interval, and the disc with holes is a
regular neighbourhood of a lollipop tree that ends in the coloured points of the boundary.  Each
small colouring of the tree gives a vector of the boundary: the coloured graph at level zero with
circles round the holes above it, each circle coloured by `(1 - A²)⁻¹ (2 + z)`, times a power of
`1 - A²`.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsBasisVector G loop o point H κ σ v`: the vector `v` belongs to the
  small colouring `σ` of the lollipop tree `G`, where `κ` presents the handlebody `H` as a product
  round `G`.
-/

open scoped Manifold ContDiff
open BordismB WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ} {S E : ExtendedSurface} [IsEmpty E.surface.carrier]
  {P : BandedPoints S} {p : ℕ} {A : ℂˣ}

/-- The vector `v` of the surface `S` is the **vector of the graph-like basis** that belongs to the
small colouring `σ` of the lollipop tree `G`.  Here `κ` identifies the handlebody `H`, whose
boundary is `S`, with the product of an interval and a disc with `g` holes, a regular neighbourhood
of `G`.  With `h = 1 - A²`, `2 e` the colour of the trunk, `a_i` that of the loop `i`, `2 c_i` that
of its stick and `z_i` the circle round its hole,

`v = h ^ (-∑ b_i - ⌊(-e + ∑ c_i) / 2⌋) (2 + z₁) ^ b₁ ⋯ (2 + z_g) ^ b_g (G, σ')`, `b_i = a_i - c_i`,

where `σ'` agrees with `σ` except that the loop `i` has colour `c_i`.  So there are `b_i` circles
round the hole `i`, at different levels above the coloured graph, and `v` is a sum over the sets `s`
of those that are kept, each of the others counting `2`, and over the diagrams `D` on the edges in
which the Jones–Wenzl idempotents of the coloured graph are expanded.

See more: gilmer-masbaum-integral-lattices-tqft p.9
See more: gilmer-masbaum-integral-lattices-tqft p.8
See more: gilmer-masbaum-integral-lattices-tqft p.6
Convention: `σ` stands for the source's `(a, b, c)`: its stick `2 a_i` is `2 c_i` here; `e = 0` without points or loops; `ζ_p = A²`; meant for lollipop trees, their small colourings and `A² ≠ 1`. -/
def IsBasisVector (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE)
    (o : Manifold.Orientation (𝓡 2) F) (point : Fin nV → ℕ) (H : ExtendedBordismB E S)
    (κ : H.toBordismB.carrier → F × ℝ) (σ : Fin nE → ℕ) (v : PointStateSpace p A P) : Prop :=
  let σ' := halfStickColouring G loop σ
  IsPlanarProduct g G o point P H κ ∧
    ∃ w : (∀ e, TemperleyLiebB.Diagram (σ' e) (σ' e)) →
        Finset (Σ i, Fin (loopExponent G loop σ i)) → PointStateSpace p A P,
      (∀ D s, IsFlatVector G loop H κ σ' D s (w D s)) ∧
      v = relLollipopFactor G loop A σ • ∑ D, ∑ s,
        ((1 - (A : ℂ) ^ 2)⁻¹ ^ (∑ i, loopExponent G loop σ i) * 2 ^ sᶜ.card *
          ∏ e, (TemperleyLiebB.TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (σ' e)).repr
            (TemperleyLiebB.jonesWenzl ℂ _ (σ' e)) (D e)) • w D s

end FurtherTheorems.GraphLikeBasis
