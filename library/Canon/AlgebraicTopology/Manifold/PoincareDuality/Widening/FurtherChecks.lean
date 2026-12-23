import Canon.AlgebraicTopology.Manifold.PoincareDuality

universe u

namespace TopCat

variable (R : Type u) [CommRing R]

/-- A class `z ∈ H_n(M, M - K; R)` that the `R`-orientation `o` determines at `K`
(`IsOrientationClassAt`) is an `R`-fundamental class of `M` at `K` (`IsFundamentalClassAt`):
its image in `H_n(M, M - x; R)` is a free generator for every `x ∈ K`.
Not claimed: that such a `z` exists, nor that it is unique.
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 161).
Catalogue: ht-con-poincar-duality-homomorphism. -/
theorem IsOrientationClassAt.isFundamentalClassAt {M : TopCat.{u}} {n : ℕ}
    (o : ROrientation R M n) (K : Set M)
    (z : (relativeSingularHomologyFunctor R n).obj (pair M Kᶜ))
    (h : IsOrientationClassAt R o K z) : IsFundamentalClassAt R M n K z := by
  intro x hx
  obtain ⟨U, hU, hxU⟩ := o.isCover x
  rw [h x hx U hU hxU]
  exact o.isFundamental U hU x hxU

end TopCat
