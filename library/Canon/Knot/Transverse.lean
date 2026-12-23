/-
Transverse links in the standard contact structure of Euclidean 3-space.
-/
import Canon.Knot.LinkingNumber

/-!
# Transverse links

The standard contact structure of `ℝ³` is the field of planes `ker α` for the 1-form
`α = dz + x dy - y dx`.  A link is transverse when `α` is positive on its velocities, so that it
is oriented by the contact structure.  The nowhere-zero section `∂_x + y ∂_z` of the contact planes
is nowhere tangent to a transverse link, and the linking number of the link with its push-off along
this section is the self-linking number of the transverse link.

## Main definitions

* `Knot.standardContactForm`: the 1-form `α = dz + x dy - y dx`.
* `Knot.Link.IsTransverse`: the link is positively transverse to `ker α`.
* `Knot.Link.TransverselyIsotopic`: isotopy of oriented links through transverse links.
* `Knot.Link.IsTransverseSelfLinkingNumber`: the self-linking number of a transverse link.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The standard contact form `α = dz + x dy - y dx` of `ℝ³`; in cylindrical coordinates it is
`dz + r² dθ` (`Knot.standardContactForm_comp_fderiv_cylindrical`).  The standard contact structure
is the field of planes `ker α`.  The exterior derivative of `α` does not degenerate on these planes
(`Knot.exists_extDeriv_standardContactForm_ne_zero`).

See more: orevkov-shevchishin-markov-theorem-transversal p.2
See more: plamenevskaya-transverse-knots-khovanov p.2
Convention: the coordinates `x, y, z` are the components `0, 1, 2`; a tangent vector at a point is a vector of `ℝ³`. -/
def standardContactForm (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj (2 : Fin 3) + p 0 • EuclideanSpace.proj (1 : Fin 3) -
    p 1 • EuclideanSpace.proj (0 : Fin 3)

/-- The section `∂_x + y ∂_z` of the standard contact structure, at the point `p`.  It vanishes
nowhere, so it trivialises the contact planes. -/
def contactSection (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1, 0, p 1]

namespace Link

variable {n : ℕ}

/-- A link in `ℝ³` is transverse to the standard contact structure, with the orientation that the
contact form gives it: the form `α = dz + x dy - y dx` is positive on the velocity of every
component at every time.  The form vanishes nowhere on a link exactly when one choice of
orientations of its components makes it so (`Checks.Transverse.forall_ne_zero_iff`).

See more: orevkov-shevchishin-markov-theorem-transversal p.2
Convention: the orientation of the link is part of it and must be the one that `α` gives, so that `α` is positive, not merely nonzero, on the velocities. -/
def IsTransverse (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∀ i t, 0 < standardContactForm (L i t) (deriv (L i) t)

/-- Two oriented links in `ℝ³` are transversely isotopic: after a renumbering of the components, a
smooth family of links, every one of which is transverse, leads from the first to the second.
For transverse links taken as subsets of `ℝ³`, it is a family over `[0, 1]` of links on which the
contact form vanishes nowhere: `Knot.Link.transverselyIsotopic_iff_carrier`. Up to transverse
isotopy these are the transverse links of the three-sphere with its standard contact structure:
`FurtherNotions.TransverseSphere.exists_transverse_correspondence`.

See more: orevkov-shevchishin-markov-theorem-transversal p.2
Convention: components are unnumbered; a link is parametrized, and the isotopy may end at the given parametrization because the increasing reparametrizations of a transverse link are transversely isotopic to it; the time runs over the real line, the two links standing at `0` and `1`. -/
def TransverselyIsotopic (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 i p.2) ∧
      F 0 = L.reindex σ ∧ F 1 = L' ∧ ∀ u, (F u).IsTransverse

/-- The integer `z` is the self-linking number of the transverse link `L`: for every small
`ε > 0`, the link `L` and its copy `L'`, pushed off by `ε` along the section `∂_x + y ∂_z` of the
contact planes, are disjoint, so that together they form a link `P`, and `z` is the linking number
`lk(L, L')`, the sum of the linking numbers of the components of `L` with those of `L'`.
It is minus the obstruction to extending over a Seifert surface, without zeros in the contact
planes, a field along `L` that is tangent to the surface and points out of it:
`Checks.TransverseObstruction.isTransverseSelfLinkingNumber_iff`. The source's formula
`-b + n₊ - n₋` for a closed braid that is transversely isotopic to `L` gives this number and fixes
its sign: `Checks.TransverseSelfLinking.isTransverseSelfLinkingNumber_iff`.

See more: plamenevskaya-transverse-knots-khovanov p.3
Convention: by the push-off along a global trivialisation of the contact planes, equivalent to the obstruction to extending a vector field of `TΣ ∩ ξ` over a Seifert surface `Σ`; only transverse links have a self-linking number; it is a relation, and each transverse link has exactly one. -/
def IsTransverseSelfLinkingNumber (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (z : ℤ) : Prop :=
  L.IsTransverse ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + n),
      (∀ i t, P (Fin.castAdd n i) t = L i t ∧
        P (Fin.natAdd n i) t = L i t + ε • contactSection (L i t)) ∧
      ∑ i, ∑ j, P.linkingNumber (Fin.castAdd n i) (Fin.natAdd n j) = z

end Link

end Knot
