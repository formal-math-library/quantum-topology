/-
The JSJ decomposition of the complement of a link in the 3-sphere.
-/
import Canon.Knot.CompactComplement
import Canon.Manifold3.EssentialTorus
import Canon.Manifold3.GeometricDecomposition
import Mathlib.Order.Minimal

/-!
# The JSJ decomposition of a link complement

The complement of a link `L` in the 3-sphere is taken compact: the sphere without an open tubular
neighbourhood of `L`. When `L` is non-split this is an irreducible 3-manifold, and its JSJ
decomposition is the smallest family of disjoint essential tori that cuts it into pieces each of
which is Seifert fibred or hyperbolic. A split link is first cut into its split components, the
largest sublinks that are non-split, and its JSJ decomposition is the family of the JSJ
decompositions of the complements of these sublinks.

A sublink is given by the set `s : Set (Fin n)` of the numbers of its components.

## Main definition

* `Knot.Link.IsJSJDecomposition L M 𝒯`: for every split component `s` of `L`, the set `M s` is a
  compact complement of that sublink and `𝒯 s` is a JSJ family of tori in `M s`.
-/

open scoped Manifold Set.Notation
open Metric

namespace Knot

namespace Link

variable {n : ℕ}

/-- The components of the link `L` of the 3-sphere that are numbered by the set `s` form a split
link: a 2-sphere separates some of them from the others. In full: a homeomorphism `h` of the
3-sphere, a round 2-sphere `{y | ⟪v, y⟫ = c}` and a set `a` of numbers are such that `h` carries
the components numbered in `s` and in `a` into the open side `⟪v, y⟫ < c` and those numbered in `s`
and not in `a` into the open side `c < ⟪v, y⟫`, and there is at least one component of each
kind. -/
def IsSplitOn (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (s : Set (Fin n)) :
    Prop :=
  ∃ (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (v : EuclideanSpace ℝ (Fin 4)) (c : ℝ) (a : Set (Fin n)),
    (s ∩ a).Nonempty ∧ (s \ a).Nonempty ∧
      (∀ i ∈ s ∩ a, ∀ t, inner ℝ v (h (L i t) : EuclideanSpace ℝ (Fin 4)) < c) ∧
      ∀ i ∈ s \ a, ∀ t, c < inner ℝ v (h (L i t) : EuclideanSpace ℝ (Fin 4))

/-- The set `s` numbers a split component of the link `L` of the 3-sphere: the sublink of the
components numbered by `s` is non-split, and no larger set of components has this property. -/
def IsSplitComponent (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (s : Set (Fin n)) : Prop :=
  Maximal (fun s => ¬ L.IsSplitOn s) s

/-- The pair `(M, 𝒯)` is a **JSJ decomposition** (toroidal decomposition) **of the complement** of
the link `L` of the 3-sphere. Here `M` and `𝒯` assign to every set `s` of components of `L` a
subset `M s` of the sphere and a family `𝒯 s` of subsets of the sphere.

The split components of `L` are its maximal non-split sublinks: the sets `s` of components such
that no 2-sphere separates some components of `s` from the others, and that are contained in no
larger set with this property. A non-split link has one split component, the link itself.

For every split component `s`:

* `M s` is a compact complement of the sublink of the components in `s`: the sphere without an
  open tubular neighbourhood of that sublink, a compact 3-manifold whose boundary consists of
  tori;
* the members of `𝒯 s` lie in `M s`;
* `𝒯 s`, read in `M s`, is a minimal admissible family. A family of subsets of `M s` is
  admissible when it is a geometric decomposition of `M s`, that is, a finite family of disjoint
  embedded incompressible tori that cuts `M s` into components each of which is Seifert fibred or
  hyperbolic (its interior carries a complete hyperbolic structure of finite volume), and each
  of its tori is essential: incompressible and not parallel into the boundary of `M s`. Minimal
  means that no proper subfamily is admissible.

For the sets `s` that are not split components, `M s` and `𝒯 s` are empty.

So for a non-split link the notion is a compact complement of the link with its JSJ tori, and
for a split link it is the family of the JSJ decompositions of the complements of its split
components. That a minimal admissible family exists and is unique up to isotopy is a theorem
and is not part of the notion.

See more: detcherry-kalfagianni-yang-tv-volume p.19
See more: detcherry-kalfagianni-yang-tv-volume p.4
Convention: a relation, as the compact complement depends on the tubular neighbourhood removed: `M s` is a compact complement of the split component with components `s`, `𝒯 s` its JSJ tori, both empty at other `s`; split: a homeomorphism of the sphere puts components on both sides of a round 2-sphere.
-/
def IsJSJDecomposition (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (M : Set (Fin n) → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (𝒯 : Set (Fin n) → Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) : Prop :=
  ∀ s : Set (Fin n),
    (L.IsSplitComponent s →
      (∃ (m : ℕ) (f : Fin m ↪ Fin n), Set.range f = s ∧
        (L.sublink f).IsCompactComplement (M s)) ∧
      (∀ A ∈ 𝒯 s, A ⊆ M s) ∧
      Minimal (fun 𝒮 : Set (Set ↥(M s)) => Manifold3.IsGeometricDecomposition 𝒮 ∧
        ∀ A ∈ 𝒮, Manifold3.IsEssentialTorus A) ((fun A => M s ↓∩ A) '' 𝒯 s)) ∧
    (¬ L.IsSplitComponent s → M s = ∅ ∧ 𝒯 s = ∅)

end Link

end Knot
