/-
The manifolds in the proof of the theorem of Kirby and Siebenmann.
-/
import Canon.Lemmas.StatementNotions.PLTopology.Germs
import Canon.Manifold3.Rokhlin

/-!
# Manifolds over a torus

A piecewise-linear manifold of dimension five that is a disc times a two-dimensional torus outside a
compact part of its interior is described by its cover `W`, a subset of `ℝ⁵ × V`.  The coordinates
`2` and `3` are those of the torus, and `W` is `ℝ⁵` away from their plane.

## Main definitions

* `KirbySiebenmann.IsTorusManifold W`: the cover of such a manifold.
* `KirbySiebenmann.IsStretching φ R`: the homeomorphism `φ` of `W` stretches the lower flat part
  over everything below the upper flat part.
* `KirbySiebenmann.IsFlattening h`: the homeomorphism `h` makes `W` flat.
* `KirbySiebenmann.IsPuncturedPoincareSphere P`: a homology sphere of Rokhlin invariant one, without
  a point.
-/

open Set Topology PLBlob PLTopology
open scoped Manifold ContDiff

noncomputable section

namespace KirbySiebenmann

/-- The point lies at distance at least `r` from the plane of the two periodic directions. -/
def IsFar (r : ℝ) (x : Fin 5 → ℝ) : Prop := r ≤ |x 0| ∨ r ≤ |x 1| ∨ r ≤ |x 4|

/-- The lower edge of the upper flat part: level two over the inner disc, level minus one far
out. -/
def level (x : Fin 5 → ℝ) : ℝ := max (-1) (min 2 (8 - 3 * max |x 0| |x 1|))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Set ((Fin 5 → ℝ) × V)}

/-- A subset of `ℝ⁵ × V` is periodic in the directions `2` and `3` and **flat** away from the plane
of these directions. -/
structure IsFlatOutside (W : Set ((Fin 5 → ℝ) × V)) : Prop where
  add_mem : ∀ p ∈ W, ∀ (i : Fin 5) (n : ℤ), i = 2 ∨ i = 3 → p + (Pi.single i (n : ℝ), 0) ∈ W
  mem_iff : ∀ x v, IsFar 1 x → ((x, v) ∈ W ↔ v = 0)

/-- The **cover of a manifold over a torus**: a piecewise-linear manifold without boundary, of
dimension five, that is periodic, and flat away from the plane of the periodic directions. -/
structure IsTorusManifold (W : Set ((Fin 5 → ℝ) × V)) : Prop extends IsFlatOutside W where
  isClosed : IsClosed W
  exists_norm_le : ∃ C : ℝ, ∀ p ∈ W, ‖p.2‖ ≤ C
  sameGerm : ∀ p ∈ W, SameGerm W p (univ : Set (Fin 5 → ℝ)) 0

/-- The homeomorphism `φ` **stretches** the lower flat part of `W` over everything that is not in
the upper flat part. It is periodic, and the identity far out. -/
structure IsStretching (φ : PLHomeo W W) (R : ℝ) : Prop where
  map_add : ∀ (p q : W) (i : Fin 5) (n : ℤ), i = 2 ∨ i = 3 →
    q.1 = p.1 + (Pi.single i (n : ℝ), 0) → (φ q).1 = (φ p).1 + (Pi.single i (n : ℝ), 0)
  eq_self : ∀ p : W, IsFar R p.1.1 → φ p = p
  cover : ∀ p : W, level (φ p).1.1 < (φ p).1.1 4 ∨ p.1.1 4 < -level p.1.1

/-- A homeomorphism from the cover `W` to the flat space, at bounded distance from the projection
and equal to it far out. -/
structure IsFlattening (h : PLHomeo W (univ : Set (Fin 5 → ℝ))) : Prop where
  exists_eq : ∃ R : ℝ, ∀ p : W, IsFar R p.1.1 → (h p).1 = p.1.1
  exists_norm_sub_le : ∃ C : ℝ, ∀ p : W, ‖(h p).1 - p.1.1‖ ≤ C

/-- The second integral homology of the space is zero. -/
abbrev HasTrivialSecondHomology (X : Type) [TopologicalSpace X] : Prop :=
  Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))

/-- The space is an integral homology sphere of dimension three and Rokhlin invariant one, without a
point. -/
def IsPuncturedPoincareSphere (P : Type) [TopologicalSpace P] : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
    (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M) (y : M),
    Manifold3.IsRokhlinInvariantMod2 o 1 ∧ Nonempty (P ≃ₜ ({y}ᶜ : Set M))

end KirbySiebenmann

end
