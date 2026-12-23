/-
Smooth hypercoverings of a complex variety with normal crossings compactifications.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Projective

/-!
# Compactified hypercoverings

A complex variety `X` has a proper hypercovering by smooth varieties `U_p`, each the complement of a
normal crossings divisor in a smooth projective variety.  A map of `U_p` to `X` is proper exactly
when it extends continuously to the compactification by the point at infinity of `X`.  So such a
hypercovering is given here by the smooth projective varieties, with their faces, and by their maps
to the one-point compactification of `X`.

## Main definitions

* `FurtherNotions.IsNormalCrossing D`: the set `D` of points of a nonsingular variety is a normal
  crossings divisor.
* `FurtherNotions.CompactifiedHypercovering X r`: the smooth hypercoverings of `X` with normal crossings
  compactifications, truncated to the levels `0, …, r`.
-/

open Module Module.Grassmannian Set

namespace FurtherNotions

attribute [local instance] Grassmannian.classicalTopology

/-- The set `D` of points of the nonsingular variety `S` in a product of two Grassmannians of `ℂ^n`
is a **normal crossings divisor**: near each pair of coframes of a point of `S` there are
holomorphic functions `g₁, …, g_r, h₁, …, h_s` with linearly independent differentials such that the
pairs of coframes of points of `S` are given by `g = 0`, and among them those of points of `D` by
`h₁ ⋯ h_s = 0`.  Equivalently, `D` is around every point of `S` the union of coordinate hyperplanes
of a holomorphic chart of `S`: `FurtherNotions.isNormalCrossing_iff_exists_isHolomorphicChart`.

See more: standard textbooks
Convention: the divisor is reduced and given by its points; it may be empty, and its components may cross themselves. -/
def IsNormalCrossing {n a b : ℕ}
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)} (D : Set S) : Prop :=
  ∀ A ∈ coframeSpace S, ∃ (U : Set (Fin a ⊕ Fin b → Fin n → ℂ)) (r s : ℕ)
    (g : (Fin a ⊕ Fin b → Fin n → ℂ) → (Fin r → ℂ) × (Fin s → ℂ)),
    IsOpen U ∧ A ∈ U ∧ ContDiffOn ℂ 1 g U ∧
      (∀ B ∈ U, Function.Surjective (fderiv ℂ g B)) ∧
      coframeSpace S ∩ U = {B ∈ U | (g B).1 = 0} ∧
      coframeSpace (Subtype.val '' D) ∩ U = {B ∈ U | (g B).1 = 0 ∧ ∏ j, (g B).2 j = 0}

/-- An `r`-truncated **smooth hypercovering with normal crossings compactifications** of the variety
`X`: a semi-simplicial smooth projective variety with the levels `0, …, r` and with regular maps to
the one-point compactification of `X`.  The points of a level over infinity form a normal crossings
divisor, and the complements of these divisors are a proper hypercovering of `X`: level `0` maps
onto `X`, and points over `X` that fit together like the faces of a simplex are the faces of a
point.  These are exactly the proper smooth hypercoverings of `X` by the complements `U_p` of normal
crossings divisors: `FurtherNotions.exists_compactifiedHypercovering_iff_isProperMap`.  Every variety
has one, for every `r`: `FurtherNotions.ComplexVariety.nonempty_compactifiedHypercovering`.

See more: Deligne, Théorie de Hodge III, 6.2
Convention: hypercoverings are semi-simplicial: they have faces and no degeneracies, which cohomological descent does not need. -/
structure CompactifiedHypercovering {M : Type} [TopologicalSpace M] (X : ComplexVariety M)
    (r : ℕ) : Type where
  /-- The compactifications of the levels, as a semi-simplicial variety over a point. -/
  levels : SmoothTruncation
    (univ : Set (Grassmannian ℂ (Fin 0 → ℂ) 0 × Grassmannian ℂ (Fin 0 → ℂ) 0)) (r + 1)
  /-- The maps of the levels to the one-point compactification of `X`. -/
  toBase : ∀ p, (levels.obj p).points → OnePoint M
  isRegularMap_toBase : ∀ p,
    (ComplexVariety.ofPair (levels.obj p).isZariskiClosed).IsRegularMap X (toBase p)
  /-- The maps are continuous, also at infinity, so that the points over `X` are proper over it. -/
  continuous_toBase : ∀ p, Continuous (toBase p)
  toBase_face : ∀ p hp i x,
    toBase ⟨p, Nat.lt_of_succ_lt hp⟩ (levels.face p hp i x) = toBase ⟨p + 1, hp⟩ x
  isNormalCrossing : ∀ p, IsNormalCrossing (toBase p ⁻¹' {OnePoint.infty})
  /-- Level `0` maps onto `X`. -/
  exists_toBase_eq : ∀ x : M, ∃ y, toBase 0 y = x
  /-- Two points of level `0` over the same point of `X` are the faces of a point. -/
  exists_face_zero_eq : ∀ (h : 1 < r + 1) (y : Fin 2 → (levels.obj 0).points),
    toBase 0 (y 0) = toBase 0 (y 1) → toBase 0 (y 0) ≠ OnePoint.infty →
      ∃ x, ∀ i, levels.face 0 h i x = y i
  /-- Points of a higher level that lie over `X` and fit together are the faces of a point. -/
  exists_face_succ_eq : ∀ (p : ℕ) (h : p + 2 < r + 1)
    (y : Fin (p + 3) → (levels.obj ⟨p + 1, Nat.lt_of_succ_lt h⟩).points),
    (∀ i j : Fin (p + 2), i ≤ j → levels.face p (Nat.lt_of_succ_lt h) i (y j.succ) =
      levels.face p (Nat.lt_of_succ_lt h) j (y i.castSucc)) →
    toBase _ (y 0) ≠ OnePoint.infty → ∃ x, ∀ i, levels.face (p + 1) h i x = y i

end FurtherNotions
