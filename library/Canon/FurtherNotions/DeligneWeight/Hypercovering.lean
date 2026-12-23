/-
Smooth hypercoverings of a complex variety, with all their levels and compactifications.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Hypercovering

/-!
# Smooth hypercoverings

Deligne finds the weight filtration of a complex variety `X` from a proper hypercovering of `X` by
smooth varieties `U_0, U_1, …`, each with a smooth projective compactification `X_p` in which the
complement of `U_p` is a normal crossings divisor.

## Main definitions

* `ComparisonTheorems.DeligneWeight.SmoothHypercovering X`: such a hypercovering with its
  compactifications.
-/

open CategoryTheory Module Module.Grassmannian FurtherNotions

noncomputable section

namespace ComparisonTheorems.DeligneWeight

attribute [local instance] Grassmannian.classicalTopology

/-- A **smooth proper hypercovering** `U_0, U_1, …` of the complex variety `X`, **with smooth
projective compactifications** `X_0, X_1, …` in which the complements of the `U_p` are normal
crossings divisors.  The compactifications form a semi-simplicial variety.

The maps of the `U_p` to `X` are given by continuous maps of the `X_p` to the one-point
compactification of `X` that are regular where they are finite: `U_p` is the part of `X_p` that lies
over `X`, and its complement lies over infinity.  So the maps of the `U_p` to `X` are proper.  The
`U_p` form a hypercovering: `U_0` maps onto `X`, two points of `U_0` over the same point of `X` are
the faces of a point of `U_1`, and points of `U_(p + 1)` that fit together like the faces of a
simplex are the faces of a point of `U_(p + 2)`.

See more: Deligne, Théorie de Hodge III, 6.2
Convention: hypercoverings are semi-simplicial: they have faces and no degeneracies, which cohomological descent does not need. A map to `X` from an open subset of a compact space is proper exactly when its extension by infinity is continuous. -/
structure SmoothHypercovering {M : Type} [TopologicalSpace M] (X : ComplexVariety M) : Type where
  /-- The smooth projective variety `X_p`. -/
  level : ℕ → SmoothProjectiveVariety
  /-- The faces of the points of `X_(p + 1)`. -/
  face : ∀ p : ℕ, Fin (p + 2) → C((level (p + 1)).points, (level p).points)
  isRegular_face : ∀ p j, IsRegularPairMap _ _ (face p j)
  face_face : ∀ (p : ℕ) (i j : Fin (p + 2)), i ≤ j → ∀ x,
    face p i (face (p + 1) j.succ x) = face p j (face (p + 1) i.castSucc x)
  /-- The map of `X_p` to the one-point compactification of `X`. -/
  toBase : ∀ p : ℕ, C((level p).points, OnePoint M)
  isRegularMap_toBase : ∀ p,
    (ComplexVariety.ofPair (level p).isZariskiClosed).IsRegularMap X (toBase p)
  toBase_face : ∀ p j x, toBase p (face p j x) = toBase (p + 1) x
  isNormalCrossing : ∀ p, IsNormalCrossing (toBase p ⁻¹' {OnePoint.infty})
  /-- `U_0` maps onto `X`. -/
  exists_toBase_eq : ∀ x : M, ∃ y, toBase 0 y = x
  /-- Two points of `U_0` over the same point of `X` are the faces of a point. -/
  exists_face_zero_eq : ∀ y : Fin 2 → (level 0).points, toBase 0 (y 0) = toBase 0 (y 1) →
    toBase 0 (y 0) ≠ OnePoint.infty → ∃ x, ∀ i, face 0 i x = y i
  /-- Points of `U_(p + 1)` that fit together are the faces of a point. -/
  exists_face_succ_eq : ∀ (p : ℕ) (y : Fin (p + 3) → (level (p + 1)).points),
    (∀ i j : Fin (p + 2), i ≤ j → face p i (y j.succ) = face p j (y i.castSucc)) →
      toBase (p + 1) (y 0) ≠ OnePoint.infty → ∃ x, ∀ i, face (p + 1) i x = y i

namespace SmoothHypercovering

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} (S : SmoothHypercovering X)

/-- The compactification `X_p` as a space. -/
abbrev space (p : ℕ) : TopCat.{0} :=
  TopCat.of (S.level p).points

/-- The smooth variety `U_p` as a space: the points of `X_p` over `X`, with their images in `X`. -/
abbrev openPart (p : ℕ) : TopCat.{0} :=
  TopCat.of {y : (S.level p).points × M // S.toBase p y.1 = y.2}

/-- The inclusion `j_p` of `U_p` in `X_p`. -/
def inclusion (p : ℕ) : S.openPart p ⟶ S.space p :=
  TopCat.ofHom ⟨fun y => y.1.1, by fun_prop⟩

/-- The map of `U_p` to `X`. -/
def augmentation (p : ℕ) : S.openPart p ⟶ TopCat.of M :=
  TopCat.ofHom ⟨fun y => y.1.2, by fun_prop⟩

/-- The faces of the points of `U_(p + 1)`. -/
def openFace (p : ℕ) (j : Fin (p + 2)) : S.openPart (p + 1) ⟶ S.openPart p :=
  TopCat.ofHom ⟨Subtype.map (Prod.map (S.face p j) id) fun y hy => (S.toBase_face p j y.1).trans hy,
    ((S.face p j).continuous.prodMap continuous_id).subtype_map _⟩

end SmoothHypercovering

end ComparisonTheorems.DeligneWeight
