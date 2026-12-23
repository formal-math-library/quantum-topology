import Canon.FactorizationHomology.FramedManifold
import Canon.FactorizationHomology.RectMap

/-!
# Cubes, framed manifolds, rectilinear and framed embeddings

The pieces of which the objects of the topological category of framed manifolds with little
cubes are made: a piece is a disjoint union of finitely many standard open cubes or a framed
manifold of dimension `n`, a framed submanifold of some `ℝ^r × ℝ^n`.  Cubes are embedded in
cubes by rectilinear embeddings and in framed manifolds by framed embeddings.

## Main definitions

* `FactorizationHomology.Piece n`, `Piece.pts`: pieces and their spaces of points.
* `FactorizationHomology.IsRectilinear`: rectilinear embeddings of cubes in cubes.
* `FactorizationHomology.IsFramedEmbedding`: framed embeddings of cubes in a framed manifold.
-/

open Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- A piece: `Sum.inl k` is the disjoint union of `k` copies of the standard open cube
`(-1, 1)^n`, and `Sum.inr M` is the framed manifold `M`. -/
abbrev Piece (n : ℕ) : Type := ℕ ⊕ FramedManifold n

/-- The space of points of a piece: `k` copies of the cube, or the manifold. -/
@[reducible] def Piece.pts : Piece n → Type
  | Sum.inl k => Fin k × Cube n
  | Sum.inr M => M.support

instance Piece.instTopologicalSpacePts : ∀ P : Piece n, TopologicalSpace P.pts
  | Sum.inl k => inferInstanceAs (TopologicalSpace (Fin k × Cube n))
  | Sum.inr M => inferInstanceAs (TopologicalSpace M.support)

instance Piece.instLocallyCompactSpacePts (k : ℕ) :
    LocallyCompactSpace (Piece.pts (Sum.inl k : Piece n)) :=
  inferInstanceAs (LocallyCompactSpace (Fin k × Cube n))

/-- A map `j` from the disjoint union of `k` copies of the open cube `(-1, 1)^n` to the
disjoint union of `l` copies is a *rectilinear embedding* if it is an open embedding and on
every cube it is a rectilinear embedding in one of the `l` cubes: a map of the form
`x ↦ (a₁ x₁ + b₁, …, aₙ xₙ + bₙ)` with all `aᵢ > 0`.

See more: lurie-ha p.758
See more: lurie-classification-tft-cobordism-hypothesis p.90
Convention: the source's rectilinear embeddings of a union of cubes in one cube are taken with any number of cubes as target, as the morphisms of the category of disjoint unions of cubes are; for one cube as target this is the source's notion. -/
def IsRectilinear {k l : ℕ} (j : C(Fin k × Cube n, Fin l × Cube n)) : Prop :=
  IsOpenEmbedding j ∧ ∀ c : Fin k, ∃ (c' : Fin l) (a b : Fin n → ℝ), (∀ i, 0 < a i) ∧
    ∀ y : Cube n, (j (c, y)).1 = c' ∧ ∀ i, (j (c, y)).2.1 i = a i * y.1 i + b i

/-- A pair `(j, γ)` is a *framed embedding* of `k` cubes in the framed manifold `M`: `j` is an
open embedding of the disjoint union of the cubes in `M`, smooth on each cube, and `γ` is a
homotopy from the standard framing of the cubes to the framing pulled back along `j`.  A framing
of the cubes is a map to the invertible matrices, the standard one being constant at the
identity, so `γ` is a family of paths of invertible matrices that start at the identity; the
pulled back framing sends a vector `v` at `x` to the coordinates, in the framing of `M`, of its
image under the differential of `j`, so at the end of the path this vector of coordinates has to
be `γ (x, 1) v`.  Since `M` lies in some `ℝ^r × ℝ^n`, smoothness and the differential are those
of `j` as a map to such a space.

See more: lurie-classification-tft-cobordism-hypothesis p.90
Convention: disks are replaced by open cubes; embeddings are smooth, the manifolds being smooth; a homotopy of framings is a continuous path of maps from the cubes to the invertible matrices. -/
def IsFramedEmbedding {k : ℕ} (M : FramedManifold n) (j : C(Fin k × Cube n, M.support))
    (γ : C((Fin k × Cube n) × I, GLn n)) : Prop :=
  IsOpenEmbedding j ∧ (∀ p, γ (p, 0) = 1) ∧ ∀ c : Fin k,
    ∃ (r : ℕ) (f : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)), ContDiffOn ℝ ∞ f (Cube n) ∧
      ∀ y : Cube n, (j (c, y) : Inf n) = toInf r n (f y) ∧
        ∀ v : Fin n → ℝ, ((j (c, y) : Inf n), toInf r n (fderiv ℝ f y v),
          (γ ((c, y), 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v) ∈ M.graph

end FactorizationHomology
