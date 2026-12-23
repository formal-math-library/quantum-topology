import Mathlib.Geometry.Manifold.Instances.Real

open Set
open scoped ContDiff

noncomputable section

namespace EuclideanQuadrant

variable {m : ℕ}

/-- A map `f` defined on a subset `S` of `ℝ^m_+` is *smooth* if it extends to a `C^∞` map on some
open neighbourhood of `S` in `ℝ^m`: there are an open `W ⊆ ℝ^m` containing `S` and a map
`g : ℝ^m → ℝ^m`, `C^∞` on `W`, with `g y = f y` for all `y ∈ S`. Values of `f` off `S` are
irrelevant.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.1.1, unnumbered.
Catalogue: qt-def-compatible-charts-manifold-with-corners. -/
def SmoothOnSubset (S : Set (EuclideanQuadrant m))
    (f : EuclideanQuadrant m → EuclideanQuadrant m) : Prop :=
  ∃ (W : Set (EuclideanSpace ℝ (Fin m))) (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
    IsOpen W ∧ Subtype.val '' S ⊆ W ∧ ContDiffOn ℝ ∞ g W ∧ ∀ y ∈ S, g y.1 = (f y).1

end EuclideanQuadrant

namespace OpenPartialHomeomorph

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- The *index* of a chart `φ : U → ℝ^m_+` of a manifold with corners at a point `x`: the number
of the `m` coordinates of `φ(x)` that are zero. A chart at `x` of index `p` is a chart `φ` with
`x ∈ φ.source` and `φ.cornerIndex x = p`. Off the source the value is junk.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.1.1, unnumbered.
Catalogue: qt-def-chart-manifold-with-corners. -/
def cornerIndex (φ : OpenPartialHomeomorph X (EuclideanQuadrant m)) (x : X) : ℕ :=
  (Finset.univ.filter fun i : Fin m => (φ x).1 i = 0).card

/-- Two charts `φ, φ'` of a manifold with corners are *compatible* if the transition map
`φ' ∘ φ⁻¹ : φ(U ∩ U') → ℝ^m_+` is a diffeomorphism onto its image `φ'(U ∩ U')`: it and its
inverse `φ ∘ φ'⁻¹` are smooth in the sense of `EuclideanQuadrant.SmoothOnSubset`. Charts with
disjoint sources are compatible.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.1.1, unnumbered.
Catalogue: qt-def-compatible-charts-manifold-with-corners. -/
def CornerCompatible (φ φ' : OpenPartialHomeomorph X (EuclideanQuadrant m)) : Prop :=
  EuclideanQuadrant.SmoothOnSubset (φ.symm.trans φ').source (φ.symm.trans φ') ∧
    EuclideanQuadrant.SmoothOnSubset (φ'.symm.trans φ).source (φ'.symm.trans φ)

end OpenPartialHomeomorph

/-- An *atlas* of `m`-dimensional corner charts on a space `X`: a family of pairwise compatible
charts `U → ℝ^m_+` (`OpenPartialHomeomorph.CornerCompatible`) containing a chart at every point
of `X`. A chart is a homeomorphism from an open subset of `X` onto an open subset of `ℝ^m_+`.
Atlases are ordered by inclusion of their families of charts.
See more: schommer-pries-thesis-2d-extended-tqft p.204
See more: hopkins-singer-quadratic-functions p.90
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.1.1, unnumbered.
Catalogue: qt-def-atlas-manifold-with-corners. -/
@[ext]
structure CornerAtlas (X : Type*) [TopologicalSpace X] (m : ℕ) where
  /-- The charts of the atlas. -/
  charts : Set (OpenPartialHomeomorph X (EuclideanQuadrant m))
  /-- Any two charts of the atlas are compatible. -/
  compatible : ∀ φ ∈ charts, ∀ φ' ∈ charts, φ.CornerCompatible φ'
  /-- Every point lies in the source of some chart of the atlas. -/
  exists_mem_source : ∀ x : X, ∃ φ ∈ charts, x ∈ φ.source

namespace CornerAtlas

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- Atlases are ordered by inclusion of their families of charts.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.1.1, unnumbered.
Catalogue: qt-def-atlas-manifold-with-corners. -/
instance : PartialOrder (CornerAtlas X m) :=
  PartialOrder.lift CornerAtlas.charts fun _ _ h => CornerAtlas.ext h

/-- A chart of the atlas at `x`, chosen.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.1.1, unnumbered.
Catalogue: qt-def-atlas-manifold-with-corners. -/
def chartAt (A : CornerAtlas X m) (x : X) : OpenPartialHomeomorph X (EuclideanQuadrant m) :=
  (A.exists_mem_source x).choose

/-- The *index* of a point `x` with respect to an atlas: the index at `x` of the chart
`A.chartAt x`, a chart of the atlas whose domain contains `x`. Compatible charts have equal
indices at a common point of their domains, so each chart of the atlas at `x` gives this number.
See more: schommer-pries-thesis-2d-extended-tqft p.204
See more: hopkins-singer-quadratic-functions p.90
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.1.1, unnumbered.
Catalogue: qt-def-atlas-manifold-with-corners. -/
def index (A : CornerAtlas X m) (x : X) : ℕ :=
  (A.chartAt x).cornerIndex x

@[simp]
theorem le_iff_charts_subset (A B : CornerAtlas X m) : A ≤ B ↔ A.charts ⊆ B.charts :=
  Iff.rfl

end CornerAtlas
