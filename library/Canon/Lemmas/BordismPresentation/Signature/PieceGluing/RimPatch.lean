/-
The data of a gluing along a piece whose rim may have corners.
-/
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.Completion

/-!
# Rim patches

Two manifolds `A`, `B` with collars of their boundaries `PA`, `PB` are to be glued along a piece
`F` of these boundaries, with a prescribed boundary `P` made of the two free parts by maps
`β : PA → P`, `γ : PB → P`.  Near the rim of the piece the gluing is described by one patch: a
manifold `Z` lying over the rim, a map `χ : ℝ × Z → P`, and for each side a map
`Ξ : [0, ∞) × (ℝ × Z) → [0, ∞) × PA` of collar coordinates, which may bend the collar where the
rim has corners.

## Main definitions

* `BordismPresentation.Signature.IsFreeSides`: the maps of the free parts.
* `BordismPresentation.Signature.IsRimSide`: the patch seen from one side.
* `BordismPresentation.Signature.IsRimOverlap`: two points of the patch over the same point of
  the rim.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

open _root_.Manifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H' PA] [IsManifold J ∞ PA]
  {PB : Type} [TopologicalSpace PB] [ChartedSpace H' PB] [IsManifold J ∞ PB]
  {P : Type} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type} [TopologicalSpace HY] {K : ModelWithCorners ℝ EY HY}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace HY Z]

/-- The points of the boundary of a side which are not interior points of the piece. -/
def offInner (J : ModelWithCorners ℝ E' H') (ι : F → PA) : Set PA :=
  (ι '' (J.boundary F)ᶜ)ᶜ

/-- The maps `β`, `γ` make the closed manifold `P` of the parts of `PA` and `PB` off the inside
of the piece: off the piece they are orientation-preserving local diffeomorphisms, they agree on
the boundary of the piece, and they are injective, meet only there, and cover. -/
structure IsFreeSides (oPA : Manifold.Orientation J PA) (oPB : Manifold.Orientation J PB)
    (oP : Manifold.Orientation J P) (ιA : F → PA) (ιB : F → PB) (β : PA → P) (γ : PB → P) :
    Prop where
  free_left : ∀ d, d ∉ range ιA → IsLocalDiffeomorphAt J J ∞ β d ∧ oPA.PreservesAt oP β d
  free_right : ∀ e, e ∉ range ιB → IsLocalDiffeomorphAt J J ∞ γ e ∧ oPB.PreservesAt oP γ e
  rim : ∀ y ∈ J.boundary F, β (ιA y) = γ (ιB y)
  injOn_left : InjOn β (offInner J ιA)
  injOn_right : InjOn γ (offInner J ιB)
  meet : ∀ d ∈ offInner J ιA, ∀ e ∈ offInner J ιB, β d = γ e →
    ∃ y ∈ J.boundary F, ιA y = d ∧ ιB y = e
  cover : ∀ v, (∃ d ∈ offInner J ιA, β d = v) ∨ ∃ e ∈ offInner J ιB, γ e = v

variable (K) in
/-- The patch `χ` of the rim, seen from one side through `Ξ`: for a point `(t, (w, z))` of the
open set `D` around the rim, `Ξ` gives collar coordinates on the side, the piece being `0 ≤ w` at
height `0`, where its points are `q (w, z)`; for `w < 0` at height `0` the patch is the free part,
and there, as for `0 < w`, the map is a product near height `0`. -/
structure IsRimSide (D : Set (EuclideanHalfSpace 1 × (ℝ × Z))) (ι : F → PA) (β : PA → P)
    (χ : ℝ × Z → P) (Ξ : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PA)
    (q : ℝ × Z → F) : Prop where
  isOpen : IsOpen D
  mem_zero : ∀ z, (halfLineMk 0, ((0 : ℝ), z)) ∈ D
  continuousOn : ContinuousOn Ξ D
  injOn : ∀ z, ∃ O ∈ 𝓝 (halfLineMk 0, ((0 : ℝ), z)), InjOn Ξ O
  isOpen_image : ∀ O ⊆ D, IsOpen O → IsOpen (Ξ '' O)
  isLocalDiffeomorphAt : ∀ p ∈ D, (0 < halfLineCoord p.1 ∨ p.2.1 < 0) →
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ).prod K)) ((𝓡∂ 1).prod J) ∞ Ξ p
  height_eq_zero_iff : ∀ p ∈ D, halfLineCoord (Ξ p).1 = 0 ↔ halfLineCoord p.1 = 0
  mem_range_iff : ∀ p ∈ D, halfLineCoord p.1 = 0 → ((Ξ p).2 ∈ range ι ↔ 0 ≤ p.2.1)
  piece : ∀ p ∈ D, halfLineCoord p.1 = 0 → 0 ≤ p.2.1 → (Ξ p).2 = ι (q p.2)
  free : ∀ p ∈ D, halfLineCoord p.1 = 0 → p.2.1 < 0 →
    β (Ξ p).2 = χ p.2 ∧ ∀ᶠ p' in 𝓝 p, Ξ p' = (p'.1, (Ξ (halfLineMk 0, p'.2)).2)
  inner : ∀ p ∈ D, halfLineCoord p.1 = 0 → 0 < p.2.1 →
    q p.2 ∉ J.boundary F ∧ IsLocalDiffeomorphAt (𝓘(ℝ).prod K) J ∞ q p.2 ∧
      ∀ᶠ p' in 𝓝 p, Ξ p' = (p'.1, ι (q p'.2))
  rim : ∀ z, q (0, z) ∈ J.boundary F ∧ β (ι (q (0, z))) = χ (0, z)

/-- The points `z`, `z'` of a patch lie over the same point of the rim compatibly: a map `σ`
taking `z` to `z'` commutes, near them, with `χ` and with the two side maps. -/
def IsRimOverlap (χ : ℝ × Z → P)
    (ΞA : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PA)
    (ΞB : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PB) (z z' : Z) : Prop :=
  ∃ σ : Z → Z, ContinuousAt σ z ∧ σ z = z' ∧
    ∀ᶠ p in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), z)),
      χ (p.2.1, σ p.2.2) = χ p.2 ∧ ΞA (p.1, (p.2.1, σ p.2.2)) = ΞA p ∧
        ΞB (p.1, (p.2.1, σ p.2.2)) = ΞB p

end BordismPresentation.Signature

end
