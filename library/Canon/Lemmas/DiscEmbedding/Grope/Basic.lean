import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The data of gropes and towers: tubes, plumbed discs, tubed discs

All local models live in `ℂ × ℂ`, the first coordinate along a surface and the second across it.

* `IsTube I Λ R`: a map `R : ℂ × ℂ → M` into the interior which is periodic in the first
  coordinate under `Λ` and otherwise an embedding: a box for `Λ = 0`, a framed circle for
  `Λ = ℤ`, a framed torus for `Λ = ℤ[i]`.
* `PlumbedDiscs I M ι`: finitely many thickened discs whose only coincidences are swaps of
  coordinates, or swaps followed by conjugations, at finitely many pairs of points.
* `PlumbedDiscs.HasCollar`: the disc leaves a framed circle along a ray normal to it.
* `TubedDiscs I M ι`: plumbed discs with, for each pair, a framed torus which near its point `0`
  is a parallel of the first sheet pushed along the second; tubing each pair to its torus gives
  embedded stages.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- The lattice of Gaussian integers, the periods of a framed torus. -/
def gaussLattice : AddSubgroup ℂ := AddSubgroup.closure {1, Complex.I}

/-- The periods of a framed circle. -/
def circlePeriods : AddSubgroup ℂ := AddSubgroup.zmultiples 1

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM]

/-- A tube with periods `Λ`: a smooth map of `ℂ × ℂ` with bijective differential into the interior,
two points having one image exactly when they differ by a period in the first coordinate. -/
structure IsTube (J : ModelWithCorners ℝ EM HM) {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] (Λ : AddSubgroup ℂ) (R : ℂ × ℂ → M) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ × ℂ) J ∞ R
  /-- Its differential is bijective. -/
  bijective_mfderiv : ∀ p, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J R p)
  /-- It lands in the interior. -/
  mem_interior : ∀ p, R p ∈ J.interior M
  /-- It is injective modulo the periods. -/
  eq_iff : ∀ p q, R p = R q ↔ p.2 = q.2 ∧ q.1 - p.1 ∈ Λ

/-- The change of coordinates at a double point: the identity, or conjugation for the other sign. -/
def sheetFlip (b : Bool) (z : ℂ) : ℂ := if b then z else (starRingEnd ℂ) z

theorem sheetFlip_sheetFlip (b : Bool) (z : ℂ) : sheetFlip b (sheetFlip b z) = z := by
  cases b <;> simp [sheetFlip]

/-- A finite family of thickened discs, plumbed with themselves and with one another. The disc
`i` is `toFun i (x, 0)` for `‖x‖ ≤ 1`; the map is regular a little beyond it, on
`ball 0 2 × ball 0 radius`. -/
structure PlumbedDiscs (J : ModelWithCorners ℝ EM HM) (M : Type*) [TopologicalSpace M]
    [ChartedSpace HM M] (ι : Type*) where
  /-- The thickened discs. -/
  toFun : ι → ℂ × ℂ → M
  /-- The radius of the fibres and of the boxes at the double points. -/
  radius : ℝ
  /-- The pairs of preimages of the double points, the sheet to be tubed first. -/
  pairs : Finset ((ι × ℂ) × (ι × ℂ))
  /-- The sign of each pair. -/
  sign : (ι × ℂ) × (ι × ℂ) → Bool
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The maps are smooth. -/
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ (toFun i) (ball 0 2 ×ˢ ball 0 radius)
  /-- The differentials are bijective. -/
  bijective_mfderiv : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) radius,
    Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (toFun i) p)
  /-- The thickened discs lie in the interior. -/
  mem_interior : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) radius, toFun i p ∈ J.interior M
  /-- The boxes at the double points lie inside the discs. -/
  norm_pairs : ∀ pq ∈ pairs, ‖pq.1.2‖ + radius < 1 ∧ ‖pq.2.2‖ + radius < 1
  /-- The boxes of all preimages of double points are disjoint. -/
  separated : ∀ pq ∈ pairs, ∀ pq' ∈ pairs,
    (pq.1.1 = pq'.1.1 → pq ≠ pq' → 2 * radius < ‖pq.1.2 - pq'.1.2‖) ∧
      (pq.2.1 = pq'.2.1 → pq ≠ pq' → 2 * radius < ‖pq.2.2 - pq'.2.2‖) ∧
      (pq.1.1 = pq'.2.1 → 2 * radius < ‖pq.1.2 - pq'.2.2‖)
  /-- At a pair the two sheets are plumbed. -/
  plumbed : ∀ pq ∈ pairs, ∀ a b : ℂ, ‖a‖ < radius → ‖b‖ < radius →
    toFun pq.1.1 (pq.1.2 + a, b) = toFun pq.2.1 (pq.2.2 + sheetFlip (sign pq) b,
      sheetFlip (sign pq) a)
  /-- There are no coincidences other than the plumbings. -/
  eq_imp : ∀ i j, ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1, ∀ v w : ℂ,
    ‖v‖ < radius → ‖w‖ < radius → toFun i (x, v) = toFun j (y, w) →
      (i = j ∧ x = y ∧ v = w) ∨ ∃ pq ∈ pairs,
        ((pq.1.1 = i ∧ pq.2.1 = j ∧ ‖x - pq.1.2‖ < radius ∧ ‖y - pq.2.2‖ < radius) ∨
          (pq.2.1 = i ∧ pq.1.1 = j ∧ ‖x - pq.2.2‖ < radius ∧ ‖y - pq.1.2‖ < radius))

namespace PlumbedDiscs

variable {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {ι : Type*}

/-- The disc `i` of a family. -/
def disc (D : PlumbedDiscs J M ι) (i : ι) : Set M :=
  (fun x => D.toFun i (x, 0)) '' closedBall 0 1

/-- The boundary circle of the disc `i`. -/
def rim (D : PlumbedDiscs J M ι) (i : ι) : Set M :=
  (fun x => D.toFun i (x, 0)) '' sphere 0 1

/-- All discs of a family. -/
def support (D : PlumbedDiscs J M ι) : Set M := ⋃ i, D.disc i

/-- The open discs miss `X` and the circles lie in it: the discs are attached to `X`. -/
def AttachedTo (D : PlumbedDiscs J M ι) (X : Set M) : Prop :=
  ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1, D.toFun i (x, 0) ∈ X ↔ ‖x‖ = 1

/-- The disc `i` leaves the framed circle `C` along its positive normal ray: in the coordinates
of `C` the collar is `{Im z = 0, Im w = 0, Re w ≥ 0}` and the fibre is `(Im z, Im w)`. -/
def HasCollar (D : PlumbedDiscs J M ι) (i : ι) (C : ℂ × ℂ → M) : Prop :=
  ∃ δ > 0, ∀ (s ρ : ℝ) (v : ℂ), |ρ| < δ → ‖v‖ < δ →
    D.toFun i ((1 - ρ : ℝ) * exp ((2 * Real.pi * s : ℝ) * Complex.I), v) =
      C (⟨s, v.re⟩, ⟨ρ, v.im⟩)

end PlumbedDiscs

/-- Plumbed discs with a framed torus at each pair: near its point `0` the torus is the parallel
of the first sheet at height `height` along the second sheet. The tori meet the discs only at
these points of the second sheets and are disjoint from one another. -/
structure TubedDiscs (J : ModelWithCorners ℝ EM HM) (M : Type*) [TopologicalSpace M]
    [ChartedSpace HM M] (ι : Type*) extends PlumbedDiscs J M ι where
  /-- The tori. -/
  torus : (ι × ℂ) × (ι × ℂ) → ℂ × ℂ → M
  /-- The height of the tori over the first sheets. -/
  height : ℝ
  /-- The radius of the tubes. -/
  tubeRadius : ℝ
  /-- The height is positive and within the boxes. -/
  height_pos : 0 < height ∧ height < radius
  /-- The tubes are thin. -/
  tubeRadius_pos : 0 < tubeRadius ∧ tubeRadius < radius - height ∧ tubeRadius < 1 / 4
  /-- They are tori. -/
  isTube_torus : ∀ pq ∈ pairs, IsTube J gaussLattice (torus pq)
  /-- Near `0` a torus is a parallel of the first sheet. -/
  torus_eq : ∀ pq ∈ pairs, ∀ a b : ℂ, ‖a‖ ≤ tubeRadius → ‖b‖ ≤ tubeRadius →
    torus pq (a, b) = toFun pq.1.1 (pq.1.2 + a, height + b)
  /-- A torus meets the discs at its point `0` alone. -/
  torus_mem : ∀ pq ∈ pairs, ∀ z, torus pq (z, 0) ∈ toPlumbedDiscs.support → z ∈ gaussLattice
  /-- A torus enters the tube of a pair only as its own torus, next to its point `0`. -/
  torus_mem_tube : ∀ pq ∈ pairs, ∀ pq' ∈ pairs, ∀ z a : ℂ, ∀ t ∈ Icc 0 height, ‖a‖ ≤ tubeRadius →
    torus pq (z, 0) = toFun pq'.1.1 (pq'.1.2 + a, (t : ℂ)) →
      pq = pq' ∧ t = height ∧ ∃ l ∈ gaussLattice, z - l = a
  /-- The tori are disjoint. -/
  torus_disjoint : ∀ pq ∈ pairs, ∀ pq' ∈ pairs, pq ≠ pq' → ∀ z z',
    torus pq (z, 0) ≠ torus pq' (z', 0)

namespace TubedDiscs

variable {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {ι : Type*}

/-- The part of the disc `i` kept by the tubing: small open discs about the first points of the
pairs are removed. -/
def kept (T : TubedDiscs J M ι) (i : ι) : Set ℂ :=
  {x | ‖x‖ ≤ 1 ∧ ∀ pq ∈ T.pairs, pq.1.1 = i → T.tubeRadius ≤ ‖x - pq.1.2‖}

/-- The tube at a pair. -/
def tube (T : TubedDiscs J M ι) (pq : (ι × ℂ) × (ι × ℂ)) : Set M :=
  (fun p : ℂ × ℝ => T.toFun pq.1.1 (pq.1.2 + p.1, (p.2 : ℂ))) ''
    (sphere 0 T.tubeRadius ×ˢ Icc 0 T.height)

/-- The punctured torus at a pair. -/
def punctured (T : TubedDiscs J M ι) (pq : (ι × ℂ) × (ι × ℂ)) : Set M :=
  (fun z => T.torus pq (z, 0)) '' {z | ∀ l ∈ gaussLattice, T.tubeRadius ≤ ‖z - l‖}

/-- The stage of index `i`: the kept part of its disc, with a tube and a punctured torus at each
pair whose first sheet it is. -/
def stage (T : TubedDiscs J M ι) (i : ι) : Set M :=
  (fun x => T.toFun i (x, 0)) '' T.kept i ∪
    ⋃ pq ∈ T.pairs, ⋃ (_ : pq.1.1 = i), T.tube pq ∪ T.punctured pq

end TubedDiscs

end DiscEmbedding
