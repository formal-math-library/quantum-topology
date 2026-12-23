import Canon.DefectTQFT.FRS.Cut
import Canon.DefectTQFT.FRS.Double

/-!
# The world sheets of the two-point correlators and the balls that give their bases

The two-point correlator on the sphere has a bulk insertion at each pole, the one on the disc a
boundary insertion at the top and at the bottom.  Their doubles are two spheres and one sphere
with two marked points each, and the balls with a straight band between the poles, with one
coupon on it, give their standard vectors.

## Main definitions

* `DefectTQFT.FRS.TwoPointSphere A i j i' j' φ φ'`: spheres with two bulk insertions.
* `DefectTQFT.FRS.TwoPointDisc A M N U U' ψ ψ'`: discs with two boundary insertions.
* `DefectTQFT.FRS.IsArcBalls coord colour coupon B`: balls with straight coloured arcs filling spheres.
* `DefectTQFT.FRS.IsSphereDoubleCoord`, `DefectTQFT.FRS.IsDiscDoubleCoord`: the doubles of the
  two-point sheets as round spheres.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set DGGPR
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  (A : C) [MonObj A]

/-- A world sheet of the two-point correlator on the sphere: the round sphere, oriented by the
outward normal, with the bulk field `φ` at the north pole, germ `-∂x`, and `φ'` at the south
pole, germ `∂x`.

See more: ffrs-tft-construction-rcft p.18
Convention: any sheet with such coordinates; the outward normal orients it, as 2-orientations here are the source's reversed; germs up to positive multiples; a generalisation to any labels, the source's being simple with `i' = ī`, `j' = j̄`: duality enters with `e`, `e'` of `IsBulkPairing`. -/
structure TwoPointSphere (i j i' j' : C) (φ : bulkFields k A i j) (φ' : bulkFields k A i' j') where
  /-- The world sheet. -/
  sheet : WorldSheet k A
  /-- Its coordinates in space. -/
  coord : sheet.carrier → ℝ × ℝ × ℝ
  /-- The coordinates are smooth. -/
  coord_smooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ coord
  /-- They are injective. -/
  coord_injective : Function.Injective coord
  /-- They fill the sphere. -/
  coord_range : range coord = roundSphere
  /-- They preserve orientation. -/
  coord_positive : ∀ x u v, IsPositivePair sheet.orientation x u v →
    0 < det3 (coord x) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) coord x u)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) coord x v)
  /-- There are two bulk insertions. -/
  bulkEquiv : Bool ≃ sheet.Bulk
  /-- There is no boundary insertion. -/
  isEmpty_bdry : IsEmpty sheet.Bdry
  /-- They are at the poles, with these germs. -/
  bulk_pole : ∀ b, coord (sheet.bulkPt (bulkEquiv b)) = pole b ∧ ∃ c > (0 : ℝ),
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) coord (sheet.bulkPt (bulkEquiv b))
      (sheet.bulkVec (bulkEquiv b)) = (-(c * side b), (0 : ℝ), (0 : ℝ))
  /-- The north pole carries `φ`. -/
  upper_field : sheet.bulkLeft (bulkEquiv true) = i ∧ sheet.bulkRight (bulkEquiv true) = j ∧
    Arrow.mk (sheet.bulkField (bulkEquiv true)) = Arrow.mk φ.1
  /-- The south pole carries `φ'`. -/
  lower_field : sheet.bulkLeft (bulkEquiv false) = i' ∧ sheet.bulkRight (bulkEquiv false) = j' ∧
    Arrow.mk (sheet.bulkField (bulkEquiv false)) = Arrow.mk φ'.1

/-- A world sheet of the two-point correlator on the disc: the unit disc, oriented clockwise, with
the boundary field `ψ : M ⊗ U ⟶ N` at `(0, 1)` and `ψ' : N ⊗ U' ⟶ M` at `(0, -1)`, both germs
along the boundary orientation; so the half `x < 0` of the boundary is labelled `M`.

See more: ffrs-tft-construction-rcft p.14
Convention: any sheet with such coordinates; the disc is clockwise, as 2-orientations here are the source's reversed; a generalisation to any labels, the source's being simple with `U' = k̄` for `U = k`: duality enters with `e` of `IsBoundaryPairing`. -/
structure TwoPointDisc (M N : Mod C A) (U U' : C) (ψ : boundaryFields k M N U)
    (ψ' : boundaryFields k N M U') where
  /-- The world sheet. -/
  sheet : WorldSheet k A
  /-- Its coordinates in the plane. -/
  coord : sheet.carrier → ℝ × ℝ
  /-- The coordinates are smooth. -/
  coord_smooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ coord
  /-- They are injective. -/
  coord_injective : Function.Injective coord
  /-- They fill the disc. -/
  coord_range : range coord = unitDisc
  /-- They send the orientation to the clockwise one. -/
  coord_positive : ∀ x u v, IsPositivePair sheet.orientation x u v →
    let du : ℝ × ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) coord x u
    let dv : ℝ × ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) coord x v
    du.1 * dv.2 - du.2 * dv.1 < 0
  /-- There is no bulk insertion. -/
  isEmpty_bulk : IsEmpty sheet.Bulk
  /-- There are two boundary insertions. -/
  bdryEquiv : Bool ≃ sheet.Bdry
  /-- They are at `(0, ±1)`, their germs positive on the boundary. -/
  bdry_pole : ∀ b, coord (sheet.bdryPt (bdryEquiv b)) = (0, side b) ∧
    IsBoundaryPositive sheet.orientation (sheet.bdryPt (bdryEquiv b))
      (sheet.bdryVec (bdryEquiv b))
  /-- The upper point carries `ψ`. -/
  upper_field : sheet.bdryColour (bdryEquiv true) = U ∧ sheet.bdrySource (bdryEquiv true) = M ∧
    sheet.bdryTarget (bdryEquiv true) = N ∧
    Arrow.mk (sheet.bdryField (bdryEquiv true)) = Arrow.mk ψ.1
  /-- The lower point carries `ψ'`. -/
  lower_field : sheet.bdryColour (bdryEquiv false) = U' ∧
    sheet.bdrySource (bdryEquiv false) = N ∧ sheet.bdryTarget (bdryEquiv false) = M ∧
    Arrow.mk (sheet.bdryField (bdryEquiv false)) = Arrow.mk ψ'.1

variable {A}

/-- The closed unit ball of space. -/
def roundBall : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- `B` fills the surface `S`, whose components, indexed by `ι`, are the round spheres by `coord`,
with as many round balls, in weight `0`: in ball `i` the band over the `z`-axis from the north
pole, coloured
`colour i true`, and the band from the south pole, coloured `colour i false`, both directed
inwards and framed by `∂y`, end at a coupon in the plane `y = 0` coloured `coupon i`.

See more: ffrs-tft-construction-rcft p.14
See more: frs-tft-construction-rcft p.23
Convention: `B⁺` with ends having outward normals: orientations are the source's reversed, its `(U,+)`, core into the ball (frs p.23), is DGGPR's `positive = false`; the coupon is `λ` read as `U ⟶ U'ᘁ`; a generalisation to any number of balls and any colours, the source's being `U_k`, `U_k̄`. -/
def IsArcBalls [RightRigidCategory C] {S : DecoratedSurface C} {ι : Type}
    (coord : S.surface.carrier → ι × (ℝ × ℝ × ℝ)) (colour : ι → Bool → C)
    (coupon : ∀ i, colour i true ⟶ (colour i false)ᘁ)
    (B : DecoratedCobordism DecoratedSurface.empty S) : Prop :=
  B.weight = 0 ∧ ∃ Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ),
    (∀ i, IsOpen {x | (Ψ x).1 = i}) ∧ Function.Injective Ψ ∧ range Ψ = univ ×ˢ roundBall ∧
    ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun x => (Ψ x).2) ∧
    B.toBordismB.orientation.Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (fun x => (Ψ x).2) ∧
    (∀ s, Ψ (B.toBordismB.outEnd s) = coord s) ∧
    B.graph.figure.1 =
      {z | ∃ (i : ι) (b : Bool), ∃ r ∈ Ico (1 / 4 : ℝ) 1, ∃ a > (0 : ℝ), ∃ d > (0 : ℝ),
        ∃ c : ℝ, Ψ z.1 = (i, (0, 0, side b * r)) ∧ z.2.2.2 = colour i b ∧
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) z.1 z.2.1 =
            ((0 : ℝ), (0 : ℝ), -(a * side b)) ∧
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) z.1 z.2.2.1 = ((0 : ℝ), d, c)} ∧
    ∃ δ ∈ Ioo (0 : ℝ) 1, B.graph.figure.2 =
      {w | ∃ i, w.2 = Arrow.mk (coupon i) ∧ IsSameCoupon
        (fun q : unitSquare =>
          (i, (δ * ((q : ℝ × ℝ).1 - 1 / 2), (0 : ℝ), (1 / 4) * (1 - 2 * (q : ℝ × ℝ).2))))
        (Ψ ∘ w.1)}

/-- `coord` presents the double of the two-point sphere as two round spheres: the upper sheet by
the coordinates of the sheet and the lower by their reflection in the plane `y = 0`; the upper
sheet, which carries the colours `U` of the bulk fields, is sphere `0`. -/
def IsSphereDoubleCoord {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
    (T : TwoPointSphere A i j i' j' φ φ') (D : Double T.sheet)
    (coord : D.surface.surface.carrier → Fin 2 × (ℝ × ℝ × ℝ)) : Prop :=
  ∀ s, let c := T.coord (D.incl s).1
    coord s = if 0 < (D.incl s).2 then (0, c) else (1, (c.1, -c.2.1, c.2.2))

/-- `coord` presents the double of the two-point disc as one round sphere: the point over `(x, y)`
of the disc goes to `(x, ±√(1 - x² - y²), y)`, with `+` on the upper sheet; so the disc is the
plane `y = 0` of space and the upper sheet the half `y > 0`. -/
def IsDiscDoubleCoord {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
    {ψ' : boundaryFields k N M U'} (T : TwoPointDisc A M N U U' ψ ψ') (D : Double T.sheet)
    (coord : D.surface.surface.carrier → Fin 1 × (ℝ × ℝ × ℝ)) : Prop :=
  ∀ s, let c := T.coord (D.incl s).1
    coord s = (0, (c.1, (if 0 ≤ (D.incl s).2 then (1 : ℝ) else -1) *
      Real.sqrt (1 - c.1 ^ 2 - c.2 ^ 2), c.2))

end DefectTQFT.FRS

end
