/-
Bordered three-manifolds: the surface of a pointed matched circle, parametrised boundaries and
gluings.
-/
import Canon.BorderedFloer.PointedMatchedCircle
import Canon.Manifold.Orientation
import Canon.Manifold.OrientedHomeomorphic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Bordered three-manifolds

The surface `F(Z)` of a pointed matched circle of genus `k` is the disc with its boundary divided
into `4k` sides, one around each point, each glued to the side of the partner point with the
direction reversed.  The marked disc has radius `1/2`; on its boundary the basepoint is at `1/2`
and the point `p` at the angle of the middle of the side `p`.  A bordered three-manifold is a
compact oriented three-manifold whose boundary is parametrised by `F(Z)`.

## Main definitions

* `BorderedFloer.PointedMatchedCircle.Surface`: the surface `F(Z)`.
* `BorderedFloer.PointedMatchedCircle.Surface.conj`: the identification of `F(-Z)` with `-F(Z)`.
* `BorderedFloer.IsBorderedManifold`: bordered three-manifolds.
* `BorderedFloer.IsBorderedEquivalent`: their equivalence.
* `BorderedFloer.IsBorderedGluing`: the closed manifold glued from two of them.
-/

open scoped Manifold ContDiff Real
open Set Complex

namespace BorderedFloer

namespace PointedMatchedCircle

/-- The point at the proportion `u` of the side `p` of the polygon with `n` sides. -/
noncomputable def sidePoint {n : ℕ} (p : Fin n) (u : ℝ) : ℂ :=
  exp (((2 * π * ((p : ℝ) + u) / n : ℝ) : ℂ) * I)

variable {k : ℕ}

/-- Two points of the disc are glued in the surface of a pointed matched circle: they lie at
reversed proportions of the sides of two partners, or both are vertices of the polygon. -/
def IsGlued (Z : PointedMatchedCircle k) (x y : Metric.closedBall (0 : ℂ) 1) : Prop :=
  (∃ p : Fin (4 * k), ∃ u ∈ Icc (0 : ℝ) 1,
      (x : ℂ) = sidePoint p u ∧ (y : ℂ) = sidePoint (Z.partner p) (1 - u)) ∨
    (‖(x : ℂ)‖ = 1 ∧ (x : ℂ) ^ (4 * k) = 1 ∧ ‖(y : ℂ)‖ = 1 ∧ (y : ℂ) ^ (4 * k) = 1)

/-- The *surface* `F(Z)` of a pointed matched circle: the closed disc, counterclockwise oriented,
with the sides around the points glued in pairs by the matching, reversing their directions, and
with one vertex.

See more: lot-bordered-heegaard-floer p.30
Convention: the polygon model; the marked disc is the closed disc of radius `1/2`, its basepoint is `1/2` and the point `p` sits at the angle of the middle of side `p`; for `k = 0` the whole boundary is one vertex and the surface a sphere. -/
def Surface (Z : PointedMatchedCircle k) : Type :=
  Quot Z.IsGlued

instance (Z : PointedMatchedCircle k) : TopologicalSpace Z.Surface :=
  inferInstanceAs (TopologicalSpace (Quot Z.IsGlued))

namespace Surface

variable {Z : PointedMatchedCircle k}

/-- The image in the surface of a point of the disc. -/
def mk (x : Metric.closedBall (0 : ℂ) 1) : Z.Surface :=
  Quot.mk _ x

theorem mem_closedBall_of_le {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r ≤ 1) :
    z ∈ Metric.closedBall (0 : ℂ) 1 := by
  simpa [mem_closedBall_zero_iff] using hz.trans hr

/-- The point of the surface at the radius `r ≤ 1` and the turn `t` of the disc; the centre when
`r` is not in `[0, 1]`. -/
noncomputable def polar (Z : PointedMatchedCircle k) (r t : ℝ) : Z.Surface :=
  if h : r ∈ Icc (0 : ℝ) 1 then
    mk ⟨(r : ℂ) * exp (((2 * π * t : ℝ) : ℂ) * I),
      mem_closedBall_of_le (r := r)
        (by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg h.1]) h.2⟩
  else mk ⟨0, by simp⟩

/-- The point of the boundary circle of the marked disc at the turn `t`; the basepoint is at the
turn `0`. -/
noncomputable def markedCircle (Z : PointedMatchedCircle k) (t : ℝ) : Z.Surface :=
  polar Z (1 / 2) t

/-- The marked disc, of radius one half around the centre. -/
def markedDisc (Z : PointedMatchedCircle k) : Set Z.Surface :=
  {x | ∃ r t, r ∈ Icc (0 : ℝ) (1 / 2) ∧ x = polar Z r t}

/-- The closure of the complement of the marked disc. -/
def markedComplement (Z : PointedMatchedCircle k) : Set Z.Surface :=
  {x | ∃ r t, r ∈ Icc (1 / 2 : ℝ) 1 ∧ x = polar Z r t}

/-- The core of the handle of the pair `i`: the two radial segments from the points of the pair
on the marked circle to the glued middles of their sides. -/
def handleCore (Z : PointedMatchedCircle k) (i : Fin (2 * k)) : Set Z.Surface :=
  {x | ∃ q r, Z.matching q = i ∧ r ∈ Icc (1 / 2 : ℝ) 1 ∧
    x = polar Z r (((q : ℝ) + 1 / 2) / (4 * k))}

end Surface

/-- Partners in the reversed circle. -/
theorem partner_reverse (Z : PointedMatchedCircle k) (p : Fin (4 * k)) :
    Z.reverse.partner p.rev = (Z.partner p).rev := by
  have h : Z.reverse.matching (Z.partner p).rev = Z.reverse.matching p.rev := by
    simp [reverse, Z.matching_partner]
  exact ((Z.reverse.eq_or_eq_partner h).resolve_left
    fun e => Z.partner_ne p (Fin.rev_injective e)).symm

/-- Complex conjugation carries a side to the reversed side. -/
theorem conj_sidePoint (p : Fin (4 * k)) (u : ℝ) :
    (starRingEnd ℂ) (sidePoint p u) = sidePoint p.rev (1 - u) := by
  have hk : ((4 * k : ℕ) : ℂ) ≠ 0 := by
    have := p.2
    exact_mod_cast show 4 * k ≠ 0 by omega
  rw [sidePoint, sidePoint, ← exp_conj, map_mul, conj_ofReal, conj_I, exp_eq_exp_iff_exists_int]
  refine ⟨-1, ?_⟩
  have h : ((p.rev : ℕ) : ℂ) + ((p : ℕ) : ℂ) + 1 = ((4 * k : ℕ) : ℂ) := by
    exact_mod_cast show (p.rev : ℕ) + p + 1 = 4 * k by rw [Fin.val_rev]; omega
  push_cast at h hk ⊢
  have hk' : (k : ℂ) ≠ 0 := right_ne_zero_of_mul hk
  field_simp
  linear_combination -h

/-- The identification of `F(-Z)` with `-F(Z)`: complex conjugation of the disc.

See more: lot-bordered-heegaard-floer p.78 -/
noncomputable def Surface.conj (Z : PointedMatchedCircle k) : Z.Surface → Z.reverse.Surface :=
  Quot.lift (fun x => Surface.mk ⟨(starRingEnd ℂ) (x : ℂ), by
      rw [mem_closedBall_zero_iff, Complex.norm_conj]
      exact mem_closedBall_zero_iff.1 x.2⟩)
    (by
      rintro x y (⟨p, u, hu, hx, hy⟩ | ⟨hx, hx', hy, hy'⟩)
      · refine Quot.sound (Or.inl ⟨p.rev, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_, ?_⟩)
        · simp only [hx, conj_sidePoint]
        · simp only [hy, conj_sidePoint, partner_reverse, sub_sub_cancel]
      · exact Quot.sound (Or.inr ⟨by simpa using hx, by simp [← map_pow, hx'],
          by simpa using hy, by simp [← map_pow, hy']⟩))

end PointedMatchedCircle

open PointedMatchedCircle

variable {k : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanHalfSpace 3) Y']
  [IsManifold (𝓡∂ 3) ∞ Y']

/-- The map `φ` carries the orientation of the surface to the boundary orientation of `o`, outward
normal first, at the centre of the disc: read in the chart at its image, small counterclockwise
circles around the centre wind once, positively exactly when the two boundary coordinates follow
an outward vector to a positive frame. -/
def PreservesBoundaryOrientation (Z : PointedMatchedCircle k) (o : Manifold.Orientation (𝓡∂ 3) Y)
    (φ : Z.Surface → Y) : Prop :=
  let y₀ := φ (Surface.polar Z 0 0)
  ∃ (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡∂ 3) y₀)) (ε : ℤˣ),
    (∀ i : Fin 3, b (i.cast (finrank_euclideanSpace_fin).symm) =
        (EuclideanSpace.single i (if i = 0 then -1 else 1) : EuclideanSpace ℝ (Fin 3))) ∧
      (ε = 1 ↔ b.orientation = o.toFun y₀) ∧
      ∃ δ > 0, ∀ r ∈ Ioo (0 : ℝ) δ,
        (∀ t, φ (Surface.polar Z r t) ∈ (extChartAt (𝓡∂ 3) y₀).source) ∧
        ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 1 - θ 0 = ((ε : ℤ) : ℝ) * (2 * π) ∧
          ∀ t ∈ Icc (0 : ℝ) 1,
            let v := extChartAt (𝓡∂ 3) y₀ (φ (Surface.polar Z r t)) - extChartAt (𝓡∂ 3) y₀ y₀
            (⟨v 1, v 2⟩ : ℂ) ≠ 0 ∧
              (⟨v 1, v 2⟩ : ℂ) = (‖(⟨v 1, v 2⟩ : ℂ)‖ : ℂ) * exp ((θ t : ℂ) * I)

/-- A *bordered three-manifold* with boundary `F(Z)`: a compact connected oriented
three-manifold with an orientation-preserving homeomorphism from `F(Z)` onto its boundary, which
is therefore connected.

See more: lot-bordered-heegaard-floer p.38 ; lot-bordered-heegaard-floer p.7
Convention: the manifold is smooth, Hausdorff and connected, as the source presupposes (a closed component is in no diagram); the parametrisation is a homeomorphism onto the boundary, as on p.38 (isotopy classes agree with the smooth ones for surfaces); the boundary is oriented outward normal first. -/
structure IsBorderedManifold [T2Space Y] (Z : PointedMatchedCircle k)
    (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y) : Prop where
  /-- The manifold is compact. -/
  compactSpace : CompactSpace Y
  /-- The manifold is connected. -/
  connectedSpace : ConnectedSpace Y
  /-- The parametrisation is a homeomorphism onto the boundary. -/
  isEmbedding_boundary : Topology.IsEmbedding φ ∧ range φ = (𝓡∂ 3).boundary Y
  /-- It preserves orientation. -/
  orientation : PreservesBoundaryOrientation Z o φ

/-- Two bordered three-manifolds with the same boundary are equivalent: an orientation preserving
homeomorphism commutes with the parametrisations.

See more: lot-bordered-heegaard-floer p.38 -/
def IsBorderedEquivalent {Z : PointedMatchedCircle k} (o : Manifold.Orientation (𝓡∂ 3) Y)
    (φ : Z.Surface → Y) (o' : Manifold.Orientation (𝓡∂ 3) Y') (φ' : Z.Surface → Y') : Prop :=
  ∃ h : Y ≃ₜ Y', o.HomeomorphPreserves o' h ∧ ∀ x, h (φ x) = φ' x

/-- The closed oriented manifold `(M, oM)` is glued from the bordered manifolds `(Y, o, φ)` with
boundary `F(-Z)` and `(Y', o', φ')` with boundary `F(Z)`: it is compact Hausdorff without boundary,
by `j` and `j'` they cover it, smoothly and preserving orientation on the interiors, and they meet
exactly in their boundaries, identified by `φ(x̄) = φ'(x)`.

See more: lot-bordered-heegaard-floer p.8
Convention: `F(-Z)` is `F(Z)` with the orientation reversed, by complex conjugation of the disc. -/
structure IsBorderedGluing [T2Space Y] [T2Space Y'] {Z : PointedMatchedCircle k}
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.reverse.Surface → Y)
    (o' : Manifold.Orientation (𝓡∂ 3) Y') (φ' : Z.Surface → Y')
    (oM : Manifold.Orientation (𝓡 3) M) (j : Y → M) (j' : Y' → M) : Prop where
  /-- The two pieces are bordered manifolds, with boundaries `F(-Z)` and `F(Z)`. -/
  bordered : IsBorderedManifold Z.reverse o φ ∧ IsBorderedManifold Z o' φ'
  /-- The glued manifold is closed: compact, and its charts have no boundary. -/
  compactSpace : CompactSpace M
  /-- The glued manifold is Hausdorff. -/
  t2Space : T2Space M
  /-- The first piece is embedded. -/
  isEmbedding_left : Topology.IsEmbedding j
  /-- The second piece is embedded. -/
  isEmbedding_right : Topology.IsEmbedding j'
  /-- The pieces cover the manifold. -/
  union_eq_univ : range j ∪ range j' = univ
  /-- They meet exactly in the boundaries, identified by the parametrisations. -/
  eq_iff : ∀ a b, j a = j' b ↔ ∃ x, a = φ (Surface.conj Z x) ∧ b = φ' x
  /-- On the interior the first inclusion is smooth and preserves orientation. -/
  left_interior : ∀ a, (𝓡∂ 3).IsInteriorPoint a →
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ j a ∧ o.PreservesAt oM j a
  /-- On the interior the second inclusion is smooth and preserves orientation. -/
  right_interior : ∀ a, (𝓡∂ 3).IsInteriorPoint a →
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ j' a ∧ o'.PreservesAt oM j' a

end BorderedFloer
