/-
Figures cut along a non-separating sphere in models over space.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfJoined
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Lemmas.Skein.CubeChart

/-!
# Graphs cut along a non-separating sphere, figure by figure

A graph in a manifold glued from a piece along two balls has the elements of the graph of the
piece outside the unit balls, no coupon of the piece meets the closed collars, and the balls show
given figures, the second one in coordinates turned about the first axis.

## Main definitions

* `DGGPR.SphereSum.turnedPoint`: the point of Euclidean space with the given turned coordinates.
* `DGGPR.SphereSum.pushStrand`: a coloured point of a strand carried by a map.
* `DGGPR.SphereSum.IsSelfFigureCut`: a graph cut along a non-separating sphere.

## Main results

* `DGGPR.SphereSum.range_subset_ball_or_disjoint`: a coupon off a closed collar.
* `DGGPR.SphereSum.IsSelfFigureCut.coupon_cases`: a coupon of the piece lies in an open unit
  ball or avoids both closed balls of radius four.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB
open scoped Manifold ContDiff

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point whose coordinates, turned about the first axis by a half turn, are those given. -/
def turnedPoint (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Skein.ofCoords3 (p.1, -p.2.1, -p.2.2)

variable {C : Type u}

/-- A coloured point with a direction and a normal, carried by a map and its differential. -/
def pushStrand {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (e : N → M)
    (z : Σ x : N, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) :
    Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C :=
  ⟨e z.1, mfderiv (𝓡 3) (𝓡 3) e z.1 z.2.1, mfderiv (𝓡 3) (𝓡 3) e z.1 z.2.2.1, z.2.2.2⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph `TX` is cut along a non-separating sphere into the graph `T`, whose balls show the
figures `F₁` and `F₂`. -/
structure IsSelfFigureCut (M N : BordismB.ClosedOrientedManifold 3) (φ₁ φ₂ : E3 → N.carrier)
    (e : N.carrier → M.carrier) (TX : InManifold C M.orientation)
    (T : InManifold C N.orientation) (F₁ F₂ : Figure C) : Prop where
  /-- The manifold is cut. -/
  cut : IsSelfJoined M.toOther N.toOther φ₁ φ₂ e
  /-- Outside the balls the ribbons go onto those of the graph. -/
  strands : TX.strands =
    pushStrand e '' {z ∈ T.strands | z.1 ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1}
  /-- Outside the balls the coupons go onto those of the graph. -/
  coupons : TX.coupons = {w | ∃ w₀ ∈ T.coupons,
    (∀ q, w₀.1 q ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) ∧ w.2 = w₀.2 ∧
      IsSameCoupon (e ∘ w₀.1) w.1}
  /-- No coupon meets a closed collar. -/
  collars : ∀ w ∈ T.coupons, ∀ q,
    w.1 q ∉ φ₁ '' (closedBall 0 4 \ ball 0 1) ∪ φ₂ '' (closedBall 0 4 \ ball 0 1)
  /-- What the first ball shows. -/
  ball₁ : ({z ∈ T.strands | z.1 ∈ φ₁ '' closedBall 0 4},
      {w ∈ T.coupons | ∀ q, w.1 q ∈ φ₁ '' closedBall 0 4}) =
    Figure.image (𝓡 3) (φ₁ ∘ Skein.ofCoords3) F₁
  /-- What the second ball shows. -/
  ball₂ : ({z ∈ T.strands | z.1 ∈ φ₂ '' closedBall 0 4},
      {w ∈ T.coupons | ∀ q, w.1 q ∈ φ₂ '' closedBall 0 4}) =
    Figure.image (𝓡 3) (φ₂ ∘ turnedPoint) F₂

/-- A connected coupon that avoids the closed collar of a ball lies in the open unit ball or
avoids the closed ball of radius four. -/
theorem range_subset_ball_or_disjoint {N : BordismB.ClosedOrientedManifold 3}
    {φ : E3 → N.carrier} (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    {T : InManifold C N.orientation} {w : (unitSquare → N.carrier) × Arrow C} (hw : w ∈ T.coupons)
    (hcol : ∀ q, w.1 q ∉ φ '' (closedBall 0 4 \ ball 0 1)) :
    range w.1 ⊆ φ '' ball 0 1 ∨ Disjoint (range w.1) (φ '' closedBall 0 4) := by
  have hcont := (T.injective_of_mem_coupons (show (w.1, w.2) ∈ T.coupons from hw)).2
  have : PreconnectedSpace ↥unitSquare := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_Icc.prod isPreconnected_Icc)
  have hV : IsOpen (φ '' closedBall 0 4)ᶜ :=
    ((isCompact_closedBall (0 : E3) 4).image hφ.contMDiff.continuous).isClosed.isOpen_compl
  have hsub : range w.1 ⊆ φ '' ball 0 1 ∪ (φ '' closedBall 0 4)ᶜ := by
    rintro _ ⟨q, rfl⟩
    by_cases hm : w.1 q ∈ φ '' closedBall 0 4
    · obtain ⟨v, hv, hvq⟩ := hm
      exact .inl ⟨v, by_contra fun hv1 => hcol q ⟨v, ⟨hv, hv1⟩, hvq⟩, hvq⟩
    · exact .inr hm
  exact ((isPreconnected_range hcont).subset_or_subset (hφ.isOpenMap _ isOpen_ball) hV
    (disjoint_compl_right.mono_left (image_mono
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))))
    hsub).imp_right
    fun hc => disjoint_left.2 hc

/-- A coupon of the piece lies in one of the open unit balls or avoids both closed balls of radius
four: its points avoid the closed collars and form a connected set. -/
theorem IsSelfFigureCut.coupon_cases {M N : BordismB.ClosedOrientedManifold 3}
    {φ₁ φ₂ : E3 → N.carrier} {e : N.carrier → M.carrier} {TX : InManifold C M.orientation}
    {T : InManifold C N.orientation} {F₁ F₂ : Figure C}
    (h : IsSelfFigureCut M N φ₁ φ₂ e TX T F₁ F₂)
    {w : (unitSquare → N.carrier) × Arrow C} (hw : w ∈ T.coupons) :
    range w.1 ⊆ φ₁ '' ball 0 1 ∨ range w.1 ⊆ φ₂ '' ball 0 1 ∨
      Disjoint (range w.1) (φ₁ '' closedBall 0 4 ∪ φ₂ '' closedBall 0 4) := by
  rcases range_subset_ball_or_disjoint h.cut.isLocalDiffeomorph.1 hw
      (fun q hq => h.collars w hw q (.inl hq)) with h1 | h1
  · exact .inl h1
  rcases range_subset_ball_or_disjoint h.cut.isLocalDiffeomorph.2 hw
      (fun q hq => h.collars w hw q (.inr hq)) with h2 | h2
  · exact .inr (.inl h2)
  exact .inr (.inr (disjoint_union_right.2 ⟨h1, h2⟩))

end DGGPR.SphereSum

end
