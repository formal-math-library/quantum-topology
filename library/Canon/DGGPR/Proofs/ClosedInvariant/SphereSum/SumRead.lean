/-
The reading of the pieces of a graph cut along a separating sphere.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.BallReading
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumFigureCut
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumGraph

/-!
# The pieces of a separating cut read by two separated links

A piece of a separating cut whose ball holds or misses each coupon is surgery on a link that sees
the ball in the standard chart, outside the ball of radius four, or about the pole, inside the
unit ball.  The two links together have the sum as their surgery, and the new cores and the pole
stay off the balls of radius four, where the graphs of the pieces and of the sum have the same
points.  So one reading serves all cuts of one graph.

## Main definitions

* `DGGPR.SphereSum.IsSumRead`: two separated links that read a sum and avoid its graph.

## Main results

* `DGGPR.SphereSum.exists_chartRead_ball`, `DGGPR.SphereSum.exists_turnRead_ball`
* `DGGPR.SphereSum.IsSumFigureCut.notMem_carrier_iff₁`,
  `DGGPR.SphereSum.IsSumFigureCut.notMem_carrier_iff₂`
* `DGGPR.SphereSum.IsSumFigureCut.exists_sumRead`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter Metric RibbonGraphB
open Canon (ClosedEmbeddedRibbonGraph CouponColour SpatialFramedLink SphereThree TangleEnd
  toSphereThree toSphereThree_injective toSphereThree_ne_northPole)
open RibbonSkein.OtherBridge (IsPictureOf labelArrow)
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Readings

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Y : Canon.ClosedOrientedManifold 3} {φ : E3 → Y.carrier}
  {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Y.carrier}

/-- A manifold with a ball that holds coupons is read outside the ball of radius four, where the
chart of the ball is the standard one. -/
theorem exists_chartRead_ball [ConnectedSpace Y.carrier] (h : IsBallChart T φ) :
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → Y.carrier) (σ : Fin L.numComponents → ℝ × ℂ → Y.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing Y.orientation τ ψ σ ∧
      (∀ i t, σ i (t, 0) ∉ T.1.image) ∧ ψ SphereThree.northPole ∉ T.1.image ∧
      (∀ w ∈ closedBall (0 : E3) 4,
        toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ w) ∧
      ∀ i p, τ i p ∉ closedBall (0 : E3) 4 := by
  obtain ⟨L, τ, ψ, σ, hτ, hg, hcore, hk, hpole⟩ := exists_surgery_balls T (l := 1)
    (φ := fun _ => φ) (fun _ => ⟨h.isLocalDiffeomorph, h.injective, h.positive⟩)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun q => (h.coupons q).imp (fun hq => ⟨0, hq⟩) fun hq _ => hq)
    (k := fun _ => toSphereThree)
    (fun _ => ⟨fun x => Canon.CircleSurgery.isLocalDiffeomorphAt_toSphereThree x,
      toSphereThree_injective, Canon.preservesOrientationAt_toSphereThree⟩)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have hout : ∀ i t, L.curve i t ∉ closedBall (0 : E3) 4 := fun i t hm =>
    (hk 0 _ hm).1 (mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩))
  obtain ⟨τ', σ', hτ', hg', hd, hσ⟩ := hg.exists_shrink_off hτ isClosed_closedBall hout
  exact ⟨L, τ', ψ, σ', hτ', hg', fun i t => hσ i t ▸ hcore i t,
    hpole fun _ ⟨w, _, e⟩ => toSphereThree_ne_northPole w e, hk 0, hd⟩

/-- A manifold with a ball that holds coupons is read in the unit ball of space, the chart of the
ball being seen about the pole. -/
theorem exists_turnRead_ball [ConnectedSpace Y.carrier] (h : IsBallChart T φ) :
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → Y.carrier) (σ : Fin L.numComponents → ℝ × ℂ → Y.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing Y.orientation τ ψ σ ∧
      (∀ i t, σ i (t, 0) ∉ T.1.image) ∧
      (∀ v ∈ closedBall (0 : E3) 4,
        Canon.turnChart v ∉ L.toLink.sphereImage ∧ ψ (Canon.turnChart v) = φ v) ∧
      ∀ i p, τ i p ∈ ball (0 : E3) 1 := by
  obtain ⟨L, τ, ψ, σ, hτ, hg, hcore, hk, -⟩ := exists_surgery_balls T (l := 1)
    (φ := fun _ => φ) (fun _ => ⟨h.isLocalDiffeomorph, h.injective, h.positive⟩)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun q => (h.coupons q).imp (fun hq => ⟨0, hq⟩) fun hq _ => hq)
    (k := fun _ => Canon.turnChart)
    (fun _ => ⟨Canon.isLocalDiffeomorph_turnChart, Canon.turnChart_injective,
      Canon.isOrientationPreserving_turnChart⟩)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have hin : ∀ i t, L.curve i t ∉ (ball (0 : E3) 1)ᶜ := fun i t hm => by
    have hw : 1 ≤ ‖L.curve i t‖ := not_lt.1 fun h => hm (mem_ball_zero_iff.2 h)
    obtain ⟨he, hv⟩ := Canon.toSphereThree_eq_turnChart hw
    exact (hk 0 _ hv).1 (he ▸ mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩))
  obtain ⟨τ', σ', hτ', hg', hd, hσ⟩ := hg.exists_shrink_off hτ isOpen_ball.isClosed_compl hin
  exact ⟨L, τ', ψ, σ', hτ', hg', fun i t => hσ i t ▸ hcore i t, hk 0,
    fun i p => not_not.1 (hd i p)⟩

end Readings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N₁ N₂ : BordismB.ClosedOrientedManifold 3} {φ₁ : E3 → N₁.carrier} {φ₂ : E3 → N₂.carrier}
  {e₁ : N₁.carrier → M.carrier} {e₂ : N₂.carrier → M.carrier}
  {TX : InManifold C M.orientation} {T₁ : InManifold C N₁.orientation}
  {T₂ : InManifold C N₂.orientation} {F₁ F₂ : Figure C}

/-- A point outside the ball of radius four whose image is no image from the other exterior is on
the graph of the piece when its image is on the graph. -/
private theorem mem_carrier_iff_of_not_overlap {N N' : BordismB.ClosedOrientedManifold 3}
    {φ : E3 → N.carrier} {φ' : E3 → N'.carrier} {e : N.carrier → M.carrier}
    {e' : N'.carrier → M.carrier} {T : InManifold C N.orientation}
    {T' : InManifold C N'.orientation}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hinj : InjOn e (φ '' closedBall 0 1)ᶜ)
    (hS : TX.strands = pushStrand e '' {z ∈ T.strands | z.1 ∉ φ '' closedBall 0 1} ∪
      pushStrand e' '' {z ∈ T'.strands | z.1 ∉ φ' '' closedBall 0 1})
    (hC : TX.coupons = {w | ∃ w₀ ∈ T.coupons, (∀ q, w₀.1 q ∉ φ '' closedBall 0 1) ∧ w.2 = w₀.2 ∧
        IsSameCoupon (e ∘ w₀.1) w.1} ∪
      {w | ∃ w₀ ∈ T'.coupons, (∀ q, w₀.1 q ∉ φ' '' closedBall 0 1) ∧ w.2 = w₀.2 ∧
        IsSameCoupon (e' ∘ w₀.1) w.1})
    (hcol : ∀ w ∈ T.coupons, ∀ q, w.1 q ∉ φ '' (closedBall 0 4 \ ball 0 1))
    {y : N.carrier} (hy : y ∉ φ '' closedBall 0 4)
    (hcross : ∀ p ∉ φ' '' closedBall 0 1, e' p ≠ e y) :
    e y ∈ TX.carrier ↔ y ∈ T.carrier := by
  have hy1 : y ∉ φ '' closedBall 0 1 := fun hm =>
    hy (image_mono (closedBall_subset_closedBall (by norm_num)) hm)
  rw [← InManifold.support_eq_carrier, ← InManifold.support_eq_carrier,
    InManifold.support_eq_figure, InManifold.support_eq_figure]
  constructor
  · rintro (⟨z, hz, hzy⟩ | hm)
    · rcases hS.subset hz with ⟨z₀, ⟨hz₀, hz₁⟩, rfl⟩ | ⟨z₀, ⟨-, hz₁⟩, rfl⟩
      · exact .inl ⟨z₀, hz₀, hinj hz₁ hy1 hzy⟩
      · exact (hcross _ hz₁ hzy).elim
    · obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 hm
      rcases hC.subset hw with ⟨w₀, hw₀, hout, -, hs⟩ | ⟨w₀, -, hout, -, hs⟩ <;>
        rw [hs.range_eq] at hyw <;> obtain ⟨q, hq⟩ := hyw
      · exact .inr (mem_iUnion₂.2 ⟨w₀, hw₀, q, hinj (hout q) hy1 hq⟩)
      · exact (hcross _ (hout q) hq).elim
  · rintro (⟨z, hz, rfl⟩ | hm)
    · exact .inl ⟨_, hS.superset (.inl ⟨z, ⟨hz, hy1⟩, rfl⟩), rfl⟩
    · obtain ⟨w₀, hw₀, q, rfl⟩ := mem_iUnion₂.1 hm
      have hd := (range_subset_ball_or_disjoint hφ hw₀ (hcol w₀ hw₀)).resolve_left fun hsub =>
        hy (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
          (hsub ⟨q, rfl⟩))
      refine .inr (mem_iUnion₂.2 ⟨(e ∘ w₀.1, w₀.2), hC.superset (.inl ⟨w₀, hw₀, fun p hp => ?_,
        rfl, IsSameCoupon.refl _⟩), q, rfl⟩)
      exact disjoint_left.1 hd ⟨p, rfl⟩
        (image_mono (closedBall_subset_closedBall (by norm_num)) hp)

/-- **Outside the first ball of radius four the graph has the points of the first piece.** -/
theorem IsSumFigureCut.notMem_carrier_iff₁
    (h : IsSumFigureCut M N₁ N₂ φ₁ φ₂ e₁ e₂ TX T₁ T₂ F₁ F₂) {y : N₁.carrier}
    (hy : y ∉ φ₁ '' closedBall 0 4) : e₁ y ∉ TX.carrier ↔ y ∉ T₁.carrier := by
  refine (mem_carrier_iff_of_not_overlap h.chart₁.1 h.cut.injOn₁ h.strands h.coupons h.collar₁ hy
    fun p hp e => ?_).not
  obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ := h.cut.overlap ⟨⟨y, fun hm =>
    hy (image_mono (closedBall_subset_closedBall (by norm_num)) hm), e.symm⟩, p, hp, rfl⟩
  refine hy ⟨v, mem_closedBall_zero_iff.2 hv.2.le, h.cut.injOn₁ ?_ (fun hm =>
    hy (image_mono (closedBall_subset_closedBall (by norm_num)) hm)) (hv'.trans e)⟩
  rintro ⟨u, hu, huv⟩
  linarith [mem_closedBall_zero_iff.1 (h.cut.injective₁ huv ▸ hu), hv.1]

/-- **Outside the second ball of radius four the graph has the points of the second piece.** -/
theorem IsSumFigureCut.notMem_carrier_iff₂
    (h : IsSumFigureCut M N₁ N₂ φ₁ φ₂ e₁ e₂ TX T₁ T₂ F₁ F₂) {y : N₂.carrier}
    (hy : y ∉ φ₂ '' closedBall 0 4) : e₂ y ∉ TX.carrier ↔ y ∉ T₂.carrier := by
  refine (mem_carrier_iff_of_not_overlap h.chart₂.1 h.cut.injOn₂
    (h.strands.trans (union_comm _ _)) (h.coupons.trans (union_comm _ _)) h.collar₂ hy
    fun p hp e => ?_).not
  obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ := h.cut.overlap ⟨⟨p, hp, rfl⟩, y, fun hm =>
    hy (image_mono (closedBall_subset_closedBall (by norm_num)) hm), e.symm⟩
  have hv₂ := Canon.sphereTurn_mem_collarShell hv
  refine hy ⟨Canon.sphereTurn v, mem_closedBall_zero_iff.2 hv₂.2.le, h.cut.injOn₂ ?_ (fun hm =>
    hy (image_mono (closedBall_subset_closedBall (by norm_num)) hm))
    ((h.cut.turn v hv).symm.trans (hv'.trans e))⟩
  rintro ⟨u, hu, huv⟩
  linarith [mem_closedBall_zero_iff.1 (h.cut.injective₂ huv ▸ hu), hv₂.1]

/-- Two separated links that read the sum of two pieces: each reads its piece with the chart of
its ball, together they read the sum by the glued maps, and the new cores and the pole are off the
balls of radius four and off the graph of the sum. -/
structure IsSumRead (φ₁ : E3 → N₁.carrier) (φ₂ : E3 → N₂.carrier) (e₁ : N₁.carrier → M.carrier)
    (e₂ : N₂.carrier → M.carrier) (TX : InManifold C M.orientation) (L₁ L₂ : SpatialFramedLink)
    (τ₁ : Fin L₁.numComponents → ℝ × ℂ → E3) (τ₂ : Fin L₂.numComponents → ℝ × ℂ → E3)
    (ψ₁ : SphereThree → N₁.toOther.carrier) (ψ₂ : SphereThree → N₂.toOther.carrier)
    (σ₁ : Fin L₁.numComponents → ℝ × ℂ → N₁.toOther.carrier)
    (σ₂ : Fin L₂.numComponents → ℝ × ℂ → N₂.toOther.carrier) (hap : L₁.IsApart L₂)
    (ψ : SphereThree → M.toOther.carrier)
    (σ : Fin (L₁.join L₂ hap).numComponents → ℝ × ℂ → M.toOther.carrier) : Prop where
  /-- The framings of the first link. -/
  framings₁ : L₁.toLink.HasTubeFramings τ₁ L₁.framingNumber
  /-- The surgery on the first link. -/
  gluing₁ : L₁.toLink.IsSurgeryGluing N₁.toOther.orientation τ₁ ψ₁ σ₁
  /-- The first ball is seen in the standard chart. -/
  standard : ∀ w ∈ closedBall (0 : E3) 4,
    toSphereThree w ∉ L₁.toLink.sphereImage ∧ ψ₁ (toSphereThree w) = φ₁ w
  /-- The tubes of the first link avoid the ball of radius four. -/
  tube₁ : ∀ i p, τ₁ i p ∉ closedBall (0 : E3) 4
  /-- The framings of the second link. -/
  framings₂ : L₂.toLink.HasTubeFramings τ₂ L₂.framingNumber
  /-- The surgery on the second link. -/
  gluing₂ : L₂.toLink.IsSurgeryGluing N₂.toOther.orientation τ₂ ψ₂ σ₂
  /-- The second ball is seen about the pole. -/
  turned : ∀ v ∈ closedBall (0 : E3) 4,
    Canon.turnChart v ∉ L₂.toLink.sphereImage ∧ ψ₂ (Canon.turnChart v) = φ₂ v
  /-- The tubes of the second link are in the unit ball. -/
  tube₂ : ∀ i p, τ₂ i p ∈ ball (0 : E3) 1
  /-- The framings of the two links together. -/
  framings : (L₁.join L₂ hap).toLink.HasTubeFramings (Fin.append τ₁ τ₂)
    (L₁.join L₂ hap).framingNumber
  /-- The surgery on the two links together. -/
  gluing : (L₁.join L₂ hap).toLink.IsSurgeryGluing M.toOther.orientation (Fin.append τ₁ τ₂) ψ σ
  /-- Outside the unit ball the map is that of the first piece. -/
  outside : ∀ q ∉ toSphereThree '' closedBall (0 : E3) 1, ψ q = e₁ (ψ₁ q)
  /-- In the ball of radius four the map is that of the second piece. -/
  inside : ∀ w ∈ ball (0 : E3) 4, toSphereThree w ∉ L₂.toLink.sphereImage →
    ψ (toSphereThree w) = e₂ (ψ₂ (toSphereThree w))
  /-- The new cores of the first link. -/
  solid₁ : ∀ i, σ (Fin.castAdd _ i) = e₁ ∘ σ₁ i
  /-- The new cores of the second link. -/
  solid₂ : ∀ j, σ (Fin.natAdd _ j) = e₂ ∘ σ₂ j
  /-- The new cores are off the graph. -/
  core_notMem : ∀ i s, σ i (s, 0) ∉ TX.carrier
  /-- The pole is off the graph. -/
  pole_notMem : ψ SphereThree.northPole ∉ TX.carrier

namespace IsSumRead

variable {L₁ L₂ : SpatialFramedLink} {τ₁ : Fin L₁.numComponents → ℝ × ℂ → E3}
  {τ₂ : Fin L₂.numComponents → ℝ × ℂ → E3} {ψ₁ : SphereThree → N₁.toOther.carrier}
  {ψ₂ : SphereThree → N₂.toOther.carrier}
  {σ₁ : Fin L₁.numComponents → ℝ × ℂ → N₁.toOther.carrier}
  {σ₂ : Fin L₂.numComponents → ℝ × ℂ → N₂.toOther.carrier} {hap : L₁.IsApart L₂}
  {ψ : SphereThree → M.toOther.carrier}
  {σ : Fin (L₁.join L₂ hap).numComponents → ℝ × ℂ → M.toOther.carrier}
  (R : IsSumRead φ₁ φ₂ e₁ e₂ TX L₁ L₂ τ₁ τ₂ ψ₁ ψ₂ σ₁ σ₂ hap ψ σ)

include R

/-- In the ball of radius four the first reading is the chart. -/
theorem eventuallyEq_chart₁ {z : E3} (hz : z ∈ ball (0 : E3) 4) :
    ψ₁ ∘ toSphereThree =ᶠ[𝓝 z] φ₁ := by
  filter_upwards [isOpen_ball.mem_nhds hz] with u hu
  exact (R.standard u (ball_subset_closedBall hu)).2

/-- Off the unit ball the second reading is the turned chart. -/
theorem eventuallyEq_chart₂ {z : E3} (hz : 1 < ‖z‖) :
    ψ₂ ∘ toSphereThree =ᶠ[𝓝 z] fun x => φ₂ (Canon.sphereTurn x) := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with u hu
  obtain ⟨e, hm⟩ := Canon.toSphereThree_eq_turnChart hu.le
  exact (congrArg ψ₂ e).trans (R.turned _ hm).2

/-- Off the unit ball and the links the map is the first reading, glued, which sees the ball of
radius four only there. -/
theorem exterior₁ {z : E3} (hz : z ∉ (L₁.join L₂ hap).toLink.image) (h1 : 1 < ‖z‖) :
    ψ₁ (toSphereThree z) ∉ φ₁ '' closedBall 0 1 ∧
      ψ ∘ toSphereThree =ᶠ[𝓝 z] (fun x => e₁ (ψ₁ (toSphereThree x))) ∧
      ContinuousAt (ψ₁ ∘ toSphereThree) z ∧
      ∀ v ∈ closedBall (0 : E3) 4, ψ₁ (toSphereThree z) = φ₁ v → z = v := by
  have hz₁ : z ∉ L₁.toLink.image := fun hm =>
    hz ((SpatialFramedLink.image_join hap).ge (.inl hm))
  have hq : toSphereThree z ∉ L₁.toLink.sphereImage := fun hm =>
    hz₁ (toSphereThree_injective.mem_set_image.1 hm)
  have hball : toSphereThree z ∉ toSphereThree '' closedBall (0 : E3) 1 := fun hm =>
    h1.not_ge (mem_closedBall_zero_iff.1 (toSphereThree_injective.mem_set_image.1 hm))
  refine ⟨notMem_ball_of_chart R.gluing₁ R.standard hball hq, ?_,
    (R.gluing₁.isLocalDiffeomorphAt_comp_toSphereThree hz₁).contMDiffAt.continuousAt,
    fun v hv e => toSphereThree_injective (R.gluing₁.exterior_injective hq (R.standard v hv).1
      (e.trans (R.standard v hv).2.symm))⟩
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with u hu
  exact R.outside _ fun hm => hu.not_ge
    (mem_closedBall_zero_iff.1 (toSphereThree_injective.mem_set_image.1 hm))

/-- In the ball of radius four and off the links the map is the second reading, glued, which sees
the collar only there. -/
theorem exterior₂ {z : E3} (hz : z ∉ (L₁.join L₂ hap).toLink.image) (h4 : ‖z‖ < 4) :
    ψ₂ (toSphereThree z) ∉ φ₂ '' closedBall 0 1 ∧
      ψ ∘ toSphereThree =ᶠ[𝓝 z] (fun x => e₂ (ψ₂ (toSphereThree x))) ∧
      ContinuousAt (ψ₂ ∘ toSphereThree) z ∧
      ∀ v ∈ Canon.collarShell, ψ₂ (toSphereThree z) = φ₂ v → z = Canon.sphereTurn v := by
  have hz₂ : z ∉ L₂.toLink.image := fun hm =>
    hz ((SpatialFramedLink.image_join hap).ge (.inr hm))
  have hq : toSphereThree z ∉ L₂.toLink.sphereImage := fun hm =>
    hz₂ (toSphereThree_injective.mem_set_image.1 hm)
  refine ⟨notMem_ball_of_turnChart R.gluing₂ R.turned h4 hq, ?_,
    (R.gluing₂.isLocalDiffeomorphAt_comp_toSphereThree hz₂).contMDiffAt.continuousAt,
    fun v hv e => ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h4),
      L₂.toLink.isCompact_image.isClosed.isOpen_compl.mem_nhds hz₂] with u hu hu₂
    exact R.inside u hu fun hm => hu₂ (toSphereThree_injective.mem_set_image.1 hm)
  · obtain ⟨e', hm⟩ := Canon.toSphereThree_eq_turnChart
      (Canon.sphereTurn_mem_collarShell hv).1.le
    rw [Canon.sphereTurn_sphereTurn] at e' hm
    exact toSphereThree_injective (R.gluing₂.exterior_injective hq (e' ▸ (R.turned v hm).1)
      (e.trans ((R.turned v hm).2.symm.trans (congrArg ψ₂ e'.symm))))

end IsSumRead

/-- A chart of a piece whose coupons avoid the closed collar is a chart of the ball of an embedded
graph pictured as the piece. -/
private theorem isBallChart_of_isPictureOf {N : BordismB.ClosedOrientedManifold 3}
    {φ : E3 → N.carrier} {T : InManifold C N.orientation}
    {G : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) N.carrier} (hG : IsPictureOf G T)
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Canon.IsOrientationPreserving
      (Canon.standardOrientation 3) N.toOther.orientation φ) (hi : Injective φ)
    (hcol : ∀ w ∈ T.coupons, ∀ q, w.1 q ∉ φ '' (closedBall 0 4 \ ball 0 1)) :
    IsBallChart (Y := N.toOther) G φ := by
  refine ⟨hφ.1, hi, hφ.2, fun c => ?_⟩
  have hw : ((fun q : unitSquare => G.1.coupon c q), labelArrow (G.1.label c)) ∈ T.coupons := by
    rw [hG.coupons_eq]
    exact ⟨c, rfl, IsSameCoupon.refl _⟩
  rw [show Icc (0 : ℝ × ℝ) 1 = unitSquare from Icc_prod_eq 0 1, image_eq_range]
  exact (range_subset_ball_or_disjoint hφ.1 hw (hcol _ hw)).imp_left
    (·.trans (image_mono (ball_subset_ball (by norm_num))))

/-- **The pieces of a separating cut are read by separated links**: the link of the first piece
sees its ball in the standard chart from outside the ball of radius four, that of the second
about the pole from inside the unit ball, and together they read the sum off its graph. -/
theorem IsSumFigureCut.exists_sumRead [ConnectedSpace N₁.carrier] [ConnectedSpace N₂.carrier]
    (h : IsSumFigureCut M N₁ N₂ φ₁ φ₂ e₁ e₂ TX T₁ T₂ F₁ F₂) :
    ∃ (L₁ L₂ : SpatialFramedLink) (τ₁ : Fin L₁.numComponents → ℝ × ℂ → E3)
      (τ₂ : Fin L₂.numComponents → ℝ × ℂ → E3) (ψ₁ : SphereThree → N₁.toOther.carrier)
      (ψ₂ : SphereThree → N₂.toOther.carrier)
      (σ₁ : Fin L₁.numComponents → ℝ × ℂ → N₁.toOther.carrier)
      (σ₂ : Fin L₂.numComponents → ℝ × ℂ → N₂.toOther.carrier) (hap : L₁.IsApart L₂)
      (ψ : SphereThree → M.toOther.carrier)
      (σ : Fin (L₁.join L₂ hap).numComponents → ℝ × ℂ → M.toOther.carrier),
      IsSumRead φ₁ φ₂ e₁ e₂ TX L₁ L₂ τ₁ τ₂ ψ₁ ψ₂ σ₁ σ₂ hap ψ σ := by
  obtain ⟨G₁, hG₁⟩ := RibbonSkein.OtherBridge.exists_graph_isPictureOf T₁
  obtain ⟨G₂, hG₂⟩ := RibbonSkein.OtherBridge.exists_graph_isPictureOf T₂
  have : ConnectedSpace N₁.toOther.carrier := ‹ConnectedSpace N₁.carrier›
  have : ConnectedSpace N₂.toOther.carrier := ‹ConnectedSpace N₂.carrier›
  obtain ⟨L₁, τ₁, ψ₁, σ₁, hτ₁, hg₁, hcore₁, hpole₁, hk₁, hd₁⟩ :=
    exists_chartRead_ball (isBallChart_of_isPictureOf hG₁ h.chart₁ h.cut.injective₁ h.collar₁)
  obtain ⟨L₂, τ₂, ψ₂, σ₂, hτ₂, hg₂, hcore₂, hk₂, hd₂⟩ :=
    exists_turnRead_ball (isBallChart_of_isPictureOf hG₂ h.chart₂ h.cut.injective₂ h.collar₂)
  have hap : L₁.IsApart L₂ := fun i j s u e => hd₁ i (s, 0) (by
    rw [hg₁.tubes.core i s, e, ← hg₂.tubes.core j u]
    exact closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall (hd₂ j _)))
  obtain ⟨ψ, σ, hτ, hg, hψ₁, hψ₂, hσ₁, hσ₂⟩ :=
    h.cut.exists_gluing hg₁ hτ₁ hg₂ hτ₂ hk₁ hk₂ hd₁ hd₂ hap
  refine ⟨L₁, L₂, τ₁, τ₂, ψ₁, ψ₂, σ₁, σ₂, hap, ψ, σ, hτ₁, hg₁, hk₁, hd₁, hτ₂, hg₂, hk₂, hd₂,
    hτ, hg, hψ₁, hψ₂, hσ₁, hσ₂, fun i s => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [hσ₁]
      exact (h.notMem_carrier_iff₁ fun ⟨v, hv, e⟩ =>
        hg₁.core_notMem i s ⟨_, (hk₁ v hv).1, (hk₁ v hv).2.trans e⟩).2
          (hG₁.carrier_eq ▸ hcore₁ i s)
    | right j =>
      rw [hσ₂]
      exact (h.notMem_carrier_iff₂ fun ⟨v, hv, e⟩ =>
        hg₂.core_notMem j s ⟨_, (hk₂ v hv).1, (hk₂ v hv).2.trans e⟩).2
          (hG₂.carrier_eq ▸ hcore₂ j s)
  · rw [hψ₁ _ fun ⟨w, _, e⟩ => toSphereThree_ne_northPole w e]
    exact (h.notMem_carrier_iff₁ fun ⟨v, hv, e⟩ =>
      toSphereThree_ne_northPole v (hg₁.exterior_injective (hk₁ v hv).1
        L₁.toLink.northPole_notMem_sphereImage ((hk₁ v hv).2.trans e))).2
          (hG₁.carrier_eq ▸ hpole₁)

end DGGPR.SphereSum

end
