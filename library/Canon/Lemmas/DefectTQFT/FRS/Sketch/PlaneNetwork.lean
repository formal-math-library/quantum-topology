/-
Parts of sketches as networks in the slice.
-/
import Canon.Lemmas.DefectTQFT.FRS.Sketch.PlanePart

/-!
# Sketches drawn on a world sheet

A selection of a sketch drawn through a map of the plane is a network in the slice, framed
upwards; it has no slots, so its ribbons end at its rectangles or are free.

## Main definitions

* `DefectTQFT.FRS.Gluing.single`: one part without slots.
* `DefectTQFT.FRS.GraphSketch.PlaneSelection.drawnNetwork`: the network.

## Main results

* `DefectTQFT.FRS.GraphSketch.PlaneSelection.drawnNetwork_ribbon`,
  `DefectTQFT.FRS.GraphSketch.PlaneSelection.drawnNetwork_coupon`: its ribbons and coupons.
* `DefectTQFT.FRS.GraphSketch.PlaneSelection.trace_drawnNetwork`: its points.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- One part without slots, glued to nothing. -/
def Gluing.single {pt : Fin 0 → X.carrier} {vec : Fin 0 → EuclideanSpace ℝ (Fin 2)}
    {out : Fin 0 → Bool} {col : Fin 0 → C} (L : LocalPart X 0 pt vec out col) : Gluing X where
  Place := Unit
  size _ := 0
  pt _ := pt
  vec _ := vec
  out _ := out
  col _ := col
  part _ := L
  Seg := Empty
  seg σ := σ.elim
  segColour σ := σ.elim
  slot _ j := j.elim0
  slot_unique _ _ j := j.elim0
  slot_point _ j := j.elim0
  slot_velocity _ j := j.elim0
  slot_colour _ j := j.elim0
  seg_smooth σ := σ.elim
  seg_regular σ := σ.elim
  seg_injective σ := σ.elim
  apart i i' hne := absurd (Subsingleton.elim i i') hne
  seg_part _ σ := σ.elim

namespace GraphSketch.PlaneSelection

variable {S : GraphSketch C} (P : S.PlaneSelection) (kind : S.Coupon → CouponKind X) (x₀ : ℝ)
  {wd : ℝ} (hwd : 0 < wd) {U : Set Plane} {Φ : Plane → X.carrier} (hΦ : IsDrawingMap Φ U)
  (hpos : ∀ z ∈ U, ∀ a b : Plane, 0 < area a b →
    IsPositivePair X.orientation (Φ z) (drawDeriv Φ U z a) (drawDeriv Φ U z b))
  (hint : MapsTo Φ U ((𝓡∂ 2).interior X.carrier))
  (hcurve : ∀ r ∈ P.ribbons, ∀ h ∈ Icc (P.lo r) (P.hi r), planePoint x₀ wd (S.path r h) h ∈ U)
  (hrect : ∀ c ∈ P.coupons, ∀ p ∈ Icc (S.left c) (S.right c), ∀ h ∈ Icc (S.bot c) (S.top c),
    planePoint x₀ wd p h ∈ U)

/-- The selection drawn through the map, as one part. -/
def drawnGluing : Gluing X :=
  Gluing.single ((P.planePart kind x₀ hwd hcurve hrect).toLocalPart hΦ
    (fun z hz a b h => hpos z hz a b (by simpa using h))
    fun c _ hq => hint ((P.planePart kind x₀ hwd hcurve hrect).square_mem c hq))

/-- **The selection drawn on the world sheet.** -/
def drawnNetwork : Network X :=
  (P.drawnGluing kind x₀ hwd hΦ hpos hint hcurve hrect).network

/-- The number of a chosen ribbon. -/
def ribbonIndex (r : {r // r ∈ P.ribbons}) :
    Fin (P.drawnNetwork kind x₀ hwd hΦ hpos hint hcurve hrect).graph.ribbons :=
  (P.drawnGluing kind x₀ hwd hΦ hpos hint hcurve hrect).ribbonEquiv (Sum.inl ⟨(), r⟩)

/-- The number of a chosen rectangle. -/
def couponIndex (c : {c // c ∈ P.coupons}) :
    Fin (P.drawnNetwork kind x₀ hwd hΦ hpos hint hcurve hrect).graph.coupons :=
  (P.drawnGluing kind x₀ hwd hΦ hpos hint hcurve hrect).couponEquiv ⟨(), c⟩

theorem exists_ribbonIndex
    (ρ : Fin (P.drawnNetwork kind x₀ hwd hΦ hpos hint hcurve hrect).graph.ribbons) :
    ∃ r, P.ribbonIndex kind x₀ hwd hΦ hpos hint hcurve hrect r = ρ := by
  obtain ⟨⟨⟨⟩, r⟩ | σ, rfl⟩ :=
    (P.drawnGluing kind x₀ hwd hΦ hpos hint hcurve hrect).ribbonEquiv.surjective ρ
  exacts [⟨r, rfl⟩, σ.elim]

theorem exists_couponIndex
    (c : Fin (P.drawnNetwork kind x₀ hwd hΦ hpos hint hcurve hrect).graph.coupons) :
    ∃ d, P.couponIndex kind x₀ hwd hΦ hpos hint hcurve hrect d = c := by
  obtain ⟨⟨⟨⟩, d⟩, rfl⟩ :=
    (P.drawnGluing kind x₀ hwd hΦ hpos hint hcurve hrect).couponEquiv.surjective c
  exact ⟨d, rfl⟩

/-- The ribbons: the chosen ones in the slice, framed upwards. -/
theorem drawnNetwork_ribbon (r : {r // r ∈ P.ribbons}) :
    (P.drawnNetwork kind x₀ hwd hΦ hpos hint hcurve hrect).strand
        (P.ribbonIndex kind x₀ hwd hΦ hpos hint hcurve hrect r) =
      (fun s => (Φ (P.curve x₀ wd r.1 s), (0 : ℝ))) ∧
    (P.drawnNetwork kind x₀ hwd hΦ hpos hint hcurve hrect).framing
        (P.ribbonIndex kind x₀ hwd hΦ hpos hint hcurve hrect r) = (fun _ => (0, 1)) ∧
    (P.drawnNetwork kind x₀ hwd hΦ hpos hint hcurve hrect).colouring.ribbon
        (P.ribbonIndex kind x₀ hwd hΦ hpos hint hcurve hrect r) = S.colour r.1 :=
  ⟨funext fun s => Gluing.network_strand _ _ s, rfl, Gluing.network_colour _ _⟩

/-- The coupons: the chosen rectangles with their kinds, morphisms and legs. -/
theorem drawnNetwork_coupon (c : {c // c ∈ P.coupons}) :
    (P.drawnNetwork kind x₀ hwd hΦ hpos hint hcurve hrect).plaque
        (P.couponIndex kind x₀ hwd hΦ hpos hint hcurve hrect c) =
      (fun q => Φ (planePoint x₀ wd (S.left c.1 + q.1 * (S.right c.1 - S.left c.1))
        (S.bot c.1 + q.2 * (S.top c.1 - S.bot c.1)))) ∧
    (P.drawnNetwork kind x₀ hwd hΦ hpos hint hcurve hrect).kind
        (P.couponIndex kind x₀ hwd hΦ hpos hint hcurve hrect c) = kind c.1 ∧
    Arrow.mk ((P.drawnNetwork kind x₀ hwd hΦ hpos hint hcurve hrect).colouring.coupon
        (P.couponIndex kind x₀ hwd hΦ hpos hint hcurve hrect c)) = Arrow.mk (S.morph c.1) ∧
    ∀ top, (P.drawnNetwork kind x₀ hwd hΦ hpos hint hcurve hrect).graph.legs
        (P.couponIndex kind x₀ hwd hΦ hpos hint hcurve hrect c) top =
      (P.baseLegs c top).map fun r =>
        (P.ribbonIndex kind x₀ hwd hΦ hpos hint hcurve hrect r, !top) := by
  refine ⟨?_, ?_, ?_, fun top => ?_⟩
  · exact ((P.drawnGluing kind x₀ hwd hΦ hpos hint hcurve hrect).network_plaque () c).trans
      (funext fun q => congrArg Φ (affineSquare_rect x₀ wd c.1 q))
  · exact (P.drawnGluing kind x₀ hwd hΦ hpos hint hcurve hrect).network_kind () c
  · exact (P.drawnGluing kind x₀ hwd hΦ hpos hint hcurve hrect).network_coupon () c
  refine ((P.drawnGluing kind x₀ hwd hΦ hpos hint hcurve hrect).graph_legs () c top).trans ?_
  exact List.map_map

/-- **The points** are the images of the chosen ribbons and rectangles. -/
theorem trace_drawnNetwork :
    (P.drawnNetwork kind x₀ hwd hΦ hpos hint hcurve hrect).trace =
      Φ '' (P.planePart (X := X) kind x₀ hwd hcurve hrect).image := by
  refine (Gluing.trace_network _).trans ?_
  simp only [drawnGluing, Gluing.single, iUnion_of_empty, union_empty, iUnion_const]
  exact (P.planePart kind x₀ hwd hcurve hrect).image_toLocalPart hΦ _ _

end GraphSketch.PlaneSelection

end DefectTQFT.FRS

end
