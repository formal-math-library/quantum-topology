/-
Networks of the prescription up to coupons which wait for their fragments.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Existence

/-!
# Networks which nearly follow the prescription

When sheets are glued along circles, the coupons of the boundary fields and vertices on these
circles are left inside the glued sheet as squares coloured by the multiplication and by the
comultiplication.  Such a network follows the prescription except at these squares, which later
give way to fragments of vertices and edges one after the other.

## Main definitions

* `FieldTheoryResults.RTDefect.IsPendingCoupon`: a square of a multiplication or a comultiplication which
  waits for its fragment.
* `FieldTheoryResults.RTDefect.IsNearlyFRS`: the networks with such squares.

## Main results

* `FieldTheoryResults.RTDefect.IsNearlyFRS.isFRS`: without waiting squares the prescription holds.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set DefectTQFT.FRS
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} (N : Network X)

/-- The coupon is a square of the multiplication or of the comultiplication, with legs of colour
`A` pointing upwards, which is recorded as a vertex. -/
def IsPendingCoupon (c : Fin N.graph.coupons) : Prop :=
  N.kind c = .vertex ∧ ∃ bot top, N.LegsAre c bot top ∧
    ((bot.map N.colouring.ribbon = [A, A] ∧ top.map N.colouring.ribbon = [A] ∧
        Arrow.mk (N.colouring.coupon c) = Arrow.mk μ[A]) ∨
      (bot.map N.colouring.ribbon = [A] ∧ top.map N.colouring.ribbon = [A, A] ∧
        Arrow.mk (N.colouring.coupon c) = Arrow.mk Δ[A]))

/-- The ribbon ends at a waiting square. -/
def EndsPending (r : Fin N.graph.ribbons) : Prop :=
  ∃ c, IsPendingCoupon N c ∧ (r, true) ∈ N.graph.legs c false

/-- The `i`-th outgoing leg of a coupon of this kind has to end at an edge. -/
def IsEdgeBound (K : CouponKind X) (i : ℕ) : Prop :=
  (∀ b, K ≠ .boundaryField b) ∧ ((∃ y, K = .boundaryVertex y) → i ≠ 1)

/-- The network follows the prescription on a sheet without bulk insertions, except that some
coupons are waiting squares, beyond the collar, and ribbons which should end at edges may end at
them.  All ribbons lie in the slice with vertical framing. -/
structure IsNearlyFRS : Prop where
  /-- The coupons have their shapes, save the waiting squares. -/
  shape : ∀ c, N.HasShape c ∨ IsPendingCoupon N c
  /-- Every insertion has one field. -/
  field : ∀ b, ∃! c, N.kind c = .boundaryField b
  /-- Outgoing ribbons end where they should or, instead of an edge, at a waiting square. -/
  target : ∀ c i r, (N.graph.legs c true)[i]? = some (r, false) →
    N.HasTarget c i r ∨ IsEdgeBound (N.kind c) i ∧ EndsPending N r
  /-- The free ends are the starts of the ribbons of the fields. -/
  free : ∀ r e, N.graph.IsFree (r, e) ↔ e = false ∧ ∃ b, N.IsBoundaryLeg b r
  /-- The ribbons lie in the slice. -/
  slice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0
  /-- After their starts they are inside the sheet. -/
  inside : ∀ r, ∀ s ∈ Ioc (0 : ℝ) 1, (N.strand r s).1 ∈ (𝓡∂ 2).interior X.carrier
  /-- They are framed vertically. -/
  vertical : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, N.framing r s = (0, 1)
  /-- The ribbons of the fields start at their insertions. -/
  leg_start : ∀ b r, N.IsBoundaryLeg b r → N.strand r 0 = (X.bdryPt b, 0)
  /-- The shadow is a decomposition, with the waiting squares beyond the collar. -/
  decomposition : ∃ (d : X.carrier → ℝ) (π : X.carrier → X.carrier),
    IsCollar d π ∧ N.IsShiftedBoundary d π ∧ HasDiscFaces d N.shadow ∧
      ∀ c, IsPendingCoupon N c → ∀ q ∈ unitSquare, 1 < d (N.plaque c q)

variable {N}

/-- A waiting square is not of the shape of its kind. -/
theorem not_hasShape_of_isPendingCoupon {c : Fin N.graph.coupons} (h : IsPendingCoupon N c) :
    ¬ N.HasShape c := by
  rintro ⟨bot', top', ⟨hb', -⟩, e', -, -⟩
  obtain ⟨hk, bot, top, ⟨hb, -⟩, h | h⟩ := h <;>
  · have hlen := congrArg List.length (hb.symm.trans hb')
    rw [hk] at e'
    simp only [List.length_map] at hlen
    have h1 := congrArg List.length h.1
    have h2 := congrArg List.length e'
    simp [CouponKind.bottom] at h1 h2
    simp [h2] at hlen
    simp [hlen] at h1

variable [IsEmpty X.Bulk]

/-- **Without waiting squares** a nearly prescribed network is prescribed. -/
theorem IsNearlyFRS.isFRS (hN : IsNearlyFRS N) (hp : ∀ c, ¬ IsPendingCoupon N c)
    (hpos : ∀ b, IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)) (D : Double X) :
    N.IsFRS D := by
  obtain ⟨d, π, hcol, hsh, hfaces, -⟩ := hN.decomposition
  refine ⟨⟨fun c => (hN.shape c).resolve_right (hp c), fun b => isEmptyElim b,
    fun b => isEmptyElim b, hN.field, fun c i r h => (hN.target c i r h).resolve_right
      fun ⟨_, c', hc', _⟩ => hp c' hc', fun r e => (hN.free r e).trans (and_congr_right fun _ =>
      ⟨Or.inr, fun h => h.resolve_left fun ⟨p, _⟩ => isEmptyElim p⟩)⟩,
    ⟨fun r _ => ⟨hN.slice r, hN.inside r⟩,
      fun r _ _ s hs => hN.vertical r s (Ioo_subset_Icc_self hs),
      fun b r h => ⟨hN.leg_start b r h, fun hneg => absurd (hpos b) hneg⟩,
      fun p => isEmptyElim p, fun p => isEmptyElim p, fun p => isEmptyElim p,
      fun p => isEmptyElim p⟩,
    d, π, hcol, hsh, hfaces⟩

end FieldTheoryResults.RTDefect

end
