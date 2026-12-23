import Canon.Lemmas.RibbonGraph.LegDirection

/-!
# The colour of a coupon in terms of directions in space

The colour of a coupon is a morphism between tensor products of the colours of the attached ribbons
or of their duals, according to the directions of the ribbons.  The library reads these directions
off from the record of attachments.  Here they are compared with the picture: in a diagram a ribbon
counts as directed upwards at a coupon when it crosses the base of the coupon upwards, and ribbons
that come straight from points of the boundary count with the directions of these points.

## Main results

* `Checks.RibbonGraph.baseColour_eq`: the object on a base of a coupon, from the velocities of the
  attached ribbons.
* `Checks.RibbonGraph.baseColour_eq_of_points`, `Checks.RibbonGraph.exists_hom_of_points`: a coupon
  between points of the two boundaries is coloured by a morphism from the tensor product of the
  directed colours of the lower points to that of the upper ones.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe v u

namespace Checks.RibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The ribbon with the base `b` attached to the base `top` of the coupon `c` of a diagram runs
upwards there: its velocity, in the direction of the ribbon, crosses the base of the coupon from
the side below it to the side above it, where the coupon goes up from its bottom base to its top
base. -/
def RunsUp (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool)
    (b : Fin D.graph.ribbons × Bool) : Prop :=
  ∃ x ∈ Ioo (0 : ℝ) 1, D.strand b.1 (level b.2) = D.plaque c (x, level top) ∧
    ∃ a : ℝ, ∃ k > (0 : ℝ), outward (D.graph.dir b.1) • deriv (D.strand b.1) (level b.2) =
      a • fderiv ℝ (D.plaque c) (x, level top) (1, 0) +
        k • fderiv ℝ (D.plaque c) (x, level top) (0, 1)

/-- The ribbons that run upwards at a coupon of a diagram are those that the record of attachments
counts as directed upwards. -/
theorem runsUp_iff (D : Diagram A B) {c : Fin D.graph.coupons} {top : Bool}
    {b : Fin D.graph.ribbons × Bool} (hb : b ∈ D.graph.legs c top) :
    RunsUp D c top b ↔ D.graph.upward b (!top) = true := by
  obtain ⟨x, hx, hp, ⟨a, k, hk, hv⟩, -⟩ := D.exists_isLegAt hb
  have hv' : outward (D.graph.dir b.1) • deriv (D.strand b.1) (level b.2) =
      (-(outward (D.graph.dir b.1) * outward b.2) * a) •
          fderiv ℝ (D.plaque c) (x, level top) (1, 0) +
        (-(outward (D.graph.dir b.1) * outward b.2 * outward top) * k) •
          fderiv ℝ (D.plaque c) (x, level top) (0, 1) := by
    have h1 : outward b.2 * outward b.2 = 1 := by cases b.2 <;> simp [outward]
    have h2 : outward (D.graph.dir b.1) =
        -(outward (D.graph.dir b.1) * outward b.2) * -outward b.2 := by
      linear_combination (-outward (D.graph.dir b.1)) * h1
    rw [h2, ← smul_smul, hv, smul_add, smul_smul, smul_smul, ← h2]
    congr 2
    ring
  have hs : D.graph.upward b (!top) = true ↔
      0 < -(outward (D.graph.dir b.1) * outward b.2 * outward top) * k := by
    rw [mul_pos_iff_of_pos_right hk]
    unfold upward
    cases top <;> cases b.2 <;> cases D.graph.dir b.1 <;> simp [outward]
  rw [hs]
  constructor
  · rintro ⟨x', hx', hp', a', k', hk', h'⟩
    obtain rfl : x = x' := congrArg Prod.fst (D.plaque_injective c c _ _
      (Diagram.mem_unitSquare_level hx top) (Diagram.mem_unitSquare_level hx' top)
      (hp.symm.trans hp')).2
    rw [hv', ← Diagram.fderiv_apply_eq_add (x, level top) (_, _),
      ← Diagram.fderiv_apply_eq_add (x, level top) (a', k')] at h'
    have h2 := D.plaque_immersion c _ (Diagram.mem_unitSquare_level hx top) h'
    exact (congrArg Prod.snd h2).trans_gt hk'
  · exact fun h => ⟨x, hx, hp, -(outward (D.graph.dir b.1) * outward b.2) * a,
      -(outward (D.graph.dir b.1) * outward b.2 * outward top) * k, h, hv'⟩

open Classical in
/-- The object on a base of a coupon of a diagram is the tensor product, over the ribbons attached
to it in their order, of the colours of those that run upwards there and of the duals of the
colours of those that run downwards. -/
theorem baseColour_eq (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool) :
    D.graph.baseColour D.colouring.ribbon c top =
      tensorList ((D.graph.legs c top).map fun b =>
        if RunsUp D c top b then D.colouring.ribbon b.1 else (D.colouring.ribbon b.1)ᘁ) :=
  congrArg tensorList (List.map_congr_left fun b hb => by
    simp only [legColour, runsUp_iff D hb])

/-- A ribbon that joins a base of a coupon to a point of the boundary contributes the colour of that
point, with its direction when the ribbon goes on from the bottom face of the cube to a bottom base
or from a top base to the top face, and with the opposite direction when it turns back. -/
theorem legColour_eq (D : Diagram A B) {r : Fin D.graph.ribbons} {e : Bool} (top top' : Bool)
    (hf : D.graph.IsFree (r, !e)) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (if top' then B else A).pts)
    (hp : D.strand r (level !e) = (a.1.1, a.1.2, level top')) :
    D.graph.legColour D.colouring.ribbon (!top) (r, e) =
      if a.2.2.2 == (top' == top) then a.2.2.1 else (a.2.2.1)ᘁ := by
  obtain ⟨t, a', ha', hc, hd, hv, -⟩ := D.free_end (r, !e) hf
  have h1 := hp.symm.trans hv
  obtain rfl := Diagram.level_inj (congrArg (fun p => p.2.2) h1)
  obtain rfl : a = a' := (if top' then B else A).position_injective a ha a' ha'
    (Prod.ext (congrArg (fun p => p.1) h1) (congrArg (fun p => p.2.1) h1))
  rw [← hc, hd]
  unfold legColour upward
  cases top <;> cases top' <;> cases e <;> cases D.graph.dir r <;> rfl

/-- If all ribbons at a base of a coupon come straight from points of the boundary, those at the
bottom base from the bottom face of the cube and those at the top base from the top face, then the
object on that base is the tensor product of the colours of these points or their duals, according
to their directions. -/
theorem baseColour_eq_of_points (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool)
    (a : Fin D.graph.ribbons × Bool → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
    (h : ∀ b ∈ D.graph.legs c top, D.graph.IsFree (b.1, !b.2) ∧
      a b ∈ (if top then B else A).pts ∧
      D.strand b.1 (level !b.2) = ((a b).1.1, (a b).1.2, level top)) :
    D.graph.baseColour D.colouring.ribbon c top =
      tensorList ((D.graph.legs c top).map fun b =>
        if (a b).2.2.2 then (a b).2.2.1 else ((a b).2.2.1)ᘁ) :=
  congrArg tensorList (List.map_congr_left fun b hb => by
    obtain ⟨h1, h2, h3⟩ := h b hb
    simpa using legColour_eq D top top h1 h2 h3)

/-- A coupon whose ribbons all come straight from points of the boundary is coloured by a morphism
from the tensor product of the directed colours of the points below it to that of the points above
it. -/
theorem exists_hom_of_points (D : Diagram A B) (c : Fin D.graph.coupons)
    (a : Fin D.graph.ribbons × Bool → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
    (h : ∀ top, ∀ b ∈ D.graph.legs c top, D.graph.IsFree (b.1, !b.2) ∧
      a b ∈ (if top then B else A).pts ∧
      D.strand b.1 (level !b.2) = ((a b).1.1, (a b).1.2, level top)) :
    ∃ f : tensorList ((D.graph.legs c false).map fun b =>
          if (a b).2.2.2 then (a b).2.2.1 else ((a b).2.2.1)ᘁ) ⟶
        tensorList ((D.graph.legs c true).map fun b =>
          if (a b).2.2.2 then (a b).2.2.1 else ((a b).2.2.1)ᘁ),
      Arrow.mk (D.colouring.coupon c) = Arrow.mk f := by
  rw [← baseColour_eq_of_points D c false a (h false),
    ← baseColour_eq_of_points D c true a (h true)]
  exact ⟨_, rfl⟩

end Checks.RibbonGraph
