/-
The fragments of a network which is placed on a triangulation.
-/
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Ribbons

/-!
# Placed networks are put together by the rules

The fragments which are placed on a triangulation are joined by the rules of the prescription: half
edges end at edges, ribbons of modules run from one vertex on the boundary to the next.

## Main results

* `DefectTQFT.FRS.DualTriangulation.Placement.isAssembled`
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

universe w v u

namespace DefectTQFT.FRS.DualTriangulation.Placement

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {D : Double X} {T : DualTriangulation X} (P : T.Placement N D)

include P

/-- The coupon at which a ribbon ends is determined by it. -/
theorem coupon_unique {c c' : Fin N.graph.coupons} {i t t' : Bool} {y : T.Band}
    (h : (P.ribbon y, i) ∈ N.graph.legs c t) (h' : (P.ribbon y, i) ∈ N.graph.legs c' t') :
    c = c' := by
  by_contra hne
  exact N.graph.legs_disjoint c t c' t' (fun e => hne (Prod.mk.inj e).1) h h'

/-- A half edge ends at its edge. -/
theorem endsAtEdge (h : T.Inner × Bool) : N.EndsAtEdge (P.ribbon (.half h.1 h.2)) := by
  obtain ⟨c, S, bot, top, hF, hL, hy⟩ := P.exists_coupon_bottom (.half h.1 h.2)
  refine ⟨c, ?_, by rw [hL.1]; simpa using hy⟩
  generalize N.kind c = κ at hF
  cases hF <;> simp_all

/-- The ribbon inside the fragment of a bulk insertion ends at its field. -/
theorem endsAtBulk (b : X.Bulk) : N.EndsAtBulk b (P.ribbon (.link b)) := by
  obtain ⟨c, S, bot, top, hF, hL, hy⟩ := P.exists_coupon_bottom (.link b)
  refine ⟨c, ?_, (P.getElem?_legs hL 1 _).2 ?_⟩ <;> generalize N.kind c = κ at hF <;>
    cases hF <;> simp_all

/-- **The fragments are put together by the rules.** -/
theorem isAssembled : N.IsAssembled := by
  refine ⟨P.shape, fun b => ?_, fun b => ?_, fun b => ?_, fun c i r hr => ?_, fun r i => ?_⟩
  · obtain ⟨c, hc, hr⟩ := P.endsAtBulk b
    refine ⟨c, hc, fun c' hc' => ?_⟩
    obtain ⟨S, bot, top, hF, hL, -⟩ := P.fragment c'
    rw [hc'] at hF
    cases hF
    exact P.coupon_unique (i := true) (y := .link b) (t := false) (by simp [hL.1])
      (List.mem_of_getElem? hr)
  · obtain ⟨c, S, bot, top, hF, hL, hy⟩ := P.exists_coupon (y := .link b) (i := false)
      (by simp [P.free])
    have hk : N.kind c = .pair b := by
      generalize N.kind c = κ at hF
      cases hF <;> simp_all
    refine ⟨c, hk, fun c' hc' => ?_⟩
    obtain ⟨S', bot', top', hF', hL', -⟩ := P.fragment c'
    rw [hc'] at hF'
    cases hF'
    exact P.coupon_unique (i := false) (y := .link b) (t := true) (by simp [hL'.2])
      (by rw [hL.2]; simpa using hy)
  · obtain ⟨c, hc, hr⟩ := P.isBoundaryLeg_iff.2 (rfl : Band.leg b = .leg b)
    refine ⟨c, hc, fun c' hc' => ?_⟩
    obtain ⟨S, bot, top, hF, hL, -⟩ := P.fragment c'
    rw [hc'] at hF
    cases hF
    exact P.coupon_unique (i := true) (y := .leg b) (t := false) (by simp [hL.1])
      (List.mem_of_getElem? hr)
  · obtain ⟨S, bot, top, hF, hL, -⟩ := P.fragment c
    rw [hL.2] at hr
    unfold Network.HasTarget
    generalize N.kind c = κ at hF
    have hmod : ∀ e, N.EndsAsModule (P.ribbon (.module e)) := fun e => P.endsAsModule_iff.2 ⟨e, rfl⟩
    cases hF with
    | vertex h₁ h₂ h₃ =>
      match i, hr with
      | 0, hr => simp at hr; exact hr ▸ P.endsAtEdge h₁
      | 1, hr => simp at hr; exact hr ▸ P.endsAtEdge h₂
      | 2, hr => simp at hr; exact hr ▸ P.endsAtEdge h₃
      | _ + 3, hr => simp at hr
    | edge e j => simp at hr
    | boundaryVertex x h hx g g' =>
      match i, hr with
      | 0, hr => simp at hr; exact hr ▸ P.endsAtEdge h
      | 1, hr => simp at hr; exact hr ▸ hmod g'.1
      | _ + 2, hr => simp at hr
    | boundaryField b g g' =>
      match i, hr with
      | 0, hr => simp at hr; exact hr ▸ hmod g'.1
      | _ + 1, hr => simp at hr
    | pair b =>
      match i, hr with
      | 0, hr => simp at hr; exact hr ▸ P.endsAtBulk b
      | 1, hr => simp at hr; exact hr ▸ P.endsAtEdge (T.behind b)
      | _ + 2, hr => simp at hr
    | bulkField b =>
      match i, hr with
      | 0, hr => simp at hr; exact hr ▸ P.endsAtEdge (T.ahead b)
      | _ + 1, hr => simp at hr
  · obtain ⟨y, rfl⟩ := P.ribbon.surjective r
    rw [P.free]
    simp only [P.isVertical_iff, P.isBoundaryLeg_iff]

end DefectTQFT.FRS.DualTriangulation.Placement

end
