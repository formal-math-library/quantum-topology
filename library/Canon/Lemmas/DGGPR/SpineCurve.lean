/-
Closed curves off a spine without ends.
-/
import Canon.DGGPR.SpineHandlebody
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Closed curves off a spine

The complement of a spine of a handlebody without marked points retracts to the boundary surface,
and every closed curve in it is freely homotopic to its image there.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR.CobordismGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} {H : BordismB (DecoratedSurface.empty (C := C)).surface S.surface}
  {G : CobordismGraph (S := DecoratedSurface.empty) (S' := S) H}

/-- Without marked points a graph has the points of the ribbon graph without ends with its
figure. -/
theorem support_eq_of_figure_eq (hS : S.marks = ∅) {T : InManifold C H.orientation}
    (hT : T.figure = G.figure) : T.support = G.support := by
  rw [T.support_eq_figure, support, iUnion_chart_image_support_eq, ← hT, hS,
    show (DecoratedSurface.empty (C := C)).marks = ∅ from rfl]
  simp
  rfl

/-- The complement of a spine without ends retracts to the boundary surface, and its closed curves
are freely homotopic to their images. -/
theorem IsSpine.exists_retraction (hG : G.IsSpine) (hS : S.marks = ∅)
    {T : InManifold C H.orientation} (hT : T.figure = G.figure) :
    ∃ r : C(↥(T.support)ᶜ, S.surface.carrier),
      (∀ (x : ↥(T.support)ᶜ) p, (x : H.carrier) = H.outEnd p → r x = p) ∧
      ∀ μ : C(Circle, ↥(T.support)ᶜ), ∃ ν : C(Circle, ↥(T.support)ᶜ), μ.Homotopic ν ∧
        ∀ z, (ν z : H.carrier) = H.outEnd (r (μ z)) := by
  obtain ⟨-, h, hh⟩ := hG
  have hs := support_eq_of_figure_eq hS hT
  let i : C(↥(T.support)ᶜ, {x : H.carrier // x ∉ G.support}) :=
    ⟨fun x => ⟨x.1, fun hx => x.2 (hs.superset hx)⟩, by fun_prop⟩
  let j : C({x : H.carrier // x ∉ G.support}, ↥(T.support)ᶜ) :=
    ⟨fun x => ⟨x.1, fun hx => x.2 (hs.subset hx)⟩, by fun_prop⟩
  have h0 : ∀ p, H.outEnd p ∉ G.support := fun p hp => by
    have := (G.outEnd_mem_support_iff p).1 hp
    rw [hS, image_empty] at this
    exact this
  have hp0 : ∀ p : S.surface.carrier, p ∉ MarkedPoint.pt '' S.marks := fun p hp => by
    rw [hS, image_empty] at hp
    exact hp
  refine ⟨⟨fun x => (h (i x)).1.1, by fun_prop⟩, fun x p hx => ?_, fun μ => ?_⟩
  · have := hh (i x) ⟨p, hp0 p⟩ hx
    show (h (i x)).1.1 = p
    rw [this]
  · refine ⟨⟨fun z => j (h.symm ((h (i (μ z))).1, ⟨0, le_rfl, zero_lt_one⟩)), by fun_prop⟩,
      .symm ⟨⟨⟨fun q => j (h.symm ((h (i (μ q.2))).1, ⟨q.1 * (h (i (μ q.2))).2,
        mul_nonneg q.1.2.1 (h (i (μ q.2))).2.2.1, (mul_le_of_le_one_left (h (i (μ q.2))).2.2.1
          q.1.2.2).trans_lt (h (i (μ q.2))).2.2.2⟩)), by fun_prop⟩, fun z => ?_, fun z => ?_⟩⟩,
      fun z => ?_⟩
    · exact congrArg (fun t => j (h.symm ((h (i (μ z))).1, t))) (Subtype.ext (zero_mul _))
    · have e := congrArg j (h.symm_apply_apply (i (μ z)))
      exact (congrArg (fun t => j (h.symm ((h (i (μ z))).1, t))) (Subtype.ext (one_mul _))).trans e
    · exact congrArg Subtype.val (h.symm_apply_eq.2 (hh ⟨_, h0 _⟩ _ rfl).symm)

end DGGPR.CobordismGraph
