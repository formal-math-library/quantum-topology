/-
The clauses of the notion of a spine handlebody, as lemmas.
-/
import Canon.DGGPR.SpineHandlebody

/-!
# Interface of spine handlebodies

The proofs about spine bases read and build spine handlebodies through these lemmas alone.
A spine handlebody passes to every filling whose coupons have as many legs on their bases and whose
complement is again a product.

## Main results

* `SkeinStructure.GraphBasis.IsSpine.legs_bottom`.
* `SkeinStructure.GraphBasis.IsSpine.exists_homeomorph`.
* `SkeinStructure.GraphBasis.IsSpine.of_legs`,
  `SkeinStructure.GraphBasis.IsSpine.of_legs_add`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S₁ S₂ : DecoratedSurface C} {M : DecoratedCobordism DecoratedSurface.empty S}

/-- The vertices of a spine have nothing on their bottom bases. -/
theorem IsSpine.legs_bottom (hM : M.graph.IsSpine)
    (c : Fin M.graph.diagram.graph.coupons) : M.graph.diagram.graph.legs c false = [] :=
  (hM.1 c).1

/-- The complement of a spine is the product of the surface off the marks with a half open
interval, by a homeomorphism that is the identity on the surface. -/
theorem IsSpine.exists_homeomorph (hM : M.graph.IsSpine) :
    ∃ h : {x : M.toBordismB.carrier // x ∉ M.graph.support} ≃ₜ
        {p : S.surface.carrier // p ∉ MarkedPoint.pt '' S.marks} × Ico (0 : ℝ) 1,
      ∀ x p, x.1 = M.toBordismB.outEnd p.1 → h x = (p, ⟨0, le_rfl, zero_lt_one⟩) :=
  hM.2

/-- A filling is a spine handlebody when its coupons have empty bottom bases and at most three legs
and its complement is a product. -/
theorem IsSpine.intro
    (hbottom : ∀ c, M.graph.diagram.graph.legs c false = [])
    (htop : ∀ c, (M.graph.diagram.graph.legs c true).length ≤ 3)
    (h : ∃ h : {x : M.toBordismB.carrier // x ∉ M.graph.support} ≃ₜ
        {p : S.surface.carrier // p ∉ MarkedPoint.pt '' S.marks} × Ico (0 : ℝ) 1,
      ∀ x p, x.1 = M.toBordismB.outEnd p.1 → h x = (p, ⟨0, le_rfl, zero_lt_one⟩)) :
    M.graph.IsSpine :=
  ⟨fun c => ⟨hbottom c, htop c⟩, h⟩

/-- **Transfer.** A filling is a spine handlebody when each of its coupons has as many legs on
either base as a coupon of a given spine and its complement is a product. -/
theorem IsSpine.of_legs {M₁ : DecoratedCobordism DecoratedSurface.empty S₁}
    (h₁ : M₁.graph.IsSpine)
    (hlegs : ∀ c, ∃ c', ∀ top, (M.graph.diagram.graph.legs c top).length =
      (M₁.graph.diagram.graph.legs c' top).length)
    (h : ∃ h : {x : M.toBordismB.carrier // x ∉ M.graph.support} ≃ₜ
        {p : S.surface.carrier // p ∉ MarkedPoint.pt '' S.marks} × Ico (0 : ℝ) 1,
      ∀ x p, x.1 = M.toBordismB.outEnd p.1 → h x = (p, ⟨0, le_rfl, zero_lt_one⟩)) :
    M.graph.IsSpine := by
  refine ⟨fun c => ?_, h⟩
  obtain ⟨c', e⟩ := hlegs c
  exact ⟨List.length_eq_zero_iff.1 ((e false).trans (List.length_eq_zero_iff.2 (h₁.1 c').1)),
    (e true).le.trans (h₁.1 c').2⟩

/-- **Transfer from two spines.** A filling is a spine handlebody when each of its coupons has as
many legs on either base as a coupon of one of two given spines and its complement is a product. -/
theorem IsSpine.of_legs_add {M₁ : DecoratedCobordism DecoratedSurface.empty S₁}
    (h₁ : M₁.graph.IsSpine) {M₂ : DecoratedCobordism DecoratedSurface.empty S₂}
    (h₂ : M₂.graph.IsSpine)
    (hlegs : ∀ c, (∃ c', ∀ top, (M.graph.diagram.graph.legs c top).length =
        (M₁.graph.diagram.graph.legs c' top).length) ∨
      ∃ c', ∀ top, (M.graph.diagram.graph.legs c top).length =
        (M₂.graph.diagram.graph.legs c' top).length)
    (h : ∃ h : {x : M.toBordismB.carrier // x ∉ M.graph.support} ≃ₜ
        {p : S.surface.carrier // p ∉ MarkedPoint.pt '' S.marks} × Ico (0 : ℝ) 1,
      ∀ x p, x.1 = M.toBordismB.outEnd p.1 → h x = (p, ⟨0, le_rfl, zero_lt_one⟩)) :
    M.graph.IsSpine := by
  refine ⟨fun c => ?_, h⟩
  rcases hlegs c with ⟨c', e⟩ | ⟨c', e⟩
  · exact ⟨List.length_eq_zero_iff.1 ((e false).trans (List.length_eq_zero_iff.2 (h₁.1 c').1)),
      (e true).le.trans (h₁.1 c').2⟩
  · exact ⟨List.length_eq_zero_iff.1 ((e false).trans (List.length_eq_zero_iff.2 (h₂.1 c').1)),
      (e true).le.trans (h₂.1 c').2⟩

end SkeinStructure.GraphBasis

end
