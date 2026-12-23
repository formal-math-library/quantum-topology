/-
The filled dual graph follows the prescription.
-/
import Canon.DefectTQFT.RTDefect.Proofs.DualDrawing.FlatPrescription
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.FilledFaces
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.SiteData

/-!
# The filled dual graph follows the prescription

With the fragments in all sites every coupon is a vertex or an edge and every ribbon runs from a
vertex into an edge, so if the faces are discs, the flat graph gives networks of the prescription
on every sheet without insertions.

## Main results

* `FieldTheoryResults.RTDefect.siteData_coupon_cases`: the rectangles of the fragments.
* `FieldTheoryResults.RTDefect.exists_kind_isFRS`: the filled graph follows the prescription.

This file is a lemma library.
-/

open Set CategoryTheory MonoidalCategory DefectTQFT.RTDefect DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

/-- The rectangles of the fragments are vertices and edges. -/
theorem siteData_coupon_cases {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C)
    [FrobeniusObj A] (pos : Bool) (c : (siteData A true pos).Coupon) :
    ((siteData A true pos).below c = [] ∧ ((siteData A true pos).above c).length = 3 ∧
        Arrow.mk ((siteData A true pos).morph c) = Arrow.mk (vertexMorphism A)) ∨
      (((siteData A true pos).below c).length = 2 ∧ (siteData A true pos).above c = [] ∧
        Arrow.mk ((siteData A true pos).morph c) = Arrow.mk (edgeMorphism A)) := by
  cases pos <;> cases c <;>
    first
      | exact Or.inl ⟨rfl, rfl, rfl⟩
      | exact Or.inr ⟨rfl, rfl, rfl⟩

/-- The rectangles of a fragment are joined to its vertex by ribbons. -/
theorem exists_centre_siteData {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C)
    [FrobeniusObj A] (pos : Bool) :
    ∃ c₀, ∀ c, c = c₀ ∨ ∃ r,
      (r ∈ (siteData A true pos).below c₀ ∨ r ∈ (siteData A true pos).above c₀) ∧
        (r ∈ (siteData A true pos).below c ∨ r ∈ (siteData A true pos).above c) := by
  cases pos
  · refine ⟨MulCoupon.fan, fun c => ?_⟩
    cases c
    · exact Or.inl rfl
    · exact Or.inr ⟨MulRibbon.fanLeft, by simp [siteData], by simp [siteData]⟩
    · exact Or.inr ⟨MulRibbon.fanRight, by simp [siteData], by simp [siteData]⟩
  · refine ⟨ComulCoupon.fan, fun c => ?_⟩
    cases c
    · exact Or.inl rfl
    · exact Or.inr ⟨ComulRibbon.fanLeft, by simp [siteData], by simp [siteData]⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  [IsEmpty X.Bulk] [IsEmpty X.Bdry] {F : BordismB.ClosedOrientedManifold 2} {E S : Type}
  [Finite E] [Finite S] {L : LegSystem F E S} (R : L.Filling A)

/-- **A filling by the fragments with disc faces follows the prescription.** -/
theorem exists_kind_isFRS (hdata : ∀ t, ∃ pos, R.data t = siteData A true pos)
    (hface : ∀ x ∉ R.shadow, Nonempty (connectedComponentIn R.shadowᶜ x ≃ₜ ℝ × ℝ))
    (e : F.carrier ≃ₘ⟮𝓡 2, 𝓡∂ 2⟯ X.carrier)
    (he : ∀ x, F.orientation.PreservesAt X.orientation e x) :
    ∃ kind, ∀ D : Double X, (R.flatGraph.toNetwork e he kind).IsFRS D := by
  classical
  have hcase : ∀ t d, ((R.data t).below d = [] ∧ ((R.data t).above d).length = 3 ∧
        Arrow.mk ((R.data t).morph d) = Arrow.mk (vertexMorphism A)) ∨
      (((R.data t).below d).length = 2 ∧ (R.data t).above d = [] ∧
        Arrow.mk ((R.data t).morph d) = Arrow.mk (edgeMorphism A)) := fun t => by
    obtain ⟨pos, h⟩ := hdata t
    rw [h]
    exact siteData_coupon_cases A pos
  let kind : Fin R.flatGraph.graph.coupons → CouponKind X := fun c =>
    if R.flatGraph.graph.legs c false = [] then .vertex else .edge
  refine ⟨kind, fun D => FlatGraph.isFRS_toNetwork R.flatGraph e he kind (fun c => ?_) (fun c => ?_)
    (fun c r _ => ?_) ?_ D⟩
  · by_cases h : R.flatGraph.graph.legs c false = []
    exacts [Or.inl (if_pos h), Or.inr (if_neg h)]
  · revert c
    intro (c : Fin (Nat.card R.Block))
    set b := R.blockNo.symm c with hb
    let side : Bool → List (Fin (Nat.card R.Strand)) := fun top =>
      (R.legPieces b top).map fun p => R.strandNo (R.strandOf p)
    have hlegs : ∀ top, R.flatGraph.graph.legs c top = (side top).map fun r => (r, !top) :=
      fun top => (R.legs_flatGraph c top).trans (by simp only [side, List.map_map]; rfl)
    have hslen : ∀ top, (side top).length =
        (if top then (R.data b.1).above b.2 else (R.data b.1).below b.2).length := fun top => by
      simp [side, LegSystem.Filling.legPieces]
    have hlen : ∀ top, (R.flatGraph.graph.legs c top).length =
        (if top then (R.data b.1).above b.2 else (R.data b.1).below b.2).length := fun top =>
      (congrArg List.length (hlegs top)).trans ((List.length_map _).trans (hslen top))
    have hcol : ∀ top, (side top).map R.flatGraph.colouring.ribbon =
        List.replicate (side top).length A := fun top => List.map_const'
    refine ⟨side false, side true, ⟨hlegs false, hlegs true⟩, ?_⟩
    rcases hcase b.1 b.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hk : kind c = .vertex := if_pos (List.length_eq_zero_iff.1
        ((hlen false).trans (congrArg List.length h1)))
      change (side false).map R.flatGraph.colouring.ribbon = (kind c).bottom ∧
        (side true).map R.flatGraph.colouring.ribbon = (kind c).top ∧
          Arrow.mk (R.flatGraph.colouring.coupon c) = (kind c).morphism
      rw [hk, hcol, hcol, hslen, hslen, if_neg Bool.false_ne_true, if_pos rfl, h1, h2]
      exact ⟨rfl, rfl, (R.coupon_flatGraph c).trans (hb ▸ h3)⟩
    · have hk : kind c = .edge := if_neg fun h => by
        have h' : 0 = ((R.data b.1).below b.2).length :=
          (congrArg List.length h).symm.trans (hlen false)
        omega
      change (side false).map R.flatGraph.colouring.ribbon = (kind c).bottom ∧
        (side true).map R.flatGraph.colouring.ribbon = (kind c).top ∧
          Arrow.mk (R.flatGraph.colouring.coupon c) = (kind c).morphism
      rw [hk, hcol, hcol, hslen, hslen, if_neg Bool.false_ne_true, if_pos rfl, h1, h2]
      exact ⟨rfl, rfl, (R.coupon_flatGraph c).trans (hb ▸ h3)⟩
  · obtain ⟨c', top, hr⟩ := R.flatGraph.attached r true
    obtain ⟨p, -, hp⟩ := R.mem_legs hr
    obtain rfl : top = false := by
      have h : true = !top := congrArg Prod.snd hp
      cases top
      · rfl
      · exact Bool.noConfusion h
    exact ⟨c', if_neg (List.ne_nil_of_mem hr), hr⟩
  · rw [← R.shadow_eq]
    exact hface

end FieldTheoryResults.RTDefect

end
