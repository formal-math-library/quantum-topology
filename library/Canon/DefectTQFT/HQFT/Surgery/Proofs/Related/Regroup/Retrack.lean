/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.Moved

/-!
# Fillings with tracks of the same classes

Tracks with the classes of the tracks of a coloured graph colour it with the same degrees, colours
and elements, and the surgery presentations of the filling are presentations of the new one.

## Main definitions

* `ShortProofs.SurgeryHQFT.retrackedColouring`: the colouring with other tracks.
* `ShortProofs.SurgeryHQFT.retrackedFilling`: the filling with other tracks.

## Main results

* `ShortProofs.SurgeryHQFT.exists_presentation_retracked`: presentations with the same value.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT (mapDegree)

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} [PathConnectedSpace X]

/-- A colouring with other tracks of the same classes. -/
def retrackedColouring {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {g : C(↥Γ.supportᶜ, X)}
    (u : Colouring S φ Γ g) (A : ∀ a, Path x (g (Γ.arcBase a)))
    (T : ∀ c, Path x (g (Γ.couponBase c)))
    (hA : ∀ (γ : ∀ z, Path x z) a, pathClass φ γ (A a) = pathClass φ γ (u.arcTrack a))
    (hT : ∀ (γ : ∀ z, Path x z) c, pathClass φ γ (T c) = pathClass φ γ (u.couponTrack c)) :
    Colouring S φ Γ g where
  arcTrack := A
  couponTrack := T
  degree := u.degree
  degree_eq a := by
    obtain ⟨γ, hγ⟩ := exists_tethers (x := x)
    refine ⟨_, (armCurve a).map g.continuous, (meridianCurve a).map g.continuous,
      fun s => ⟨(armCurve a s).2, rfl⟩, fun s => ⟨(meridianCurve a s).2, rfl⟩, ?_⟩
    rw [← trackDegree_colouring u γ hγ a, trackDegree_eq g _ γ hγ]
    show trackDegree φ g A a = _
    rw [trackDegree_eq g _ γ hγ, hA]
  colour := u.colour
  colour_mem := u.colour_mem
  inElem := u.inElem
  inElem_eq c i := by
    obtain ⟨γ, hγ⟩ := exists_tethers (x := x)
    refine ⟨(inCurve c i).map g.continuous, fun s => ⟨(inCurve c i s).2, rfl⟩, ?_⟩
    rw [← trackIn_colouring u γ hγ c i, trackIn_eq g _ _ γ hγ]
    show trackIn φ g A T c i = _
    rw [trackIn_eq g _ _ γ hγ, hA, hT]
  outElem := u.outElem
  outElem_eq c j := by
    obtain ⟨γ, hγ⟩ := exists_tethers (x := x)
    refine ⟨_, (outCurve c j).map g.continuous, (arcCurve c j).map g.continuous,
      fun s => ⟨(outCurve c j s).2, rfl⟩, fun s => ⟨(arcCurve c j s).2, rfl⟩, ?_⟩
    rw [← trackOut_colouring u γ hγ c j, trackOut_eq g _ _ γ hγ c j rfl]
    show trackOut φ g A T c j = _
    rw [trackOut_eq g _ _ γ hγ c j rfl, hA, hT]
  hom := u.hom

variable (P : Filling S φ) (A : ∀ a, Path x (P.map (P.graph.arcBase a)))
  (T : ∀ c, Path x (P.map (P.graph.couponBase c)))
  (hA : ∀ (γ : ∀ z, Path x z) a, pathClass φ γ (A a) = pathClass φ γ (P.colouring.arcTrack a))
  (hT : ∀ (γ : ∀ z, Path x z) c, pathClass φ γ (T c) = pathClass φ γ (P.colouring.couponTrack c))

/-- The filling with other tracks of the same classes. -/
@[reducible] def retrackedFilling : Filling S φ where
  bare := P.bare
  isEmpty₀ := P.isEmpty₀
  graph := P.graph
  map := P.map
  map_basepoint := P.map_basepoint
  colouring := retrackedColouring P.colouring A T hA hT

/-- The slots of the coupons do not depend on the tracks. -/
theorem firstSlot_retracked {α : Type*} (L : List (Fin P.graph.coupons ⊕ α))
    (c : Fin P.graph.coupons) :
    (retrackedFilling P A T hA hT).firstSlot L c = P.firstSlot L c := by
  induction L with
  | nil => rfl
  | cons a r ih =>
    cases a with
    | inl c' =>
      show (if c' = c then 0 else _) = if c' = c then 0 else _
      rw [ih]
    | inr b =>
      show 1 + _ = 1 + _
      rw [ih]

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **A retracked filling has the presentations of the filling**, with the same link, signature
and value. -/
theorem exists_presentation_retracked
    (Q : SurgeryPresentation (retrackedFilling P A T hA hT)) :
    ∃ Q' : SurgeryPresentation P, Q'.components = Q.components ∧
      linkSignature Q' = linkSignature Q ∧
      ∀ (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a i, S.grading.component a (R a i)),
        Q'.value D N R hR = Q.value D N R hR := by
  obtain ⟨γ, hγ⟩ := exists_tethers (x := x)
  have hshift : ∀ c, ∃ p : Path x (Q.viewed (P.graph.couponBase c)),
      LiesAlong Q.viewed (fun s => Q.surgery (Knot.stereoInv (spacePoint Q.slots
        ((((retrackedFilling P A T hA hT).firstSlot Q.segments c : ℝ) - 3 / 8 +
          ((P.graph.size c : ℝ) - 1 / 4) / 2 : ℝ) -
            (1 - 7 / 8 * s : ℝ) * Complex.I) 0))) p ∧
      φ (FundamentalGroup.Concat.mk ((p.trans
        (Q.homotopy.evalAt (P.graph.couponBase c)).symm).trans
          (P.colouring.couponTrack c).symm)) = Q.shift c := fun c => by
    obtain ⟨p, hp, he⟩ := Q.shift_eq c
    refine ⟨p, hp, ?_⟩
    rw [pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_symm,
      pathClass_symm] at he ⊢
    rw [← he, ← hT γ c]
    rfl
  refine ⟨{
    slots := Q.slots
    components := Q.components
    word := Q.word
    segments := Q.segments
    segments_perm := Q.segments_perm
    shift := Q.shift
    linkDegree := Q.linkDegree
    length_eq := Q.length_eq
    row_eq := Q.row_eq
    slot := Q.slot
    slot_eq := fun a => by rw [← firstSlot_retracked P A T hA hT]; exact Q.slot_eq a
    turns := Q.turns
    turns_pos := Q.turns_pos
    turns_end := Q.turns_end
    turns_between := Q.turns_between
    componentSlot := Q.componentSlot
    componentSlot_label := Q.componentSlot_label
    componentSlot_unique := Q.componentSlot_unique
    cover := Q.cover
    link := Q.link
    link_eq := Q.link_eq
    tube := Q.tube
    framing_eq := Q.framing_eq
    surgery := Q.surgery
    isSurgeryMap := Q.isSurgeryMap
    coupon_eq := fun c q hq => by
      rw [← firstSlot_retracked P A T hA hT]; exact Q.coupon_eq c q hq
    arc_eq := Q.arc_eq
    viewed := Q.viewed
    homotopy := Q.homotopy
    viewed_high := Q.viewed_high
    meridian := Q.meridian
    shift_eq := fun c => by rw [← firstSlot_retracked P A T hA hT]; exact hshift c },
    rfl, rfl, fun D N R hR => rfl⟩

end ShortProofs.SurgeryHQFT

end
