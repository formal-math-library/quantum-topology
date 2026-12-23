/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExtendedFilling
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.BandTracks

/-!
# Fillings with the map moved by a homotopy

The tracks of a coloured graph, followed by the paths of a homotopy of the map on the complement,
colour the graph with the same degrees, colours and elements for the other map.  The surgery
presentations of the filling are presentations of the moved one, with the same data.

## Main definitions

* `ShortProofs.SurgeryHQFT.movedColouring`: the colouring with moved tracks.
* `ShortProofs.SurgeryHQFT.movedFilling`: the filling with the moved map.

## Main results

* `ShortProofs.SurgeryHQFT.trackDegree_colouring`, `trackIn_colouring`, `trackOut_colouring`: a
  colouring has the degrees and elements of its tracks.
* `ShortProofs.SurgeryHQFT.exists_presentation_moved`: presentations with the same value.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT (PathDegree mapDegree)
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Paths from the base point to all points, constant at the base point. -/
theorem exists_tethers [PathConnectedSpace X] :
    ∃ γ : ∀ z : X, Path x z, γ x = Path.refl x := by
  classical
  exact ⟨Function.update (fun z => PathConnectedSpace.somePath x z) x (Path.refl x),
    Function.update_self _ _ _⟩

section Graph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {g g' : C(↥Γ.supportᶜ, X)}
  (u : Colouring S φ Γ g) (γ : ∀ z, Path x z) (hγ : γ x = Path.refl x)

include hγ in
/-- A colouring has the degrees of its tracks. -/
theorem trackDegree_colouring (a : Γ.Arc) : trackDegree φ g u.arcTrack a = u.degree a := by
  obtain ⟨y, p, l, hp, hl, hφ⟩ := u.degree_eq a
  rw [trackDegree_eq g _ γ hγ, ← hφ, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans,
    pathClass_trans, pathClass_trans, pathClass_symm, pathClass_symm,
    pathClass_eq_deg_of_liesAlong φ γ hp (armCurve a) fun _ => rfl,
    pathClass_eq_deg_of_liesAlong φ γ hl (meridianCurve a) fun _ => rfl]

include hγ in
/-- A colouring has the elements of its tracks at the inputs. -/
theorem trackIn_colouring (c : Fin Γ.coupons) (i : Fin (Γ.size c)) :
    trackIn φ g u.arcTrack u.couponTrack c i = u.inElem c i := by
  obtain ⟨p, hp, hφ⟩ := u.inElem_eq c i
  rw [trackIn_eq g _ _ γ hγ, ← hφ, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans,
    pathClass_symm, pathClass_eq_deg_of_liesAlong φ γ hp (inCurve c i) fun _ => rfl]

include hγ in
/-- A colouring has the elements of its tracks at the outputs. -/
theorem trackOut_colouring (c : Fin Γ.coupons) (j : Fin (Γ.size c)) :
    trackOut φ g u.arcTrack u.couponTrack c j = u.outElem c j := by
  obtain ⟨y, p, q, hp, hq, hφ⟩ := u.outElem_eq c j
  rw [trackOut_eq g _ _ γ hγ c j rfl, ← hφ, pathClass_of_loop φ γ hγ, pathClass_trans,
    pathClass_trans, pathClass_trans, pathClass_symm,
    pathClass_eq_deg_of_liesAlong φ γ hp (outCurve c j) fun _ => rfl,
    pathClass_eq_deg_of_liesAlong φ γ hq (upCurve (Γ.perm.symm ⟨c, j⟩)) fun _ => rfl]

/-- The degree of a path for the moved map. -/
theorem deg_moved (H : g.Homotopy g') {a b : ↥Γ.supportᶜ} (p : Path a b) :
    (mapDegree φ γ g').deg p =
      (pathClass φ γ (H.evalAt a))⁻¹ * (mapDegree φ γ g).deg p * pathClass φ γ (H.evalAt b) := by
  rw [mul_assoc, mapDegree_mul_evalAt φ γ H p, inv_mul_cancel_left]

include hγ in
/-- Tracks followed by the homotopy give the same degrees. -/
theorem trackDegree_moved (H : g.Homotopy g') (a : Γ.Arc) :
    trackDegree φ g' (fun a => (u.arcTrack a).trans (H.evalAt (Γ.arcBase a))) a = u.degree a := by
  rw [← trackDegree_colouring u γ hγ, trackDegree_eq g' _ γ hγ, trackDegree_eq g _ γ hγ,
    pathClass_trans, deg_moved γ H, deg_moved γ H]
  group

include hγ in
/-- Tracks followed by the homotopy give the same elements at the inputs. -/
theorem trackIn_moved (H : g.Homotopy g') (c : Fin Γ.coupons) (i : Fin (Γ.size c)) :
    trackIn φ g' (fun a => (u.arcTrack a).trans (H.evalAt (Γ.arcBase a)))
      (fun c => (u.couponTrack c).trans (H.evalAt (Γ.couponBase c))) c i = u.inElem c i := by
  rw [← trackIn_colouring u γ hγ, trackIn_eq g' _ _ γ hγ, trackIn_eq g _ _ γ hγ,
    pathClass_trans, pathClass_trans, deg_moved γ H]
  group

include hγ in
/-- Tracks followed by the homotopy give the same elements at the outputs. -/
theorem trackOut_moved (H : g.Homotopy g') (c : Fin Γ.coupons) (j : Fin (Γ.size c)) :
    trackOut φ g' (fun a => (u.arcTrack a).trans (H.evalAt (Γ.arcBase a)))
      (fun c => (u.couponTrack c).trans (H.evalAt (Γ.couponBase c))) c j = u.outElem c j := by
  rw [← trackOut_colouring u γ hγ, trackOut_eq g' _ _ γ hγ c j rfl, trackOut_eq g _ _ γ hγ c j rfl,
    pathClass_trans, pathClass_trans, deg_moved γ H, deg_moved γ H]
  simp only [outMiddle]
  group

end Graph

variable [PathConnectedSpace X]

/-- A colouring with the tracks followed by a homotopy of the map. -/
def movedColouring {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {g g' : C(↥Γ.supportᶜ, X)}
    (u : Colouring S φ Γ g) (H : g.Homotopy g') : Colouring S φ Γ g' where
  arcTrack a := (u.arcTrack a).trans (H.evalAt (Γ.arcBase a))
  couponTrack c := (u.couponTrack c).trans (H.evalAt (Γ.couponBase c))
  degree := u.degree
  degree_eq a :=
    have ⟨γ, hγ⟩ := exists_tethers (x := x)
    ⟨_, (armCurve a).map g'.continuous, (meridianCurve a).map g'.continuous,
      fun s => ⟨(armCurve a s).2, rfl⟩, fun s => ⟨(meridianCurve a s).2, rfl⟩,
      trackDegree_moved u γ hγ H a⟩
  colour := u.colour
  colour_mem := u.colour_mem
  inElem := u.inElem
  inElem_eq c i :=
    have ⟨γ, hγ⟩ := exists_tethers (x := x)
    ⟨(inCurve c i).map g'.continuous, fun s => ⟨(inCurve c i s).2, rfl⟩,
      trackIn_moved u γ hγ H c i⟩
  outElem := u.outElem
  outElem_eq c j :=
    have ⟨γ, hγ⟩ := exists_tethers (x := x)
    ⟨_, (outCurve c j).map g'.continuous, (arcCurve c j).map g'.continuous,
      fun s => ⟨(outCurve c j s).2, rfl⟩, fun s => ⟨(arcCurve c j s).2, rfl⟩,
      trackOut_moved u γ hγ H c j⟩
  hom := u.hom

variable (P : Filling S φ) {g : C(↥P.graph.supportᶜ, X)}
  (hg : ∀ p ∈ P.bare.base₁.basepoints, ∀ h : P.bare.incl₁ p ∈ P.graph.supportᶜ,
    g ⟨P.bare.incl₁ p, h⟩ = x) (H : P.map.Homotopy g)

/-- The filling with the map moved by a homotopy. -/
@[reducible] def movedFilling : Filling S φ where
  bare := P.bare
  isEmpty₀ := P.isEmpty₀
  graph := P.graph
  map := g
  map_basepoint := hg
  colouring := movedColouring P.colouring H

/-- The slots of the coupons do not depend on the map. -/
theorem firstSlot_moved {α : Type*} (L : List (Fin P.graph.coupons ⊕ α))
    (c : Fin P.graph.coupons) :
    (movedFilling P hg H).firstSlot L c = P.firstSlot L c := by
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

/-- **A moved filling has the presentations of the filling**, with the same link, signature and
value. -/
theorem exists_presentation_moved (Q : SurgeryPresentation P) :
    ∃ Q' : SurgeryPresentation (movedFilling P hg H), Q'.components = Q.components ∧
      linkSignature Q' = linkSignature Q ∧
      ∀ (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a i, S.grading.component a (R a i)),
        Q'.value D N R hR = Q.value D N R hR := by
  obtain ⟨γ, hγ⟩ := exists_tethers (x := x)
  have hshift : ∀ c, ∃ p : Path x (Q.viewed (P.graph.couponBase c)),
      LiesAlong Q.viewed (fun s => Q.surgery (Knot.stereoInv (spacePoint Q.slots
        (((P.firstSlot Q.segments c : ℝ) - 3 / 8 + ((P.graph.size c : ℝ) - 1 / 4) / 2 : ℝ) -
          (1 - 7 / 8 * s : ℝ) * Complex.I) 0))) p ∧
      φ (FundamentalGroup.Concat.mk ((p.trans
        ((H.symm.trans Q.homotopy).evalAt (P.graph.couponBase c)).symm).trans
          ((movedFilling P hg H).colouring.couponTrack c).symm)) = Q.shift c := fun c => by
    obtain ⟨p, hp, he⟩ := Q.shift_eq c
    refine ⟨p, hp, ?_⟩
    let z := P.graph.couponBase c
    have hev : pathClass φ γ ((H.symm.trans Q.homotopy).evalAt z) =
        (pathClass φ γ (H.evalAt z))⁻¹ * pathClass φ γ (Q.homotopy.evalAt z) := by
      rw [← pathClass_symm, ← pathClass_trans]
      refine pathClass_eq_of_apply_eq φ γ _ _ fun t => ?_
      show (H.symm.trans Q.homotopy) (t, z) = _
      rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
      split_ifs <;> rfl
    rw [pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_symm,
      pathClass_symm] at he ⊢
    rw [← he, hev]
    show _ * (pathClass φ γ ((P.colouring.couponTrack c).trans (H.evalAt z)))⁻¹ = _
    rw [pathClass_trans]
    group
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
    slot_eq := fun a => by rw [firstSlot_moved]; exact Q.slot_eq a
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
    coupon_eq := fun c q hq => by rw [firstSlot_moved]; exact Q.coupon_eq c q hq
    arc_eq := Q.arc_eq
    viewed := Q.viewed
    homotopy := H.symm.trans Q.homotopy
    viewed_high := Q.viewed_high
    meridian := Q.meridian
    shift_eq := fun c => by rw [firstSlot_moved]; exact hshift c },
    rfl, rfl, fun D N R hR => rfl⟩

end ShortProofs.SurgeryHQFT

end
