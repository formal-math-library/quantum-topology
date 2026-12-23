/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.BookPicture
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookPicture

/-!
# The picture of an open book from the values of its diagrams

When the diagrams on the screens of an open book have the value of the picture of the book, the
surgery invariant of its labelled dual graph is the surgery sum with the factor of the book times
the coloured traces of the word.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_bookPicture_of_values`: the picture.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB DGGPR
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open DefectTQFT DefectTQFT.GModular DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.BookPage
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookLayering bookFlips bookWord bookSchedule rowTable
  excursion allLetters)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene IsBookPlan
  HasPlannedLines WindowPlan IsStraightening slope)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (centres)
open ReshetikhinTuraev (Component)
open scoped Manifold ContDiff Real

universe w' v' v

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, X)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}

/-- **The picture of an open book from the values of its diagrams**: some straightenings of the
pieces give, for every timed homeomorphism, the surgery formula of the dual graph with the factor
of the flips and the rim. -/
theorem exists_bookPicture_of_values [IsAlgClosed k] (S : BraidedGCrossed k G C)
    (hS : S.IsGModular) (D : k) (hD : IsNeutralRank S D)
    (c : ∀ g, (S.grading.component g).FullSubcategory) (hdim : ∀ g, colourDim (k := k) c g ≠ 0)
    (P : OpenBook.Presentation φ w t d V.orientation g) (ht : wordRow d w (slotRow w t) = slotRow w t)
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) {ρ : PathDegree V.carrier G}
    (hρ : P.IsRowLabelled ρ t d) {s : BookShears w}
    {plan : Fin (bookFlips w).length → WindowPlan}
    (hplan : ∀ j, IsBookPlan w j (plan j) ∧ HasPlannedLines (s.forms j) (s.line j) (plan j))
    (hchoice : ∀ slack : ℝ, 0 < slack → Nonempty (BookChoices s slack))
    (hval : HasBookValues S hS c P hB hρ s plan) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    ∀ [Fintype (TensorCat.SimpleClass (S.grading.component 1).FullSubcategory)],
    ∃ (Str : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
      (δ : Fin (bookFlips w).length → ℝ)
      (_ : ∀ j, IsStraightening (slope ((bookSchedule w).ratios j)) (δ j) (Str j)),
    ∀ (Cs : Fin (bookLayering w).flips → Set (page n)) (h : ℕ → page n → ℝ)
      (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs h)
      (e : V.carrier ≃ₜ V.carrier)
      (he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
      (τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ)
      (r : Fin (bookFlips w).length × Fin 4 → ℝ),
    ((bookLayering w).withHeights hh).IsTimed P.isBookMap_bookMap Str e τ r →
    (∀ j, r j < δ j.1) →
    ∃ (T' : RibbonGraphB.InManifold (S.grading.component 1).FullSubcategory V.orientation)
      (m : ℕ) (ec : Fin m ≃ Component w)
      (tr : (Fin m → TensorCat.SimpleClass (S.grading.component 1).FullSubcategory) → k),
      T'.figure = ((ρ.labelling ((P.system hh hB).map e he)).data c
        (NeutralBraiding.ofCrossed S) fun h => h).innerFigure ∧
      ReshetikhinTuraev.IsGraphInvariant k (pivotalTwist
          (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality) D T' 0
        (ReshetikhinTuraev.surgeryFactor k (pivotalTwist
            (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality) D
            (ReshetikhinTuraev.braidClosureValue.signature w) m *
          ∑ col, (∏ j, TensorCat.ribbonScalarDim k (pivotalTwist
            (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality)
              (col j).out) * tr col) ∧
      ∀ col, tr col = P.bookFactor hh ρ (colourDim (k := k) c) *
        colouredBraidTrace S w t d (leftObj S c d fun i => (col (ec.symm i)).out.obj)
          (leftObj_mem S c d _ fun i => (col (ec.symm i)).out.property) ht := by
  classical
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  intro _
  obtain ⟨δv, hδv, hval⟩ := hval
  obtain ⟨δr, hδr, hroom⟩ := Cell.exists_pos_windowRoom w
  obtain ⟨Ch⟩ := hchoice (min δv δr) (lt_min hδv hδr)
  refine ⟨Ch.straighten, Ch.depth, Ch.straightening, fun Cs h hh e he τ r hT hr => ?_⟩
  set Dd := (ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
    fun h => h with hDd
  obtain ⟨ec, E, Φ, -, hΦ, hvert, hbox, hclose⟩ := P.exists_bookClosure hB Ch hh Dd
  have hclear : Cell.IsClearBook Ch := fun j z hz => Ch.clear_of_room (min_le_right _ _) hroom j z hz
  let colS := fun col : Fin P.m → TensorCat.SimpleClass (S.grading.component 1).FullSubcategory =>
    P.seamColour hh hB he Dd fun a => (col (ec.symm a)).out
  have hshown := fun col => E.isShownBy hclear (col := colS col)
    (fun _ _ ha => P.obj_partner hh hB he Dd ha) (P.coupon_left hh hB he Dd)
    (P.coupon_right hh hB he Dd) (fun m b h' => P.seamColour_lowerFace hh hB he Dd _ m b h')
    (fun m b h' => P.seamColour_upperFace hh hB he Dd _ m b h')
    (P.seamColour_slot hh hB he Dd _)
  choose hA Dg Q K hfront hrule hdir hpiece hcoupon hfig using fun col =>
    hclose (fun j => (col j).out) (colS col) (fun _ => rfl) (hshown col)
  refine P.exists_bookPicture S hS D hD c hdim ht hB hρ Ch.straightening hh hT hr ec hΦ hvert hbox
    _ hA Dg hfig fun col => ?_
  choose place hplace using fun j => E.exists_besideWindow j (min_le_right _ _) hroom
  choose germ hgerm using fun j =>
    E.exists_isGermOf (Q col) (hplan j).1 (hplan j).2 (hplace j)
  exact hval _ Ch (min_le_left _ _) E Cs h hh e he hT.fixed (col ∘ ec.symm)
    { diagram := Dg col
      shows := Q col
      couponEquiv := K col
      centred := hA col
      front := hfront col
      dir := hdir col
      passage := hrule col (E.front_or_passage E.scale (hshown col))
      forward := fun p => (hpiece col p).1
      colour := fun p => (hpiece col p).2.1
      plaque := fun m => (hcoupon col m).1
      coupon_eq := fun m => (hcoupon col m).2.1
      legs := fun m => (hcoupon col m).2.2
      plan := plan
      germ := germ
      plannedLines := fun j => (hplan j).2
      isGerm := hgerm } rfl

end FieldTheoryResults.SurgeryHQFT

end
