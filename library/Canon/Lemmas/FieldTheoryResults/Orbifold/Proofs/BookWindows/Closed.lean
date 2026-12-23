/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.Value
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.System
import Canon.DefectTQFT.HQFT.Surgery.Proofs.BookPicture
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.AnyUniverse.BookInvariant
import Canon.Lemmas.Pivotal.Ribbon

/-!
# The surgery invariant of an open book of one colour

The dual graph of the system of tetrahedra of an open book with one object at all faces has as
surgery invariant the surgery sum, over simple objects at the components of the closed braid, of
the traces of the operator of the book.

## Main results

* `FieldTheoryResults.Orbifold.exists_isGraphInvariant_constBook`: the invariant.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB DGGPR
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookLayering bookFlips bookWord bookSchedule)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices IsStraightening slope)
open ReshetikhinTuraev (Component)
open FieldTheoryResults.SurgeryHQFT (BookDrawing)
open scoped Manifold ContDiff Real

universe w' v' v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {Y : Type v'} [TopologicalSpace Y] {y : Y} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat Y y ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, Y)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}

/-- **The invariant of the dual graph of an open book of one colour**: for straightenings of the
pieces and every timed homeomorphism, the surgery factor times the sum over simple objects at the
components of their dimensions and the trace of the operator of the book. -/
theorem exists_isGraphInvariant_constBook (hθ : IsModular k θ)
    (hD₀ : D₀ ^ 2 = premodularDim k θ) [Fintype (TensorCat.SimpleClass C)]
    (P : Presentation φ w t d V.orientation g) [Nonempty V.carrier]
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) (X : C) :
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
    (∀ j, r j < δ j.1) → ∀ f : Fin (bookFlips w).length → (X ⊗ X ⟶ X ⊗ X),
    ∃ (T' : InManifold C V.orientation) (ec : Fin P.m ≃ Component w),
      T'.figure = (constData (T := (P.system hh hB).map e he) X f).innerFigure ∧
      (∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) ∧
      ReshetikhinTuraev.IsGraphInvariant k θ D₀ T' 0
        (ReshetikhinTuraev.surgeryFactor k θ D₀
            (ReshetikhinTuraev.braidClosureValue.signature w) P.m *
          ∑ col : Fin P.m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
            endScalar k (ribbonTrace θ (bookOp θ X (fun i => (col (ec.symm (Component.mk w i))).out)
              (fun i => congrArg (fun a => (col (ec.symm a)).out) (Component.mk_strandPerm w i))
              f))) := by
  classical
  obtain ⟨s, plan, hplan, hchoice⟩ := Cell.exists_bookChoices w
  obtain ⟨δv, hδv, hval⟩ := exists_pos_bookValue X hθ.1.2 w
  obtain ⟨δr, hδr, hroom⟩ := Cell.exists_pos_windowRoom w
  obtain ⟨Ch⟩ := hchoice (min δv δr) (lt_min hδv hδr)
  refine ⟨Ch.straighten, Ch.depth, Ch.straightening, fun Cs h hh e he τ r hT hr f => ?_⟩
  let Dd : ((P.system hh hB).map e he).DualData C := constData X f
  obtain ⟨ec, E, Φ, hec, hΦ, hvert, hbox, hclose⟩ := P.exists_bookClosure hB Ch hh Dd
  have hclear : Cell.IsClearBook Ch := fun j z hz =>
    Ch.clear_of_room (min_le_right _ _) hroom j z hz
  let colS := fun col : Fin P.m → TensorCat.SimpleClass C =>
    P.seamColour hh hB he Dd fun a => (col (ec.symm a)).out
  have hshown := fun col => E.isShownBy hclear (col := colS col)
    (fun _ _ ha => P.obj_partner hh hB he Dd ha) (P.coupon_left hh hB he Dd)
    (P.coupon_right hh hB he Dd) (fun m b h' => P.seamColour_lowerFace hh hB he Dd _ m b h')
    (fun m b h' => P.seamColour_upperFace hh hB he Dd _ m b h')
    (P.seamColour_slot hh hB he Dd _)
  choose hA Dg Q K hfront hrule hdir hpiece hcoupon hfig using fun col =>
    hclose (fun j => (col j).out) (colS col) (fun _ => rfl) (hshown col)
  choose place hplace using fun j => E.exists_besideWindow j (min_le_right _ _) hroom
  obtain ⟨T', hT', hinv⟩ := exists_isGraphInvariant_book hθ hD₀ P hB Ch.straightening hh hT hr
    (Cell.bookFlips_pos w) Dd hΦ hvert hbox _ hA Dg hfig
  refine ⟨T', ec, hT', hec, ?_⟩
  convert hinv using 5 with col
  choose germ hgerm using fun j =>
    E.exists_isGermOf (Q col) (hplan j).1 (hplan j).2 (hplace j)
  let B : BookDrawing E (fun _ _ => X) (fun m => Arrow.mk (f m))
      (fun i => (col (ec.symm (Component.mk w i))).out) (Coordinates.seamBoundary (colS col)) :=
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
      isGerm := hgerm }
  obtain ⟨hw, hA'⟩ := hval (min_le_left _ _) B
    fun i => congrArg (fun a => (col (ec.symm a)).out) (Component.mk_strandPerm w i)
  exact ((congrArg (ribbonTrace θ) hA').trans
    (TensorCat.ribbonTrace_conj θ (_ ≪≫ DefectTQFT.BookPicture.signedIso _ hw).symm _)).symm

end FieldTheoryResults.Orbifold

end
