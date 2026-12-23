/-
The surgery invariant of an open book of one colour changed at the seam.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.SeamClosure
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.StackedClosure
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.Closed

/-!
# An open book of one colour changed at the seam

The straight picture of an open book with one object at all faces is cut out of a slab of times at
the seam, and a figure of straight points is put there.  When for every colouring of the braid
this figure and the slots are shown by a diagram over the row at the seam, the surgery invariant of
the changed graph is the surgery sum of the traces of the operator of the book followed by the
values of these diagrams.

## Main results

* `FieldTheoryResults.Orbifold.exists_isGraphInvariant_seamBook`: the invariant.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB DGGPR
open Autonomous (listObj)
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookLayering bookFlips bookWord bookSchedule rowTable
  slots)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightFigure
  straightPoint straightDomain bookChart)
open DefectTQFT.BookPicture (signedIso)
open TangleB.RibbonCat (signedObj)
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

/-- **The invariant of an open book of one colour changed at the seam**: for the screen of the
book, every timed homeomorphism and every figure of straight points in the slab, the surgery
factor times the sum over simple objects at the components of their dimensions and the trace of
the operator of the book followed by the inserted diagram. -/
theorem exists_isGraphInvariant_seamBook (hθ : IsModular k θ)
    (hD₀ : D₀ ^ 2 = premodularDim k θ) [Fintype (TensorCat.SimpleClass C)]
    (P : Presentation φ w t d V.orientation g)
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) (X : C)
    (f : Fin (bookFlips w).length → (X ⊗ X ⟶ X ⊗ X))
    {Z : Set ℂ} (hZ : IsCompact Z) (hZd : Z ⊆ straightDomain (slots n)) :
    ∃ (s : BookShears w) (slack : ℝ) (Ch : BookChoices s slack),
    ∀ (Cs : Fin (bookLayering w).flips → Set (page n)) (h : ℕ → page n → ℝ)
      (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs h)
      (e : V.carrier ≃ₜ V.carrier)
      (he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier),
    let Dd : ((P.system hh hB).map e he).DualData C := constData X f
    ∃ (ec : Fin P.m ≃ Component w) (E : BookScene Ch) (t₂ : ℝ),
      (∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) ∧
      t₂ ∈ Ioo (0 : ℝ) E.margin ∧
      ∀ F₀ : Figure C, (∀ p : ℝ × ℝ × ℝ,
          (∃ z ∈ F₀.1, z.1 = p) ∨ (∃ r ∈ F₀.2, ∃ q, r.1 q = p) →
            p.2.2 ∈ Icc t₂ E.margin ∧ straightPoint p ∈ Z) →
      ∀ T : InManifold C V.orientation,
        T.figure = Figure.image (𝓡∂ (2 + 1))
          (bookChart P.quot (bookWord w) (bookSchedule w).time)
          (cutSlab t₂ E.margin (straightFigure (Model.centres (bookWord w) ∘ (bookSchedule w).time)
            (rowTable n) (bookFlips w) Ch.straighten (fun m j => Dd.obj (m, j))
            (fun m => Arrow.mk (Dd.coupon m))
            (((bookLayering w).withHeights hh).colour fun a => Dd.obj a)) ⊔ F₀) →
      ∀ Ed : (col : Fin P.m → TensorCat.SimpleClass C) → Diagram
          (Coordinates.seamBoundary (P.seamColour hh hB he Dd fun a => (col (ec.symm a)).out))
          (Coordinates.seamBoundary (P.seamColour hh hB he Dd fun a => (col (ec.symm a)).out)),
        (∀ col, (Ed col).figure = F₀.map (seamBox E t₂) ⊔
          slotLines (P.seamColour hh hB he Dd fun a => (col (ec.symm a)).out)) →
      ∃ hw : ∀ col : Fin P.m → TensorCat.SimpleClass C,
          (Coordinates.seamBoundary
              (P.seamColour hh hB he Dd fun a => (col (ec.symm a)).out)).colWord.map signedObj =
            (rowWord X fun i => (col (ec.symm (Component.mk w i))).out).map signedObj,
        ReshetikhinTuraev.IsGraphInvariant k θ D₀ T 0
          (ReshetikhinTuraev.surgeryFactor k θ D₀
              (ReshetikhinTuraev.braidClosureValue.signature w) P.m *
            ∑ col : Fin P.m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
              endScalar k (ribbonTrace θ
                (bookOp θ X (fun i => (col (ec.symm (Component.mk w i))).out)
                    (fun i => congrArg (fun a => (col (ec.symm a)).out)
                      (Component.mk_strandPerm w i)) f ≫
                  (Boundary.evalObjIso _ ≪≫ signedIso signedObj (hw col)).inv ≫
                    (Ed col).presentedVal hθ.1.2 (Coordinates.seamBoundary_isCentred _)
                      (Coordinates.seamBoundary_isCentred _) ≫
                    (Boundary.evalObjIso _ ≪≫ signedIso signedObj (hw col)).hom))) := by
  classical
  obtain ⟨s, plan, hplan, hchoice⟩ := Cell.exists_bookChoices w
  obtain ⟨δv, hδv, hval⟩ := exists_pos_bookValue X hθ.1.2 w
  obtain ⟨δr, hδr, hroom⟩ := Cell.exists_pos_windowRoom w
  obtain ⟨Ch⟩ := hchoice (min δv δr) (lt_min hδv hδr)
  refine ⟨s, _, Ch, fun Cs h hh e he => ?_⟩
  intro Dd
  obtain ⟨ec, E, Φ, m, t₂, hec, hΦ, hvert, ht₂, hclose⟩ :=
    exists_seamClosure P hB Ch hh Dd hZ hZd
  refine ⟨ec, E, t₂, hec, ht₂, fun F₀ hF₀ T hT Ed hEd => ?_⟩
  have hclear : Cell.IsClearBook Ch := fun j z hz =>
    Ch.clear_of_room (min_le_right _ _) hroom j z hz
  let colS := fun col : Fin P.m → TensorCat.SimpleClass C =>
    P.seamColour hh hB he Dd fun a => (col (ec.symm a)).out
  have hshown := fun col => E.isShownBy hclear (col := colS col)
    (fun _ _ ha => P.obj_partner hh hB he Dd ha) (P.coupon_left hh hB he Dd)
    (P.coupon_right hh hB he Dd) (fun m b h' => P.seamColour_lowerFace hh hB he Dd _ m b h')
    (fun m b h' => P.seamColour_upperFace hh hB he Dd _ m b h')
    (P.seamColour_slot hh hB he Dd _)
  choose Dg Q K hfigs hfront hrule hdir hpiece hcoupon using fun col =>
    (hshown col).exists_relabelled
  choose place hplace using fun j => E.exists_besideWindow j (min_le_right _ _) hroom
  choose germ hgerm using fun col j =>
    E.exists_isGermOf (Q col) (hplan j).1 (hplan j).2 (hplace j)
  let B : ∀ col, BookDrawing E (fun _ _ => X) (fun m => Arrow.mk (f m))
      (fun i => (col (ec.symm (Component.mk w i))).out) (Coordinates.seamBoundary (colS col)) :=
    fun col =>
    { diagram := Dg col
      shows := Q col
      couponEquiv := K col
      centred := Coordinates.seamBoundary_isCentred _
      front := hfront col
      dir := hdir col
      passage := hrule col (E.front_or_passage E.scale (hshown col))
      forward := fun p => (hpiece col p).1
      colour := fun p => (hpiece col p).2.1
      plaque := fun m => (hcoupon col m).1
      coupon_eq := fun m => (hcoupon col m).2.1
      legs := fun m => (hcoupon col m).2.2
      plan := plan
      germ := germ col
      plannedLines := fun j => (hplan j).2
      isGerm := hgerm col }
  choose hw hA' using fun col => hval (min_le_left _ _) (B col)
    fun i => congrArg (fun a => (col (ec.symm a)).out) (Component.mk_strandPerm w i)
  refine ⟨hw, ?_⟩
  have hq := Cell.quot_one P (Stages.monodromy_bookWord w)
  obtain ⟨hF₁, hF₂⟩ := seamFigure_mem E hq (obj := fun m j => Dd.obj (m, j))
    (coupon := fun m => Arrow.mk (Dd.coupon m))
    (col := ((bookLayering w).withHeights hh).colour fun a => Dd.obj a) ht₂.1.le hZd hF₀
  obtain ⟨-, -, ε, hε, h₀, h₁⟩ := Cell.time_ends (bookSchedule w)
  have hσ : ContDiff ℝ ∞ (bookSchedule w).time := Stages.contDiff_staircase _ _
  have hinv := isGraphInvariant_slabClosure hθ hD₀ P T _
    (Coordinates.fst_bookSpot_ne_linkStrand P hσ hε h₀ h₁ _ hF₁)
    (Coordinates.snd_bookSpot_ne_linkStrand P hσ hε h₀ h₁ _ hF₂)
    (hT.trans (Coordinates.image_bookSpot P hσ hε h₀ h₁ _ hF₁ hF₂).symm) hΦ hvert E.isBox
    (fun col => Coordinates.seamBoundary (colS col))
    (fun col => Coordinates.seamBoundary_isCentred _) Dg Ed m
    (fun col => hclose (fun j => (col j).out) (colS col) (fun _ => rfl) (hshown col) (Dg col)
      (hfigs col) F₀ hF₀ (Ed col) (hEd col))
  convert hinv using 5 with col
  have hd : (B col).diagram.presentedVal hθ.1.2 (B col).centred (B col).centred =
      (Dg col).presentedVal hθ.1.2 (Coordinates.seamBoundary_isCentred _)
        (Coordinates.seamBoundary_isCentred _) := rfl
  set eA := Boundary.evalObjIso (Coordinates.seamBoundary (colS col)) ≪≫
    signedIso signedObj (hw col) with heA
  refine (TensorCat.ribbonTrace_conj θ eA.symm _).symm.trans (congrArg (ribbonTrace θ) ?_)
  rw [← hd, hA' col]
  simp only [← heA, Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end FieldTheoryResults.Orbifold

end
