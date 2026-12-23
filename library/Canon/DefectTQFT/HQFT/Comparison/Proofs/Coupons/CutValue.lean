/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.LayoutSum
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnedEndDegrees
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.ClassLabels
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.LevelRuns
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.RimValueLabels
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.SegmentStarts

/-!
# The value of the cut book of a presentation

The state sum of the cut book of a presentation, with a functional of the free faces that gives the
entries of the coupons at the summands of the colours of the arcs, is the value of the presentation
times powers of the weight of the vertices and of the dimension of the neutral component.

## Main definitions

* `FieldTheoryResults.CutBook.turnedEdge`: the degrees of the flips of a turned cut book.
* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.couponEntry`: the entries of a coupon.
* `SurgeryPresentation.topHalves`, `bottomHalves`: the labels at the slits of the two rows.
* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.IsCouponFunctional`: the functional.

## Main results

* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.systemSumWith_layout_eq_value`: the value.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open CategoryTheory.Semisimple CenterInduction Pivotal TensorNetwork
open TensorCat.Grading TensorCat.Grading.GCentre
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages HQFT
open DefectTQFT.BookPage (rimOf)
open CategoryTheory.PivotalCategoryB (scalarDim)
open FieldTheoryResults.CutBook FieldTheoryResults.RimSystem
open FieldTheoryResults.CouponRows
  (segMatrix IsLevelCovered gapSide couponCells isDualPair_of_isStateBases Cell)
open StateSum (slotsObj IsStateBases categoryLabelModel TraceDual)
open StateSum.Graded (IsLabelFamily Covers)
open scoped Classical

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutBook

/-- The degree of an edge of the tetrahedron of a flip in a turned cut book. -/
abbrev turnedEdge {n : ℕ} {w : List (Fin (n - 1) × Bool)} {R : Set (page n)} {d : C(page n, ℝ)}
    [T2Space (DefectTQFT.SurgeryHQFT.OpenBook.CutBook w ∅)]
    [T2Space (range ((cutQuot w R).comp
      ((timeLift w d).comp (isotopyMap (bookSchedule w).isotopy))))]
    {S : Set (Fin (turnedLayering w).size)} {G : Type w'} [Group G]
    (ρ : PathDegree (DefectTQFT.SurgeryHQFT.OpenBook.CutBook w R) G)
    (hg : (turnedLayering w).IsCutMap S (turnedBook w)
      (cutBookMap w R d (bookSchedule w).isotopy)) :
    Fin (bookFlips w).length → Fin 4 → Fin 4 → G :=
  middleEdge (turnFlips w) ((bookSchedule w).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph w)
    (bookHomeomorph_apply w)
    (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
      ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p))
    (isBookMap_turnedBook w) hg (ρ.comap (squeezedIncl w R d (bookSchedule w).isotopy))

end FieldTheoryResults.CutBook

namespace FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

section Halves

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P) {J : Type*}

/-- The labels of the halves of the slots above the word. -/
abbrev topHalves (hi lo : P.graph.Arc ⊕ Fin Q.components → J) :
    Fin Q.slots × Bool → J := fun c =>
  bif c.2 then hi (Q.topAt c.1).2 else lo (Q.topAt c.1).2

/-- The labels of the halves of the slots below the word, those above where the strands go. -/
abbrev bottomHalves (hi lo : P.graph.Arc ⊕ Fin Q.components → J) :
    Fin Q.slots × Bool → J := fun c =>
  bif c.2 then hi (Q.topAt ((Braid.strandPerm Q.word).symm c.1)).2
    else lo (Q.topAt ((Braid.strandPerm Q.word).symm c.1)).2

end Halves

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsIdempotentComplete C] {γ : Grading G C} {n : G → ℕ}
  {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] (an : ∀ g, Anchor k γ g)
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {φ : FundamentalGroup.Concat X x ≃* G}
  {P : Filling (Crossing.structure' an cr) φ} (Q : SurgeryPresentation P)
  {J : Type*} [Fintype J] [DecidableEq J] {deg : J → G} {S : J → C} {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  (D₀ : ∀ j, TraceDual tr (S j) ((S j)ᘁ : C)) (hS : IsLabelFamily k γ deg S)
  {w : ∀ g, Fin (n g) → k} (hw0 : ∀ g i, w g i ≠ 0)
  {I₀ : Type*} [Fintype I₀] [DecidableEq I₀] [Nonempty I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  {L : P.graph.Arc → Type} [∀ a, Fintype (L a)] {hiA loA : ∀ a, L a → J}
  (p : ∀ a l, P.colouring.colour a ⟶ induced (hR 1) (S (loA a l) ⊗ ((S (hiA a l))ᘁ : C)))
  (q : ∀ a l, induced (hR 1) (S (loA a l) ⊗ ((S (hiA a l))ᘁ : C)) ⟶ P.colouring.colour a)

/-- **The entries of a coupon** between chosen summands of the colours of the arcs, with given
labels on the components. -/
def couponEntry (κ : ∀ a, L a) (uC lC : Fin Q.components → J) (c : Fin P.graph.coupons) :
    J → J → List (Cell J I₀) → List (Cell J I₀) → k :=
  segMatrix S (fun j => ((S j)ᘁ : C)) D₀ B B' hR hS.mem (Sum.elim (fun a => hiA a (κ a)) uC)
    (Sum.elim (fun a => loA a (κ a)) lC) P.drawnInputs P.drawnOutputs Q.shift
    (Q.slitMate hR an cr D₀ (Sum.elim (fun a => hiA a (κ a)) uC)
      (Sum.elim (fun a => loA a (κ a)) lC) hw0
      (Q.slitHom hR an cr _ _ fun c =>
        rowMap (Crossing.structure' an cr) (P.colouring.inputs c) (fun _ a => q a (κ a)) ≫
          P.colouring.hom c ≫
          rowMap (Crossing.structure' an cr) (P.colouring.outputs c) fun _ a => p a (κ a))) c

variable (hγ : γ.IsGFusion k)
  (hw : ∀ g i, rightTrace (R g i) ((R g i)ᘁ : C) (𝟙 _) = w g i • 𝟙 _)
  (hdA : ∀ a l, deg (hiA a l) = (P.colouring.degree a)⁻¹ ∧ deg (loA a l) = 1)
  {d : C(page Q.slots, ℝ)} (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4)
  (hd₀ : ∀ p, d p = 0 ↔ p ∉ Q.layout.segments)
  (ρ : PathDegree (DefectTQFT.SurgeryHQFT.OpenBook.CutBook Q.word Q.layout.rects) G)
  [T2Space (DefectTQFT.SurgeryHQFT.OpenBook.CutBook Q.word ∅)]
  [T2Space (range ((cutQuot Q.word Q.layout.rects).comp
    ((timeLift Q.word d).comp (isotopyMap (bookSchedule Q.word).isotopy))))]
  (hρ : ∀ ⦃a b : Fin (turnedLayering Q.word).flips × Fin 4⦄ ⦃l l' : Fin 3⦄,
    (turnedLayering Q.word).IsCut Q.layout.cutTriangles a →
    (turnedLayering Q.word).IsCut Q.layout.cutTriangles b →
    (Layering.cutSystem (isBookMap_turnedBook Q.word) (Q.layout.isCutMap hd hd₀)).sideCentre a l =
        (Layering.cutSystem (isBookMap_turnedBook Q.word) (Q.layout.isCutMap hd hd₀)).sideCentre b
          l' →
      (Q.layout.isCutMap hd hd₀).stageDegree (isBookMap_turnedBook Q.word)
          (ρ.comap (squeezedIncl Q.word Q.layout.rects d (bookSchedule Q.word).isotopy))
          ((turnedLayering Q.word).stageOf a).1 ((turnedLayering Q.word).stageOf a).2
            (l.succAbove 0)
          (l.succAbove 1) =
        (Q.layout.isCutMap hd hd₀).stageDegree (isBookMap_turnedBook Q.word)
          (ρ.comap (squeezedIncl Q.word Q.layout.rects d (bookSchedule Q.word).isotopy))
          ((turnedLayering Q.word).stageOf b).1 ((turnedLayering Q.word).stageOf b).2
            (l'.succAbove 0)
          (l'.succAbove 1))
  (hfront : IsRowLabelledAt Q.word (ρ.comap (pageFront Q.word Q.layout.rects))
    (fun l => (Q.topAt l).1) Q.slotDegree)
  (hback : IsRowLabelledAt Q.word (ρ.comap (pageBack Q.word Q.layout.rects))
    (fun l => (Q.bottomAt l).1) (Q.slotDegree ∘ (Braid.strandPerm Q.word).symm))

section Functional

variable (col : G → Finset J) (st : J → J → J → Finset I₀)

/-- **The functional of the coupons on the two ends**: at every colouring of the ends that closes
up, times the dimensions on the slits of the arcs and inside the segments, it is `z` times the sum
over the summands with these labels of the products of the entries of the coupons. -/
def IsCouponFunctional (z : k)
    (Ψ : (Q.layout.cutTriangles → (Fin 3 → J) × I₀) →
      (Q.layout.cutTriangles → (Fin 3 → J) × I₀) → k) : Prop :=
  ∀ σ ∈ Fintype.piFinset (openColours (isBookMap_turnedBook Q.word)
    (Q.layout.isCutMap hd hd₀)
    (ρ.comap (squeezedIncl Q.word Q.layout.rects d (bookSchedule Q.word).isotopy)) col st 0),
  ∀ τ ∈ Fintype.piFinset (openColours (isBookMap_turnedBook Q.word)
    (Q.layout.isCutMap hd hd₀)
    (ρ.comap (squeezedIncl Q.word Q.layout.rects d (bookSchedule Q.word).isotopy)) col st
    (turnedLayering Q.word).flips),
  (∀ i, i ∉ Q.layout.cutTriangles → τ i = σ ((turnedLayering Q.word).closing i)) →
  SharedEnds (isBookMap_turnedBook Q.word) (Q.layout.isCutMap hd hd₀) σ τ →
  ∀ uC lC : Fin Q.components → J, (∀ e, deg (uC e) = (Q.linkDegree e)⁻¹) →
    (∀ e, deg (lC e) = 1) →
  Ψ (fun i => τ i) (fun i => σ ((turnedLayering Q.word).closing i)) *
      ((∏ a : P.graph.Arc,
          tr (S (boundLabel (fun y => σ (number Q.slots y))
              (.inr (Q.layout.slot a, true)))) (𝟙 _) *
            tr (S (boundLabel (fun y => σ (number Q.slots y))
              (.inr (Q.layout.slot a, false)))) (𝟙 _)) *
        ∏ s : InnerSide Q.layout,
          tr (S ((σ (innerSide Q.layout s).1).1 (innerSide Q.layout s).2)) (𝟙 _)) =
    z * ∑ κ : ∀ a, L a,
      if ∀ a, boundLabel (fun y => σ (number Q.slots y)) (.inr (Q.layout.slot a, true)) =
          hiA a (κ a) ∧
        boundLabel (fun y => σ (number Q.slots y)) (.inr (Q.layout.slot a, false)) =
          loA a (κ a) then
        ∏ e, Q.couponEntry hR an cr D₀ hS hw0 B B' p q κ uC lC e
          (gapSide (endRow τ)
            ⟨Q.layout.first e, Nat.lt_succ_of_le (le_of_add_le_left (Q.layout.first_add_le e))⟩)
          (gapSide (endRow τ)
            ⟨Q.layout.first e + Q.layout.size e, Nat.lt_succ_of_le (Q.layout.first_add_le e)⟩)
          (couponCells Q.layout.size Q.layout.first Q.layout.first_add_le (endRow τ) e)
          (couponCells Q.layout.size Q.layout.first Q.layout.first_add_le
            (fun y => σ (number Q.slots y)) e)
      else 0

end Functional

section Labels

include hρ hfront

variable {col : G → Finset J} (hcol : ∀ g, col g = Finset.univ.filter fun j => deg j = g)
  {st : J → J → J → Finset I₀} (hdeg : ∀ a b c, ∀ i ∈ st a b c, deg b = deg a * deg c)
  {z : k} {Ψ : (Q.layout.cutTriangles → (Fin 3 → J) × I₀) →
    (Q.layout.cutTriangles → (Fin 3 → J) × I₀) → k}
  (hΨ : Q.IsCouponFunctional hR an cr D₀ hS hw0 B B' p q hd hd₀ ρ col st z Ψ)
  (ℓ : Q.BoundClass → J) (hℓ : ∀ y, deg (ℓ y) = Q.classDegree ρ y)
  (x₀ : StateSum.RowSlot J I₀)

include hcol hdeg hΨ hℓ

omit [IsSpherical C] [Nonempty I₀] [DecidableEq I₀] in
/-- **The functional at two turned rows** with the labels of the classes, times the dimensions of
all labels, is `z` times the entries of the coupons at the summands with the labels of the arcs. -/
theorem prod_dims_mul_functional (Ts : List (G × J × J)) (Ts' : List (G × J × J))
    (hTs : Ts = rowSlots (pageEdge Q.word (ρ.comap (pageFront Q.word Q.layout.rects)))
      (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr)))
    (hTs' : Ts' = rowSlots (pageEdge Q.word (ρ.comap (pageBack Q.word Q.layout.rects)))
      (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr)))
    {q₀ : StateSum.RowIndex J I₀ Ts.length} {q₁ : StateSum.RowIndex J I₀ Ts'.length}
    (hq₀ : q₀ ∈ CouponRows.turnedSet deg st (rowRim (ℓ ∘ Sum.inl)) Ts x₀)
    (hq₁ : q₁ ∈ CouponRows.turnedSet deg st (rowRim (ℓ ∘ Sum.inl)) Ts' x₀)
    (T₀ T₁ : Index Q.slots → (Fin 3 → J) × I₀)
    (hT₀ : T₀ = turnedColouring (rowRim (ℓ ∘ Sum.inl)) (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr))
      (q₀.labels x₀))
    (hT₁ : T₁ = turnedColouring (rowRim (ℓ ∘ Sum.inl))
      (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr)) (q₁.labels x₀))
    (hJ : CouponRows.IsJoined Q.layout.size Q.layout.first T₀ T₁) :
    (∏ y : Q.BoundClass, tr (S (ℓ y)) (𝟙 _)) *
        (∏ s : InnerSide Q.layout, tr (S ((T₀ ((number Q.slots).symm
          (innerSide Q.layout s).1)).1 (innerSide Q.layout s).2)) (𝟙 _)) *
        Ψ (fun i => T₁ ((number Q.slots).symm ((turnedLayering Q.word).closing i)))
          (fun i => T₀ ((number Q.slots).symm ((turnedLayering Q.word).closing i))) =
      z * ((∏ r, tr (S (ℓ (.inl r))) (𝟙 _)) *
        (∏ e : Fin Q.components, tr (S (ℓ (.inr (.inr e, true)))) (𝟙 _) *
          tr (S (ℓ (.inr (.inr e, false)))) (𝟙 _)) *
        ∑ κ : ∀ a, L a,
          if ∀ a, ℓ (.inr (.inl a, true)) = hiA a (κ a) ∧ ℓ (.inr (.inl a, false)) = loA a (κ a)
          then
            ∏ e, Q.couponEntry hR an cr D₀ hS hw0 B B' p q κ (fun e => ℓ (.inr (.inr e, true)))
              (fun e => ℓ (.inr (.inr e, false))) e
              (gapSide T₁
                ⟨Q.layout.first e, Nat.lt_succ_of_le (le_of_add_le_left (Q.layout.first_add_le e))⟩)
              (gapSide T₁
                ⟨Q.layout.first e + Q.layout.size e, Nat.lt_succ_of_le (Q.layout.first_add_le e)⟩)
              (couponCells Q.layout.size Q.layout.first Q.layout.first_add_le T₁ e)
              (couponCells Q.layout.size Q.layout.first Q.layout.first_add_le T₀ e)
          else 0) := by
  have hℓd : ∀ y, deg (ℓ (Q.boundClass y)) = boundDegree Q.layout hd hd₀ ρ y := fun y => by
    rw [hℓ, ← Q.boundDegree_classRep hd hd₀ ρ hfront,
      ← colourDeg_bindPoint Q.layout hd hd₀ ρ hρ, ← colourDeg_bindPoint Q.layout hd hd₀ ρ hρ,
      (Q.bindPoint_eq_iff_boundClass hd hd₀).2 (Q.boundClass_classRep (Q.boundClass y))]
  have e₀ : Ts = rowSlots (startDegree Q.layout hd hd₀ ρ)
      (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr)) :=
    hTs.trans (congrArg List.ofFn (funext fun l =>
      Prod.ext (startDegree_slot (hd := hd) (hd₀ := hd₀) l false 2 0).symm rfl))
  have e₁ : Ts' = rowSlots (endDegree Q.layout hd hd₀ ρ)
      (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr)) :=
    hTs'.trans (congrArg List.ofFn (funext fun l =>
      Prod.ext (endDegree_slot (hd := hd) (hd₀ := hd₀) l false 2 0).symm rfl))
  have hstart := (exists_turnedSet_bound_iff hdeg x₀
    (isTurnedDegree_startDegree Q.layout hd hd₀ ρ) (lab := ℓ ∘ Q.boundClass) hℓd _ e₀
    T₀).1 ⟨q₀, hq₀, hT₀.symm⟩
  have hend := (exists_turnedSet_bound_iff hdeg x₀ (isTurnedDegree_endDegree Q.layout hd hd₀ ρ)
    (lab := ℓ ∘ Q.boundClass ∘ pullSide Q.word) (fun y => (hℓd _).trans
      (endDegree_boundSide Q.layout hd hd₀ ρ hρ y).symm) _ e₁ T₁).1 ⟨q₁, hq₁, hT₁.symm⟩
  set σ : Fin (turnedLayering Q.word).size → (Fin 3 → J) × I₀ := fun i =>
    T₀ ((number Q.slots).symm i) with hσdef
  set τ : Fin (turnedLayering Q.word).size → (Fin 3 → J) × I₀ := fun i =>
    T₁ ((number Q.slots).symm ((turnedLayering Q.word).closing i))
  have hσI : (fun y => σ (number Q.slots y)) = T₀ := funext fun y => by simp [σ]
  have hτI : endRow τ = T₁ := funext fun y => congrArg T₁
    ((congrArg (number Q.slots).symm
      ((turnedLayering Q.word).closing.apply_symm_apply _)).trans
      ((number Q.slots).symm_apply_apply y))
  have hσ := (mem_openColours_start (st := st) Q.layout hd hd₀ ρ hρ hcol σ).2 fun y => by
    simpa only [hσdef, Equiv.symm_apply_apply] using hstart.1 y
  have hτ := (mem_openColours_end (st := st) Q.layout hd hd₀ ρ hρ hcol τ).2 fun y => by
    rw [hτI]; exact hend.1 y
  obtain ⟨hclose, hshared⟩ := (close_and_sharedEnds_iff Q.layout hd hd₀ σ τ).2 (by
    rw [hσI, hτI]
    refine ⟨hstart.2.1, hend.2.1, hJ, fun y y' h => ?_, fun y => ?_⟩
    · exact (congrFun hstart.2.2 y).trans ((congrArg ℓ
        ((Q.bindPoint_eq_iff_boundClass hd hd₀).1 h)).trans (congrFun hstart.2.2 y').symm)
    · exact (congrFun hend.2.2 y).trans (congrFun hstart.2.2 (pullSide Q.word y)).symm)
  have hslit : ∀ (a : Q.layout.Arc) b,
      boundLabel T₀ (.inr (Q.layout.slot a, b)) = ℓ (.inr (.inl a, b)) :=
    fun a b => (congrFun hstart.2.2 _).trans (congrArg (fun u => ℓ (.inr (u, b)))
      (Q.topAt_slot a))
  have h := hΨ σ hσ τ hτ hclose hshared (fun e => ℓ (.inr (.inr e, true)))
    (fun e => ℓ (.inr (.inr e, false))) (fun e => hℓ (.inr (.inr e, true)))
    (fun e => hℓ (.inr (.inr e, false)))
  simp only [hτI] at h
  erw [hσI] at h
  have hdim : ∀ (a : Q.layout.Arc) b, tr (S (boundLabel T₀ (.inr (Q.layout.slot a, b)))) (𝟙 _) =
      tr (S (ℓ (.inr (.inl a, b)))) (𝟙 _) := fun a b =>
    congrArg (fun u => tr (S u) (𝟙 (S u))) (hslit a b)
  simp only [hslit] at h
  refine Eq.trans ?_ ((congrArg (((∏ r, tr (S (ℓ (.inl r))) (𝟙 _)) *
    ∏ e : Fin Q.components, tr (S (ℓ (.inr (.inr e, true)))) (𝟙 _) *
      tr (S (ℓ (.inr (.inr e, false)))) (𝟙 _)) * ·) h).trans (mul_left_comm _ _ _))
  have hclasses : (∏ y : Q.BoundClass, tr (S (ℓ y)) (𝟙 _)) =
      (∏ r, tr (S (ℓ (.inl r))) (𝟙 _)) *
        ((∏ a : P.graph.Arc, tr (S (ℓ (.inr (.inl a, true)))) (𝟙 _) *
            tr (S (ℓ (.inr (.inl a, false)))) (𝟙 _)) *
          ∏ e : Fin Q.components, tr (S (ℓ (.inr (.inr e, true)))) (𝟙 _) *
            tr (S (ℓ (.inr (.inr e, false)))) (𝟙 _)) := by
    simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool]
  rw [hclasses]
  have alg : ∀ a b e i f : k, a * (b * e) * i * f = a * e * (f * (b * i)) := fun _ _ _ _ _ => by
    ring
  refine (alg _ _ _ _ _).trans ?_
  congr 3
  exact Finset.prod_congr rfl fun a _ =>
    congrArg₂ (· * ·) (hdim a true).symm (hdim a false).symm

omit [IsSpherical C] [Nonempty I₀] [DecidableEq I₀] in
/-- **The ends over labels of the classes**: for any weight of the runs between two rows, a sum
over rows with the functional is `z` times a sum over summands of the entries of the coupons. -/
theorem sum_ends_functional (Ts : List (G × J × J)) (Ts' : List (G × J × J))
    (hTs : Ts = rowSlots (pageEdge Q.word (ρ.comap (pageFront Q.word Q.layout.rects)))
      (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr)))
    (hTs' : Ts' = rowSlots (pageEdge Q.word (ρ.comap (pageBack Q.word Q.layout.rects)))
      (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr)))
    (run : StateSum.RowIndex J I₀ Ts.length → StateSum.RowIndex J I₀ Ts'.length → k) :
    ∑ q₀ ∈ CouponRows.turnedSet deg st (rowRim (ℓ ∘ Sum.inl)) Ts x₀,
      ∑ q₁ ∈ CouponRows.turnedSet deg st (rowRim (ℓ ∘ Sum.inl)) Ts' x₀,
        (if CouponRows.IsJoined Q.layout.size Q.layout.first
            (turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl))
              (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr)) (q₀.labels x₀))
            (turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl))
              (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr)) (q₁.labels x₀)) then
          (∏ y : Q.BoundClass, tr (S (ℓ y)) (𝟙 _)) *
            (∏ s : InnerSide Q.layout, tr (S ((turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl))
              (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr)) (q₀.labels x₀) ((number Q.slots).symm
                (innerSide Q.layout s).1)).1 (innerSide Q.layout s).2)) (𝟙 _)) *
            Ψ (fun i => turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl))
                (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr)) (q₁.labels x₀)
                ((number Q.slots).symm ((turnedLayering Q.word).closing i)))
              (fun i => turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl))
                (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr)) (q₀.labels x₀)
                ((number Q.slots).symm ((turnedLayering Q.word).closing i))) * run q₀ q₁
        else 0) =
      z * ∑ κ : ∀ a, L a,
        if ∀ a, ℓ (.inr (.inl a, true)) = hiA a (κ a) ∧ ℓ (.inr (.inl a, false)) = loA a (κ a) then
          (∏ r, tr (S (ℓ (.inl r))) (𝟙 _)) *
            (∏ e : Fin Q.components, tr (S (ℓ (.inr (.inr e, true)))) (𝟙 _) *
              tr (S (ℓ (.inr (.inr e, false)))) (𝟙 _)) *
            ∑ q₀ ∈ CouponRows.turnedSet deg st (rowRim (ℓ ∘ Sum.inl)) Ts x₀,
              ∑ q₁ ∈ CouponRows.turnedSet deg st (rowRim (ℓ ∘ Sum.inl)) Ts' x₀,
                (if CouponRows.IsJoined Q.layout.size Q.layout.first
                    (turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl))
                      (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr)) (q₀.labels x₀))
                    (turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl))
                      (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr))
                      (q₁.labels x₀)) then
                  ∏ e, Q.couponEntry hR an cr D₀ hS hw0 B B' p q κ
                    (fun e => ℓ (.inr (.inr e, true))) (fun e => ℓ (.inr (.inr e, false))) e
                    (gapSide (turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl))
                        (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr)) (q₁.labels x₀))
                      ⟨Q.layout.first e,
                        Nat.lt_succ_of_le (le_of_add_le_left (Q.layout.first_add_le e))⟩)
                    (gapSide (turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl))
                        (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr)) (q₁.labels x₀))
                      ⟨Q.layout.first e + Q.layout.size e,
                        Nat.lt_succ_of_le (Q.layout.first_add_le e)⟩)
                    (couponCells Q.layout.size Q.layout.first Q.layout.first_add_le
                      (turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl))
                        (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr))
                        (q₁.labels x₀)) e)
                    (couponCells Q.layout.size Q.layout.first Q.layout.first_add_le
                      (turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl))
                        (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr)) (q₀.labels x₀)) e)
                else 0) * run q₀ q₁
        else 0 := by
  simp only [Finset.mul_sum]
  simp only [Finset.ite_sum_zero, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun q₀ hq₀ => ?_) Finset.sum_comm
  refine Eq.trans (Finset.sum_congr rfl fun q₁ hq₁ => ?_) Finset.sum_comm
  by_cases hJ : CouponRows.IsJoined Q.layout.size Q.layout.first
      (turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl))
        (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr)) (q₀.labels x₀))
      (turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl))
        (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr)) (q₁.labels x₀))
  · simp only [if_pos hJ]
    rw [Q.prod_dims_mul_functional hR an cr D₀ hS hw0 B B' p q hd hd₀ ρ hρ hfront hcol hdeg hΨ ℓ
      hℓ x₀ Ts Ts' hTs hTs' hq₀ hq₁ _ _ rfl rfl hJ, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun κ _ => ?_
    split_ifs
    · ring
    · simp
  · simp only [if_neg hJ, zero_mul, mul_zero, ite_self, Finset.sum_const_zero]

end Labels

section Trace

include hfront hback

variable {col : G → Finset J} (hcol : ∀ g, col g = Finset.univ.filter fun j => deg j = g)
  {st : J → J → J → Finset I₀} (hdeg : ∀ a b c, ∀ i ∈ st a b c, deg b = deg a * deg c)
  (hst : IsStateBases S B B' tr st)
  (hzero : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)
  (hinv : ∀ j, Covers γ deg S (deg j)⁻¹)
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0)
  {H : G → Prop}
  (hc : HQFTRows.CornerCompleteOn (tr := tr) S (fun j => ((S j)ᘁ : C)) D₀ B B' col H)
  (hH : ∀ i a b, H (turnedEdge ρ (Q.layout.isCutMap hd hd₀) i a b))
  (hu : ∀ W ∈ staticWalks Q.slots, ∀ f ∈ W, ∀ a : Fin (bookFlips Q.word).length,
    HQFTRows.IsUndoneAt f
      (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gp
      (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gn
      col st (fun j => tr (S j) (𝟙 (S j))) (turnedEdge ρ (Q.layout.isCutMap hd hd₀) a))

include hcol hdeg hinv hcyc hsep hdim hc hH hu

omit [IsSpherical C] [Nonempty I₀] in
/-- **The trace of the word and the coupons at labels of the classes** as sums over turned rows
of runs between the turns. -/
theorem trace_eq_sum_turned (hi lo : P.graph.Arc ⊕ Fin Q.components → J) (r : Fin 6 → J)
    (hhi : ∀ c, deg (hi c) = (Sum.elim P.colouring.degree Q.linkDegree c)⁻¹)
    (hlo : ∀ c, deg (lo c) = 1) (hr : ∀ m, deg (r m) = Q.classDegree ρ (.inl m))
    (hlev : IsLevelCovered P.drawnInputs P.drawnOutputs Q.shift deg S γ hi lo Q.segments (rowRim r))
    (mc : ∀ c, slotsObj S (fun j => ((S j)ᘁ : C)) R
          (dualRow hi lo ((P.drawnOutputs c).map (moveLabel (Q.shift c)))) (𝟙_ C) ⟶
        slotsObj S (fun j => ((S j)ᘁ : C)) R
          (dualRow hi lo ((P.drawnInputs c).map (moveLabel (Q.shift c)))) (𝟙_ C))
    (hw : StateSum.wordLetters deg Q.word
        (dualRow hi lo (layerTop P.drawnInputs Q.shift Q.segments)) =
      dualRow hi lo (layerBottom P.drawnOutputs Q.shift Q.segments))
    (x₀ : StateSum.RowSlot J I₀) (Ts Ts' : List (G × J × J))
    (hTs : Ts = rowSlots (pageEdge Q.word (ρ.comap (pageFront Q.word Q.layout.rects)))
      (slitPair id (Q.topHalves hi lo)))
    (hTs' : Ts' = rowSlots (pageEdge Q.word (ρ.comap (pageBack Q.word Q.layout.rects)))
      (slitPair id (Q.bottomHalves hi lo))) :
    LinearMap.trace k _ (Linear.rightComp k (S (r 0))
      ((StateSum.wordMap deg hR D₀ hS.mem Q.word
          (dualRow hi lo (layerTop P.drawnInputs Q.shift Q.segments))
          ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3)) ≫
        eqToHom (congrArg (fun q => slotsObj S (fun j => ((S j)ᘁ : C)) R q
          ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3))) hw) ≫
        segsMap hi lo P.drawnInputs P.drawnOutputs Q.shift mc Q.segments
          ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3))) ▷ (((S (r 2))ᘁ : C) ⊗ ((S (r 1))ᘁ : C)))) =
      ∑ q₀ ∈ CouponRows.turnedSet deg st (rowRim r) Ts x₀,
        ∑ q₁ ∈ CouponRows.turnedSet deg st (rowRim r) Ts' x₀,
          (if CouponRows.IsJoined Q.layout.size Q.layout.first
              (turnedColouring (n := Q.slots) (rowRim r)
                (slitPair id (Q.topHalves hi lo))
                (q₀.labels x₀))
              (turnedColouring (n := Q.slots) (rowRim r)
                (slitPair id (Q.bottomHalves hi lo)) (q₁.labels x₀)) then
            ∏ e, segMatrix S (fun j => ((S j)ᘁ : C)) D₀ B B' hR hS.mem hi lo P.drawnInputs
              P.drawnOutputs Q.shift mc e
              (gapSide (turnedColouring (n := Q.slots) (rowRim r)
                  (slitPair id (Q.bottomHalves hi lo)) (q₁.labels x₀))
                ⟨Q.layout.first e,
                  Nat.lt_succ_of_le (le_of_add_le_left (Q.layout.first_add_le e))⟩)
              (gapSide (turnedColouring (n := Q.slots) (rowRim r)
                  (slitPair id (Q.bottomHalves hi lo)) (q₁.labels x₀))
                ⟨Q.layout.first e + Q.layout.size e,
                  Nat.lt_succ_of_le (Q.layout.first_add_le e)⟩)
              (couponCells Q.layout.size Q.layout.first Q.layout.first_add_le
                (turnedColouring (rowRim r)
                  (slitPair id (Q.bottomHalves hi lo)) (q₁.labels x₀)) e)
              (couponCells Q.layout.size Q.layout.first Q.layout.first_add_le
                (turnedColouring (rowRim r)
                  (slitPair id (Q.topHalves hi lo))
                  (q₀.labels x₀)) e)
          else 0) *
            ∑ xr ∈ StateSum.rowSet deg st (rowRim r) Ts x₀,
              ∑ y ∈ BookStages.freeColourings Q.word (middleDegree (turnFlips Q.word)
                  ((bookSchedule Q.word).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph Q.word)
                  (bookHomeomorph_apply Q.word)
                  (fun p => (Model.pageMonodromy_mem_innerPage_iff Q.word _).trans
                    ((bookSchedule Q.word).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p))
                  (isBookMap_turnedBook Q.word) (Q.layout.isCutMap hd hd₀)
                  (ρ.comap (squeezedIncl Q.word Q.layout.rects d (bookSchedule Q.word).isotopy)))
                  col st (Sum.elim r (Q.topHalves hi lo))
                  (bookFlips Q.word).length,
                CouponRows.gapsKernel (gapBack
                    (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gn
                    fun j => tr (S j) (𝟙 (S j))) (rowRim r) q₀ xr *
                  StateSum.stepSum (BookStages.freeColourings Q.word
                    (middleDegree (turnFlips Q.word)
                    ((bookSchedule Q.word).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph Q.word)
                    (bookHomeomorph_apply Q.word)
                    (fun p => (Model.pageMonodromy_mem_innerPage_iff Q.word _).trans
                      ((bookSchedule Q.word).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p))
                    (isBookMap_turnedBook Q.word) (Q.layout.isCutMap hd hd₀)
                    (ρ.comap (squeezedIncl Q.word Q.layout.rects d (bookSchedule Q.word).isotopy)))
                    col st (Sum.elim r (Q.topHalves hi lo)))
                    (BookStages.freeStep Q.word
                      (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gp
                      (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gn
                      fun j => tr (S j) (𝟙 (S j)))
                    0 (bookFlips Q.word).length
                    (rowColouring (rowRim r)
                      (slitPair id (Q.topHalves hi lo))
                      (xr.labels x₀) ∘ (number Q.slots).symm) y *
                  CouponRows.gapsKernel (gapTurn
                    (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gp
                    fun j => tr (S j) (𝟙 (S j))) (rowRim r)
                    (BookStages.labelsIndex Ts'.length
                      (readLabels (y ∘ rowPlace Q.word (bookWord Q.word).length))) q₁ := by
  have hbot : Q.bottomHalves hi lo =
      fun c => bif c.2 then hi (Q.bottomAt c.1).2 else lo (Q.bottomAt c.1).2 :=
    funext fun c => by simp only [bottomHalves, Q.topAt_snd, Equiv.apply_symm_apply]
  have emid := middleDegree_turned ρ (Q.layout.isCutMap hd hd₀)
  have htop : dualRow hi lo (layerTop P.drawnInputs Q.shift Q.segments) = Ts := by
    rw [hTs]; exact Q.dualRow_layerTop_eq_rowSlots hi lo hfront
  have hbottom : dualRow hi lo (layerBottom P.drawnOutputs Q.shift Q.segments) = Ts' := by
    rw [hTs', hbot]; exact Q.dualRow_layerBottom_eq_rowSlots hi lo hback
  have hsnd : (dualRow hi lo (layerBottom P.drawnOutputs Q.shift Q.segments)).map (fun t => t.2) =
      List.ofFn (slitPair id (Q.bottomHalves hi lo)) := by
    rw [hbottom, hTs', rowSlots, List.map_ofFn]
    rfl
  subst htop hbottom
  refine BookStages.trace_rightComp_word_coupons_joined
    (isFlipDegrees_middle (turnFlips Q.word) _ _ _ _ (isBookMap_turnedBook Q.word)
      (Q.layout.isCutMap hd hd₀) _)
    (middleDegree_trans (turnFlips Q.word) _ _ _ _ (isBookMap_turnedBook Q.word)
      (Q.layout.isCutMap hd hd₀) _)
    (d := Q.slotDegree) (emid.symm ▸ hfront.isEdgeDegree) hcol (fun m => ?_) (fun l => hlo _)
    (fun l => hhi _) hR D₀ hS hi lo P.drawnInputs P.drawnOutputs Q.shift mc hdeg hst hzero hinv
    hcyc hsep hdim hc hH hu Q.layout.size Q.layout.first Q.layout.first_add_le
    (fun c => P.length_drawnInputs c) (fun c => P.length_drawnOutputs c) Q.segments
    Q.segments_perm (fun i c h => Q.segStart_segments i c h) Q.segStart_segments_length hlev ?_
    hsnd (fun l hl => ?_) hw x₀
  · rw [emid]; exact hr m
  · rw [emid]; exact hTs
  · have h := Q.bottomAt_eq_topAt (i := l) fun ⟨a, e⟩ => hl a.1 (by
      subst e
      simp [CutExterior.Layout.slot])
    have e := congrFun hbot
    refine Prod.ext ?_ ?_ <;> simp [slitPair, topHalves, e, h]

end Trace

include hγ hw hdA hρ hfront hback

/-- **The state sum of the cut book of a presentation is its value**: with a functional of the
free faces that at every colouring of the two ends gives, times the dimensions on the slits of the
arcs and inside the segments, `z` times the entries of the coupons at the summands with these
labels, the state sum is `z` times the value times powers of the weight of the vertices and of the
dimension. -/
theorem systemSumWith_layout_eq_value [Nonempty J]
    {col : G → Finset J} (hcol : ∀ g, col g = Finset.univ.filter fun j => deg j = g)
    {st : J → J → J → Finset I₀} (hdeg : ∀ a b c, ∀ i ∈ st a b c, deg b = deg a * deg c)
    (hst : IsStateBases S B B' tr st)
    (hzero : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)
    (hinv : ∀ j, Covers γ deg S (deg j)⁻¹)
    (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
      (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
    (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0)
    (htr : ∀ j, tr (S j) (𝟙 (S j)) = scalarDim k (S j))
    {H : G → Prop}
    (hc : HQFTRows.CornerCompleteOn (tr := tr) S (fun j => ((S j)ᘁ : C)) D₀ B B' col H)
    (hH : ∀ i a b, H (turnedEdge ρ (Q.layout.isCutMap hd hd₀) i a b))
    (hu : ∀ W ∈ staticWalks Q.slots, ∀ f ∈ W, ∀ a : Fin (bookFlips Q.word).length,
      HQFTRows.IsUndoneAt f
        (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gp
        (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gn
        col st (fun j => tr (S j) (𝟙 (S j))) (turnedEdge ρ (Q.layout.isCutMap hd hd₀) a))
    (hlev : ∀ (hi lo : P.graph.Arc ⊕ Fin Q.components → J) (r : Fin 6 → J),
      (∀ c, deg (hi c) = (Sum.elim P.colouring.degree Q.linkDegree c)⁻¹) →
      (∀ c, deg (lo c) = 1) → (∀ p, deg (r p) = Q.classDegree ρ (.inl p)) →
      IsLevelCovered P.drawnInputs P.drawnOutputs Q.shift deg S γ hi lo Q.segments (rowRim r))
    (hcov : ∀ p, Covers γ deg S (Q.classDegree ρ (.inl p)))
    {ll : Fin (n 1) → J} {lu : ∀ c, Fin (n (Q.linkDegree c)⁻¹) → J}
    (hll : ∀ j, deg j = 1 ↔ ∃ i, ll i = j) (hll' : Injective ll) (hSll : ∀ i, S (ll i) = R 1 i)
    (hlu : ∀ c j, deg j = (Q.linkDegree c)⁻¹ ↔ ∃ i, lu c i = j) (hlu' : ∀ c, Injective (lu c))
    (hSlu : ∀ c i, S (lu c i) = R _ i)
    (hmod : letI := Grading.GCentre.rightRigid γ
      letI := Grading.GCentre.pivotal γ
      (Crossing.structure' an cr).IsGModular)
    (hD : ∑ i, scalarDim k (R 1 i) ^ 2 ≠ 0) {N : G → ℕ} {T : ∀ a, Fin (N a) → γ.GCentre}
    (hT : ∀ a, (Crossing.structure' an cr).grading.IsRepresentativeSimples k a (T a))
    (hsum : ∀ a, ∑ l, p a l ≫ q a l = 𝟙 _)
    (hp : ∀ a l, p a l ≫ q a l ≫ p a l = p a l) (hq : ∀ a l, q a l ≫ p a l ≫ q a l = q a l)
    (c z : k)
    (Ψ : (Q.layout.cutTriangles → (Fin 3 → J) × I₀) →
      (Q.layout.cutTriangles → (Fin 3 → J) × I₀) → k)
    (hΨ : Q.IsCouponFunctional hR an cr D₀ hS hw0 B B' p q hd hd₀ ρ col st z Ψ) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    systemSumWith (ρ.comap (squeezedIncl Q.word Q.layout.rects d (bookSchedule Q.word).isotopy))
        (Layering.cutSystem (isBookMap_turnedBook Q.word) (Q.layout.isCutMap hd hd₀))
        (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gp
        (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gn col st
        (fun j => tr (S j) (𝟙 (S j))) c
        (fun χ s => Ψ
          (fun i => centreColour (Layering.cutSystem (isBookMap_turnedBook Q.word)
            (Q.layout.isCutMap hd hd₀)) χ s (lastFace (turnedLayering Q.word) i))
          fun i => centreColour (Layering.cutSystem (isBookMap_turnedBook Q.word)
            (Q.layout.isCutMap hd hd₀)) χ s (firstFace (turnedLayering Q.word) i)) =
      c⁻¹ ^ (Layering.cutSystem (isBookMap_turnedBook Q.word)
          (Q.layout.isCutMap hd hd₀)).vertexPoints.card *
        (z * ((∑ i, scalarDim k (R 1 i) ^ 2) ^ (2 * Q.components + 6) *
          Q.value (∑ i, scalarDim k (R 1 i) ^ 2) N T (fun a => (hT a).mem))) := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  set hB := isDualPair_of_isStateBases S hst hzero
  set hg := Q.layout.isCutMap hd hd₀
  let x₀ : StateSum.RowSlot J I₀ :=
    let j₀ := Classical.arbitrary J
    ⟨j₀, j₀, j₀, j₀, j₀, fun _ => Classical.arbitrary I₀⟩
  refine (Q.systemSumWith_layout hd hd₀ ρ hρ hfront hcol hdeg _ _ _ c x₀ Ψ).trans
    (congrArg (_ * ·) ?_)
  have hv := Q.value_eq_sum_rim_finite hR an cr hw0 hγ hS hw (ll := ll) (lu := lu)
    (fun i => (hll _).2 ⟨i, rfl⟩) hSll (fun c i => (hlu c _).2 ⟨i, rfl⟩) hSlu hiA loA
    (fun a l => by rw [(hdA a l).1, (hdA a l).2, inv_one, mul_one]) D₀ hmod hD hT p q hsum hp hq
    (fun p => Q.classDegree ρ (.inl p)) hcov (Q.rimRelation_front hfront)
    (fun p => col (Q.classDegree ρ (.inl p))) (fun p j => by simp [hcol])
  set D := ∑ i, scalarDim k (R 1 i) ^ 2
  rw [hv, ← mul_assoc (D ^ (2 * Q.components + 6)), ← zpow_natCast, ← zpow_add₀ hD,
    show ((2 * Q.components + 6 : ℕ) : ℤ) + (-(2 * Q.components : ℤ) - 6) = 0 by push_cast; ring,
    zpow_zero, one_mul]
  -- the labels of the components
  let uC : (Q.BoundClass → J) → Fin Q.components → J := fun ℓ e => ℓ (.inr (.inr e, true))
  let lC : (Q.BoundClass → J) → Fin Q.components → J := fun ℓ e => ℓ (.inr (.inr e, false))
  have hcls : (fun y => col (Q.classDegree ρ y)) =
      Sum.elim (fun p => col (Q.classDegree ρ (.inl p)))
      (fun y : (P.graph.Arc ⊕ Fin Q.components) × Bool => Sum.elim
        (fun a => bif y.2 then col (P.colouring.degree a)⁻¹ else col 1)
        (fun e => bif y.2 then Finset.univ.image (lu e) else Finset.univ.image ll) y.1) := by
    funext y
    rcases y with y | ⟨a | e, _ | _⟩
    all_goals first
      | rfl
      | (ext j; simp [classDegree, hcol, hll, hlu])
  have hclass : ∀ ℓ ∈ Fintype.piFinset (fun y => col (Q.classDegree ρ y)),
      ∀ y, deg (ℓ y) = Q.classDegree ρ y := fun ℓ hℓ y => by
    simpa [hcol] using Fintype.mem_piFinset.1 hℓ y
  set gp := (categoryLabelModel tr S B B' hB).gp
  set gn := (categoryLabelModel tr S B B' hB).gn
  set dim : J → k := fun j => tr (S j) (𝟙 (S j)) with hdim'
  set δ := middleDegree (turnFlips Q.word)
    ((bookSchedule Q.word).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph Q.word)
    (bookHomeomorph_apply Q.word) (fun p => (Model.pageMonodromy_mem_innerPage_iff Q.word _).trans
      ((bookSchedule Q.word).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p))
    (isBookMap_turnedBook Q.word) hg
    (ρ.comap (squeezedIncl Q.word Q.layout.rects d (bookSchedule Q.word).isotopy))
  set Ef := pageEdge Q.word (ρ.comap (pageFront Q.word Q.layout.rects))
  set Eb := pageEdge Q.word (ρ.comap (pageBack Q.word Q.layout.rects))
  -- the labels of the slits above and below the word, and the rows with these slits
  let hl₀ : (Q.BoundClass → J) → Fin Q.slots → J × J := fun ℓ =>
    slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr)
  let hl₁ : (Q.BoundClass → J) → Fin Q.slots → J × J := fun ℓ =>
    slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr)
  -- the runs between two rows
  let run : ∀ (ℓ : Q.BoundClass → J), StateSum.RowIndex J I₀ (rowSlots Ef (hl₀ ℓ)).length →
      StateSum.RowIndex J I₀ (rowSlots Eb (hl₁ ℓ)).length → k := fun ℓ q q' =>
    ∑ xr ∈ StateSum.rowSet deg st (rowRim (ℓ ∘ Sum.inl)) (rowSlots Ef (hl₀ ℓ)) x₀,
      ∑ y ∈ BookStages.freeColourings Q.word δ col st
          (Sum.elim (ℓ ∘ Sum.inl) (ℓ ∘ Q.boundClass ∘ Sum.inr)) (bookFlips Q.word).length,
        CouponRows.gapsKernel (gapBack gn dim) (rowRim (ℓ ∘ Sum.inl)) q xr *
          StateSum.stepSum (BookStages.freeColourings Q.word δ col st
              (Sum.elim (ℓ ∘ Sum.inl) (ℓ ∘ Q.boundClass ∘ Sum.inr)))
            (BookStages.freeStep Q.word gp gn dim) 0 (bookFlips Q.word).length
            (rowColouring (rowRim (ℓ ∘ Sum.inl)) (hl₀ ℓ) (xr.labels x₀) ∘
              (number Q.slots).symm) y *
          CouponRows.gapsKernel (gapTurn gp dim) (rowRim (ℓ ∘ Sum.inl))
            (BookStages.labelsIndex (rowSlots Eb (hl₁ ℓ)).length
              (readLabels (y ∘ rowPlace Q.word (bookWord Q.word).length))) q'
  -- the part of a choice of summands
  obtain ⟨part, hpart⟩ : ∃ f : (Q.BoundClass → J) → (∀ a, L a) → k, f = fun ℓ κ =>
    (∏ r, dim (ℓ (.inl r))) * (∏ e, dim (uC ℓ e) * dim (lC ℓ e)) *
      ∑ q₀ ∈ CouponRows.turnedSet deg st (rowRim (ℓ ∘ Sum.inl)) (rowSlots Ef (hl₀ ℓ)) x₀,
        ∑ q₁ ∈ CouponRows.turnedSet deg st (rowRim (ℓ ∘ Sum.inl)) (rowSlots Eb (hl₁ ℓ)) x₀,
          (if CouponRows.IsJoined Q.layout.size Q.layout.first
              (turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl)) (hl₀ ℓ) (q₀.labels x₀))
              (turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl)) (hl₁ ℓ) (q₁.labels x₀)) then
            ∏ e, Q.couponEntry hR an cr D₀ hS hw0 B B' p q κ (uC ℓ) (lC ℓ) e
              (gapSide (turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl)) (hl₁ ℓ)
                  (q₁.labels x₀))
                ⟨Q.layout.first e, Nat.lt_succ_of_le (le_of_add_le_left (Q.layout.first_add_le e))⟩)
              (gapSide (turnedColouring (n := Q.slots) (rowRim (ℓ ∘ Sum.inl)) (hl₁ ℓ)
                  (q₁.labels x₀))
                ⟨Q.layout.first e + Q.layout.size e, Nat.lt_succ_of_le (Q.layout.first_add_le e)⟩)
              (couponCells Q.layout.size Q.layout.first Q.layout.first_add_le
                (turnedColouring (rowRim (ℓ ∘ Sum.inl)) (hl₁ ℓ) (q₁.labels x₀)) e)
              (couponCells Q.layout.size Q.layout.first Q.layout.first_add_le
                (turnedColouring (rowRim (ℓ ∘ Sum.inl)) (hl₀ ℓ) (q₀.labels x₀)) e)
          else 0) * run ℓ q₀ q₁ := ⟨_, rfl⟩
  calc
    _ = ∑ ℓ ∈ Fintype.piFinset fun y => col (Q.classDegree ρ y), z * ∑ κ : ∀ a, L a,
        if ∀ a, ℓ (.inr (.inl a, true)) = hiA a (κ a) ∧ ℓ (.inr (.inl a, false)) = loA a (κ a)
          then part ℓ κ else 0 := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [hpart]
      refine Eq.trans ?_ (Q.sum_ends_functional hR an cr D₀ hS hw0 B B' p q hd hd₀ ρ hρ hfront hcol
        hdeg hΨ ℓ (hclass ℓ hℓ) x₀ _ _ rfl rfl (run ℓ))
      rfl
    _ = _ := by
      rw [hcls, ← Finset.mul_sum]
      refine congrArg (z * ·) ?_
      have e := (CouponRows.sum_classLabels (fun p => col (Q.classDegree ρ (.inl p)))
        (fun a => col (P.colouring.degree a)⁻¹) (fun _ => col 1) lu (fun _ => ll) hlu'
        (fun _ => hll')
        hiA loA (fun a l => by simp [hcol, (hdA a l).1])
        (fun a l => by simp [hcol, (hdA a l).2]) part)
      refine Eq.trans (Eq.trans ?eq e) ?_
      case eq => congr!
      refine Finset.sum_congr (by congr!) fun i _ => Finset.sum_congr (by congr!) fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr (by congr!) fun κ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr (by congr!) fun r hr => ?_
      have hr' : ∀ m, deg (r m) = Q.classDegree ρ (.inl m) := fun m => by
        simpa [hcol] using Fintype.mem_piFinset.1 hr m
      set hi : P.graph.Arc ⊕ Fin Q.components → J :=
        Sum.elim (fun a => hiA a (κ a)) fun c => lu c (j c)
      set lo : P.graph.Arc ⊕ Fin Q.components → J :=
        Sum.elim (fun a => loA a (κ a)) fun c => ll (i c)
      have hhi : ∀ c, deg (hi c) = (Sum.elim P.colouring.degree Q.linkDegree c)⁻¹ := fun c => by
        rcases c with a | c
        · exact (hdA a (κ a)).1
        · exact (hlu c _).2 ⟨_, rfl⟩
      have hlo : ∀ c, deg (lo c) = 1 := fun c => by
        rcases c with a | c
        · exact (hdA a (κ a)).2
        · exact (hll _).2 ⟨_, rfl⟩
      rw [hpart]
      simp only [← htr]
      refine Eq.trans ?_ (congrArg (fun t => ((∏ c, tr (S (ll (i c))) (𝟙 _)) *
          ∏ c, tr (S (lu c (j c))) (𝟙 _)) * ((∏ m, tr (S (r m)) (𝟙 _)) * t))
        (Q.trace_eq_sum_turned hR an cr D₀ hS B B' hd hd₀ ρ hfront hback hcol hdeg hst hzero
          hinv hcyc hsep hdim hc hH hu hi lo r hhi hlo hr' (hlev hi lo r hhi hlo hr') _
          (Q.wordLetters_slitRows an cr hi lo fun c => by rw [hhi, hlo, inv_one, mul_one]) x₀ _ _
          rfl rfl)).symm
      simp only [hdim', uC, lC, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false]
      rw [Finset.prod_mul_distrib]
      refine Eq.trans ?_ (mul_assoc _ _ _)
      refine congrArg₂ (· * ·) ?_ ?_
      · ring
      · rfl

end FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

end
