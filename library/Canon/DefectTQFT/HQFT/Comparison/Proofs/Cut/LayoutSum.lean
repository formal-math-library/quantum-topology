/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.EndSums
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.PresentationClasses
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.SharedStages
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnedRuns

/-!
# The state sum of the cut book of a presentation over labels of its classes

With the rows at the two ends labelled by the presentation, the state sum of its cut book with a
functional of the free faces is a sum over labels of the classes on the boundary and over two turned
rows that agree away from the coupons of the functional times the runs between the turns.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.classDegree`: the degrees of the classes.

## Main results

* `FieldTheoryResults.CutBook.systemSumWith_turned_open`: the turned cut sum over open colours at the ends.
* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.systemSumWith_layout`: the state sum.
-/

open CategoryTheory TensorCat DefectTQFT HQFT Set Function
open DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.BookPage (rimOf)
open FieldTheoryResults.CutBook FieldTheoryResults.RimSystem
open FieldTheoryResults.CouponRows (IsJoined turnedSet gapsKernel)
open FieldTheoryResults.BookStages (rimDegree freeColourings freeStep labelsIndex slotName)
open StateSum (TetWeights stepSum RowSlot RowIndex)
open scoped Classical

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutBook

variable {Y M N : Type} [MetricSpace Y] [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
  [T2Space N] {U : Set Y} {μ : Y → Y} {L : Layering Y U μ} {m : ℕ}
  (F : L.FirstFlips m) (cover : ∀ p, ∃ i q, L.tri 0 i q = p) (e : Y ≃ₜ Y)
  (he : ∀ p, μ p = e p) (hU : ∀ p, e p ∈ U ↔ p ∈ U)
  {K : Type*} [Field K] {I I₀ : Type*} (gp gn : TetWeights K I I₀) (dim : I → K)
  {S : Set (Fin (F.layering cover e he hU).size)} {f : C(Y × Icc (0 : ℝ) 1, M)} {g :
    C(Y × Icc (0 : ℝ) 1, N)}
  (hf : IsBookMap U μ f) (hg : (F.layering cover e he hU).IsCutMap S f g)
  {G : Type w'} [Group G] (ρ : PathDegree N G) (col : G → Finset I)
  (st : I → I → I → Finset I₀) (c : K) {ζ : Type*} [Nonempty I] [Nonempty I₀] [Fintype ζ]

/-- **The turned cut sum over open colours of the two ends**, the labels read off the first. -/
theorem systemSumWith_turned_open [DecidableEq I] [DecidableEq I₀]
    (hgl : ((F.layering cover e he hU).system hf).IsGlued)
    {ez : ζ → N} (hez : Injective ez)
    (hE : ∀ p, (∃ z, ez z = p) ↔ p ∈ (Layering.cutSystem hf hg).edgeCentres ∧
      ∀ k, (Layering.cutSystem hf hg).edgeCentre k ((F.layering cover e he hU).order k 0)
        ((F.layering cover e he hU).order k 2) ≠ p)
    (rep : ζ → Fin (F.layering cover e he hU).size × Fin 3)
    (hrep : ∀ z, cutSide hf hg 0 (rep z).1 (rep z).2 = ez z)
    (Ψ : (S → (Fin 3 → I) × I₀) → (S → (Fin 3 → I) × I₀) → K) :
    systemSumWith ρ (Layering.cutSystem hf hg) gp gn col st dim c
        (fun χ s => Ψ (fun i => centreColour (Layering.cutSystem hf hg) χ s (lastFace
          (F.layering cover e he hU) i))
          fun i => centreColour (Layering.cutSystem hf hg) χ s (firstFace
            (F.layering cover e he hU) i)) =
      c⁻¹ ^ (Layering.cutSystem hf hg).vertexPoints.card *
        ∑ σ ∈ Fintype.piFinset (openColours hf hg ρ col st 0),
          ∑ τ ∈ Fintype.piFinset (openColours hf hg ρ col st (F.layering cover e he hU).flips),
            if (∀ i, i ∉ S → τ i = σ ((F.layering cover e he hU).closing i)) ∧
                SharedEnds hf hg σ τ then
              (∏ z, dim ((σ (rep z).1).1 (rep z).2)) *
                Ψ (fun i => τ i) (fun i => σ ((F.layering cover e he hU).closing i)) *
              ∑ x ∈ Fintype.piFinset (cutColours hf hg ρ col st ez
                  (fun z => (σ (rep z).1).1 (rep z).2) m),
              ∑ y ∈ Fintype.piFinset (cutColours hf hg ρ col st ez
                  (fun z => (σ (rep z).1).1 (rep z).2) (m + L.flips)),
                turnStep F cover e he hU gp gn dim σ x *
                  stepSum (fun j => Fintype.piFinset (cutColours hf hg ρ col st ez
                      (fun z => (σ (rep z).1).1 (rep z).2) (m + j)))
                    (L.stepAt (L.flipWeight gp gn dim)) 0 L.flips x y *
                  turnBackStep F cover e he hU gp gn dim y τ
            else 0 := by
  have hflips : m + L.flips + m = (F.layering cover e he hU).flips := Nat.add_assoc _ _ _
  refine (systemSumWith_turned_shared F cover e he hU gp gn dim hf hg ρ col st c hgl hez hE
    Ψ).trans (congrArg _ ?_)
  rw [hflips]
  simp only [Finset.mul_sum]
  refine (sum_shared_ends hf hg ρ col st hez rep hrep _ fun β σ τ h => ?_).trans
    (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_)
  · simp [h]
  · by_cases h : (∀ i, i ∉ S → τ i = σ ((F.layering cover e he hU).closing i)) ∧
        SharedEnds hf hg σ τ
    · rw [if_pos h, if_pos ⟨⟨h.1, endsAgree_of_sharedEnds hf hg h.2⟩, h.2⟩]
      simp only [mul_assoc]
    · rw [if_neg h, if_neg fun h' => h ⟨h'.1.1, h'.2⟩]
      simp

end FieldTheoryResults.CutBook

namespace FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P) {d : C(page Q.slots, ℝ)} (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4)
  (hd₀ : ∀ p, d p = 0 ↔ p ∉ Q.layout.segments)
  (ρ : PathDegree (DefectTQFT.SurgeryHQFT.OpenBook.CutBook Q.word Q.layout.rects) G)

/-- **The degree of the label of a class on the boundary**: inverse to the rim of the row at the
start, to the arc or component at an upper half and one at a lower half. -/
def classDegree : Q.BoundClass → G :=
  Sum.elim (fun p => (rimDegree (rimOf (pageEdge Q.word
      (ρ.comap (pageFront Q.word Q.layout.rects)))) p)⁻¹)
    fun z => bif z.2 then (Sum.elim P.colouring.degree Q.linkDegree z.1)⁻¹ else 1

variable [T2Space (DefectTQFT.SurgeryHQFT.OpenBook.CutBook Q.word ∅)]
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
          (l.succAbove 0) (l.succAbove 1) =
        (Q.layout.isCutMap hd hd₀).stageDegree (isBookMap_turnedBook Q.word)
          (ρ.comap (squeezedIncl Q.word Q.layout.rects d (bookSchedule Q.word).isotopy))
          ((turnedLayering Q.word).stageOf b).1 ((turnedLayering Q.word).stageOf b).2
          (l'.succAbove 0) (l'.succAbove 1))
  {t : Fin Q.slots → G}
  (hfront : IsRowLabelledAt Q.word (ρ.comap (pageFront Q.word Q.layout.rects)) t Q.slotDegree)
  {J I₀ : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [Fintype I₀] [DecidableEq I₀]
  [Nonempty I₀] {deg : J → G}
  {col : G → Finset J} (hcol : ∀ g, col g = Finset.univ.filter fun j => deg j = g)
  {st : J → J → J → Finset I₀} (hdeg : ∀ a b c, ∀ i ∈ st a b c, deg b = deg a * deg c)

include hfront

omit [T2Space (DefectTQFT.SurgeryHQFT.OpenBook.CutBook Q.word ∅)]
  [T2Space (range ((cutQuot Q.word Q.layout.rects).comp
    ((timeLift Q.word d).comp (isotopyMap (bookSchedule Q.word).isotopy))))] [DecidableEq G] in
/-- A side in a class has its degree. -/
theorem boundDegree_classRep (z : Q.BoundClass) :
    boundDegree Q.layout hd hd₀ ρ (Q.classRep z) = Q.classDegree ρ z := by
  rcases z with p | ⟨c, b⟩
  · exact boundDegree_rim p
  · have h := (Q.exists_topAt_eq c).choose_spec
    obtain ⟨h₀, h₁⟩ := boundDegree_slit (L := Q.layout) (hd := hd) (hd₀ := hd₀) hfront
      (Q.exists_topAt_eq c).choose
    cases b
    · exact h₀
    · refine h₁.trans ?_
      rw [slotDegree, h]
      rfl

include hρ hcol hdeg

/-- **The state sum of the cut book of a presentation** over labels of the classes on the
boundary and over turned rows at the two ends. -/
theorem systemSumWith_layout (gp gn : TetWeights k J I₀) (dim : J → k) (c : k)
    (x₀ : RowSlot J I₀)
    (Ψ : (Q.layout.cutTriangles → (Fin 3 → J) × I₀) →
      (Q.layout.cutTriangles → (Fin 3 → J) × I₀) → k) :
    systemSumWith (ρ.comap (squeezedIncl Q.word Q.layout.rects d (bookSchedule Q.word).isotopy))
        (Layering.cutSystem (isBookMap_turnedBook Q.word) (Q.layout.isCutMap hd hd₀)) gp gn col st
        dim c
        (fun χ s => Ψ
          (fun i => centreColour (Layering.cutSystem (isBookMap_turnedBook Q.word)
            (Q.layout.isCutMap hd hd₀)) χ s (lastFace (turnedLayering Q.word) i))
          fun i => centreColour (Layering.cutSystem (isBookMap_turnedBook Q.word)
            (Q.layout.isCutMap hd hd₀)) χ s (firstFace (turnedLayering Q.word) i)) =
      c⁻¹ ^ (Layering.cutSystem (isBookMap_turnedBook Q.word)
          (Q.layout.isCutMap hd hd₀)).vertexPoints.card *
        ∑ ℓ ∈ Fintype.piFinset fun z => col (Q.classDegree ρ z),
          ∑ q ∈ turnedSet deg st (rowRim (ℓ ∘ Sum.inl))
              (rowSlots (pageEdge Q.word (ρ.comap (pageFront Q.word Q.layout.rects)))
                (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr))) x₀,
            ∑ q' ∈ turnedSet deg st (rowRim (ℓ ∘ Sum.inl))
                (rowSlots (pageEdge Q.word (ρ.comap (pageBack Q.word Q.layout.rects)))
                  (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr))) x₀,
              let T₀ : Index Q.slots → (Fin 3 → J) × I₀ := turnedColouring (rowRim (ℓ ∘ Sum.inl))
                (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr)) (q.labels x₀)
              let T₁ : Index Q.slots → (Fin 3 → J) × I₀ := turnedColouring (rowRim (ℓ ∘ Sum.inl))
                (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr)) (q'.labels x₀)
              if IsJoined Q.layout.size Q.layout.first T₀ T₁ then
                (∏ z : Q.BoundClass, dim (ℓ z)) *
                  (∏ s : InnerSide Q.layout, dim ((T₀ ((number Q.slots).symm
                    (innerSide Q.layout s).1)).1 (innerSide Q.layout s).2)) *
                  Ψ (fun i => T₁ ((number Q.slots).symm ((turnedLayering Q.word).closing i)))
                    (fun i => T₀ ((number Q.slots).symm ((turnedLayering Q.word).closing i))) *
                  ∑ xr ∈ StateSum.rowSet deg st (rowRim (ℓ ∘ Sum.inl))
                      (rowSlots (pageEdge Q.word (ρ.comap (pageFront Q.word Q.layout.rects)))
                        (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr))) x₀,
                    ∑ y ∈ freeColourings Q.word (middleDegree (turnFlips Q.word)
                        ((bookSchedule Q.word).exists_tri_eq (Nat.zero_le _))
                        (bookHomeomorph Q.word) (bookHomeomorph_apply Q.word)
                        (fun p => (Model.pageMonodromy_mem_innerPage_iff Q.word _).trans
                          ((bookSchedule Q.word).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p))
                        (isBookMap_turnedBook Q.word) (Q.layout.isCutMap hd hd₀)
                        (ρ.comap (squeezedIncl Q.word Q.layout.rects d
                          (bookSchedule Q.word).isotopy)))
                        col st (Sum.elim (ℓ ∘ Sum.inl) (ℓ ∘ Q.boundClass ∘ Sum.inr))
                        (bookFlips Q.word).length,
                      gapsKernel (gapBack gn dim) (rowRim (ℓ ∘ Sum.inl)) q xr *
                        stepSum (freeColourings Q.word (middleDegree (turnFlips Q.word)
                          ((bookSchedule Q.word).exists_tri_eq (Nat.zero_le _))
                          (bookHomeomorph Q.word) (bookHomeomorph_apply Q.word)
                          (fun p => (Model.pageMonodromy_mem_innerPage_iff Q.word _).trans
                            ((bookSchedule Q.word).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p))
                          (isBookMap_turnedBook Q.word) (Q.layout.isCutMap hd hd₀)
                          (ρ.comap (squeezedIncl Q.word Q.layout.rects d
                            (bookSchedule Q.word).isotopy)))
                          col st (Sum.elim (ℓ ∘ Sum.inl) (ℓ ∘ Q.boundClass ∘ Sum.inr)))
                          (freeStep Q.word gp gn dim) 0 (bookFlips Q.word).length
                          (rowColouring (rowRim (ℓ ∘ Sum.inl))
                            (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr)) (xr.labels x₀) ∘
                              (number Q.slots).symm) y *
                        gapsKernel (gapTurn gp dim) (rowRim (ℓ ∘ Sum.inl))
                          (labelsIndex (rowSlots
                            (pageEdge Q.word (ρ.comap (pageBack Q.word Q.layout.rects)))
                            (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr))).length
                            (readLabels (y ∘ rowPlace Q.word (bookWord Q.word).length))) q'
              else 0 := by
  set cover := (bookSchedule Q.word).exists_tri_eq (Nat.zero_le (bookFlips Q.word).length)
  set hU := fun p : page Q.slots => (Model.pageMonodromy_mem_innerPage_iff Q.word _).trans
    ((bookSchedule Q.word).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p)
  set hf := isBookMap_turnedBook Q.word
  set hg := Q.layout.isCutMap hd hd₀
  set ρ' := ρ.comap (squeezedIncl Q.word Q.layout.rects d (bookSchedule Q.word).isotopy)
  have hez := Q.classPoint_injective hd hd₀
  refine (systemSumWith_turned_open (turnFlips Q.word) cover (bookHomeomorph Q.word)
    (bookHomeomorph_apply Q.word) hU gp gn dim hf hg ρ' col st c (isGlued_turnedLayering Q.word)
    hez (Q.exists_classPoint_eq_iff hd hd₀) Q.classSide (Q.cutSide_classSide hd hd₀) Ψ).trans
    (congrArg (HMul.hMul _) ?_)
  refine (sum_joinedEnds Q.layout hd hd₀ ρ hρ hcol hdeg Q.boundClass Q.classRep
    Q.boundClass_classRep (fun _ _ => Q.bindPoint_eq_iff_boundClass hd hd₀) x₀ _).trans ?_
  have hrows : ∀ hl : Fin Q.slots → J × J,
      rowSlots (startDegree Q.layout hd hd₀ ρ) hl =
          rowSlots (pageEdge Q.word (ρ.comap (pageFront Q.word Q.layout.rects))) hl ∧
        rowSlots (endDegree Q.layout hd hd₀ ρ) hl =
          rowSlots (pageEdge Q.word (ρ.comap (pageBack Q.word Q.layout.rects))) hl := fun hl =>
    ⟨congrArg List.ofFn (funext fun l =>
        Prod.ext (startDegree_slot (hd := hd) (hd₀ := hd₀) l false 2 0) rfl),
      congrArg List.ofFn (funext fun l =>
        Prod.ext (endDegree_slot (hd := hd) (hd₀ := hd₀) l false 2 0) rfl)⟩
  refine Finset.sum_congr (congrArg Fintype.piFinset (funext fun z =>
    congrArg col (Q.boundDegree_classRep hd hd₀ ρ hfront z))) fun ℓ hℓ => ?_
  rw [show ℓ ∘ Q.boundClass ∘ Sum.inl = ℓ ∘ Sum.inl from rfl]
  have hrim : ∀ p : Fin 6, deg ((ℓ ∘ Sum.inl) p) = (rimDegree (rimOf (pageEdge Q.word
      (ρ.comap (pageFront Q.word Q.layout.rects)))) p)⁻¹ := fun p => by
    simpa [hcol, classDegree] using Fintype.mem_piFinset.1 hℓ (.inl p)
  obtain ⟨e₀, -⟩ := hrows (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr))
  obtain ⟨-, e₁⟩ := hrows (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr))
  rw [e₀, e₁]
  refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun q' hq' => ?_
  refine ite_congr rfl (fun hJ => ?_) fun _ => rfl
  set σ : Fin (turnedLayering Q.word).size → (Fin 3 → J) × I₀ := fun i =>
    turnedColouring (rowRim (ℓ ∘ Sum.inl)) (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr))
      (q.labels x₀) ((number Q.slots).symm i) with hσdef
  set τ : Fin (turnedLayering Q.word).size → (Fin 3 → J) × I₀ := fun i =>
    turnedColouring (rowRim (ℓ ∘ Sum.inl))
      (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr)) (q'.labels x₀)
      ((number Q.slots).symm ((turnedLayering Q.word).closing i))
  -- the start is open and shared
  have hdegℓ : ∀ y, deg (ℓ (Q.boundClass y)) = boundDegree Q.layout hd hd₀ ρ y := fun y => by
    have h := Fintype.mem_piFinset.1 hℓ (Q.boundClass y)
    simp only [hcol, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rw [h, ← Q.boundDegree_classRep hd hd₀ ρ hfront, ← colourDeg_bindPoint Q.layout hd hd₀ ρ hρ,
      ← colourDeg_bindPoint Q.layout hd hd₀ ρ hρ,
      (Q.bindPoint_eq_iff_boundClass hd hd₀).2 (Q.boundClass_classRep (Q.boundClass y))]
  have hstart := (exists_turnedSet_bound_iff hdeg x₀ (isTurnedDegree_startDegree Q.layout hd hd₀ ρ)
    (lab := ℓ ∘ Q.boundClass) hdegℓ _ e₀.symm _).1 ⟨q, hq, rfl⟩
  have hσ₀ : σ ∈ Fintype.piFinset (openColours hf hg ρ' col st 0) :=
    (mem_openColours_start Q.layout hd hd₀ ρ hρ hcol σ).2 fun y => by
      simp only [hσdef, Equiv.symm_apply_apply]
      exact hstart.1 y
  set β : Q.BoundClass ⊕ InnerSide Q.layout → J := fun z =>
    (σ (Q.classSide z).1).1 (Q.classSide z).2
  have hβ : ∀ z, β z ∈ col (colourDeg ρ' (Layering.cutSystem hf hg) (Q.classPoint d z)) :=
    fun z => by
      have h := (mem_faceColours.1 (Fintype.mem_piFinset.1 hσ₀ (Q.classSide z).1)).1
        (Q.classSide z).2
      rwa [Q.cutSide_classSide hd hd₀] at h
  have hclass : ∀ z, β (.inl z) = ℓ z := fun z => by
    have h := congrFun hstart.2.2 (Q.classRep z)
    rw [Function.comp_apply, Q.boundClass_classRep] at h
    refine Eq.trans ?_ h
    simp only [β, σ, classSide, Sum.elim_inl, Equiv.symm_apply_apply]
    rfl
  have hshared : SharedEnds hf hg σ τ := by
    have hend := (exists_turnedSet_bound_iff hdeg x₀ (isTurnedDegree_endDegree Q.layout hd hd₀ ρ)
      (lab := ℓ ∘ Q.boundClass ∘ pullSide Q.word) (fun y => (hdegℓ _).trans
        (endDegree_boundSide Q.layout hd hd₀ ρ hρ y).symm) _ e₁.symm _).1 ⟨q', hq', rfl⟩
    have hσI : (fun y => σ (number Q.slots y)) = turnedColouring (rowRim (ℓ ∘ Sum.inl))
        (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr)) (q.labels x₀) :=
      funext fun y => by simp [σ]
    have hτI : endRow τ = turnedColouring (rowRim (ℓ ∘ Sum.inl))
        (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr)) (q'.labels x₀) :=
      funext fun y => congrArg (turnedColouring (rowRim (ℓ ∘ Sum.inl))
        (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr)) (q'.labels x₀))
        ((congrArg (number Q.slots).symm
        ((turnedLayering Q.word).closing.apply_symm_apply _)).trans
          ((number Q.slots).symm_apply_apply y))
    refine ((close_and_sharedEnds_iff Q.layout hd hd₀ σ τ).2 ?_).2
    rw [hσI, hτI]
    refine ⟨hstart.2.1, hend.2.1, hJ, fun y y' h => ?_, fun y => ?_⟩
    · exact (congrFun hstart.2.2 y).trans ((congrArg ℓ
        ((Q.bindPoint_eq_iff_boundClass hd hd₀).1 h)).trans (congrFun hstart.2.2 y').symm)
    · exact (congrFun hend.2.2 y).trans (congrFun hstart.2.2 (pullSide Q.word y)).symm
  have hσc : ∀ i, σ i ∈ cutColours hf hg ρ' col st (Q.classPoint d) β 0 i := fun i =>
    (mem_cutColours_iff hf hg ρ' col st hez hβ).2 ⟨Fintype.mem_piFinset.1 hσ₀ i, fun m z hz =>
      hshared false false i (Q.classSide z).1 m (Q.classSide z).2
        (hz.trans (Q.cutSide_classSide hd hd₀ z).symm)⟩
  have hmid : ∀ E : Index Q.slots → Fin 3 → Fin 3 → G, E = pageEdge Q.word
      (ρ.comap (pageFront Q.word Q.layout.rects)) → DefectTQFT.BookPage.IsEdgeDegree Q.slotDegree id
        E := fun E e => e ▸ hfront.isEdgeDegree
  have emid := middleDegree_turned ρ hg
  have hslot : ∀ m : Fin Q.slots, ℓ (Q.boundClass (.inr (slotName Q.word (bookWord Q.word).length m,
      true))) = ℓ (Q.boundClass (pullSide Q.word (.inr (m, true)))) ∧
      ℓ (Q.boundClass (.inr (slotName Q.word (bookWord Q.word).length m,
      false))) = ℓ (Q.boundClass (pullSide Q.word (.inr (m, false)))) := fun m => by
    simp [slotName, pullSide, strandPerm_bookWord, Equiv.Perm.inv_def]
  have hpair : slitPair (slotName Q.word (bookWord Q.word).length) (ℓ ∘ Q.boundClass ∘ Sum.inr) =
      slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr) :=
    funext fun m => Prod.ext (hslot m).1 (hslot m).2
  have hbot : ((q.labels x₀).shift Q.slots).firstDown = (ℓ ∘ Sum.inl) 3 :=
    congrFun hstart.2.2 (.inl 3)
  have hD1 := sum_turnStep_middle_turnBackStep gp gn dim hf hg ρ' (isGlued_turnedLayering Q.word)
    hρ (fun j z h => ((Q.exists_classPoint_eq_iff hd hd₀ _).1 ⟨z, rfl⟩).2 j h.symm) hβ hcol hdeg
    (hmid _ emid) (βr := ℓ ∘ Sum.inl) (fun p => by rw [emid]; exact hrim p)
    (sig := ℓ ∘ Q.boundClass ∘ Sum.inr)
    (fun l => (hdegℓ (.inr (l, false))).trans (boundDegree_slit hfront l).1)
    (fun l => (hdegℓ (.inr (l, true))).trans (boundDegree_slit hfront l).2)
    (ts := rowSlots (pageEdge Q.word (ρ.comap (pageFront Q.word Q.layout.rects)))
      (slitPair id (ℓ ∘ Q.boundClass ∘ Sum.inr)))
    (ts' := rowSlots (pageEdge Q.word (ρ.comap (pageBack Q.word Q.layout.rects)))
      (slitPair id (ℓ ∘ Q.boundClass ∘ pullSide Q.word ∘ Sum.inr)))
    (by rw [emid]) List.length_ofFn x₀ q q' hbot hσc
  rw [hpair] at hD1
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ rfl) hD1
  exact (Fintype.prod_sum_type fun z => dim (β z)).trans (by simp only [hclass]; rfl)

end FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

end
