/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.CutFree
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnColours
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.FreeRows
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.MiddleTrace

/-!
# The runs between two turned rows

A turn that is not zero ends at the colours of a row, so the sum between the colours of two turned
rows of the turns, of the runs through a cut book and of the turns back is the sum over the rows
with states at the start and the free colourings at the end of the weights of the gaps and of the
runs through the flips of the book.

## Main results

* `FieldTheoryResults.CutBook.exists_rowColouring_of_turnStep`: a turn ends at a row.
* `FieldTheoryResults.CutBook.sum_turnStep_middle_turnBackStep`: the sum between two turned rows.
-/

open Set Function
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.BookStages

open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open TetraSystem

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {G : Type w'}
  {δ : ℕ → Fin (4 * (n + 1)) → Fin 3 → Fin 3 → G} {I I₀ : Type*} {col : G → Finset I}
  {st : I → I → I → Finset I₀} {lab : Fin 6 ⊕ (Fin n × Bool) → I}

/-- **A colouring of the first row is a free colouring of the first stage.** -/
theorem comp_symm_mem_freeColourings [Group G] {T : Fin (bookFlips w).length → Fin 4 → Fin 4 → G}
    (hδ : IsFlipDegrees w δ T) {x : Index n → (Fin 3 → I) × I₀}
    (hx : x ∈ freeRows w δ col st lab 0) :
    x ∘ (number n).symm ∈ freeColourings w δ col st lab 0 := by
  have e₀ : rowPlace w 0 = number n := by
    rw [rowPlace, List.take_zero]
    exact Equiv.ext fun _ => rfl
  have h := mem_freeRows.1 hx
  rw [e₀, show letterStart n 0 = (staticFlips n).length by
    rw [letterStart, Nat.mul_zero, Nat.add_zero]] at h
  refine (freeColourings_congr (w := w) (δ := δ) (col := col) (st := st) (lab := lab) (k := 0)
    (k' := (staticFlips n).length) ?_ ?_).subset h
  · rw [bookTable, bookTable, List.take_zero, after_nil, bookFlips, List.take_left',
      (runs_staticFlips n).2]
    rfl
  · funext i a b
    obtain ⟨y, rfl⟩ := (number n).surjective i
    exact congrFun (congrFun (congrFun (rowDegree_zero hδ) y) a) b

end FieldTheoryResults.BookStages

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.RimSystem
open FieldTheoryResults.BookStages (labelsIndex freeColourings freeStep slotName)
open StateSum (TetWeights stepSum RowLabels RowSlot RimLabels RowIndex IsRowLabels)
open FieldTheoryResults.CouponRows (gapsKernel setGaps gapsOf)
open FieldTheoryResults.SurgeryHQFT (readLabels_rowColouring)

variable {J I₀ : Type*} {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The colours of a row see only the index of its labels. -/
theorem rowColouring_labelsIndex (r : RimLabels J) (hl : Fin n → J × J) (x₀ : RowSlot J I₀)
    (z : RowLabels J I₀) :
    rowColouring r hl ((labelsIndex n z).labels x₀) = rowColouring r hl z := by
  set z' := (labelsIndex n z).labels x₀
  have hs : ∀ l : Fin n, z'.slot l = z.slot l := fun l => dif_pos l.isLt
  have hz : ∀ g : Fin (n + 1), z'.topAt r.topLeft g = z.topAt r.topLeft g ∧
      (z'.shift g).firstLow = (z.shift g).firstLow ∧
      (z'.shift g).firstAcross = (z.shift g).firstAcross ∧
      (z'.shift g).firstUp = (z.shift g).firstUp ∧
      (z'.shift g).firstDown = (z.shift g).firstDown ∧
      (z'.shift g).state 0 = (z.shift g).state 0 ∧ (z'.shift g).state 1 = (z.shift g).state 1 := by
    intro g
    cases g using Fin.cases with
    | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ g => simp [RowLabels.topAt, shift_succ_eq, hs]
  funext y
  rcases y with ⟨l, b⟩ | ⟨g, b⟩ | b
  · obtain ⟨-, -, -, hu, hd, -⟩ := hz l.castSucc
    rw [Fin.val_castSucc] at hu hd
    cases b <;> simp [rowColouring, hu, hd, hs]
  · obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hz g
    cases b <;> simp [rowColouring, gapColours, h₀, h₁, h₂, h₃, h₄, h₅, h₆]
  · obtain ⟨-, -, -, hu, -⟩ := hz (Fin.last n)
    rw [Fin.val_last] at hu
    cases b
    · rfl
    · simp only [rowColouring, hu]
      rfl

/-- The index of the labels read in the colours of a row is that of the row. -/
theorem labelsIndex_readLabels (r : RimLabels J) (hl : Fin n → J × J) (x₀ : RowSlot J I₀)
    (x : RowIndex J I₀ n) :
    labelsIndex n (readLabels (rowColouring r hl (x.labels x₀))) = x := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := readLabels_rowColouring r hl (x.labels x₀)
  refine Prod.ext (Prod.ext (Prod.ext e₁ e₂) (Prod.ext e₃ e₄)) (Prod.ext e₅ (funext fun l => ?_))
  exact (e₆ l l.isLt).trans (dif_pos l.isLt)

variable {K : Type*} [Field K] (gp gn : TetWeights K J I₀) (dim : J → K)

/-- **The sides round a turned gap**, when a turn is not zero. -/
theorem of_turnStep_ne_zero {a c : Index n → (Fin 3 → J) × I₀}
    (h : turnStep (turnFlips w) ((bookSchedule w).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph w)
        (bookHomeomorph_apply w)
        (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
          ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p))
        gp gn dim (a ∘ (number n).symm) (c ∘ (number n).symm) ≠ 0) :
    (∀ y, (∀ g b, y ≠ .inr (.inl (g, b))) → c y = a y) ∧ ∀ g : Fin (n + 1),
      (c (.inr (.inl (g, true)))).1 0 = (a (.inr (.inl (g, false)))).1 0 ∧
      (c (.inr (.inl (g, true)))).1 1 = (a (.inr (.inl (g, true)))).1 0 ∧
      (c (.inr (.inl (g, false)))).1 1 = (a (.inr (.inl (g, false)))).1 2 ∧
      (c (.inr (.inl (g, false)))).1 2 = (a (.inr (.inl (g, true)))).1 2 ∧
      (c (.inr (.inl (g, false)))).1 0 = (c (.inr (.inl (g, true)))).1 2 := by
  unfold turnStep at h
  split_ifs at h with hoff
  · refine ⟨fun y hy => ?_, fun g => ?_⟩
    · have := hoff (number n y) ((gapFlip_pair_ne_iff y).2 hy)
      exact (congrArg c ((number n).symm_apply_apply y)).symm.trans
        (this.trans (congrArg a ((number n).symm_apply_apply y)))
    · have hs : SidesAgree (![c (.inr (.inl (g, true))), a (.inr (.inl (g, false))),
          a (.inr (.inl (g, true))), c (.inr (.inl (g, false)))]) := by
        by_contra hs
        refine Finset.prod_ne_zero_iff.1 h g (Finset.mem_univ g)
          (if_neg fun h' => hs ?_)
        exact (congrArg SidesAgree (flipColours_firstFlip w a c g)).mp h'
      have h₁ := hs 1 0
      have h₂ := hs 2 0
      have h₃ := hs 1 2
      have h₄ := hs 2 2
      have h₅ := hs 2 1
      have h₆ := hs 0 2
      simp [pairLabel, Fin.succAbove] at h₁ h₂ h₃ h₄ h₅ h₆
      exact ⟨h₁.symm, h₂.symm, h₃.symm, h₄.symm, h₆.symm⟩
  · exact absurd rfl h

/-- **A turn that is not zero ends at the colours of a row.** -/
theorem exists_rowColouring_of_turnStep (r : RimLabels J) (hl : Fin n → J × J) (x₀ : RowSlot J I₀)
    (q : RowIndex J I₀ n) {c : Index n → (Fin 3 → J) × I₀}
    (h : turnStep (turnFlips w) ((bookSchedule w).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph w)
        (bookHomeomorph_apply w)
        (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
          ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p))
        gp gn dim (turnedColouring r hl (q.labels x₀) ∘ (number n).symm)
        (c ∘ (number n).symm) ≠ 0) :
    ∃ p, c = rowColouring r hl ((setGaps q p).labels x₀) := by
  obtain ⟨hoff, hgap⟩ := of_turnStep_ne_zero gp gn dim h
  let z : Fin (n + 1) → J × I₀ × I₀ := fun g => ((c (.inr (.inl (g, true)))).1 2,
    (c (.inr (.inl (g, true)))).2, (c (.inr (.inl (g, false)))).2)
  set p : (J × I₀ × I₀) × (Fin n → J × I₀ × I₀) := (z 0, fun i => z i.succ)
  refine ⟨p, funext fun y => ?_⟩
  have hp : setGaps q (gapsOf (setGaps q p)) = setGaps q p := by
    rw [CouponRows.gapsOf_setGaps]
  obtain ⟨hrow, hs⟩ := (agree_iff_setGaps r hl x₀ q (setGaps q p)).2 hp
  rcases y with l | ⟨g, b⟩ | e
  · exact (hoff _ (by simp)).trans (hrow _ (by simp)).symm
  · obtain ⟨et, e₁, e₂, e₃⟩ := (sidesAgree_gapFaces_iff _ _ _ _).1 (hs g)
    obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := hgap g
    simp only [turnedColouring, turnedGapColours, cond_true, cond_false, Matrix.cons_val]
      at c₀ c₁ c₂ c₃
    have hz : (((setGaps q p).labels x₀).shift g).firstAcross = (z g).1 := by
      cases g using Fin.cases with
      | zero => rfl
      | succ i =>
        rw [Fin.val_succ, (shift_labels_succ r x₀ (setGaps q p) i).2.1]
        rfl
    have hz₀ : (((setGaps q p).labels x₀).shift g).state 0 = (z g).2.1 ∧
        (((setGaps q p).labels x₀).shift g).state 1 = (z g).2.2 := by
      cases g using Fin.cases with
      | zero => exact ⟨rfl, rfl⟩
      | succ i =>
        obtain ⟨-, -, -, -, q₀, q₁, -⟩ := shift_labels_succ r x₀ (setGaps q p) i
        rw [Fin.val_succ, q₀, q₁]
        exact ⟨rfl, rfl⟩
    cases b
    · refine Prod.ext (funext fun m => ?_) hz₀.2.symm
      fin_cases m <;> simp [rowColouring, gapColours, hz, e₁, e₃, c₂, c₃, c₄, z]
    · refine Prod.ext (funext fun m => ?_) hz₀.1.symm
      fin_cases m <;> simp [rowColouring, gapColours, hz, et, e₂, c₀, c₁, z]
  · exact (hoff _ (by simp)).trans (hrow _ (by simp)).symm

/-- **A turn back at a free colouring of the last stage** is the product of the weights of the
gaps at the labels of its row. -/
theorem turnBackStep_of_mem_freeColourings {G : Type w'} [DecidableEq G] [Fintype J] {deg : J → G}
    {col : G → Finset J} (hcol : ∀ g, col g = Finset.univ.filter fun j => deg j = g)
    {st : J → J → J → Finset I₀} {δ : ℕ → Fin (4 * (n + 1)) → Fin 3 → Fin 3 → G} {β : Fin 6 → J}
    {σ : Fin n × Bool → J} (x₀ : RowSlot J I₀) (q : RowIndex J I₀ n)
    {y : Fin (4 * (n + 1)) → (Fin 3 → J) × I₀}
    (hy : y ∈ freeColourings w δ col st (Sum.elim β σ) (bookFlips w).length) :
    turnBackStep (turnFlips w) ((bookSchedule w).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph w)
        (bookHomeomorph_apply w)
        (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
          ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p))
        gp gn dim y (turnedColouring (rowRim β) (slitPair (slotName w (bookWord w).length) σ)
          (q.labels x₀) ∘ (number n).symm ∘ (bookLayering w).closing) =
      gapsKernel (gapTurn gp dim) (rowRim β)
        (labelsIndex n (readLabels (y ∘ rowPlace w (bookWord w).length))) q := by
  set T := y ∘ rowPlace w (bookWord w).length with hT
  have hmem : T ∈ BookStages.freeRows w δ col st (Sum.elim β σ) (bookWord w).length := by
    rw [BookStages.mem_freeRows, hT, comp_assoc, Equiv.self_comp_symm, comp_id, letterStart_length]
    exact hy
  have e : y = rowColouring (rowRim β) (slitPair (slotName w (bookWord w).length) σ)
      ((labelsIndex n (readLabels T)).labels x₀) ∘ (number n).symm ∘
        (bookLayering w).closing := by
    rw [(rowColouring_labelsIndex _ _ x₀ _).trans
      (BookStages.readLabels_freeRows (deg := deg) hcol le_rfl hmem).1]
    funext i
    show y i = y (rowPlace w (bookWord w).length ((number n).symm (wordIndex (bookWord w) i)))
    simp [rowPlace]
  rw [e]
  exact turnBackStep_turned gp gn dim _ _ x₀ w (labelsIndex n (readLabels T)) q

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  {S : Set (Fin (turnedLayering w).size)} {f : C(page n × Icc (0 : ℝ) 1, M)}
  {g : C(page n × Icc (0 : ℝ) 1, N)}
  (hf : IsBookMap (innerPage n) (fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p))) f)
  (hg : (turnedLayering w).IsCutMap S f g)

/-- The sides of a triangle away from the gaps are kept by the turns. -/
theorem cutSide_turn_of_kept {y : Index n} (hy : ∀ a b, y ≠ .inr (.inl (a, b))) :
    cutSide hf hg (n + 1) (number n y) = cutSide hf hg 0 (number n y) := by
  suffices h : ∀ k ≤ n + 1, cutSide hf hg k (number n y) = cutSide hf hg 0 (number n y) from
    h _ le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    set j := firstFlip (turnFlips w) ((bookSchedule w).exists_tri_eq (Nat.zero_le _))
      (bookHomeomorph w) (bookHomeomorph_apply w)
      (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
        ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p)) ⟨k, hk⟩
    have hkeep : (turnedLayering w).Keeps j (number n y) := fun b e =>
      (gapFlip_pair_ne_iff y).2 hy _ b ((pair_firstFlip _ _ _ _ _ _ b).symm.trans e)
    rw [← ih (Nat.le_of_succ_le hk)]
    exact (sideCentre_atSide hf hg (k := (j : ℕ) + 1) j.isLt
      (AtSide.succ (Or.inl (atStage_sideFace (turnedLayering w) _ _)) hkeep)).symm

/-- **The sides of a turned gap before and after the turn**, and the new one. -/
theorem cutSide_turn_gap (a : Fin (n + 1)) :
    cutSide hf hg (n + 1) (number n (.inr (.inl (a, true)))) 0 =
        cutSide hf hg 0 (number n (.inr (.inl (a, false)))) 0 ∧
      cutSide hf hg (n + 1) (number n (.inr (.inl (a, true)))) 1 =
        cutSide hf hg 0 (number n (.inr (.inl (a, true)))) 0 ∧
      cutSide hf hg (n + 1) (number n (.inr (.inl (a, false)))) 1 =
        cutSide hf hg 0 (number n (.inr (.inl (a, false)))) 2 ∧
      cutSide hf hg (n + 1) (number n (.inr (.inl (a, false)))) 2 =
        cutSide hf hg 0 (number n (.inr (.inl (a, true)))) 2 ∧
      ∃ k, cutSide hf hg (n + 1) (number n (.inr (.inl (a, true)))) 2 =
          (Layering.cutSystem hf hg).edgeCentre k ((turnedLayering w).order k 0)
            ((turnedLayering w).order k 2) ∧
        cutSide hf hg (n + 1) (number n (.inr (.inl (a, false)))) 0 =
          (Layering.cutSystem hf hg).edgeCentre k ((turnedLayering w).order k 0)
            ((turnedLayering w).order k 2) := by
  set cover := (bookSchedule w).exists_tri_eq (Nat.zero_le (bookFlips w).length)
  set hU := fun p : page n => (Model.pageMonodromy_mem_innerPage_iff w _).trans
    ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p)
  set j := firstFlip (turnFlips w) cover (bookHomeomorph w) (bookHomeomorph_apply w) hU a
  have hj : (j : ℕ) = a := rfl
  have ho : (turnedLayering w).order j = turnOrder := by
    show (turnFlips w).flipOrder (Fin.castAdd _ a) = _
    simp [Layering.FirstFlips.flipOrder, turnFlips]
  have hpair : ∀ b, (turnedLayering w).pair j b = number n (.inr (.inl (a, !b))) := fun b =>
    (pair_firstFlip _ _ _ _ _ a b).trans (by cases b <;> rfl)
  have hkeep : ∀ (l : Fin (turnedLayering w).flips) b, (l : ℕ) < n + 1 → l ≠ j →
      (turnedLayering w).Keeps l ((turnedLayering w).pair j b) := fun l b hl hne c e => by
    have el : l = firstFlip (turnFlips w) cover (bookHomeomorph w) (bookHomeomorph_apply w) hU
      ⟨l, hl⟩ := Fin.ext rfl
    rw [el] at e
    have := (turnFlips w).pair_injective (a₁ := (⟨l, hl⟩, c)) (a₂ := (a, b))
      ((pair_firstFlip _ _ _ _ _ _ c).symm.trans (e.trans (pair_firstFlip _ _ _ _ _ _ b)))
    exact hne (Fin.ext ((congrArg Fin.val (Prod.mk.inj this).1).trans hj.symm))
  have upp : ∀ b m, cutSide hf hg (n + 1) (number n (.inr (.inl (a, !b)))) m =
      (Layering.cutSystem hf hg).sideCentre (j, upperFace turnOrder b) m := fun b m => by
    have h : AtSide (turnedLayering w) S (n + 1) ((turnedLayering w).pair j b)
        (j, upperFace ((turnedLayering w).order j) b) :=
      Or.inl (Or.inr ⟨b, rfl, rfl, hj ▸ a.isLt, fun l h₁ h₂ => hkeep l b h₂ h₁.ne'⟩)
    rw [ho, hpair] at h
    exact (congrFun (sideCentre_atSide hf hg (Nat.le_add_right _ _) h) m).symm
  have low : ∀ b m, cutSide hf hg 0 (number n (.inr (.inl (a, !b)))) m =
      (Layering.cutSystem hf hg).sideCentre (j, lowerFace turnOrder b) m := fun b m => by
    have h : AtSide (turnedLayering w) S 0 ((turnedLayering w).pair j b)
        (j, lowerFace ((turnedLayering w).order j) b) :=
      Or.inl (Or.inl ⟨b, rfl, rfl, Nat.zero_le _,
        fun l _ h₂ => hkeep l b (lt_trans h₂ (hj ▸ a.isLt)) h₂.ne⟩)
    rw [ho, hpair] at h
    exact (congrFun (sideCentre_atSide hf hg (Nat.zero_le _) h) m).symm
  have same : ∀ {u v : Fin 4} {m l : Fin 3},
      (u.succAbove (m.succAbove 0), u.succAbove (m.succAbove 1)) =
        (v.succAbove (l.succAbove 0), v.succAbove (l.succAbove 1)) →
      (Layering.cutSystem hf hg).sideCentre (j, u) m =
        (Layering.cutSystem hf hg).sideCentre (j, v) l := fun h => by
    unfold TetraSystem.sideCentre
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
  have diag : ∀ {u : Fin 4} {m : Fin 3},
      (u.succAbove (m.succAbove 1), u.succAbove (m.succAbove 0)) = (turnOrder 0, turnOrder 2) →
      (Layering.cutSystem hf hg).sideCentre (j, u) m =
        (Layering.cutSystem hf hg).edgeCentre j ((turnedLayering w).order j 0)
          ((turnedLayering w).order j 2) := fun {u m} h => by
    unfold TetraSystem.sideCentre
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2, ho]
    unfold TetraSystem.edgeCentre
    rw [edgeMiddle_comm]
  exact ⟨(upp false 0).trans ((same (by decide)).trans (low true 0).symm),
    (upp false 1).trans ((same (by decide)).trans (low false 0).symm),
    (upp true 1).trans ((same (by decide)).trans (low true 2).symm),
    (upp true 2).trans ((same (by decide)).trans (low false 2).symm), j,
    (upp false 2).trans (diag (by decide)), (upp true 0).trans (diag (by decide))⟩

section Sum

variable {G : Type w'} [Group G] [DecidableEq G] (ρ : PathDegree N G) {col : G → Finset J}
  {st : J → J → J → Finset I₀} {ζ : Type*} {ez : ζ → N} {β : ζ → J}
  (hgl : ((turnedLayering w).system hf).IsGlued)
  (hρ : ∀ ⦃a b : Fin (turnedLayering w).flips × Fin 4⦄ ⦃l l' : Fin 3⦄,
    (turnedLayering w).IsCut S a → (turnedLayering w).IsCut S b →
    (Layering.cutSystem hf hg).sideCentre a l = (Layering.cutSystem hf hg).sideCentre b l' →
      hg.stageDegree hf ρ ((turnedLayering w).stageOf a).1
          ((turnedLayering w).stageOf a).2 (l.succAbove 0) (l.succAbove 1) =
        hg.stageDegree hf ρ ((turnedLayering w).stageOf b).1
          ((turnedLayering w).stageOf b).2 (l'.succAbove 0) (l'.succAbove 1))
  (hdiag : ∀ k z, ez z ≠ (Layering.cutSystem hf hg).edgeCentre k
    ((turnedLayering w).order k 0) ((turnedLayering w).order k 2))
  (hβ : ∀ z, β z ∈ col (colourDeg ρ (Layering.cutSystem hf hg) (ez z)))

variable [Fintype J] {deg : J → G}
  (hcol : ∀ g, col g = Finset.univ.filter fun j => deg j = g)
  (hdeg : ∀ a b c, ∀ i ∈ st a b c, deg b = deg a * deg c) {d : Fin n → G}
  (h₀ : BookPage.IsEdgeDegree d id fun y => middleDegree (turnFlips w)
    ((bookSchedule w).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph w) (bookHomeomorph_apply w)
    (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
      ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p)) hf hg ρ 0 (number n y))
  {βr : Fin 6 → J} (hrim : ∀ p, deg (βr p) = (BookStages.rimDegree (BookPage.rimOf fun y =>
    middleDegree (turnFlips w)
    ((bookSchedule w).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph w) (bookHomeomorph_apply w)
    (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
      ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p)) hf hg ρ 0 (number n y))
        p)⁻¹)
  {sig : Fin n × Bool → J} (h₁ : ∀ c, deg (sig (c, false)) = 1)
  (h₂ : ∀ c, deg (sig (c, true)) = (d c)⁻¹)

variable [DecidableEq J] [Fintype I₀] [DecidableEq I₀]

omit [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype I₀] [DecidableEq I₀] in
include hgl hρ hdiag in
/-- **A free colouring reached by a turn has the colours of the cut book.** -/
theorem mem_cutColours_of_turnStep_ne_zero {a c : Index n → (Fin 3 → J) × I₀}
    (hσ : ∀ y l, (a y).1 l ∈ fixColours ez (fun p => col (colourDeg ρ (Layering.cutSystem hf hg) p))
      β (cutSide hf hg 0 (number n y) l))
    {lab : Fin 6 ⊕ (Fin n × Bool) → J}
    (hc : c ∘ (number n).symm ∈ freeColourings w (middleDegree (turnFlips w)
      ((bookSchedule w).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph w) (bookHomeomorph_apply w)
      (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
        ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p)) hf hg ρ) col st lab 0)
    (hne : turnStep (turnFlips w) ((bookSchedule w).exists_tri_eq (Nat.zero_le _))
      (bookHomeomorph w) (bookHomeomorph_apply w)
      (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
        ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p))
      gp gn dim (a ∘ (number n).symm) (c ∘ (number n).symm) ≠ 0) (i : Fin (4 * (n + 1))) :
    c ((number n).symm i) ∈ cutColours hf hg ρ col st ez β (n + 1) i := by
  obtain ⟨y, rfl⟩ := (number n).surjective i
  obtain ⟨hoff, hgap⟩ := of_turnStep_ne_zero gp gn dim hne
  obtain ⟨hd, hs⟩ := (BookStages.mem_freeColourings.1 hc).1 (number n y)
  simp only [comp_apply, Equiv.symm_apply_apply] at hd hs ⊢
  refine mem_faceColours.2 ⟨fun l => ?_, hs⟩
  by_cases hy : ∀ c e, y ≠ .inr (.inl (c, e))
  · rw [cutSide_turn_of_kept hf hg hy, hoff y hy]
    exact hσ y l
  simp only [not_forall, not_not] at hy
  obtain ⟨c, e, rfl⟩ := hy
  obtain ⟨s₀, s₁, s₂, s₃, k, s₄, s₅⟩ := cutSide_turn_gap hf hg c
  obtain ⟨c₀, c₁, c₂, c₃, -⟩ := hgap c
  set δ := middleDegree (turnFlips w) ((bookSchedule w).exists_tri_eq (Nat.zero_le _))
    (bookHomeomorph w) (bookHomeomorph_apply w)
    (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
      ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p)) hf hg ρ
  have hnew : ∀ (e : Bool) (l : Fin 3),
      cutSide hf hg (n + 1) (number n (.inr (.inl (c, e)))) l =
        (Layering.cutSystem hf hg).edgeCentre k ((turnedLayering w).order k 0)
          ((turnedLayering w).order k 2) →
      ∀ v ∈ col (δ 0 (number n (.inr (.inl (c, e)))) (l.succAbove 1) (l.succAbove 0)),
        v ∈ fixColours ez (fun p => col (colourDeg ρ (Layering.cutSystem hf hg) p)) β
          (cutSide hf hg (n + 1) (number n (.inr (.inl (c, e)))) l) := fun e l h v hv => by
    rw [fixColours_of_notMem _ β fun z hz => hdiag k z (hz.trans h)]
    refine (congrArg (fun g => v ∈ col g) ?_).mpr hv
    exact hg.colourDeg_atSide hf ρ hgl hρ (Nat.le_add_right _ _)
      (Or.inl (atStage_sideFace (turnedLayering w) _ _)) l
  cases e <;> fin_cases l
  · exact hnew false 0 s₅ _ (hd 0)
  · exact (congrArg₂ (fun v p => v ∈ fixColours ez _ β p) c₂ s₂).mpr (hσ _ 2)
  · exact (congrArg₂ (fun v p => v ∈ fixColours ez _ β p) c₃ s₃).mpr (hσ _ 2)
  · exact (congrArg₂ (fun v p => v ∈ fixColours ez _ β p) c₀ s₀).mpr (hσ _ 0)
  · exact (congrArg₂ (fun v p => v ∈ fixColours ez _ β p) c₁ s₁).mpr (hσ _ 0)
  · exact hnew true 2 s₄ _ (hd 2)

include hgl hρ hdiag hβ hcol hdeg h₀ hrim h₁ h₂

/-- **The sum between two turned rows**: the turns, the runs through the cut book and the turns
back are the weights of the gaps and the runs through the flips of the book. -/
theorem sum_turnStep_middle_turnBackStep {ts ts' : List (G × J × J)}
    (hts : ts = rowSlots (fun y => middleDegree (turnFlips w)
      ((bookSchedule w).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph w) (bookHomeomorph_apply w)
      (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
        ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p)) hf hg ρ 0 (number n y))
      (slitPair id sig))
    (hts' : ts'.length = n) (x₀ : RowSlot J I₀) (q : RowIndex J I₀ ts.length)
    (q' : RowIndex J I₀ ts'.length)
    (hbot : ((q.labels x₀).shift n).firstDown = βr 3)
    (hσ : ∀ i, turnedColouring (rowRim βr) (slitPair id sig) (q.labels x₀) ((number n).symm i) ∈
      cutColours hf hg ρ col st ez β 0 i) :
    ∑ x ∈ Fintype.piFinset (cutColours hf hg ρ col st ez β (n + 1)),
      ∑ y ∈ Fintype.piFinset (cutColours hf hg ρ col st ez β
          (n + 1 + (bookLayering w).flips)),
        turnStep (turnFlips w) ((bookSchedule w).exists_tri_eq (Nat.zero_le _))
            (bookHomeomorph w) (bookHomeomorph_apply w)
            (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
              ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p))
            gp gn dim (turnedColouring (rowRim βr) (slitPair id sig) (q.labels x₀) ∘
              (number n).symm) x *
          stepSum (fun j => Fintype.piFinset (cutColours hf hg ρ col st ez β (n + 1 + j)))
            ((bookLayering w).stepAt ((bookLayering w).flipWeight gp gn dim)) 0
            (bookLayering w).flips x y *
          turnBackStep (turnFlips w) ((bookSchedule w).exists_tri_eq (Nat.zero_le _))
            (bookHomeomorph w) (bookHomeomorph_apply w)
            (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
              ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p))
            gp gn dim y (turnedColouring (rowRim βr)
              (slitPair (slotName w (bookWord w).length) sig) (q'.labels x₀) ∘
              (number n).symm ∘ (bookLayering w).closing) =
      ∑ x ∈ StateSum.rowSet deg st (rowRim βr) ts x₀,
        ∑ y ∈ freeColourings w (middleDegree (turnFlips w)
            ((bookSchedule w).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph w)
            (bookHomeomorph_apply w)
            (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
              ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p)) hf hg ρ)
            col st (Sum.elim βr sig) (bookFlips w).length,
          gapsKernel (gapBack gn dim) (rowRim βr) q x *
            stepSum (freeColourings w (middleDegree (turnFlips w)
              ((bookSchedule w).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph w)
              (bookHomeomorph_apply w)
              (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
                ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p)) hf hg ρ)
              col st (Sum.elim βr sig)) (freeStep w gp gn dim) 0 (bookFlips w).length
              (rowColouring (rowRim βr) (slitPair id sig) (x.labels x₀) ∘ (number n).symm) y *
            gapsKernel (gapTurn gp dim) (rowRim βr)
              (labelsIndex ts'.length (readLabels (y ∘ rowPlace w (bookWord w).length))) q' := by
  have hlen : ts.length = n := by rw [hts, rowSlots, List.length_ofFn]
  rw [show StateSum.rowSet deg st (rowRim βr) ts x₀ = Finset.univ.filter fun x =>
    IsRowLabels deg st (rowRim βr) ts (x.labels x₀) by ext; simp [StateSum.mem_rowSet]]
  revert q q' hlen hts'
  generalize ts.length = a
  generalize ts'.length = b
  intro hb q q' hbot hσ ha
  cases hb.symm
  cases ha.symm
  set cover := (bookSchedule w).exists_tri_eq (Nat.zero_le (bookFlips w).length)
  set hU := fun p : page n => (Model.pageMonodromy_mem_innerPage_iff w _).trans
    ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p)
  set δ := middleDegree (turnFlips w) cover (bookHomeomorph w) (bookHomeomorph_apply w) hU hf hg ρ
  set r := rowRim βr
  set hl := slitPair (n := n) id sig
  set σ := turnedColouring r hl (q.labels x₀) ∘ (number n).symm
  set tau := turnedColouring r (slitPair (slotName w (bookWord w).length) sig) (q'.labels x₀) ∘
    (number n).symm ∘ (bookLayering w).closing
  set turn := turnStep (turnFlips w) cover (bookHomeomorph w) (bookHomeomorph_apply w) hU
    gp gn dim σ
  set back := fun y => turnBackStep (turnFlips w) cover (bookHomeomorph w) (bookHomeomorph_apply w)
    hU gp gn dim y tau
  have hδ := isFlipDegrees_middle (turnFlips w) cover (bookHomeomorph w) (bookHomeomorph_apply w)
    hU hf hg ρ
  have ht := middleDegree_trans (turnFlips w) cover (bookHomeomorph w) (bookHomeomorph_apply w)
    hU hf hg ρ
  have hA := isAllowed_middle (turnFlips w) cover (bookHomeomorph w) (bookHomeomorph_apply w)
    hU hf hg ρ col ez β hgl hρ hdiag hβ
  set emb := fun x : RowIndex J I₀ n => rowColouring r hl (x.labels x₀) ∘ (number n).symm
  have hzero : rowSlots (BookStages.rowDegree w δ 0) (slitPair (slotName w 0) sig) = ts := by
    rw [BookStages.rowDegree_zero hδ, hts, show slotName w 0 = id by funext m; simp [slotName]]
  have hfree : ∀ x : RowIndex J I₀ n, IsRowLabels deg st r ts (x.labels x₀) →
      emb x ∈ freeColourings w δ col st (Sum.elim βr sig) 0 := fun x hx => by
    have h := BookStages.rowColouring_mem_freeRows hδ ht h₀ hcol hrim h₁ h₂ (Nat.zero_le _) hdeg
      ((congrArg (fun t => IsRowLabels deg st r t (x.labels x₀)) hzero).mpr hx)
    rw [show slotName w 0 = id by funext m; simp [slotName]] at h
    exact BookStages.comp_symm_mem_freeColourings hδ h
  have hsigma : ∀ z l, (turnedColouring r hl (q.labels x₀) z).1 l ∈
      fixColours ez (fun p => col (colourDeg ρ (Layering.cutSystem hf hg) p)) β
        (cutSide hf hg 0 (number n z) l) := fun z l => by
    have h := (mem_faceColours.1 (hσ (number n z))).1 l
    rwa [Equiv.symm_apply_apply] at h
  have hcut : ∀ x : RowIndex J I₀ n, IsRowLabels deg st r ts (x.labels x₀) → turn (emb x) ≠ 0 →
      ∀ i, emb x i ∈ cutColours hf hg ρ col st ez β (n + 1) i := fun x hx hne i =>
    mem_cutColours_of_turnStep_ne_zero gp gn dim hf hg ρ hgl hρ hdiag hsigma (hfree x hx) hne i
  have hsurj : ∀ c ∈ Fintype.piFinset (cutColours hf hg ρ col st ez β (n + 1)), turn c ≠ 0 →
      ∃ x : RowIndex J I₀ n, IsRowLabels deg st r ts (x.labels x₀) ∧ emb x = c := fun c hc hne => by
    obtain ⟨c, rfl⟩ : ∃ c' : Index n → (Fin 3 → J) × I₀, c' ∘ (number n).symm = c :=
      ⟨c ∘ number n, funext fun i => congrArg c ((number n).apply_symm_apply i)⟩
    obtain ⟨p, rfl⟩ := exists_rowColouring_of_turnStep gp gn dim r hl x₀ q hne
    have hm : ∀ y, rowColouring r hl ((setGaps q p).labels x₀) y ∈
        cutColours hf hg ρ col st ez β (n + 1) (number n y) := fun y => by
      have h := Fintype.mem_piFinset.1 hc (number n y)
      exact (congrArg (fun z => rowColouring r hl ((setGaps q p).labels x₀) z ∈
        cutColours hf hg ρ col st ez β (n + 1) (number n y))
          ((number n).symm_apply_apply y)).mp h
    refine ⟨setGaps q p, ?_, rfl⟩
    rw [hts]
    refine (FieldTheoryResults.SurgeryHQFT.isRowLabels_iff deg st _ _ _ _).2
      ⟨fun y => (mem_faceColours.1 (hm y)).2, fun l => ?_, ?_⟩
    · have h := hA.le 0 (Nat.zero_le _) _ _ ((mem_faceColours.1 (hm (.inl (l, false)))).1 1)
      rw [hcol, Finset.mem_filter] at h
      exact h.2
    · have h := ((of_turnStep_ne_zero gp gn dim hne).2 (Fin.last n)).2.2.2.1
      simp [rowColouring, gapColours, turnedColouring, turnedGapColours, hbot] at h
      exact h
  set step := fun x y => stepSum
    (fun j => Fintype.piFinset (cutColours hf hg ρ col st ez β (n + 1 + j)))
    ((bookLayering w).stepAt ((bookLayering w).flipWeight gp gn dim)) 0
    (bookLayering w).flips x y
  set inner := fun x => ∑ y ∈ Fintype.piFinset (cutColours hf hg ρ col st ez β
    (n + 1 + (bookLayering w).flips)), step x y * back y
  calc _ = ∑ x ∈ Fintype.piFinset (cutColours hf hg ρ col st ez β (n + 1)), turn x * inner x :=
        Finset.sum_congr rfl fun x _ => by
          simp only [inner, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
    _ = ∑ x ∈ Finset.univ.filter fun x : RowIndex J I₀ n => IsRowLabels deg st r ts (x.labels x₀),
          turn (emb x) * inner (emb x) :=
        (Finset.sum_bij_ne_zero (fun x _ _ => emb x)
          (fun x hx h => Fintype.mem_piFinset.2
            (hcut x (Finset.mem_filter.1 hx).2 (left_ne_zero_of_mul h)))
          (fun x _ _ x' _ _ e => by
            have e' : rowColouring r hl (x.labels x₀) = rowColouring r hl (x'.labels x₀) :=
              (number n).symm.surjective.injective_comp_right e
            rw [← labelsIndex_readLabels r hl x₀ x, e', labelsIndex_readLabels])
          (fun c hc h => by
            obtain ⟨x, hx, rfl⟩ := hsurj c hc (left_ne_zero_of_mul h)
            exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, h, rfl⟩)
          fun _ _ _ => rfl).symm
    _ = _ := Finset.sum_congr rfl fun x hx => by
        replace hx := (Finset.mem_filter.1 hx).2
        rw [show turn (emb x) = gapsKernel (gapBack gn dim) r q x from
          turnStep_turned gp gn dim r hl x₀ w q x]
        by_cases hz : gapsKernel (gapBack gn dim) r q x = 0
        · simp [hz]
        have hne : turn (emb x) ≠ 0 := fun h =>
          hz ((turnStep_turned gp gn dim r hl x₀ w q x).symm.trans h)
        rw [show inner (emb x) = _ from sum_stepSum_cutColours (turnFlips w) cover
          (bookHomeomorph w) (bookHomeomorph_apply w) hU hf hg ρ col st ez β hgl hρ hdiag hβ gp gn
          dim (hfree x hx) (hcut x hx hne) back, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y hy => by
          rw [show back y = _ from turnBackStep_of_mem_freeColourings gp gn dim hcol x₀ q' hy,
            mul_assoc]

end Sum

end FieldTheoryResults.CutBook

end
