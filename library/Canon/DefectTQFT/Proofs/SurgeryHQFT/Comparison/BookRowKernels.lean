/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookStages
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.StageSides
import Canon.Lemmas.StateSum.StepSums

/-!
# The state sum of an open book as a trace over colourings of the row

Before every letter the table of the open book is the row with the slits renamed, and so it is at
the end of the excursions at rest and at the closing.  So the closed product of the steps of the
flips is the trace of a product of operators on the colourings of the row: one for the excursions
at rest and one for the nine flips of every letter.  Only colourings with one label at every
common side count.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.rowPlace`: the place of a triangle of the row.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.bookColourings`, `bookStep`: the colourings of a
  stage and the step of a flip.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.rowColourings`, `restKernel`, `letterKernel`: the
  colourings of the row before a letter and the two kinds of operators.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.flipColours_lowerFace`, `flipColours_upperFace`: the
  colours at a flip.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.rowColours_rim`, `rowColours_slit`,
  `rowColours_inner`: the labels allowed in the row.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.systemSum_system_rows`: the trace.
-/

open Set Function
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open TetraSystem Stages
open StateSum (TetWeights stepSum)
open Model (Vertex rename)

namespace Layering

variable {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ : Y → Y} (L : Layering Y U μ) {α : Type*}

theorem flipColours_lowerFace (k : Fin L.flips) (σ σ' : Fin L.size → α) (b : Bool) :
    L.flipColours k σ σ' (lowerFace (L.order k) b) = σ (L.pair k b) := by
  rw [flipColours, if_pos ⟨b, rfl⟩, stageOf_lowerFace]

theorem flipColours_upperFace (k : Fin L.flips) (σ σ' : Fin L.size → α) (b : Bool) :
    L.flipColours k σ σ' (upperFace (L.order k) b) = σ' (L.pair k b) := by
  rw [flipColours, if_neg fun ⟨b', e⟩ => lowerFace_ne_upperFace _ _ _ e.symm, stageOf_upperFace]

variable {R : Type*} [CommSemiring R] (F : Fin L.flips → (Fin 4 → α) → R)

/-- The steps of the flips, numbered. -/
def stepAt (k : ℕ) (σ σ' : Fin L.size → α) : R :=
  if hk : k < L.flips then L.transfer F ⟨k, hk⟩ σ σ' else 0

open scoped Classical in
/-- **The sum over closed colourings of the stages is a trace**, through smaller sets of
colourings that hold every colouring of the stages with a nonzero weight at every flip. -/
theorem sum_closed_eq_stepSum (A : ℕ → Fin L.size → Finset α)
    (B : ℕ → Finset (Fin L.size → α)) (hBA : ∀ k, ∀ σ ∈ B k, ∀ i, σ i ∈ A k i)
    (hne : ∀ S, L.IsStageColouring S → (∀ k i, S k i ∈ A (k : Fin (L.flips + 1)) i) →
      (∀ l, F l (L.flipColours l (S l.castSucc) (S l.succ)) ≠ 0) →
      ∀ k : Fin (L.flips + 1), S k ∈ B k)
    (hend : ∀ σ ∈ B 0, σ ∘ L.closing ∈ B L.flips) :
    ∑ S ∈ (Fintype.piFinset fun k : Fin (L.flips + 1) => Fintype.piFinset (A k)).filter
        (fun S => ∀ i, S (Fin.last L.flips) i = S 0 (L.closing i)),
      ∏ k, L.transfer F k (S k.castSucc) (S k.succ) =
    ∑ σ ∈ B 0, stepSum B (L.stepAt F) 0 L.flips σ (σ ∘ L.closing) := by
  refine StateSum.sum_closedRuns_of_ne_zero B (L.stepAt F) L.flips (fun σ => σ ∘ L.closing)
    (g := fun S => ∏ k, L.transfer F k (S k.castSucc) (S k.succ))
    (A := fun k => Fintype.piFinset (A k)) ?_
    (fun S => Finset.prod_congr rfl fun k _ => by simp [stepAt])
    (fun k _ σ hσ => Fintype.mem_piFinset.2 (hBA k σ hσ)) (fun S hS h => ?_) hend
  · intro S
    simp [funext_iff]
  simp only [Finset.mem_filter, Fintype.mem_piFinset] at hS
  have hstep : ∀ l, L.transfer F l (S l.castSucc) (S l.succ) ≠ 0 := fun l =>
    fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ l) h0)
  refine hne S ⟨fun l i hk => ?_, hS.2⟩ hS.1 fun l h0 => ?_
  · by_contra h'
    exact hstep l (if_neg fun h'' => h' (h'' i hk))
  · refine hstep l ?_
    rw [transfer]
    split_ifs
    exacts [h0, rfl]

end Layering

namespace Stages

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The place in the table before a letter of a triangle of the row. -/
def rowPlace (j : ℕ) : Index n ≃ Fin (4 * (n + 1)) :=
  (number n).trans (wordIndex ((bookWord w).take j)).symm

/-- The table before a letter is the row renamed. -/
theorem bookTable_rowPlace {j : ℕ} (hj : j ≤ (bookWord w).length) (y : Index n) :
    bookTable w (letterStart n j) (rowPlace w j y) =
      renameTri (rename (Braid.strandPerm ((bookWord w).take j))⁻¹) (rowTable n (number n y)) :=
  after_letterStart hj (number n y)

theorem rename_rimPair (π : Equiv.Perm (Fin n)) (j : Fin 6) :
    rename π (Model.rimPair n j).1 = (Model.rimPair n j).1 ∧
      rename π (Model.rimPair n j).2 = (Model.rimPair n j).2 := by
  fin_cases j <;> exact ⟨rfl, rfl⟩

theorem sidePair_rowPlace {j : ℕ} (hj : j ≤ (bookWord w).length) (y : Index n) (m : Fin 3) :
    sidePair (bookTable w (letterStart n j) (rowPlace w j y)) m =
      (sidePair (rowTable n (number n y)) m).map
        (rename (Braid.strandPerm ((bookWord w).take j))⁻¹) := by
  simp [bookTable_rowPlace w hj, sidePair, renameTri]

end Stages

namespace Presentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t₀ : Fin n → G}
  {d₀ : ReshetikhinTuraev.Component w → G} {o : Manifold.Orientation J M} {g : C(M, X)}
  (P : Presentation φ w t₀ d₀ o g) [T2Space M] {C : Fin (bookLayering w).flips → Set (page n)}
  {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h) {B : Set M} (hB : B = ∅)
  (ρ : PathDegree M G) {K : Type*} [Field K] {I I₀ : Type*} (gp gn : TetWeights K I I₀)
  (col : G → Finset I) (st : I → I → I → Finset I₀) (dim : I → K) (c : K)
  (β : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) → I)

open scoped Classical in
/-- The colourings of a stage: allowed colours with one label at every common side. -/
def bookColourings (k : ℕ) : Finset (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) :=
  (Fintype.piFinset fun i : Fin (4 * (n + 1)) => P.stageColours hh ρ col st β k i).filter
    (SidesShared (bookTable w k))

/-- The step of a flip. -/
def bookStep (k : ℕ) (σ σ' : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) : K :=
  ((bookLayering w).withHeights hh).stepAt
    (((bookLayering w).withHeights hh).flipWeight gp gn dim) k σ σ'

open scoped Classical in
/-- The colourings of the row before a letter. -/
def rowColourings (j : ℕ) : Finset (Index n → (Fin 3 → I) × I₀) :=
  (Fintype.piFinset fun y =>
      P.stageColours hh ρ col st β (letterStart n j) (rowPlace w j y)).filter
    (SidesShared fun y => rowTable n (number n y))

theorem mem_bookColourings {k : ℕ} {σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀} :
    σ ∈ P.bookColourings hh ρ col st β k ↔
      (∀ i : Fin (4 * (n + 1)), σ i ∈ P.stageColours hh ρ col st β k i) ∧
        SidesShared (bookTable w k) σ := by
  simp [bookColourings]

theorem mem_rowColourings {j : ℕ} {σ : Index n → (Fin 3 → I) × I₀} :
    σ ∈ P.rowColourings hh ρ col st β j ↔
      (∀ y, σ y ∈ P.stageColours hh ρ col st β (letterStart n j) (rowPlace w j y)) ∧
        SidesShared (fun y => rowTable n (number n y)) σ := by
  simp [rowColourings]

/-- The operator of the excursions at rest. -/
def restKernel (σ σ' : Index n → (Fin 3 → I) × I₀) : K :=
  stepSum (P.bookColourings hh ρ col st β) (bookStep hh gp gn dim) 0
    (staticFlips n).length (σ ∘ (rowPlace w 0).symm) (σ' ∘ (rowPlace w 0).symm)

/-- The operator of the nine flips of a letter. -/
def letterKernel (j : ℕ) (σ σ' : Index n → (Fin 3 → I) × I₀) : K :=
  stepSum (P.bookColourings hh ρ col st β) (bookStep hh gp gn dim) (letterStart n j) 9
    (σ ∘ (rowPlace w j).symm) (σ' ∘ (rowPlace w (j + 1)).symm)

/-- A side of the rim in the row has the label of that side. -/
theorem rowColours_rim {j : ℕ} (hj : j ≤ (bookWord w).length) {y : Index n} {m : Fin 3}
    {l : Fin 6} (e : sidePair (rowTable n (number n y)) m =
      s((Model.rimPair n l).1, (Model.rimPair n l).2)) :
    P.sideColours hh ρ col β (letterStart n j) (rowPlace w j y) m = {β (.inl l)} := by
  refine P.sideColours_rim hh ρ col β (letterStart_le hj) ?_
  rw [sidePair_rowPlace w hj, e, Sym2.map_mk, (rename_rimPair _ l).1, (rename_rimPair _ l).2]

/-- A slit in the row has the label of that half at the component through its slot. -/
theorem rowColours_slit {j : ℕ} (hj : j ≤ (bookWord w).length) {y : Index n} {m : Fin 3}
    {l : Fin n}
    (e : sidePair (rowTable n (number n y)) m = s(Vertex.leftEnd l, Vertex.rightEnd l)) :
    P.sideColours hh ρ col β (letterStart n j) (rowPlace w j y) m =
      {β (.inr (stageLab w j l, Model.side (rowStage n) (number n y) l))} := by
  set π := Braid.strandPerm ((bookWord w).take j)
  refine (P.sideColours_slit hh ρ col β (letterStart_le hj) (l := π⁻¹ l) ?_).trans ?_
  · rw [sidePair_rowPlace w hj, e, Sym2.map_mk]
    rfl
  · suffices hs : Model.side (fun i => anticlockwise (bookTable w (letterStart n j) i))
        (rowPlace w j y) (π⁻¹ l) = Model.side (rowStage n) (number n y) l by
      rw [hs]
      rfl
    rw [Model.side, Model.side, decide_eq_decide]
    refine exists_congr fun l' => ?_
    rw [bookTable_rowPlace w hj, anticlockwise_renameTri, anticlockwise_rowTable,
      show Vertex.leftEnd (π⁻¹ l) = rename π⁻¹ (.leftEnd l) from rfl,
      show Vertex.rightEnd (π⁻¹ l) = rename π⁻¹ (.rightEnd l) from rfl]
    simp only [π, Function.comp_apply, (Model.rename_injective _).eq_iff]

include hB in
/-- Every other side of the row has the labels of the degree of the row before the letter. -/
theorem rowColours_inner {j : ℕ} (hj : j ≤ (bookWord w).length) {y : Index n} {m : Fin 3}
    (hrim : ∀ l, sidePair (rowTable n (number n y)) m ≠
      s((Model.rimPair n l).1, (Model.rimPair n l).2))
    (hslit : ∀ l, sidePair (rowTable n (number n y)) m ≠ s(Vertex.leftEnd l, Vertex.rightEnd l)) :
    P.sideColours hh ρ col β (letterStart n j) (rowPlace w j y) m =
      col (P.stageEdge hh ρ j y (m.succAbove 1) (m.succAbove 0)) := by
  set π := Braid.strandPerm ((bookWord w).take j)
  refine P.sideColours_inner hh hB ρ col β (letterStart_le hj) (fun l e => hrim l ?_)
    (fun l e => hslit (π l) ?_)
  · refine Sym2.map.injective (Model.rename_injective π⁻¹) ?_
    rw [← sidePair_rowPlace w hj, e, Sym2.map_mk, (rename_rimPair _ l).1,
      (rename_rimPair _ l).2]
  · refine Sym2.map.injective (Model.rename_injective π⁻¹) ?_
    rw [← sidePair_rowPlace w hj, e, Sym2.map_mk]
    simp [rename]

/-- **The colourings of the row are those of the table before the letter**, renamed. -/
theorem mem_rowColourings_iff {j : ℕ} (hj : j ≤ (bookWord w).length)
    {σ : Index n → (Fin 3 → I) × I₀} :
    σ ∘ (rowPlace w j).symm ∈ P.bookColourings hh ρ col st β (letterStart n j) ↔
      σ ∈ P.rowColourings hh ρ col st β j := by
  set π := Braid.strandPerm ((bookWord w).take j)
  rw [P.mem_bookColourings hh ρ col st β, P.mem_rowColourings hh ρ col st β]
  refine and_congr ((rowPlace w j).symm.forall_congr fun {i} => ?_) ⟨fun H => ?_, fun H => ?_⟩
  · rw [comp_apply, Equiv.apply_symm_apply]
  · have := H.rename π (rowPlace w j) (T' := fun y => rowTable n (number n y)) fun y => by
      rw [bookTable_rowPlace w hj]
      simp only [renameTri, ← comp_assoc, ← rename_mul, π, mul_inv_cancel, rename_one, id_comp]
    simpa [comp_assoc] using this
  · refine H.rename π⁻¹ (rowPlace w j).symm (T' := bookTable w (letterStart n j)) fun i => ?_
    conv_lhs => rw [← (rowPlace w j).apply_symm_apply i]
    exact bookTable_rowPlace w hj _

include hB in
/-- **Stages with one table and the same degrees have the same colourings.** -/
theorem bookColourings_congr {k k' : ℕ} (hk : k ≤ (bookFlips w).length)
    (hk' : k' ≤ (bookFlips w).length) (htab : bookTable w k' = bookTable w k)
    (hdeg : P.bookDegree hh ρ k' = P.bookDegree hh ρ k) :
    P.bookColourings hh ρ col st β k' = P.bookColourings hh ρ col st β k := by
  classical
  have hside : ∀ i m, P.sideColours hh ρ col β k' i m = P.sideColours hh ρ col β k i m :=
      fun i m => by
    by_cases hr : ∃ l, sidePair (bookTable w k i) m =
        s((Model.rimPair n l).1, (Model.rimPair n l).2)
    · obtain ⟨l, e⟩ := hr
      rw [P.sideColours_rim hh ρ col β hk e, P.sideColours_rim hh ρ col β hk' (htab ▸ e)]
    by_cases hs : ∃ l, sidePair (bookTable w k i) m = s(Vertex.leftEnd l, Vertex.rightEnd l)
    · obtain ⟨l, e⟩ := hs
      rw [P.sideColours_slit hh ρ col β hk e, P.sideColours_slit hh ρ col β hk' (htab ▸ e), htab]
    rw [not_exists] at hr hs
    rw [P.sideColours_inner hh hB ρ col β hk hr hs,
      P.sideColours_inner hh hB ρ col β hk' (htab ▸ hr) (htab ▸ hs), hdeg]
  ext σ
  simp only [P.mem_bookColourings hh ρ col st β, P.mem_stageColours hh ρ col st β, hside, htab]

include hB in
/-- After the excursions at rest the colourings are those of the first stage. -/
theorem bookColourings_rest :
    P.bookColourings hh ρ col st β (staticFlips n).length =
      P.bookColourings hh ρ col st β 0 := by
  refine P.bookColourings_congr hh hB ρ col st β (Nat.zero_le _) ?_ ?_
    (P.bookDegree_staticFlips hh ρ)
  · rw [bookFlips, List.length_append]
    exact Nat.le_add_right _ _
  · rw [bookTable, bookTable, List.take_zero, after_nil, bookFlips, List.take_left',
      (runs_staticFlips n).2]
    rfl

/-- The closing carries the colourings of the first stage to those of the last. -/
theorem comp_closing_mem {σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀}
    (hσ : σ ∈ P.bookColourings hh ρ col st β 0) :
    σ ∘ ((bookLayering w).withHeights hh).closing ∈
      P.bookColourings hh ρ col st β (bookFlips w).length := by
  obtain ⟨hσ₁, hσ₂⟩ := (P.mem_bookColourings hh ρ col st β).1 hσ
  refine (P.mem_bookColourings hh ρ col st β).2 ⟨fun i => ?_, ?_⟩
  · have hmid : ((bookLayering w).withHeights hh).sideMiddle P.isBookMap_bookMap
        (bookFlips w).length i = ((bookLayering w).withHeights hh).sideMiddle P.isBookMap_bookMap 0
          (((bookLayering w).withHeights hh).closing i) := funext fun m =>
      DFunLike.congr_fun
        (((bookLayering w).withHeights hh).stageMap_closing P.isBookMap_bookMap i) _
    have := hσ₁ (((bookLayering w).withHeights hh).closing i)
    unfold Presentation.stageColours Layering.stageColours at this ⊢
    rw [hmid]
    exact this
  · refine hσ₂.rename (Braid.strandPerm (bookWord w))⁻¹ _
      (T' := bookTable w (bookFlips w).length) fun i => ?_
    show after (rowTable n) ((bookFlips w).take (bookFlips w).length) i = _
    rw [List.take_length, show bookTable w 0 = rowTable n from rfl,
      show ((bookLayering w).withHeights hh).closing i = wordIndex (bookWord w) i from rfl,
      bookFlips_closing]
    simp only [renameTri, ← comp_assoc, ← rename_mul, inv_mul_cancel, rename_one, id_comp]

open scoped Classical in
include P hB in
/-- **The sum over closed colourings of the stages is a trace** over those with one label at
every common side. -/
theorem sum_stages_eq_stepSum :
    ∑ S ∈ (Fintype.piFinset fun k : Fin (((bookLayering w).withHeights hh).flips + 1) =>
            Fintype.piFinset fun i => P.stageColours hh ρ col st β k i).filter
          (fun S => ∀ i, S (Fin.last _) i =
            S 0 (((bookLayering w).withHeights hh).closing i)),
      ∏ k, ((bookLayering w).withHeights hh).transfer
        (((bookLayering w).withHeights hh).flipWeight gp gn dim) k (S k.castSucc) (S k.succ) =
    ∑ σ ∈ P.bookColourings hh ρ col st β 0,
      stepSum (P.bookColourings hh ρ col st β) (bookStep hh gp gn dim) 0 (bookFlips w).length σ
        (σ ∘ ((bookLayering w).withHeights hh).closing) := by
  convert Layering.sum_closed_eq_stepSum (α := (Fin 3 → I) × I₀) ((bookLayering w).withHeights hh)
    (((bookLayering w).withHeights hh).flipWeight gp gn dim)
    (fun k i => P.stageColours hh ρ col st β k i) (P.bookColourings hh ρ col st β)
    (fun _ _ hσ => ((P.mem_bookColourings hh ρ col st β).1 hσ).1)
    (fun _ hS hA hne k => (P.mem_bookColourings hh ρ col st β).2
      ⟨hA k, P.sidesShared_of_flips hh hB hS
        (fun l => not_not.1 fun h' => hne l (if_neg h')) k⟩)
    (fun _ hσ => P.comp_closing_mem hh ρ col st β hσ) using 2
  all_goals congr!

open scoped Classical in
include P hB in
/-- **The sum over closed colourings of the stages is a trace over colourings of the row.** -/
theorem sum_stages_eq_rows :
    ∑ S ∈ (Fintype.piFinset fun k : Fin (((bookLayering w).withHeights hh).flips + 1) =>
            Fintype.piFinset fun i => P.stageColours hh ρ col st β k i).filter
          (fun S => ∀ i, S (Fin.last _) i =
            S 0 (((bookLayering w).withHeights hh).closing i)),
      ∏ k, ((bookLayering w).withHeights hh).transfer
        (((bookLayering w).withHeights hh).flipWeight gp gn dim) k (S k.castSucc) (S k.succ) =
    ∑ σ ∈ P.rowColourings hh ρ col st β 0, ∑ τ ∈ P.rowColourings hh ρ col st β 0,
      P.restKernel hh ρ gp gn col st dim β σ τ *
        stepSum (P.rowColourings hh ρ col st β) (P.letterKernel hh ρ gp gn col st dim β) 0
          (bookWord w).length τ σ := by
  rw [P.sum_stages_eq_stepSum hh hB]
  set Bk := P.bookColourings hh ρ col st β
  set step := bookStep (I := I) (I₀ := I₀) hh gp gn dim
  set e : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → Fin (4 * (n + 1)) → (Fin 3 → I) × I₀ :=
    fun σ => σ ∘ ((bookLayering w).withHeights hh).closing
  show ∑ σ ∈ Bk 0, stepSum Bk step 0 (bookFlips w).length σ (e σ) = _
  have hflips : (bookFlips w).length = 0 + (staticFlips n).length + 9 * (bookWord w).length := by
    rw [Nat.zero_add]
    exact (letterStart_length (w := w)).symm
  have hend : ∀ σ ∈ Bk 0, e σ ∈ Bk (bookFlips w).length := fun σ hσ =>
    P.comp_closing_mem hh ρ col st β hσ
  let ej : ℕ → (Index n → (Fin 3 → I) × I₀) ≃ (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) :=
    fun j => (rowPlace w j).arrowCongr (Equiv.refl _)
  have hmap : ∀ j, j ≤ (bookWord w).length →
      (Bk (letterStart n j)).map (ej j).symm.toEmbedding = P.rowColourings hh ρ col st β j :=
    fun j hj => Finset.ext fun σ => by
      rw [Finset.mem_map_equiv, Equiv.symm_symm]
      exact P.mem_rowColourings_iff hh ρ col st β hj
  have h0 : Bk 0 = Bk (letterStart n 0) := (P.bookColourings_rest hh hB ρ col st β).symm
  rw [h0, ← hmap 0 (Nat.zero_le _), Finset.sum_map]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hlast : e σ ∈ Bk (0 + (staticFlips n).length + 9 * (bookWord w).length) :=
    hflips ▸ hend σ (h0 ▸ hσ)
  rw [Finset.sum_map, hflips]
  simp only [Nat.zero_add]
  rw [StateSum.stepSum_add Bk step 0 (staticFlips n).length _ hlast, Nat.zero_add]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have hsymm : ∀ j (u : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀),
      ((ej j).symm u) ∘ (rowPlace w j).symm = u := fun j u => funext fun i => by
    simp [ej, Equiv.arrowCongr]
  simp only [Equiv.coe_toEmbedding, restKernel, hsymm]
  refine congrArg (_ * ·) ?_
  rw [StateSum.stepSum_mul Bk step (staticFlips n).length 9 _ (Nat.zero_add (staticFlips n).length ▸ hlast)]
  have he : e σ = ej (0 + (bookWord w).length) ((ej 0).symm σ) := by
    rw [Nat.zero_add]
    funext i
    simp [ej, e, Equiv.arrowCongr, rowPlace]
    rfl
  rw [he]
  conv_lhs => rw [← (ej 0).apply_symm_apply τ]
  rw [← StateSum.stepSum_map (fun j => Bk ((staticFlips n).length + 9 * j))
    (fun j => stepSum Bk step ((staticFlips n).length + 9 * j) 9) ej]
  exact StateSum.stepSum_congr _ _ (fun q _ hq => hmap q (by omega)) (fun _ _ _ _ _ => rfl) _ _

open scoped Classical in
include hB in
/-- **The state sum of a presentation is a trace over colourings of the row**, of the product of
the operators of the excursions at rest and of the letters, summed over the labels on the
binding. -/
theorem systemSum_system_rows [Nonempty I] [Nonempty I₀] :
    systemSum ρ (P.system hh hB) gp gn col st dim c =
      c⁻¹ ^ (6 + 2 * Fintype.card (ReshetikhinTuraev.Component w)) *
        ∑ β ∈ Fintype.piFinset (fun z => col (P.bindingDegree ρ (classEdge w z))⁻¹),
          (∏ z, dim (β z)) *
            ∑ σ ∈ P.rowColourings hh ρ col st β 0, ∑ τ ∈ P.rowColourings hh ρ col st β 0,
              P.restKernel hh ρ gp gn col st dim β σ τ *
                stepSum (P.rowColourings hh ρ col st β) (P.letterKernel hh ρ gp gn col st dim β) 0
                  (bookWord w).length τ σ := by
  rw [P.systemSum_system hh hB]
  exact congrArg _ (Finset.sum_congr rfl fun β _ => congrArg _
    (P.sum_stages_eq_rows hh hB ρ gp gn col st dim β))

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end
