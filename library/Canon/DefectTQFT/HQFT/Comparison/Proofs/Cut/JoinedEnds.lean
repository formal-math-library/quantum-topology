/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.JoinedRows
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.EdgeClasses
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnedBound

/-!
# The ends of the cut book of a layout with one label at every middle

The two ends of the turned book cut along the segments of a layout, read on the turned first
stage, have one label at every middle and agree off the cut exactly when both are turned rows with
one label at every common side that agree away from the coupons, with the labels on the boundary
constant on its classes and carried along the monodromy.

## Main definitions

* `FieldTheoryResults.CutBook.endRow`: the colours of the last stage on the turned first stage.
* `FieldTheoryResults.CutBook.pullSide`: the monodromy backwards on the boundary.

## Main results

* `FieldTheoryResults.CutBook.endsAgree_of_sharedEnds`: ends with one label at every middle agree.
* `FieldTheoryResults.CutBook.close_and_sharedEnds_iff`: such ends as joined turned rows.
-/

open Function Set

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)
open DefectTQFT.BookPage (gap_ne_slit)
open FieldTheoryResults.CouponRows (IsJoined gapSide)

section Ends

variable {Y M N : Type} [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
  [T2Space N] {U : Set Y} {μ : Y → Y} {T : Layering Y U μ} {S : Set (Fin T.size)}
  {f : C(Y × Icc (0 : ℝ) 1, M)} {g : C(Y × Icc (0 : ℝ) 1, N)} (hf : IsBookMap U μ f)
  (hg : T.IsCutMap S f g) {α β : Type*}

/-- **Ends with one label at every middle agree at the cut.** -/
theorem endsAgree_of_sharedEnds {σ τ : Fin T.size → (Fin 3 → α) × β}
    (h : SharedEnds hf hg σ τ) :
    EndsAgree hf hg (fun i => τ i) fun i => σ (T.closing i) := by
  rintro (i | i) (j | j) m m' e
  · exact h true true i j m m' e
  · exact h true false i (T.closing j) m m' e
  · exact h false true (T.closing i) j m m' e
  · exact h false false (T.closing i) (T.closing j) m m' e

end Ends

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The monodromy backwards on the sides of the boundary. -/
def pullSide (w : List (Fin (n - 1) × Bool)) :
    Fin 6 ⊕ (Fin n × Bool) → Fin 6 ⊕ (Fin n × Bool) :=
  Sum.map id (Prod.map (Braid.strandPerm w).symm id)

/-- The middles on the boundary follow the monodromy. -/
theorem bookHomeomorph_boundMiddle (x : Fin 6 ⊕ (Fin n × Bool)) :
    bookHomeomorph w (boundMiddle w (pullSide w x)) = boundMiddle w x := by
  rw [← bookHomeomorph_apply,
    (bookSchedule w).isFixedIsotopy_isotopy.fixed _ _ (boundMiddle_notMem w _)]
  rcases x with j | ⟨k, b⟩
  · exact pageMonodromy_rim w (by rw [coe_boundMiddle]; exact norm_rimMiddle j)
  · exact (pageMonodromy_boundMiddle w _ b).trans (by rw [Equiv.apply_symm_apply])

/-- The colours of the last stage on the turned first stage. -/
def endRow {α β : Type*} (τ : Fin (turnedLayering w).size → (Fin 3 → α) × β) (y : Index n) :
    (Fin 3 → α) × β :=
  τ ((turnedLayering w).closing.symm (number n y))

/-- A pair of ends off the broken sides. -/
theorem crossPair_eq_sidePair {y : Index n} {m : Fin 3}
    (h : sidePair (turnedTable n y) m ≠ s(Vertex.bottom, Vertex.top)) :
    crossPair y m = sidePair (turnedTable n y) m := by
  rcases y with _ | ⟨g, b⟩ | _ <;> try rfl
  simp only [crossPair]
  split_ifs with h1
  · subst h1
    exact absurd (by cases b <;> simp [sidePair, turnedTable_corners, Fin.succAbove]) h
  · rfl

variable (w) in
/-- **Sides with the same ends that are no slits have one middle.** -/
theorem middle_eq_of_crossPair {y y' : Index n} {m m' : Fin 3}
    (e : crossPair y m = crossPair y' m')
    (hne : ∀ l, crossPair y m ≠ s(Vertex.leftEnd l, Vertex.rightEnd l)) :
    stageMiddle (turnedLayering w) 0 (number n y) m =
      stageMiddle (turnedLayering w) 0 (number n y') m' := by
  obtain ⟨y₁, m₁, h₁, e₁⟩ := exists_row_middle w y m
  obtain ⟨y₂, m₂, h₂, e₂⟩ := exists_row_middle w y' m'
  rw [← e] at h₂
  rw [e₁, e₂]
  have h₀ : bookTable w 0 = rowTable n := by simp [bookTable, after_nil]
  exact tri_middle_congr w (Nat.zero_le _) _ _ ((h₀.symm ▸ h₁).trans (h₀.symm ▸ h₂).symm)
    fun k => (h₀.symm ▸ h₁) ▸ hne k

variable (L : CutExterior.Layout w) {d : C(page n, ℝ)} (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4)
  (hd₀ : ∀ p, d p = 0 ↔ p ∉ L.segments)

include hd hd₀ in
/-- A point inside the page is on no class of the boundary. -/
theorem cutBookMap_ne_bindPoint {p : page n} (hp : p ∈ innerPage n) (t : Icc (0 : ℝ) 1)
    (x : Fin 6 ⊕ (Fin n × Bool)) :
    cutBookMap w L.rects d (bookSchedule w).isotopy (p, t) ≠ bindPoint L d x := fun e => by
  rcases ((isBookMap_turnedBook w).eq_iff p hp _ t 0).1 ((L.isCutMap hd hd₀).factor _ _ e)
    with ⟨rfl, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
  · exact boundMiddle_notMem w x hp
  · exact boundMiddle_notMem w x (h ▸ (isBookMap_turnedBook w).mapsTo hp)
  · norm_num at h

include hd hd₀ in
/-- The classes of the points inside the page at the two ends. -/
theorem endPoint_eq_iff {P Q : page n} (hP : P ∈ innerPage n) (hQ : Q ∈ innerPage n) :
    (cutBookMap w L.rects d (bookSchedule w).isotopy (P, 0) =
        cutBookMap w L.rects d (bookSchedule w).isotopy (Q, 0) ↔ P = Q) ∧
    (cutBookMap w L.rects d (bookSchedule w).isotopy ((bookHomeomorph w).symm P, 1) =
        cutBookMap w L.rects d (bookSchedule w).isotopy ((bookHomeomorph w).symm Q, 1) ↔ P = Q) ∧
    (cutBookMap w L.rects d (bookSchedule w).isotopy ((bookHomeomorph w).symm P, 1) =
        cutBookMap w L.rects d (bookSchedule w).isotopy (Q, 0) ↔ P = Q ∧ Q ∉ L.segments) := by
  have hH := (bookSchedule w).isFixedIsotopy_isotopy
  have hin : ∀ p, p ∈ innerPage n →
      (bookSchedule w).isotopy (1, (bookHomeomorph w).symm p) ∈ innerPage n := fun p hp => by
    rw [← Model.pageMonodromy_mem_innerPage_iff w, bookHomeomorph_apply,
      Homeomorph.apply_symm_apply]
    exact hp
  simp only [cutBookMap_eq_iff L hd hd₀, eqvGen_glueOff_iff, hH.apply_zero]
  refine ⟨⟨?_, fun e => Or.inl (e ▸ rfl)⟩, ⟨?_, fun e => Or.inl (e ▸ rfl)⟩, ⟨?_, ?_⟩⟩
  · rintro (e | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    exacts [congrArg Prod.fst e, absurd h (by norm_num), absurd h (by norm_num), absurd hP h]
  · rintro (e | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩)
    · have e' := congrArg (pageMonodromy w) (congrArg Prod.fst e)
      simpa [bookHomeomorph_apply] using e'
    exacts [absurd h (by norm_num), absurd h (by norm_num), absurd (hin P hP) h]
  · rintro (e | ⟨-, -, e, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact absurd (congrArg (fun z : page n × Icc (0 : ℝ) 1 => (z.2 : ℝ)) e) (by norm_num)
    · rw [bookHomeomorph_apply, Homeomorph.apply_symm_apply] at e
      exact ⟨e, h⟩
    exacts [absurd h (by norm_num), absurd (hin P hP) h]
  · rintro ⟨rfl, h⟩
    refine Or.inr (Or.inl ⟨rfl, rfl, ?_, h⟩)
    rw [bookHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- The middle of a turned side at a gap that is not inside a coupon is off the segments. -/
theorem gap_middle_notMem_segments {g : Fin (n + 1)}
    (hg : ∀ c, ¬ (L.first c < g ∧ (g : ℕ) < L.first c + L.size c))
    (hi : stageMiddle (turnedLayering w) 0 (number n (.inr (.inl (g, false)))) 1 ∈ innerPage n) :
    stageMiddle (turnedLayering w) 0 (number n (.inr (.inl (g, false)))) 1 ∉ L.segments := by
  intro hs
  obtain ⟨⟨a, e⟩ | ⟨c, j⟩, h⟩ := exists_innerMiddle_eq L hi hs
  · have hR : ∀ g : Fin (n + 1), gapRight g ≠ .bottom ∧ gapRight g ≠ .top := fun g => by
      unfold gapRight; split_ifs <;> simp
    have hL : ∀ g : Fin (n + 1), gapLeft g ≠ .bottom ∧ gapLeft g ≠ .top := fun g => by
      unfold gapLeft; split_ifs <;> simp
    rw [innerMiddle, innerSide] at h
    fin_cases e <;> (
      have e' := crossPair_eq_of_middle_eq w h
      simp [crossPair, sidePair, turnedTable_corners, DefectTQFT.BookPage.corner_slot,
        Fin.succAbove, (hR g).1.symm, (hR g).2.symm, (hL g).1.symm,
        (hL g).2.symm] at e')
  · rw [innerMiddle, innerSide] at h
    have e' := crossPair_eq_of_middle_eq w h
    simp only [crossPair] at e'
    have hg' : g = innerGap L ⟨c, j⟩ := by
      rcases Sym2.eq_iff.1 e' with ⟨h₁, -⟩ | ⟨h₁, -⟩
      · simp only [gapRight] at h₁
        split_ifs at h₁ with a b b
        · exact b.trans a.symm
        · exact (Fin.castPred_inj.1 (Vertex.leftEnd.inj h₁)).symm
      · simp only [gapRight, gapLeft] at h₁
        split_ifs at h₁
    refine hg c ?_
    subst hg'
    simp [innerGap, gapInputs, CutExterior.Layout.slot]
    omega

variable [T2Space (CutBook w ∅)]
  [T2Space (range ((cutQuot w L.rects).comp
    ((timeLift w d).comp (isotopyMap (bookSchedule w).isotopy))))]

/-- The middles of the sides of the turned first stage at the start. -/
theorem cutSide_start (y : Index n) (m : Fin 3) :
    cutSide (isBookMap_turnedBook w) (L.isCutMap hd hd₀) 0 (number n y) m =
      cutBookMap w L.rects d (bookSchedule w).isotopy
        (stageMiddle (turnedLayering w) 0 (number n y) m, 0) :=
  cutSide_zero _ _ _ m

/-- The middles of the sides of the last stage are those of the first, carried back. -/
theorem cutSide_end (y : Index n) (m : Fin 3) :
    cutSide (isBookMap_turnedBook w) (L.isCutMap hd hd₀) (turnedLayering w).flips
        ((turnedLayering w).closing.symm (number n y)) m =
      cutBookMap w L.rects d (bookSchedule w).isotopy
        ((bookHomeomorph w).symm (stageMiddle (turnedLayering w) 0 (number n y) m), 1) := by
  refine (cutSide_flips _ _ _ m).trans (congrArg _ (Prod.ext ?_ rfl))
  refine (bookHomeomorph w).eq_symm_apply.2 (((turnedLayering w).tri_closing _ _).trans ?_)
  exact congrArg (fun i => (turnedLayering w).tri 0 i _)
    ((turnedLayering w).closing.apply_symm_apply _)

/-- At the boundary the start is the class of the side. -/
theorem cutSide_start_bound (x : Fin 6 ⊕ (Fin n × Bool)) :
    cutSide (isBookMap_turnedBook w) (L.isCutMap hd hd₀) 0 (number n (boundSide x).1)
      (boundSide x).2 = bindPoint L d x := by
  rw [cutSide_start L hd hd₀, middle_boundSide, bindPoint]

/-- At the boundary the end is the class of the side carried back. -/
theorem cutSide_end_bound (x : Fin 6 ⊕ (Fin n × Bool)) :
    cutSide (isBookMap_turnedBook w) (L.isCutMap hd hd₀) (turnedLayering w).flips
        ((turnedLayering w).closing.symm (number n (boundSide x).1)) (boundSide x).2 =
      bindPoint L d (pullSide w x) := by
  rw [cutSide_end L hd hd₀, middle_boundSide, ← bookHomeomorph_boundMiddle x,
    Homeomorph.symm_apply_apply]
  exact (L.isCutMap hd hd₀).collapse _ (boundMiddle_notMem w _) 1 0

variable {α β : Type*}

/-- **Ends that close up with one label at every middle are joined turned rows**, with the labels
on the boundary constant on its classes and carried by the monodromy. -/
theorem close_and_sharedEnds_iff
    (σ τ : Fin (turnedLayering w).size → (Fin 3 → α) × β) :
    ((∀ i, i ∉ L.cutTriangles → τ i = σ ((turnedLayering w).closing i)) ∧
        SharedEnds (isBookMap_turnedBook w) (L.isCutMap hd hd₀) σ τ) ↔
      SharedTurned (fun y => σ (number n y)) ∧ SharedTurned (endRow τ) ∧
        IsJoined L.size L.first (fun y => σ (number n y)) (endRow τ) ∧
        (∀ x x', bindPoint L d x = bindPoint L d x' →
          boundLabel (fun y => σ (number n y)) x = boundLabel (fun y => σ (number n y)) x') ∧
        ∀ x, boundLabel (endRow τ) x = boundLabel (fun y => σ (number n y)) (pullSide w x) := by
  set hf := isBookMap_turnedBook w
  set hgc := L.isCutMap hd hd₀
  have hcut : ∀ y, (turnedLayering w).closing.symm (number n y) ∈ L.cutTriangles ↔
      ∃ c, number n y ∈ segmentTriangles n (L.first c) (L.size c) := fun y =>
    exists_congr fun c => iff_of_eq (congrArg
      (fun i : Fin (4 * (n + 1)) => i ∈ segmentTriangles n (L.first c) (L.size c))
      ((turnedLayering w).closing.apply_symm_apply _))
  have notSlit : ∀ {y : Index n} {m : Fin 3},
      stageMiddle (turnedLayering w) 0 (number n y) m ∈ innerPage n →
      ∀ l, crossPair y m ≠ s(Vertex.leftEnd l, Vertex.rightEnd l) := fun hi l e => by
    obtain ⟨b, -, -, h⟩ := (exists_boundMiddle_eq w).2 l e
    exact boundMiddle_notMem w _ (h ▸ hi)
  constructor
  · rintro ⟨hclose, hs⟩
    have one : ∀ (b : Bool) {y y' : Index n} {m m' : Fin 3},
        stageMiddle (turnedLayering w) 0 (number n y) m =
          stageMiddle (turnedLayering w) 0 (number n y') m' →
        ((bif b then endRow τ else fun y => σ (number n y)) y).1 m =
          ((bif b then endRow τ else fun y => σ (number n y)) y').1 m' := by
      intro b y y' m m' e
      cases b
      · exact hs false false _ _ m m' ((cutSide_start L hd hd₀ y m).trans
          ((congrArg (fun P => cutBookMap w L.rects d (bookSchedule w).isotopy (P, 0)) e).trans
            (cutSide_start L hd hd₀ y' m').symm))
      · exact hs true true _ _ m m' ((cutSide_end L hd hd₀ y m).trans
          ((congrArg (fun P => cutBookMap w L.rects d (bookSchedule w).isotopy
            ((bookHomeomorph w).symm P, 1)) e).trans (cutSide_end L hd hd₀ y' m').symm))
    have shared : ∀ b, SharedTurned (bif b then endRow τ else fun y => σ (number n y)) := by
      refine fun b => ⟨fun g => one b (middle_eq_of_crossPair w (by simp [crossPair]) fun l => ?_),
        fun y y' m m' e hne hb => one b (middle_eq_of_crossPair w ?_ fun l => ?_)⟩
      · simpa [crossPair] using gap_ne_slit g l
      · rw [crossPair_eq_sidePair hb, crossPair_eq_sidePair (e ▸ hb), e]
      · rw [crossPair_eq_sidePair hb]
        exact hne l
    refine ⟨shared false, shared true, ⟨fun y hy => ?_, fun g hg => ?_⟩, fun x x' e => ?_,
      fun x => ?_⟩
    · exact (hclose _ fun h => let ⟨c, hc⟩ := (hcut y).1 h; hy c hc).trans
        (congrArg σ (Equiv.apply_symm_apply _ _))
    · set y : Index n := .inr (.inl (g, false))
      have hi : stageMiddle (turnedLayering w) 0 (number n y) 1 ∈ innerPage n := by
        refine middle_mem_innerPage w (fun j => ?_) fun l => ?_
        · rw [show crossPair y 1 = s(gapRight g, gapLeft g) by simp [crossPair, y]]
          intro e'
          unfold gapRight gapLeft at e'
          split_ifs at e' <;> fin_cases j <;>
            simp [DefectTQFT.SurgeryHQFT.OpenBook.Model.rimPair, Model.rimEdges] at e'
        · simpa [crossPair, y] using gap_ne_slit g l
      exact hs true false _ _ 1 1 ((cutSide_end L hd hd₀ y 1).trans
        (((endPoint_eq_iff L hd hd₀ hi hi).2.2.2
          ⟨rfl, gap_middle_notMem_segments L hg hi⟩).trans (cutSide_start L hd hd₀ y 1).symm))
    · exact hs false false _ _ _ _ ((cutSide_start_bound L hd hd₀ x).trans
        (e.trans (cutSide_start_bound L hd hd₀ x').symm))
    · exact hs true false _ _ _ _ ((cutSide_end_bound L hd hd₀ x).trans
        (cutSide_start_bound L hd hd₀ (pullSide w x)).symm)
  · rintro ⟨hσ, hτ, hJ, hbound, hpull⟩
    refine ⟨fun i hi => ?_, fun b b' i i' m m' e => ?_⟩
    · obtain ⟨y, hy⟩ := (number n).surjective ((turnedLayering w).closing i)
      have := hJ.away y fun c hc => hi ⟨c, hy ▸ hc⟩
      simpa [endRow, hy] using this
    -- every side is a side of the turned first stage, read at one of the two ends
    have read : ∀ (b : Bool) i, ∃ y,
        (bif b then τ else σ) i = (bif b then endRow τ else fun y => σ (number n y)) y ∧
        ∀ m, cutSide hf hgc (bif b then (turnedLayering w).flips else 0) i m =
          cutBookMap w L.rects d (bookSchedule w).isotopy
            (bif b then ((bookHomeomorph w).symm (stageMiddle (turnedLayering w) 0 (number n y) m),
              1) else (stageMiddle (turnedLayering w) 0 (number n y) m, 0)) := by
      intro b i
      cases b
      · obtain ⟨y, rfl⟩ := (number n).surjective i
        exact ⟨y, rfl, cutSide_start L hd hd₀ y⟩
      · obtain ⟨y, hy⟩ := (number n).surjective ((turnedLayering w).closing i)
        obtain rfl := ((turnedLayering w).closing.symm_apply_eq).2 hy
        exact ⟨y, rfl, cutSide_end L hd hd₀ y⟩
    obtain ⟨y, hy, hp⟩ := read b i
    obtain ⟨y', hy', hp'⟩ := read b' i'
    rw [hy, hy']
    rw [hp m, hp' m'] at e
    -- the sides on the boundary
    have onBound : ∀ (b : Bool) (y : Index n) (m : Fin 3),
        stageMiddle (turnedLayering w) 0 (number n y) m ∉ innerPage n → ∃ x,
        ((bif b then endRow τ else fun y => σ (number n y)) y).1 m =
          boundLabel (fun y => σ (number n y)) x ∧
        cutBookMap w L.rects d (bookSchedule w).isotopy
            (bif b then ((bookHomeomorph w).symm (stageMiddle (turnedLayering w) 0 (number n y) m),
              1) else (stageMiddle (turnedLayering w) 0 (number n y) m, 0)) = bindPoint L d x := by
      intro b y m hn
      obtain ⟨x, hx⟩ := (inner_or_boundSide w y m).resolve_left hn
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
      cases b
      · exact ⟨x, rfl, (cutSide_start L hd hd₀ _ _).symm.trans (cutSide_start_bound L hd hd₀ x)⟩
      · exact ⟨pullSide w x, hpull x,
          (cutSide_end L hd hd₀ _ _).symm.trans (cutSide_end_bound L hd hd₀ x)⟩
    by_cases hi : stageMiddle (turnedLayering w) 0 (number n y) m ∈ innerPage n
    · by_cases hi' : stageMiddle (turnedLayering w) 0 (number n y') m' ∈ innerPage n
      · -- both inside the page
        have same : ∀ b : Bool, stageMiddle (turnedLayering w) 0 (number n y) m =
            stageMiddle (turnedLayering w) 0 (number n y') m' →
            ((bif b then endRow τ else fun y => σ (number n y)) y).1 m =
              ((bif b then endRow τ else fun y => σ (number n y)) y').1 m' := fun b h => by
          have e' := crossPair_eq_of_middle_eq w h
          cases b
          exacts [hσ.eq_of_crossPair e' (notSlit hi), hτ.eq_of_crossPair e' (notSlit hi)]
        have cross : ∀ {z : Index n} {q : Fin 3},
            stageMiddle (turnedLayering w) 0 (number n z) q ∈ innerPage n →
            stageMiddle (turnedLayering w) 0 (number n z) q ∉ L.segments →
            (endRow τ z).1 q = (σ (number n z)).1 q := by
          intro z q hz hs
          rcases away_or_border w L hz hs with h | ⟨g, c, rfl, rfl, hg⟩
          · rw [hJ.away z h]
          · cases c
            · exact hJ.border g hg
            · exact (hτ.across g).trans ((hJ.border g hg).trans (hσ.across g).symm)
        cases b <;> cases b'
        · exact same false ((endPoint_eq_iff L hd hd₀ hi hi').1.1 e)
        · obtain ⟨h, hs⟩ := (endPoint_eq_iff L hd hd₀ hi' hi).2.2.1 e.symm
          exact (same false h.symm).trans (cross hi' (h ▸ hs)).symm
        · obtain ⟨h, hs⟩ := (endPoint_eq_iff L hd hd₀ hi hi').2.2.1 e
          exact (cross hi (h ▸ hs)).trans (same false h)
        · exact same true ((endPoint_eq_iff L hd hd₀ hi hi').2.1.1 e)
      · obtain ⟨x, -, hx⟩ := onBound b' y' m' hi'
        refine absurd (e.trans hx) ?_
        cases b
        · exact cutBookMap_ne_bindPoint L hd hd₀ hi 0 x
        · refine cutBookMap_ne_bindPoint L hd hd₀ ?_ 1 x
          rw [← (bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1,
            ← Model.pageMonodromy_mem_innerPage_iff w, bookHomeomorph_apply,
            Homeomorph.apply_symm_apply]
          exact hi
    · by_cases hi' : stageMiddle (turnedLayering w) 0 (number n y') m' ∈ innerPage n
      · obtain ⟨x, -, hx⟩ := onBound b y m hi
        refine absurd (e.symm.trans hx) ?_
        cases b'
        · exact cutBookMap_ne_bindPoint L hd hd₀ hi' 0 x
        · refine cutBookMap_ne_bindPoint L hd hd₀ ?_ 1 x
          rw [← (bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1,
            ← Model.pageMonodromy_mem_innerPage_iff w, bookHomeomorph_apply,
            Homeomorph.apply_symm_apply]
          exact hi'
      · obtain ⟨x, hl, hx⟩ := onBound b y m hi
        obtain ⟨x', hl', hx'⟩ := onBound b' y' m' hi'
        exact hl.trans ((hbound x x' (hx.symm.trans (e.trans hx'))).trans hl'.symm)

end FieldTheoryResults.CutBook

end
