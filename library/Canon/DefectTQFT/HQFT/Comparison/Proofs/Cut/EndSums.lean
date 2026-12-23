/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.EndDegrees
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.SharedLabels

/-!
# The sums over the two ends of the cut book of a layout

The colours of the two ends of a cut book with one label at every middle that close up are turned
rows with states that agree away from the coupons, with the labels of the boundary read off labels
of its classes.  So a sum over such ends is a sum over labels of the classes and over two such
rows.

## Main results

* `FieldTheoryResults.CutBook.exists_turnedSet_bound_iff`: turned rows with given labels on the boundary.
* `FieldTheoryResults.CutBook.sum_joinedEnds`: the sum over the two ends.
-/

open Function Set
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.RimSystem
open FieldTheoryResults.CouponRows (IsJoined turnedSet)
open StateSum (RowSlot RowIndex)

section Rows

variable {n : ℕ} {J I₀ : Type*} [Fintype J] [DecidableEq J] [Fintype I₀] [DecidableEq I₀]
  {G : Type w'} [Group G] {deg : J → G} {st : J → J → J → Finset I₀}
  (hdeg : ∀ a b c, ∀ i ∈ st a b c, deg b = deg a * deg c) (x₀ : RowSlot J I₀)
  {E : Index n → Fin 3 → Fin 3 → G} (hE : IsTurnedDegree E)
  {lab : Fin 6 ⊕ (Fin n × Bool) → J}
  (hlab : ∀ x, deg (lab x) =
    E (boundSide x).1 ((boundSide x).2.succAbove 1) ((boundSide x).2.succAbove 0))

include hdeg hE hlab

omit [DecidableEq J] [DecidableEq I₀] in
/-- **Turned rows with given labels on the boundary**: their colours are those with the degrees,
states, one label at common sides and these labels. -/
theorem exists_turnedSet_bound_iff (ts : List (G × J × J))
    (hts : ts = rowSlots E (slitPair id (lab ∘ Sum.inr))) (σ : Index n → (Fin 3 → J) × I₀) :
    (∃ q ∈ turnedSet deg st (rowRim (lab ∘ Sum.inl)) ts x₀,
        turnedColouring (rowRim (lab ∘ Sum.inl)) (slitPair id (lab ∘ Sum.inr)) (q.labels x₀) =
          σ) ↔
      (∀ y, (∀ m, deg ((σ y).1 m) = E y (m.succAbove 1) (m.succAbove 0)) ∧
        (σ y).2 ∈ st ((σ y).1 0) ((σ y).1 1) ((σ y).1 2)) ∧
      SharedTurned σ ∧ boundLabel σ = lab := by
  obtain rfl : n = ts.length := by rw [hts, rowSlots, List.length_ofFn]
  have hget : ∀ l, ts.get l =
      (E (.inl (l, false)) 2 0, lab (.inr (l, true)), lab (.inr (l, false))) := fun l => by
      rw [List.get_eq_getElem, List.getElem_of_eq hts]
      simp [rowSlots, slitPair]
  rw [show slitPair id (lab ∘ Sum.inr) = fun l => (ts.get l).2 from
    funext fun l => by rw [hget]; rfl]
  refine (exists_turnedSet_iff hdeg (rowRim (lab ∘ Sum.inl)) x₀ ts hE (fun l => ?_) (fun l => ?_)
    (fun l => ?_) (hlab (.inl 1)) (hlab (.inl 2)) (hlab (.inl 3)) (hlab (.inl 5)) (hlab (.inl 4))
    σ).trans
    (and_congr_right fun _ => and_congr_right fun _ => ?_)
  · rw [hget]
  · rw [hget]
    exact hlab (.inr (l, true))
  · rw [hget]
    exact hlab (.inr (l, false))
  constructor
  · rintro ⟨⟨h₀, h₃⟩, ⟨h₁, h₂⟩, ⟨h₅, h₄⟩, hs⟩
    funext x
    rcases x with p | ⟨l, b⟩
    · rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h₀, h₁, h₂, h₃, h₄, h₅]
    · have := hs l
      rw [hget] at this
      cases b
      exacts [this.2, this.1]
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun l => by rw [hget]; exact ⟨rfl, rfl⟩⟩

omit [Fintype J] [DecidableEq J] [Fintype I₀] [DecidableEq I₀] hdeg hE hlab in
/-- The colours of turned rows of one length tell the rows apart. -/
theorem turnedColouring_index_injective (r : StateSum.RimLabels J) (hl : Fin n → J × J) {a : ℕ}
    (ha : a = n) :
    Injective fun q : RowIndex J I₀ a => turnedColouring r hl (q.labels x₀) := by
  subst a
  exact LeftInverse.injective fun q => readTurned_turnedColouring r hl x₀ q

end Rows

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : CutExterior.Layout w) {d : C(page n, ℝ)}
  (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4) (hd₀ : ∀ p, d p = 0 ↔ p ∉ L.segments)
  {G : Type w'} [Group G] [DecidableEq G] (ρ : PathDegree (CutBook w L.rects) G)
  [T2Space (CutBook w ∅)]
  [T2Space (range ((cutQuot w L.rects).comp
    ((timeLift w d).comp (isotopyMap (bookSchedule w).isotopy))))]
  (hρ : ∀ ⦃a b : Fin (turnedLayering w).flips × Fin 4⦄ ⦃l l' : Fin 3⦄,
    (turnedLayering w).IsCut L.cutTriangles a → (turnedLayering w).IsCut L.cutTriangles b →
    (Layering.cutSystem (isBookMap_turnedBook w) (L.isCutMap hd hd₀)).sideCentre a l =
        (Layering.cutSystem (isBookMap_turnedBook w) (L.isCutMap hd hd₀)).sideCentre b l' →
      (L.isCutMap hd hd₀).stageDegree (isBookMap_turnedBook w)
          (ρ.comap (squeezedIncl w L.rects d (bookSchedule w).isotopy))
          ((turnedLayering w).stageOf a).1 ((turnedLayering w).stageOf a).2 (l.succAbove 0)
          (l.succAbove 1) =
        (L.isCutMap hd hd₀).stageDegree (isBookMap_turnedBook w)
          (ρ.comap (squeezedIncl w L.rects d (bookSchedule w).isotopy))
          ((turnedLayering w).stageOf b).1 ((turnedLayering w).stageOf b).2 (l'.succAbove 0)
          (l'.succAbove 1))
  {J I₀ : Type*} [Fintype J] [DecidableEq J] [Fintype I₀] [DecidableEq I₀] {deg : J → G}
  {col : G → Finset J} (hcol : ∀ g, col g = Finset.univ.filter fun j => deg j = g)
  {st : J → J → J → Finset I₀} (hdeg : ∀ a b c, ∀ i ∈ st a b c, deg b = deg a * deg c)

include hρ hcol

omit [DecidableEq J] [Fintype I₀] [DecidableEq I₀] in
/-- The colours of the start are those of turned rows with the degrees there. -/
theorem mem_openColours_start (σ : Fin (turnedLayering w).size → (Fin 3 → J) × I₀) :
    σ ∈ Fintype.piFinset (openColours (isBookMap_turnedBook w) (L.isCutMap hd hd₀)
        (ρ.comap (squeezedIncl w L.rects d (bookSchedule w).isotopy)) col st 0) ↔
      ∀ y, (∀ m, deg ((σ (number n y)).1 m) =
          startDegree L hd hd₀ ρ y (m.succAbove 1) (m.succAbove 0)) ∧
        (σ (number n y)).2 ∈
          st ((σ (number n y)).1 0) ((σ (number n y)).1 1) ((σ (number n y)).1 2) := by
  rw [Fintype.mem_piFinset]
  refine (number n).surjective.forall.trans (forall_congr' fun y => mem_faceColours.trans
    (and_congr (forall_congr' fun m => ?_) Iff.rfl))
  simp only [hcol, Finset.mem_filter, Finset.mem_univ, true_and,
    colourDeg_start L hd hd₀ ρ hρ y m]

omit [DecidableEq J] [Fintype I₀] [DecidableEq I₀] in
/-- The colours of the end are those of turned rows with the degrees there. -/
theorem mem_openColours_end (τ : Fin (turnedLayering w).size → (Fin 3 → J) × I₀) :
    τ ∈ Fintype.piFinset (openColours (isBookMap_turnedBook w) (L.isCutMap hd hd₀)
        (ρ.comap (squeezedIncl w L.rects d (bookSchedule w).isotopy)) col st
        (turnedLayering w).flips) ↔
      ∀ y, (∀ m, deg ((endRow τ y).1 m) =
          endDegree L hd hd₀ ρ y (m.succAbove 1) (m.succAbove 0)) ∧
        (endRow τ y).2 ∈ st ((endRow τ y).1 0) ((endRow τ y).1 1) ((endRow τ y).1 2) := by
  rw [Fintype.mem_piFinset]
  refine ((number n).trans (turnedLayering w).closing.symm).surjective.forall.trans
    (forall_congr' fun y => mem_faceColours.trans (and_congr (forall_congr' fun m => ?_) Iff.rfl))
  simp only [hcol, Finset.mem_filter, Finset.mem_univ, true_and]
  exact iff_of_eq (congrArg _ (colourDeg_end L hd hd₀ ρ hρ y m))

include hdeg

/-- **The sum over the two ends** that close up with one label at every middle is a sum over labels
of the classes of the boundary and over two turned rows that agree away from the coupons. -/
theorem sum_joinedEnds {Z : Type*} [Fintype Z] [DecidableEq Z] (cls : Fin 6 ⊕ (Fin n × Bool) → Z)
    (rep : Z → Fin 6 ⊕ (Fin n × Bool)) (hrep : ∀ z, cls (rep z) = z)
    (hcls : ∀ x x', bindPoint L d x = bindPoint L d x' ↔ cls x = cls x') (x₀ : RowSlot J I₀)
    {K : Type*} [AddCommMonoid K]
    (H : (Fin (turnedLayering w).size → (Fin 3 → J) × I₀) →
      (Fin (turnedLayering w).size → (Fin 3 → J) × I₀) → K) :
    ∑ σ ∈ Fintype.piFinset (openColours (isBookMap_turnedBook w) (L.isCutMap hd hd₀)
        (ρ.comap (squeezedIncl w L.rects d (bookSchedule w).isotopy)) col st 0),
      ∑ τ ∈ Fintype.piFinset (openColours (isBookMap_turnedBook w) (L.isCutMap hd hd₀)
          (ρ.comap (squeezedIncl w L.rects d (bookSchedule w).isotopy)) col st
          (turnedLayering w).flips),
        (if (∀ i, i ∉ L.cutTriangles → τ i = σ ((turnedLayering w).closing i)) ∧
            SharedEnds (isBookMap_turnedBook w) (L.isCutMap hd hd₀) σ τ then H σ τ else 0) =
      ∑ ℓ ∈ Fintype.piFinset (fun z => col (boundDegree L hd hd₀ ρ (rep z))),
        ∑ q ∈ turnedSet deg st (rowRim (ℓ ∘ cls ∘ Sum.inl))
            (rowSlots (startDegree L hd hd₀ ρ) (slitPair id (ℓ ∘ cls ∘ Sum.inr))) x₀,
          ∑ q' ∈ turnedSet deg st (rowRim (ℓ ∘ cls ∘ Sum.inl))
              (rowSlots (endDegree L hd hd₀ ρ) (slitPair id (ℓ ∘ cls ∘ pullSide w ∘ Sum.inr))) x₀,
            if IsJoined L.size L.first
                (turnedColouring (n := n) (rowRim (ℓ ∘ cls ∘ Sum.inl))
                  (slitPair id (ℓ ∘ cls ∘ Sum.inr)) (q.labels x₀))
                (turnedColouring (n := n) (rowRim (ℓ ∘ cls ∘ Sum.inl))
                  (slitPair id (ℓ ∘ cls ∘ pullSide w ∘ Sum.inr)) (q'.labels x₀))
              then H (fun i => turnedColouring (rowRim (ℓ ∘ cls ∘ Sum.inl))
                  (slitPair id (ℓ ∘ cls ∘ Sum.inr)) (q.labels x₀) ((number n).symm i))
                (fun i => turnedColouring (rowRim (ℓ ∘ cls ∘ Sum.inl))
                  (slitPair id (ℓ ∘ cls ∘ pullSide w ∘ Sum.inr)) (q'.labels x₀)
                  ((number n).symm ((turnedLayering w).closing i))) else 0 := by
  set S₀ := Fintype.piFinset (openColours (isBookMap_turnedBook w) (L.isCutMap hd hd₀)
    (ρ.comap (squeezedIncl w L.rects d (bookSchedule w).isotopy)) col st 0) with hS₀
  set S₁ := Fintype.piFinset (openColours (isBookMap_turnedBook w) (L.isCutMap hd hd₀)
    (ρ.comap (squeezedIncl w L.rects d (bookSchedule w).isotopy)) col st
    (turnedLayering w).flips) with hS₁
  set Z' := Fintype.piFinset fun z => col (boundDegree L hd hd₀ ρ (rep z))
  -- the degrees of the labels of the classes
  have hℓ : ∀ ℓ ∈ Z', ∀ x, deg (ℓ (cls x)) = boundDegree L hd hd₀ ρ x := fun ℓ hℓ x => by
    have h := Fintype.mem_piFinset.1 hℓ (cls x)
    simp only [hcol, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rw [h, ← colourDeg_bindPoint L hd hd₀ ρ hρ, ← colourDeg_bindPoint L hd hd₀ ρ hρ,
      (hcls _ _).2 (hrep (cls x))]
  -- the two ends as turned rows
  let top : (Z → J) → Finset (Fin (turnedLayering w).size → (Fin 3 → J) × I₀) := fun ℓ =>
    S₀.filter fun σ => SharedTurned (fun y => σ (number n y)) ∧
      boundLabel (fun y => σ (number n y)) = ℓ ∘ cls
  let bot : (Z → J) → Finset (Fin (turnedLayering w).size → (Fin 3 → J) × I₀) := fun ℓ =>
    S₁.filter fun τ => SharedTurned (endRow τ) ∧ boundLabel (endRow τ) = ℓ ∘ cls ∘ pullSide w
  have hpull : cls ∘ Sum.inl = cls ∘ pullSide w ∘ Sum.inl := rfl
  have endRow_comp : ∀ c : Index n → (Fin 3 → J) × I₀,
      endRow (fun i : Fin (turnedLayering w).size =>
        c ((number n).symm ((turnedLayering w).closing i))) = c := fun c => funext fun y => by
    exact congrArg c
      ((congrArg (number n).symm ((turnedLayering w).closing.apply_symm_apply _)).trans
        ((number n).symm_apply_apply y))
  have htop : ∀ ℓ ∈ Z', ∀ f : (Fin (turnedLayering w).size → (Fin 3 → J) × I₀) → K,
      ∑ q ∈ turnedSet deg st (rowRim (ℓ ∘ cls ∘ Sum.inl))
          (rowSlots (startDegree L hd hd₀ ρ) (slitPair id (ℓ ∘ cls ∘ Sum.inr))) x₀,
        f (fun i => turnedColouring (rowRim (ℓ ∘ cls ∘ Sum.inl))
          (slitPair id (ℓ ∘ cls ∘ Sum.inr)) (q.labels x₀) ((number n).symm i)) =
      ∑ σ ∈ top ℓ, f σ := by
    intro ℓ hl f
    refine (Finset.sum_image (f := f) (s := turnedSet deg st _ _ x₀)
      (g := fun q (i : Fin (turnedLayering w).size) => turnedColouring (rowRim (ℓ ∘ cls ∘ Sum.inl))
        (slitPair id (ℓ ∘ cls ∘ Sum.inr)) (q.labels x₀) ((number n).symm i)) ?inj).symm.trans ?main
    case main =>
      refine Finset.sum_congr (Finset.ext fun σ => ?_) fun _ _ => rfl
      have key := exists_turnedSet_bound_iff hdeg x₀ (isTurnedDegree_startDegree L hd hd₀ ρ)
        (lab := ℓ ∘ cls) (fun x => hℓ ℓ hl x) _ rfl (fun y => σ (number n y))
      simp only [top, Finset.mem_filter, hS₀, mem_openColours_start L hd hd₀ ρ hρ hcol]
      refine Iff.trans (Finset.mem_image.trans (exists_congr fun q => and_congr_right fun _ => ?_))
        key
      constructor
      · rintro rfl
        exact funext fun y => congrArg _ ((number n).symm_apply_apply y).symm
      · intro e
        funext i
        exact (congrFun e _).trans (congrArg σ ((number n).apply_symm_apply i))
    case inj =>
      exact fun q _ q' _ e => turnedColouring_index_injective x₀ _ _ List.length_ofFn
        (funext fun y => by
          have h := congrFun e (number n y)
          simp only [Equiv.symm_apply_apply] at h
          exact h)
  have hbot : ∀ ℓ ∈ Z', ∀ f : (Fin (turnedLayering w).size → (Fin 3 → J) × I₀) → K,
      ∑ q ∈ turnedSet deg st (rowRim (ℓ ∘ cls ∘ Sum.inl))
          (rowSlots (endDegree L hd hd₀ ρ) (slitPair id (ℓ ∘ cls ∘ pullSide w ∘ Sum.inr))) x₀,
        f (fun i => turnedColouring (rowRim (ℓ ∘ cls ∘ Sum.inl))
          (slitPair id (ℓ ∘ cls ∘ pullSide w ∘ Sum.inr)) (q.labels x₀)
          ((number n).symm ((turnedLayering w).closing i))) =
      ∑ τ ∈ bot ℓ, f τ := by
    intro ℓ hl f
    refine (Finset.sum_image (f := f) (s := turnedSet deg st _ _ x₀)
      (g := fun q (i : Fin (turnedLayering w).size) => turnedColouring (rowRim (ℓ ∘ cls ∘ Sum.inl))
        (slitPair id (ℓ ∘ cls ∘ pullSide w ∘ Sum.inr)) (q.labels x₀)
        ((number n).symm ((turnedLayering w).closing i))) ?inj).symm.trans ?main
    case main =>
      refine Finset.sum_congr (Finset.ext fun τ => ?_) fun _ _ => rfl
      have key := exists_turnedSet_bound_iff hdeg x₀ (isTurnedDegree_endDegree L hd hd₀ ρ)
        (lab := ℓ ∘ cls ∘ pullSide w)
        (fun x => (hℓ ℓ hl (pullSide w x)).trans (endDegree_boundSide L hd hd₀ ρ hρ x).symm) _ rfl
        (endRow τ)
      simp only [bot, Finset.mem_filter, hS₁, mem_openColours_end L hd hd₀ ρ hρ hcol]
      refine Iff.trans (Finset.mem_image.trans (exists_congr fun q => and_congr_right fun _ => ?_))
        key
      constructor
      · rintro rfl
        exact (endRow_comp _).symm
      · intro e
        funext i
        exact (congrFun e _).trans (congrArg τ (((turnedLayering w).closing.symm_apply_eq).2
          ((number n).apply_symm_apply _)))
    case inj =>
      exact fun q _ q' _ e => turnedColouring_index_injective x₀ _ _ List.length_ofFn
        ((endRow_comp _).symm.trans ((congrArg endRow e).trans (endRow_comp _)))
  symm
  calc
    _ = ∑ ℓ ∈ Z', ∑ σ ∈ top ℓ, ∑ τ ∈ bot ℓ,
        if IsJoined L.size L.first (fun y => σ (number n y)) (endRow τ) then H σ τ else 0 := by
      refine Finset.sum_congr rfl fun ℓ hl => ?_
      refine Eq.trans ?_ (htop ℓ hl _)
      refine Finset.sum_congr rfl fun q _ => ?_
      refine Eq.trans ?_ (hbot ℓ hl _)
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [endRow_comp]
      simp only [Equiv.symm_apply_apply]
    _ = ∑ σ ∈ S₀, ∑ ℓ ∈ Z',
        if SharedTurned (fun y => σ (number n y)) ∧
          boundLabel (fun y => σ (number n y)) = ℓ ∘ cls then
          ∑ τ ∈ bot ℓ,
            if IsJoined L.size L.first (fun y => σ (number n y)) (endRow τ) then H σ τ else 0
        else 0 := by
      simp only [top, Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun σ hσ => ?_
      set lb := boundLabel fun y => σ (number n y)
      by_cases hc : SharedTurned (fun y => σ (number n y)) ∧
          ∀ x x', bindPoint L d x = bindPoint L d x' → lb x = lb x'
      · have hlb : lb = (lb ∘ rep) ∘ cls := funext fun x =>
          hc.2 _ _ ((hcls _ _).2 (hrep (cls x)).symm)
        have hmem : lb ∘ rep ∈ Z' := Fintype.mem_piFinset.2 fun z => by
          simp only [hcol, Finset.mem_filter, Finset.mem_univ, true_and]
          have h := ((mem_openColours_start L hd hd₀ ρ hρ hcol σ).1 hσ (boundSide (rep z)).1).1
            (boundSide (rep z)).2
          exact h
        rw [Finset.sum_eq_single (lb ∘ rep) (fun ℓ _ hne => if_neg fun h => hne (funext fun z => by
            rw [comp_apply, h.2, comp_apply, hrep])) fun h => absurd hmem h,
          if_pos ⟨hc.1, hlb⟩, Finset.sum_filter]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← ite_and]
        refine if_congr ?_ rfl rfl
        rw [close_and_sharedEnds_iff L hd hd₀ σ τ]
        constructor
        · rintro ⟨⟨hs, hb⟩, hj⟩
          exact ⟨hc.1, hs, hj, hc.2, fun x => (congrFun hb x).trans
            (congrFun hlb (pullSide w x)).symm⟩
        · rintro ⟨-, hs, hj, -, hp⟩
          exact ⟨⟨hs, funext fun x => (hp x).trans (congrFun hlb (pullSide w x))⟩, hj⟩
      · rw [Finset.sum_eq_zero fun ℓ _ => if_neg fun h => hc ⟨h.1, fun x x' e => by
          rw [h.2, comp_apply, comp_apply, (hcls x x').1 e]⟩, eq_comm]
        refine Finset.sum_eq_zero fun τ _ => if_neg fun h => hc ?_
        obtain ⟨h₁, -, -, h₂, -⟩ := (close_and_sharedEnds_iff L hd hd₀ σ τ).1 h
        exact ⟨h₁, h₂⟩

end FieldTheoryResults.CutBook

end
