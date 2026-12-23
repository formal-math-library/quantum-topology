/-
Gauss words of finite sets of chords with end points on a line whose points are shared among
several circles.
-/
import Canon.Lemmas.ChordDiagram.LineWord

/-!
# Chords on a line shared among several circles

The points of a line are shared among `k` circles by a map `circ`; the points of one circle,
read in increasing order, close up to that circle.  A finite set of chords with end points on
the line then gives a family of `k` words, one for each circle.

* `ChordDiagram.linesLetters`: the word of a circle over the alphabet of sets of chords.
* `ChordDiagram.Space.ofLines`: the class of the family of words in the space of chord diagrams
  on `k` circles.
* `ChordDiagram.Space.ofLines_eq_ofWords_map`: the class does not depend on the naming of the
  chords.
* `ChordDiagram.Space.ofLines_image_of_sort`, `ChordDiagram.Space.ofLines_image_congr`: the class
  depends only on the order of the end points on each circle.
* `ChordDiagram.Space.ofLines_fourTerm`: the four-term relation for a chord with one end moving
  across the two ends of another chord.
-/

namespace ChordDiagram

open Finset

section Lines

variable {K : Type*} [LinearOrder K] {k : ℕ}

/-- The word of the circle `i` of a finite set of chords on a line shared among circles, over
the alphabet of sets of chords: the end points on the circle are read in increasing order, and
each one gives the set of chords ending at it. -/
def linesLetters (circ : K → Fin k) (U : Finset (Sym2 K)) (i : Fin k) :
    List (Finset (Sym2 K)) :=
  (((chordPoints U).filter fun z => circ z = i).sort (· ≤ ·)).map (chordsAt U)

/-- The word of the circle `i` of a finite set of chords on a line shared among circles: the
end points on the circle are read in increasing order, and each one is named by the place where
its chord is first met on the whole line. -/
def linesWord (circ : K → Fin k) (U : Finset (Sym2 K)) (i : Fin k) : List ℕ :=
  (linesLetters circ U i).map (lineLetters U).idxOf

/-- The class, in the space of chord diagrams on `k` circles, of a finite set of chords on a
line shared among the circles. -/
noncomputable def Space.ofLines (R : Type*) [CommRing R] (circ : K → Fin k)
    (U : Finset (Sym2 K)) : Space R k :=
  Space.ofWords R (linesWord circ U)

/-- The words of the empty set of chords are empty. -/
@[simp]
theorem linesWord_empty (circ : K → Fin k) :
    linesWord circ (∅ : Finset (Sym2 K)) = fun _ => [] := by
  funext i
  simp [linesWord, linesLetters, chordPoints]

/-- The letters of a circle are letters of the line. -/
theorem mem_lineLetters_of_mem_linesLetters {circ : K → Fin k} {U : Finset (Sym2 K)} {i : Fin k}
    {L : Finset (Sym2 K)} (h : L ∈ linesLetters circ U i) : L ∈ lineLetters U := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  rw [mem_sort, mem_filter] at hx
  exact List.mem_map.mpr ⟨x, (mem_sort _).mpr hx.1, rfl⟩

/-- A letter occurs on the circles together as often as on the line. -/
theorem sum_count_linesLetters (circ : K → Fin k) (U : Finset (Sym2 K))
    (L : Finset (Sym2 K)) :
    ∑ i, (linesLetters circ U i).count L = (lineLetters U).count L := by
  unfold linesLetters lineLetters
  simp only [List.count_eq_countP, List.countP_map, countP_sort]
  rw [card_eq_sum_card_fiberwise (f := circ) (t := univ) fun x _ => mem_univ _]
  refine sum_congr rfl fun i _ => ?_
  rw [filter_comm]

/-- The words of a chord set on a line shared among circles form a Gauss code under any naming
of the letters by natural numbers without repetition. -/
theorem IsChordSet.isCode_linesLetters_map {U : Finset (Sym2 K)} (hU : IsChordSet U)
    (circ : K → Fin k) (a : Finset (Sym2 K) → ℕ)
    (ha : ∀ s ∈ lineLetters U, ∀ t ∈ lineLetters U, a s = a t → s = t) :
    IsCode fun i => (linesLetters circ U i).map a := by
  intro c b hb
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hb
  have hL' := mem_lineLetters_of_mem_linesLetters hL
  have h : ∀ c', ((linesLetters circ U c').map a).count (a L)
      = (linesLetters circ U c').count L := by
    intro c'
    rw [List.count_eq_countP, List.countP_map, List.count_eq_countP]
    refine List.countP_congr fun t ht => ?_
    simp only [Function.comp_apply, beq_iff_eq]
    exact ⟨fun h => ha t (mem_lineLetters_of_mem_linesLetters ht) L hL' h, fun h => by rw [h]⟩
  rw [sum_congr rfl fun c' _ => h c', sum_count_linesLetters, hU.count_lineLetters L hL']

/-- The class of a set of chords on a line shared among circles is the class of its words under
any naming of the letters by natural numbers without repetition. -/
theorem Space.ofLines_eq_ofWords_map (R : Type*) [CommRing R] (circ : K → Fin k)
    (U : Finset (Sym2 K)) (a : Finset (Sym2 K) → ℕ)
    (ha : ∀ s ∈ lineLetters U, ∀ t ∈ lineLetters U, a s = a t → s = t) :
    Space.ofLines R circ U = Space.ofWords R fun i => (linesLetters circ U i).map a := by
  have : Nonempty (Finset (Sym2 K)) := ⟨∅⟩
  refine Space.ofWords_map_congr R (linesLetters circ U) a (lineLetters U).idxOf ?_ ?_
  · rintro s t ⟨c, hs⟩ ⟨c', ht⟩ h
    exact ha s (mem_lineLetters_of_mem_linesLetters hs) t
      (mem_lineLetters_of_mem_linesLetters ht) h
  · rintro s t ⟨c, hs⟩ - h
    exact (List.idxOf_inj (mem_lineLetters_of_mem_linesLetters hs)).1 h

section Image

variable {α : Type*} [DecidableEq α]

/-- The word of a circle of the image of a set of chords, read along a list of end points whose
images are the points of the circle in increasing order. -/
theorem linesLetters_image_of_sort {U : Finset (Sym2 α)} {φ : α → K} (circ : K → Fin k)
    (hφ : Set.InjOn φ (chordPoints U : Set α)) (i : Fin k) {l : List α}
    (hl : ∀ x ∈ l, x ∈ chordPoints U)
    (hs : (((chordPoints U).image φ).filter fun z => circ z = i).sort (· ≤ ·) = l.map φ) :
    linesLetters circ (U.image (Sym2.map φ)) i
      = (l.map (chordsAt U)).map (Finset.image (Sym2.map φ)) := by
  unfold linesLetters
  rw [chordPoints_image, hs, List.map_map, List.map_map]
  exact List.map_congr_left fun x hx => chordsAt_image hφ (hl x hx)

/-- The class of the image of a set of chords on a line shared among circles, read along lists
of end points whose images are the points of the circles in increasing order, under any naming
without repetition of the sets of chords at the end points. -/
theorem Space.ofLines_image_of_sort (R : Type*) [CommRing R] {U : Finset (Sym2 α)} {φ : α → K}
    (circ : K → Fin k) (hφ : Set.InjOn φ (chordPoints U : Set α)) {l : Fin k → List α}
    (hl : ∀ i, ∀ x ∈ l i, x ∈ chordPoints U)
    (hs : ∀ i, (((chordPoints U).image φ).filter fun z => circ z = i).sort (· ≤ ·)
      = (l i).map φ)
    (a : Finset (Sym2 α) → ℕ)
    (ha : ∀ x ∈ chordPoints U, ∀ y ∈ chordPoints U,
      a (chordsAt U x) = a (chordsAt U y) → chordsAt U x = chordsAt U y) :
    Space.ofLines R circ (U.image (Sym2.map φ))
      = Space.ofWords R fun i => ((l i).map (chordsAt U)).map a := by
  have : Nonempty (Finset (Sym2 α)) := ⟨∅⟩
  have hsub : ∀ z, (chordsAt U z : Set (Sym2 α)) ⊆ (U : Set (Sym2 α)) := fun z =>
    Finset.coe_subset.mpr (Finset.filter_subset _ _)
  have hw : linesWord circ (U.image (Sym2.map φ)) = fun i => ((l i).map (chordsAt U)).map
      fun L => (lineLetters (U.image (Sym2.map φ))).idxOf (L.image (Sym2.map φ)) := by
    funext i
    unfold linesWord
    rw [linesLetters_image_of_sort circ hφ i (hl i) (hs i), List.map_map]
    rfl
  unfold Space.ofLines
  rw [hw]
  refine Space.ofWords_map_congr R (fun i => (l i).map (chordsAt U)) a _ ?_ ?_
  · rintro s t ⟨c, hs'⟩ ⟨c', ht'⟩ h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht'
    exact ha x (hl c x hx) y (hl c' y hy) h
  · rintro s t ⟨c, hs'⟩ ⟨c', ht'⟩ h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht'
    have hmem : (chordsAt U x).image (Sym2.map φ) ∈ lineLetters (U.image (Sym2.map φ)) := by
      rw [← chordsAt_image hφ (hl c x hx)]
      refine List.mem_map.mpr ⟨φ x, (mem_sort _).mpr ?_, rfl⟩
      rw [chordPoints_image]
      exact mem_image_of_mem φ (hl c x hx)
    have h' := (List.idxOf_inj hmem).1 h
    have h'' : Sym2.map φ '' (chordsAt U x : Set (Sym2 α)) = Sym2.map φ '' (chordsAt U y) := by
      rw [← Finset.coe_image, ← Finset.coe_image, h']
    exact Finset.coe_injective
      (((map_injOn_of_injOn hφ).image_eq_image_iff (hsub x) (hsub y)).mp h'')

end Image

section Congr

variable {K' : Type*} [LinearOrder K']

/-- The class of a set of chords whose end points, taken in a set `P`, are placed on a line
shared among circles by a map `f` depends only on the circles of the end points and on the order
in which `f` places the end points of each circle: a map `g` that places them on the same
circles, in the same order on each circle, gives the same class. -/
theorem Space.ofLines_image_congr (R : Type*) [CommRing R] {α : Type*} (U : Finset (Sym2 α))
    (f : α → K) (g : α → K') (circ : K → Fin k) (circ' : K' → Fin k) (P : Set α)
    (hP : ∀ c ∈ U, ∀ x ∈ c, x ∈ P) (hf : Set.InjOn f P)
    (hc : ∀ x ∈ P, circ' (g x) = circ (f x))
    (h : ∀ x ∈ P, ∀ y ∈ P, circ (f x) = circ (f y) → f x < f y → g x < g y) :
    Space.ofLines R circ' (U.image (Sym2.map g)) = Space.ofLines R circ (U.image (Sym2.map f)) := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · rw [Finset.eq_empty_of_isEmpty U, image_empty, image_empty]
    unfold Space.ofLines
    rw [linesWord_empty, linesWord_empty]
  have hPts : ∀ x ∈ chordPoints U, x ∈ P := fun x hx => by
    obtain ⟨c, hc', hxc⟩ := mem_chordPoints.mp hx
    exact hP c hc' x hxc
  have hg : Set.InjOn g P := by
    intro x hx y hy hxy
    have hcol : circ (f x) = circ (f y) := by rw [← hc x hx, ← hc y hy, hxy]
    by_contra hne
    rcases lt_or_gt_of_ne fun e => hne (hf hx hy e) with hlt | hlt
    · exact (h x hx y hy hcol hlt).ne hxy
    · exact (h y hy x hx hcol.symm hlt).ne' hxy
  set ψ : K → α := Function.invFunOn f P with hψ
  have hψf : ∀ x ∈ P, ψ (f x) = x := fun x hx => hf.leftInvOn_invFunOn hx
  set l : Fin k → List α := fun i =>
    ((((chordPoints U).image f).filter fun z => circ z = i).sort (· ≤ ·)).map ψ with hl
  have hmem : ∀ i x, x ∈ l i ↔ x ∈ chordPoints U ∧ circ (f x) = i := by
    intro i x
    rw [hl, List.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sort, mem_filter, mem_image] at hz
      obtain ⟨⟨y, hy, rfl⟩, hzi⟩ := hz
      rw [hψf y (hPts y hy)]
      exact ⟨hy, hzi⟩
    · rintro ⟨hx, hxi⟩
      exact ⟨f x, (mem_sort _).mpr (mem_filter.mpr ⟨mem_image_of_mem f hx, hxi⟩),
        hψf x (hPts x hx)⟩
  have hlf : ∀ i, (l i).map f
      = (((chordPoints U).image f).filter fun z => circ z = i).sort (· ≤ ·) := by
    intro i
    rw [hl, List.map_map]
    conv_rhs => rw [← List.map_id ((((chordPoints U).image f).filter fun z => circ z = i).sort
      (· ≤ ·))]
    refine List.map_congr_left fun z hz => ?_
    rw [mem_sort, mem_filter, mem_image] at hz
    obtain ⟨⟨y, hy, rfl⟩, -⟩ := hz
    rw [Function.comp_apply, hψf y (hPts y hy), id]
  have hsf : ∀ i, ((l i).map f).Pairwise (· < ·) := fun i => by
    rw [hlf i]
    exact (sortedLT_sort _).pairwise
  have hlg : ∀ i, (((chordPoints U).image g).filter fun z => circ' z = i).sort (· ≤ ·)
      = (l i).map g := by
    intro i
    refine sort_eq_of_pairwise_lt ?_ fun z => ?_
    · have := hsf i
      rw [List.pairwise_map] at this ⊢
      refine this.imp_of_mem fun {x y} hx hy hxy => ?_
      have hx' := (hmem i x).mp hx
      have hy' := (hmem i y).mp hy
      exact h x (hPts x hx'.1) y (hPts y hy'.1) (hx'.2.trans hy'.2.symm) hxy
    · rw [List.mem_map, mem_filter, mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' := (hmem i x).mp hx
        exact ⟨⟨x, hx'.1, rfl⟩, (hc x (hPts x hx'.1)).trans hx'.2⟩
      · rintro ⟨⟨x, hx, rfl⟩, hzi⟩
        exact ⟨x, (hmem i x).mpr ⟨hx, (hc x (hPts x hx)).symm.trans hzi⟩, rfl⟩
  have hmem' : ∀ i, ∀ x ∈ l i, x ∈ chordPoints U := fun i x hx => ((hmem i x).mp hx).1
  set a : Finset (Sym2 α) → ℕ := fun L =>
    (lineLetters (U.image (Sym2.map f))).idxOf (L.image (Sym2.map f)) with ha
  have hsub : ∀ z, (chordsAt U z : Set (Sym2 α)) ⊆ (U : Set (Sym2 α)) := fun z =>
    Finset.coe_subset.mpr (Finset.filter_subset _ _)
  have hfU : Set.InjOn f (chordPoints U : Set α) := fun x hx y hy e =>
    hf (hPts x hx) (hPts y hy) e
  have hainj : ∀ x ∈ chordPoints U, ∀ y ∈ chordPoints U,
      a (chordsAt U x) = a (chordsAt U y) → chordsAt U x = chordsAt U y := by
    intro x hx y hy e
    have hmemx : (chordsAt U x).image (Sym2.map f) ∈ lineLetters (U.image (Sym2.map f)) := by
      rw [← chordsAt_image hfU hx]
      refine List.mem_map.mpr ⟨f x, (mem_sort _).mpr ?_, rfl⟩
      rw [chordPoints_image]
      exact mem_image_of_mem f hx
    have h' := (List.idxOf_inj hmemx).1 e
    have h'' : Sym2.map f '' (chordsAt U x : Set (Sym2 α)) = Sym2.map f '' (chordsAt U y) := by
      rw [← Finset.coe_image, ← Finset.coe_image, h']
    exact Finset.coe_injective
      (((map_injOn_of_injOn hfU).image_eq_image_iff (hsub x) (hsub y)).mp h'')
  rw [Space.ofLines_image_of_sort R circ' (fun x hx y hy e => hg (hPts x hx) (hPts y hy) e) hmem'
      hlg a hainj,
    Space.ofLines_image_of_sort R circ hfU hmem' (fun i => (hlf i).symm) a hainj]

end Congr

section FourTerm

variable {S : Finset (Sym2 K)} {X Y : K}

/-- Putting a letter into a list between two given pieces. -/
theorem insertIdx_length_append {β : Type*} (l₁ l₂ : List β) (b : β) :
    (l₁ ++ l₂).insertIdx l₁.length b = l₁ ++ b :: l₂ := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih => simp [List.insertIdx_succ_cons, ih]

/-- The words of a chord set with one more chord `s(X, Y)` between new points: the words of the
points other than `Y`, with the name `0` put at the place of `Y` on its circle. -/
private theorem ofLines_insert (R : Type*) [CommRing R] (circ : K → Fin k) (hS : IsChordSet S)
    (hX : X ∉ chordPoints S) (hY : Y ∉ insert X (chordPoints S)) {l₁ l₂ : List K}
    (hl : ((insert X (chordPoints S)).filter fun z => circ z = circ Y).sort (· ≤ ·) = l₁ ++ l₂)
    (h₁ : ∀ z ∈ l₁, z < Y) (h₂ : ∀ z ∈ l₂, Y < z) :
    IsCode (insertAt (fun i => (((insert X (chordPoints S)).filter fun z => circ z = i).sort
        (· ≤ ·)).map (pointName S X)) (circ Y) l₁.length 0) ∧
      Space.ofLines R circ (insert s(X, Y) S)
        = Space.ofWords R (insertAt (fun i => (((insert X (chordPoints S)).filter
            fun z => circ z = i).sort (· ≤ ·)).map (pointName S X)) (circ Y) l₁.length 0) := by
  have hXY : X ≠ Y := fun h => hY (h ▸ mem_insert_self _ _)
  have hYS : Y ∉ chordPoints S := fun h => hY (mem_insert_of_mem h)
  have hc₀ : s(X, Y) ∉ S := fun h => hX (mem_chordPoints.mpr ⟨_, h, Sym2.mem_mk_left X Y⟩)
  have hU := hS.insert hXY hX hYS
  have hinj := letterName_injOn hX hY
  set A := insert X (chordPoints S) with hA
  have hpts : chordPoints (insert s(X, Y) S) = insert Y A := by
    ext z
    simp only [hA, mem_chordPoints, mem_insert, exists_eq_or_imp, Sym2.mem_iff]
    tauto
  have hYl : chordsAt (insert s(X, Y) S) Y = {s(X, Y)} := by
    ext c
    simp only [chordsAt, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | hc, h⟩
      · rfl
      · exact (hYS (mem_chordPoints.mpr ⟨c, hc, h⟩)).elim
    · rintro rfl
      exact ⟨Or.inl rfl, Sym2.mem_mk_right X Y⟩
  have hXl : chordsAt (insert s(X, Y) S) X = {s(X, Y)} := by
    ext c
    simp only [chordsAt, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | hc, h⟩
      · rfl
      · exact (hX (mem_chordPoints.mpr ⟨c, hc, h⟩)).elim
    · rintro rfl
      exact ⟨Or.inl rfl, Sym2.mem_mk_left X Y⟩
  have key : ∀ z ∈ A, letterName S X Y (chordsAt (insert s(X, Y) S) z) = pointName S X z := by
    intro z hz
    rw [hA, mem_insert] at hz
    unfold pointName letterName
    rcases hz with rfl | hz
    · rw [hXl, if_pos rfl, if_pos rfl]
    · have hzX : z ≠ X := fun h => hX (h ▸ hz)
      have hzY : z ≠ Y := fun h => hYS (h ▸ hz)
      have h1 : chordsAt (insert s(X, Y) S) z = chordsAt S z := by
        unfold chordsAt
        rw [filter_insert, if_neg]
        rw [Sym2.mem_iff]
        tauto
      have h2 : chordsAt S z ≠ {s(X, Y)} := fun h =>
        hc₀ (mem_of_mem_filter _ (h ▸ mem_singleton_self _ : s(X, Y) ∈ chordsAt S z))
      rw [h1, if_neg h2, if_neg hzX]
  set w : Fin k → List ℕ := fun i =>
    ((A.filter fun z => circ z = i).sort (· ≤ ·)).map (pointName S X) with hw
  have hs : (l₁ ++ l₂).Pairwise (· < ·) := hl ▸ (sortedLT_sort _).pairwise
  have hmem : ∀ z, z ∈ l₁ ++ l₂ ↔ z ∈ A ∧ circ z = circ Y := fun z => by
    rw [← hl, mem_sort, mem_filter]
  rw [List.pairwise_append] at hs
  have hsort : ((insert Y A).filter fun z => circ z = circ Y).sort (· ≤ ·) = l₁ ++ Y :: l₂ := by
    refine sort_eq_of_pairwise_lt ?_ fun z => ?_
    · rw [List.pairwise_append, List.pairwise_cons]
      refine ⟨hs.1, ⟨h₂, hs.2.1⟩, fun x hx y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h₁ x hx
      · exact hs.2.2 x hx y hy
    · rw [mem_filter, mem_insert]
      have := hmem z
      rw [List.mem_append] at this
      rw [List.mem_append, List.mem_cons]
      constructor
      · rintro (h | rfl | h)
        · exact ⟨Or.inr (this.mp (Or.inl h)).1, (this.mp (Or.inl h)).2⟩
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr (this.mp (Or.inr h)).1, (this.mp (Or.inr h)).2⟩
      · rintro ⟨rfl | h, hc⟩
        · exact Or.inr (Or.inl rfl)
        · rcases this.mpr ⟨h, hc⟩ with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inr h')
  have hwords : (fun i => (linesLetters circ (insert s(X, Y) S) i).map (letterName S X Y))
      = insertAt w (circ Y) l₁.length 0 := by
    funext i
    unfold linesLetters insertAt
    rw [hpts, List.map_map]
    by_cases hi : i = circ Y
    · subst hi
      rw [Function.update_self, hsort, hw]
      simp only
      have hR : (List.map (pointName S X) (l₁ ++ l₂)).insertIdx l₁.length 0
          = l₁.map (pointName S X) ++ 0 :: l₂.map (pointName S X) := by
        rw [List.map_append, ← List.length_map (f := pointName S X) (as := l₁),
          insertIdx_length_append]
      rw [hl, hR, List.map_append, List.map_cons]
      congr 1
      · exact List.map_congr_left fun z hz =>
          key z ((hmem z).mp (List.mem_append_left _ hz)).1
      · congr 1
        · show letterName S X Y (chordsAt (insert s(X, Y) S) Y) = 0
          rw [hYl]
          exact if_pos rfl
        · exact List.map_congr_left fun z hz =>
            key z ((hmem z).mp (List.mem_append_right _ hz)).1
    · rw [Function.update_of_ne hi, hw]
      simp only
      have hfil : ((insert Y A).filter fun z => circ z = i) = A.filter fun z => circ z = i := by
        rw [filter_insert, if_neg fun h => hi h.symm]
      rw [hfil]
      refine List.map_congr_left fun z hz => ?_
      rw [mem_sort, mem_filter] at hz
      exact key z hz.1
  refine ⟨?_, ?_⟩
  · rw [← hwords]
    exact hU.isCode_linesLetters_map circ _ hinj
  · rw [Space.ofLines_eq_ofWords_map R circ _ _ hinj, hwords]

/-- **The four-term relation for chords on a line shared among circles.** Let `s(P, Q)` be a
chord of a chord set `S`, and `X` a point that is not an end point of `S`. Let `Y₁` and `Y₂` be
new points on the circle of `P`, just before and just after `P`, and `Y₃` and `Y₄` new points on
the circle of `Q`, just before and just after `Q`. Then the alternating sum of the classes of the
four chord sets got from `S` by adding the chord from `X` to `Y₁`, `Y₂`, `Y₃`, `Y₄` is zero. -/
theorem Space.ofLines_fourTerm (R : Type*) [CommRing R] (circ : K → Fin k) (hS : IsChordSet S)
    {P Q : K} (hPQ : s(P, Q) ∈ S) (hX : X ∉ chordPoints S) {Y₁ Y₂ Y₃ Y₄ : K}
    (hY₁ : Y₁ ∉ insert X (chordPoints S)) (c₁ : circ Y₁ = circ P)
    (h₁ : ∀ z ∈ insert X (chordPoints S), z < Y₁ ↔ z < P)
    (hY₂ : Y₂ ∉ insert X (chordPoints S)) (c₂ : circ Y₂ = circ P)
    (h₂ : ∀ z ∈ insert X (chordPoints S), Y₂ < z ↔ P < z)
    (hY₃ : Y₃ ∉ insert X (chordPoints S)) (c₃ : circ Y₃ = circ Q)
    (h₃ : ∀ z ∈ insert X (chordPoints S), z < Y₃ ↔ z < Q)
    (hY₄ : Y₄ ∉ insert X (chordPoints S)) (c₄ : circ Y₄ = circ Q)
    (h₄ : ∀ z ∈ insert X (chordPoints S), Y₄ < z ↔ Q < z) :
    Space.ofLines R circ (insert s(X, Y₁) S) - Space.ofLines R circ (insert s(X, Y₂) S)
      + Space.ofLines R circ (insert s(X, Y₃) S) - Space.ofLines R circ (insert s(X, Y₄) S)
      = 0 := by
  set A := insert X (chordPoints S) with hA
  have hP : P ∈ chordPoints S := mem_chordPoints.mpr ⟨_, hPQ, Sym2.mem_mk_left P Q⟩
  have hQ : Q ∈ chordPoints S := mem_chordPoints.mpr ⟨_, hPQ, Sym2.mem_mk_right P Q⟩
  have hPne : P ≠ Q := fun h => hS.not_isDiag _ hPQ (Sym2.mk_isDiag_iff.mpr h)
  set n := pointName S X with hn
  set w : Fin k → List ℕ := fun i =>
    ((A.filter fun z => circ z = i).sort (· ≤ ·)).map n with hw
  -- the two terms at a point `P'` of `S`, for a new point just before it and one just after it
  have terms : ∀ P' ∈ chordPoints S, ∀ Y Y', Y ∉ A → circ Y = circ P' →
      (∀ z ∈ A, z < Y ↔ z < P') → Y' ∉ A → circ Y' = circ P' → (∀ z ∈ A, Y' < z ↔ P' < z) →
      ∃ l₁ l₂, (A.filter fun z => circ z = circ P').sort (· ≤ ·) = l₁ ++ P' :: l₂ ∧
        IsCode (insertAt w (circ P') l₁.length 0) ∧
        Space.ofLines R circ (insert s(X, Y) S)
          = Space.ofWords R (insertAt w (circ P') l₁.length 0) ∧
        Space.ofLines R circ (insert s(X, Y') S)
          = Space.ofWords R (insertAt w (circ P') (l₁.length + 1) 0) := by
    intro P' hP' Y Y' hY hcY h hY' hcY' h'
    have hP'A : P' ∈ A := mem_insert_of_mem hP'
    have hP's : P' ∈ (A.filter fun z => circ z = circ P').sort (· ≤ ·) :=
      (mem_sort _).mpr (mem_filter.mpr ⟨hP'A, rfl⟩)
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hP's
    have hmem : ∀ z, z ∈ l₁ ++ P' :: l₂ ↔ z ∈ A ∧ circ z = circ P' := fun z => by
      rw [← hl, mem_sort, mem_filter]
    have hs : ((A.filter fun z => circ z = circ P').sort (· ≤ ·)).Pairwise (· < ·) :=
      (sortedLT_sort _).pairwise
    rw [hl, List.pairwise_append, List.pairwise_cons] at hs
    have hlt₁ : ∀ z ∈ l₁, z < P' := fun z hz => hs.2.2 z hz P' List.mem_cons_self
    have hlt₂ : ∀ z ∈ l₂, P' < z := fun z hz => hs.2.1.1 z hz
    have hz₁ : ∀ z ∈ l₁, z ∈ A := fun z hz => ((hmem z).mp (List.mem_append_left _ hz)).1
    have hz₂ : ∀ z ∈ l₂, z ∈ A := fun z hz =>
      ((hmem z).mp (List.mem_append_right _ (List.mem_cons_of_mem _ hz))).1
    have hlY : (A.filter fun z => circ z = circ Y).sort (· ≤ ·) = l₁ ++ P' :: l₂ := by
      rw [hcY, hl]
    have t := ofLines_insert R circ hS hX hY hlY
      (fun z hz => (h z (hz₁ z hz)).mpr (hlt₁ z hz))
      (fun z hz => by
        have hzA : z ∈ A := ((hmem z).mp (List.mem_append_right _ hz)).1
        have hz' : ¬ z < P' := by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact lt_irrefl _
          · exact (hlt₂ z hz).not_gt
        have hne : Y ≠ z := fun e => hY (e ▸ hzA)
        exact lt_of_le_of_ne (not_lt.mp fun hlt => hz' ((h z hzA).mp hlt)) hne)
    have hlY' : (A.filter fun z => circ z = circ Y').sort (· ≤ ·) = (l₁ ++ [P']) ++ l₂ := by
      rw [hcY', hl, List.append_assoc, List.singleton_append]
    have t' := ofLines_insert R circ hS hX hY' hlY'
      (fun z hz => by
        have hzA : z ∈ A := by
          rcases List.mem_append.mp hz with hz | hz
          · exact hz₁ z hz
          · rw [List.mem_singleton.mp hz]
            exact hP'A
        have hz' : ¬ P' < z := by
          rcases List.mem_append.mp hz with hz | hz
          · exact (hlt₁ z hz).not_gt
          · rw [List.mem_singleton.mp hz]
            exact lt_irrefl _
        have hne : z ≠ Y' := fun e => hY' (e ▸ hzA)
        exact lt_of_le_of_ne (not_lt.mp fun hlt => hz' ((h' z hzA).mp hlt)) hne)
      (fun z hz => (h' z (hz₂ z hz)).mpr (hlt₂ z hz))
    have hlen : (l₁ ++ [P']).length = l₁.length + 1 := by simp
    rw [hcY] at t
    rw [hcY', hlen] at t'
    exact ⟨l₁, l₂, hl, t.1, t.2, t'.2⟩
  obtain ⟨l₁, l₂, hl, hcode, e₁, e₂⟩ := terms P hP Y₁ Y₂ hY₁ c₁ h₁ hY₂ c₂ h₂
  obtain ⟨m₁, m₂, hm, -, e₃, e₄⟩ := terms Q hQ Y₃ Y₄ hY₃ c₃ h₃ hY₄ c₄ h₄
  have hwP : w (circ P) = l₁.map n ++ n P :: l₂.map n := by
    rw [hw]
    simp only
    rw [hl, List.map_append, List.map_cons]
  have hwQ : w (circ Q) = m₁.map n ++ n Q :: m₂.map n := by
    rw [hw]
    simp only
    rw [hm, List.map_append, List.map_cons]
  have hmiss : IsCodeMissing w 0 := by
    refine IsCodeMissing.of_isCode_insertAt (c := circ P) (p := l₁.length) ?_ hcode
    rw [hwP]
    simp
  have hnP : n P = n Q := by
    have hPX : P ≠ X := fun h => hX (h ▸ hP)
    have hQX : Q ≠ X := fun h => hX (h ▸ hQ)
    rw [hn]
    unfold pointName
    rw [if_neg hPX, if_neg hQX, hS.chordsAt_eq hPQ (Sym2.mem_mk_left P Q),
      hS.chordsAt_eq hPQ (Sym2.mem_mk_right P Q)]
  have g₁ : (w (circ P))[l₁.length]? = some (n P) := by
    rw [hwP]
    simp
  have g₂ : (w (circ Q))[m₁.length]? = some (n P) := by
    rw [hwQ, hnP]
    simp
  have hne : (circ P, l₁.length) ≠ (circ Q, m₁.length) := by
    intro h
    have hc : circ P = circ Q := (Prod.mk.inj h).1
    have hlen : l₁.length = m₁.length := (Prod.mk.inj h).2
    rw [hc] at hl
    have h' := (List.append_inj (hl.symm.trans hm) hlen).2
    exact hPne (List.cons.inj h').1
  have key := Space.fourTerm_relation R hmiss g₁ g₂ hne
  rw [e₁, e₂, e₃, e₄]
  exact key

end FourTerm

end Lines

end ChordDiagram
