/-
Gauss words of finite sets of chords with end points on a line.
-/
import Canon.Lemmas.ChordDiagram.Splice
import Mathlib.Data.Finset.Sort

/-!
# Chords on a line

A finite set of chords whose end points lie in a linear order gives a word: the end points are
read in increasing order and each one is named by its chord.  Closing the line to a circle makes
the word a Gauss code on one circle.

* `ChordDiagram.lineWord`: the word of a set of chords on a line, the chords named by the places
  of their first end points.
* `ChordDiagram.Space.ofLine`: its class in the space of chord diagrams on one circle.
* `ChordDiagram.lineWord_image`, `ChordDiagram.lineWord_image_congr`: the word depends only on
  the order of the end points.
* `ChordDiagram.IsChordSet.isCode_lineWord`: the word of a set of chords without common end
  points is a Gauss code.
* `ChordDiagram.Space.ofLine_fourTerm`: the four-term relation for a chord with one end moving
  across the two ends of another chord.
* `ChordDiagram.Space.ofLine_image_of_cut`: cutting the line in two and exchanging the pieces
  does not change the class.
-/

namespace ChordDiagram

open Finset

section FirstPlaces

variable {T : Type*} [DecidableEq T]

/-- The word of first places of a word over any alphabet: each letter is replaced by the place of
its first occurrence. -/
def firstPlaces (W : List T) : List ℕ := W.map W.idxOf

/-- The class of the word of first places is the class of the word under any naming of the
letters by natural numbers without repetition. -/
theorem Space.ofWords_firstPlaces (R : Type*) [CommRing R] [Nonempty T] (W : List T) (a : T → ℕ)
    (ha : ∀ s ∈ W, ∀ t ∈ W, a s = a t → s = t) :
    Space.ofWords R (fun _ : Fin 1 => firstPlaces W) = Space.ofWords R (fun _ : Fin 1 => W.map a) :=
  Space.ofWords_map_congr R (fun _ : Fin 1 => W) a W.idxOf
    (fun s t ⟨_, hs⟩ ⟨_, ht⟩ h => ha s hs t ht h)
    (fun _ _ ⟨_, hs⟩ _ h => (List.idxOf_inj hs).1 h)

/-- The word of first places does not change under a map of the letters that is one-to-one on
the letters of the word. -/
theorem firstPlaces_map {T' : Type*} [DecidableEq T'] (W : List T) (g : T → T')
    (hg : ∀ s ∈ W, ∀ t ∈ W, g s = g t → s = t) : firstPlaces (W.map g) = firstPlaces W := by
  unfold firstPlaces
  rw [List.map_map]
  refine List.map_congr_left fun s hs => ?_
  show (W.map g).idxOf (g s) = W.idxOf s
  induction W with
  | nil => simp at hs
  | cons t W ih =>
    rw [List.map_cons]
    by_cases hts : t = s
    · subst hts
      rw [List.idxOf_cons_self, List.idxOf_cons_self]
    · have hgts : g t ≠ g s := fun h => hts (hg t List.mem_cons_self s hs h)
      have hs' : s ∈ W := by
        rcases List.mem_cons.1 hs with h | h
        · exact absurd h.symm hts
        · exact h
      rw [List.idxOf_cons_ne _ hgts, List.idxOf_cons_ne _ hts,
        ih (fun a ha b hb => hg a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hs']

/-- If every letter of a word occurs twice, the word is a Gauss code on one circle under any
naming of the letters by natural numbers without repetition. -/
theorem isCode_map_of_count {W : List T} (a : T → ℕ)
    (ha : ∀ s ∈ W, ∀ t ∈ W, a s = a t → s = t) (hW : ∀ s ∈ W, W.count s = 2) :
    IsCode (fun _ : Fin 1 => W.map a) := by
  rw [isCode_iff_flat, flat_fin_one]
  intro b hb
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
  have h : (W.map a).count (a s) = W.count s := by
    rw [List.count_eq_countP, List.countP_map, List.count_eq_countP]
    refine List.countP_congr fun t ht => ?_
    simp only [Function.comp_apply, beq_iff_eq]
    exact ⟨fun h => ha t ht s hs h, fun h => by rw [h]⟩
  show (W.map a).count (a s) = 2
  rw [h, hW s hs]

/-- If every letter of a word occurs twice, its word of first places is a Gauss code on one
circle. -/
theorem isCode_firstPlaces {W : List T} (hW : ∀ s ∈ W, W.count s = 2) :
    IsCode (fun _ : Fin 1 => firstPlaces W) :=
  isCode_map_of_count W.idxOf (fun _ hs _ _ h => (List.idxOf_inj hs).1 h) hW

end FirstPlaces

section Chords

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The end points of a finite set of chords. -/
def chordPoints (U : Finset (Sym2 α)) : Finset α := U.biUnion Sym2.toFinset

/-- A point is an end point of a set of chords when some chord of the set contains it. -/
theorem mem_chordPoints {U : Finset (Sym2 α)} {x : α} : x ∈ chordPoints U ↔ ∃ c ∈ U, x ∈ c := by
  simp [chordPoints]

/-- The chords of a set that end at a given point. -/
def chordsAt (U : Finset (Sym2 α)) (x : α) : Finset (Sym2 α) := U.filter (x ∈ ·)

/-- A finite set of chords is a chord set when no chord joins a point to itself and two chords
with a common end point are equal. -/
structure IsChordSet (U : Finset (Sym2 α)) : Prop where
  /-- No chord joins a point to itself. -/
  not_isDiag : ∀ c ∈ U, ¬ c.IsDiag
  /-- Two chords with a common end point are equal. -/
  eq_of_mem : ∀ c ∈ U, ∀ c' ∈ U, ∀ x, x ∈ c → x ∈ c' → c = c'

/-- In a chord set, the chords ending at an end point of a chord are that chord alone. -/
theorem IsChordSet.chordsAt_eq {U : Finset (Sym2 α)} (hU : IsChordSet U) {c : Sym2 α}
    (hc : c ∈ U) {x : α} (hx : x ∈ c) : chordsAt U x = {c} := by
  ext c'
  simp only [chordsAt, mem_filter, mem_singleton]
  exact ⟨fun h => hU.eq_of_mem c' h.1 c hc x h.2 hx, fun h => h ▸ ⟨hc, hx⟩⟩

/-- The end points of a set of chords placed on a line by a map of their end points. -/
theorem mem_chordPoints_image {γ : Type*} {U : Finset (Sym2 γ)} {f : γ → β} {z : β} :
    z ∈ chordPoints (U.image (Sym2.map f)) ↔ ∃ c ∈ U, ∃ x ∈ c, f x = z := by
  simp only [mem_chordPoints, mem_image]
  constructor
  · rintro ⟨c', ⟨c, hc, rfl⟩, hz⟩
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp hz
    exact ⟨c, hc, x, hx, rfl⟩
  · rintro ⟨c, hc, x, hx, rfl⟩
    exact ⟨Sym2.map f c, ⟨c, hc, rfl⟩, Sym2.mem_map.mpr ⟨x, hx, rfl⟩⟩

/-- The end points of the image of a set of chords under a map of the points. -/
theorem chordPoints_image (U : Finset (Sym2 α)) (φ : α → β) :
    chordPoints (U.image (Sym2.map φ)) = (chordPoints U).image φ := by
  ext z
  rw [mem_chordPoints_image, mem_image]
  constructor
  · rintro ⟨c, hc, x, hx, rfl⟩
    exact ⟨x, mem_chordPoints.mpr ⟨c, hc, hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hxc⟩ := mem_chordPoints.mp hx
    exact ⟨c, hc, x, hxc, rfl⟩

omit [DecidableEq β] in
/-- A map of the points that is one-to-one on the end points of a set of chords is one-to-one on
its chords. -/
theorem map_injOn_of_injOn {U : Finset (Sym2 α)} {φ : α → β}
    (hφ : Set.InjOn φ (chordPoints U : Set α)) : Set.InjOn (Sym2.map φ) (U : Set (Sym2 α)) := by
  intro c hc c' hc' h
  have hc : c ∈ U := hc
  have hc' : c' ∈ U := hc'
  induction c using Sym2.ind with
  | _ x y =>
    induction c' using Sym2.ind with
    | _ x' y' =>
      have hx := mem_chordPoints.mpr ⟨_, hc, Sym2.mem_mk_left x y⟩
      have hy := mem_chordPoints.mpr ⟨_, hc, Sym2.mem_mk_right x y⟩
      have hx' := mem_chordPoints.mpr ⟨_, hc', Sym2.mem_mk_left x' y'⟩
      have hy' := mem_chordPoints.mpr ⟨_, hc', Sym2.mem_mk_right x' y'⟩
      simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hφ hx hx' h1, hφ hy hy' h2⟩
      · exact Or.inr ⟨hφ hx hy' h1, hφ hy hx' h2⟩

/-- The chords of the image of a set of chords that end at the image of an end point. -/
theorem chordsAt_image {U : Finset (Sym2 α)} {φ : α → β}
    (hφ : Set.InjOn φ (chordPoints U : Set α)) {x : α} (hx : x ∈ chordPoints U) :
    chordsAt (U.image (Sym2.map φ)) (φ x) = (chordsAt U x).image (Sym2.map φ) := by
  ext c'
  simp only [chordsAt, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, h⟩
    obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.mp h
    have : y = x := hφ (mem_chordPoints.mpr ⟨c, hc, hy⟩) hx hyx
    exact ⟨c, ⟨hc, this ▸ hy⟩, rfl⟩
  · rintro ⟨c, ⟨hc, hxc⟩, rfl⟩
    exact ⟨⟨c, hc, rfl⟩, Sym2.mem_map.mpr ⟨x, hxc, rfl⟩⟩

end Chords

section Line

variable {K : Type*} [LinearOrder K]

/-- The word of a finite set of chords on a line over the alphabet of sets of chords: the end
points are read in increasing order, and each one gives the set of chords ending at it. -/
def lineLetters (U : Finset (Sym2 K)) : List (Finset (Sym2 K)) :=
  ((chordPoints U).sort (· ≤ ·)).map (chordsAt U)

/-- The word of a finite set of chords on a line: the end points are read in increasing order,
and each one is named by the place in the word where its chord is first met. -/
def lineWord (U : Finset (Sym2 K)) : List ℕ := firstPlaces (lineLetters U)

/-- The class, in the space of chord diagrams on one circle, of a finite set of chords on a
line: the class of the diagram whose Gauss code is the word of the set. -/
noncomputable def Space.ofLine (R : Type*) [CommRing R] (U : Finset (Sym2 K)) : Space R 1 :=
  Space.ofWords R fun _ => lineWord U

/-- A strictly increasing list with the elements of a finite set is the sorted list of the
set. -/
theorem sort_eq_of_pairwise_lt {A : Finset K} {l : List K} (hl : l.Pairwise (· < ·))
    (hm : ∀ z, z ∈ l ↔ z ∈ A) : A.sort (· ≤ ·) = l := by
  have hnd : l.Nodup := hl.imp fun h => h.ne
  refine List.Perm.eq_of_sortedLE (pairwise_sort A _).sortedLE
    (hl.imp fun h => h.le).sortedLE ?_
  rw [List.perm_ext_iff_of_nodup (sort_nodup A _) hnd]
  intro z
  rw [mem_sort, hm]

/-- The number of places of the sorted list of a finite set at which a property holds. -/
theorem countP_sort (A : Finset K) (p : K → Bool) :
    ((A.sort (· ≤ ·)).countP p) = (A.filter fun z => p z).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((sort_nodup A _).filter _)]
  congr 1
  ext z
  simp

/-- In the word of a chord set every letter occurs twice. -/
theorem IsChordSet.count_lineLetters {U : Finset (Sym2 K)} (hU : IsChordSet U) :
    ∀ L ∈ lineLetters U, (lineLetters U).count L = 2 := by
  intro L hL
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hL
  rw [mem_sort, mem_chordPoints] at hx
  obtain ⟨c, hc, hxc⟩ := hx
  unfold lineLetters
  rw [List.count_eq_countP, List.countP_map, countP_sort,
    ← Sym2.card_toFinset_of_not_isDiag c (hU.not_isDiag c hc)]
  congr 1
  ext z
  simp only [Function.comp_apply, beq_iff_eq, mem_filter, Sym2.mem_toFinset, mem_chordPoints]
  constructor
  · rintro ⟨⟨c', hc', hz⟩, h⟩
    rw [hU.chordsAt_eq hc' hz, hU.chordsAt_eq hc hxc, singleton_inj] at h
    exact h ▸ hz
  · intro hz
    exact ⟨⟨c, hc, hz⟩, by rw [hU.chordsAt_eq hc hz, hU.chordsAt_eq hc hxc]⟩

/-- The word of a chord set on a line is a Gauss code on one circle. -/
theorem IsChordSet.isCode_lineWord {U : Finset (Sym2 K)} (hU : IsChordSet U) :
    IsCode (fun _ : Fin 1 => lineWord U) :=
  isCode_firstPlaces hU.count_lineLetters

/-- The word of the empty set of chords is empty. -/
@[simp]
theorem lineWord_empty : lineWord (∅ : Finset (Sym2 K)) = [] := by
  simp [lineWord, lineLetters, chordPoints, firstPlaces]

section Image

variable {K' : Type*} [LinearOrder K']

/-- The word of first places of the image of a set of chords, read along a list of end points
whose images are in increasing order. -/
theorem lineWord_image_of_sort {α : Type*} [DecidableEq α] {U : Finset (Sym2 α)} {φ : α → K'}
    (hφ : Set.InjOn φ (chordPoints U : Set α)) {l : List α} (hl : ∀ x ∈ l, x ∈ chordPoints U)
    (hs : ((chordPoints U).image φ).sort (· ≤ ·) = l.map φ) :
    lineWord (U.image (Sym2.map φ)) = firstPlaces (l.map (chordsAt U)) := by
  have h1 : lineLetters (U.image (Sym2.map φ))
      = (l.map (chordsAt U)).map (Finset.image (Sym2.map φ)) := by
    unfold lineLetters
    rw [chordPoints_image, hs, List.map_map, List.map_map]
    exact List.map_congr_left fun x hx => chordsAt_image hφ (hl x hx)
  unfold lineWord
  rw [h1]
  refine firstPlaces_map _ _ ?_
  intro L hL L' hL' h
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hL
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hL'
  have hsub : ∀ z, (chordsAt U z : Set (Sym2 α)) ⊆ (U : Set (Sym2 α)) := fun z =>
    Finset.coe_subset.mpr (Finset.filter_subset _ _)
  have h' : Sym2.map φ '' (chordsAt U x : Set (Sym2 α)) = Sym2.map φ '' (chordsAt U y) := by
    rw [← Finset.coe_image, ← Finset.coe_image, h]
  exact Finset.coe_injective
    (((map_injOn_of_injOn hφ).image_eq_image_iff (hsub x) (hsub y)).mp h')

/-- The word of a set of chords on a line depends only on the order of the end points: a map
of the points that is strictly increasing on the end points does not change it. -/
theorem lineWord_image {U : Finset (Sym2 K)} {φ : K → K'}
    (hφ : ∀ x ∈ chordPoints U, ∀ y ∈ chordPoints U, x < y → φ x < φ y) :
    lineWord (U.image (Sym2.map φ)) = lineWord U := by
  have hinj : Set.InjOn φ (chordPoints U : Set K) := by
    intro x hx y hy h
    rcases lt_trichotomy x y with hlt | heq | hlt
    · exact absurd h (hφ x hx y hy hlt).ne
    · exact heq
    · exact absurd h (hφ y hy x hx hlt).ne'
  refine lineWord_image_of_sort hinj (fun x hx => (mem_sort _).mp hx) ?_
  refine sort_eq_of_pairwise_lt ?_ fun z => ?_
  · rw [List.pairwise_map]
    exact (sortedLT_sort (chordPoints U)).pairwise.imp_of_mem fun {x y} hx hy h =>
      hφ x ((mem_sort _).mp hx) y ((mem_sort _).mp hy) h
  · simp [mem_sort]

/-- The word of a set of chords whose end points, taken in a set `P`, are placed on a line by a
map `f` depends only on the order in which `f` places them: a map `g` that places them in the
same order gives the same word. -/
theorem lineWord_image_congr {α : Type*} (U : Finset (Sym2 α)) (f : α → K) (g : α → K')
    (P : Set α) (hP : ∀ c ∈ U, ∀ x ∈ c, x ∈ P) (hf : Set.InjOn f P)
    (h : ∀ x ∈ P, ∀ y ∈ P, f x < f y → g x < g y) :
    lineWord (U.image (Sym2.map g)) = lineWord (U.image (Sym2.map f)) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · rw [Finset.eq_empty_of_isEmpty U, image_empty, image_empty, lineWord_empty, lineWord_empty]
  · set φ : K → K' := fun k => g (Function.invFunOn f P k) with hφ
    have hφf : ∀ x ∈ P, φ (f x) = g x := fun x hx => by
      show g _ = g x
      rw [hf.leftInvOn_invFunOn hx]
    have e : U.image (Sym2.map g) = (U.image (Sym2.map f)).image (Sym2.map φ) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun c hc => ?_
      rw [Function.comp_apply, Sym2.map_map]
      exact (Sym2.map_congr fun x hx => hφf x (hP c hc x hx)).symm
    rw [e]
    apply lineWord_image
    intro x hx y hy hxy
    obtain ⟨c, hc, a, ha, rfl⟩ := mem_chordPoints_image.mp hx
    obtain ⟨d, hd, b, hb, rfl⟩ := mem_chordPoints_image.mp hy
    rw [hφf a (hP c hc a ha), hφf b (hP d hd b hb)]
    exact h a (hP c hc a ha) b (hP d hd b hb) hxy

/-- Cutting the line in two and exchanging the two pieces does not change the class of a set of
chords: here `p` marks the end points of the second piece, and the map `φ` is strictly
increasing on each piece and sends the second piece before the first. -/
theorem Space.ofLine_image_of_cut (R : Type*) [CommRing R] {U : Finset (Sym2 K)} (φ : K → K')
    (p : K → Prop) [DecidablePred p]
    (hp : ∀ x ∈ chordPoints U, ∀ y ∈ chordPoints U, x < y → p x → p y)
    (hφ : ∀ x ∈ chordPoints U, ∀ y ∈ chordPoints U, x < y → (p x ↔ p y) → φ x < φ y)
    (hφ' : ∀ x ∈ chordPoints U, ∀ y ∈ chordPoints U, ¬ p x → p y → φ y < φ x) :
    Space.ofLine R (U.image (Sym2.map φ)) = Space.ofLine R U := by
  have hinj : Set.InjOn φ (chordPoints U : Set K) := by
    intro x hx y hy h
    by_contra hne
    by_cases hpx : p x <;> by_cases hpy : p y
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (hφ x hx y hy hlt (by simp [hpx, hpy])).ne h
      · exact (hφ y hy x hx hlt (by simp [hpx, hpy])).ne' h
    · exact (hφ' y hy x hx hpy hpx).ne h
    · exact (hφ' x hx y hy hpx hpy).ne' h
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (hφ x hx y hy hlt (by simp [hpx, hpy])).ne h
      · exact (hφ y hy x hx hlt (by simp [hpx, hpy])).ne' h
  set l₁ := ((chordPoints U).filter fun z => ¬ p z).sort (· ≤ ·) with hl₁
  set l₂ := ((chordPoints U).filter p).sort (· ≤ ·) with hl₂
  have m₁ : ∀ z, z ∈ l₁ ↔ z ∈ chordPoints U ∧ ¬ p z := fun z => by
    rw [hl₁, mem_sort, mem_filter]
  have m₂ : ∀ z, z ∈ l₂ ↔ z ∈ chordPoints U ∧ p z := fun z => by
    rw [hl₂, mem_sort, mem_filter]
  have s₁ : l₁.Pairwise (· < ·) := (sortedLT_sort _).pairwise
  have s₂ : l₂.Pairwise (· < ·) := (sortedLT_sort _).pairwise
  have hsort : (chordPoints U).sort (· ≤ ·) = l₁ ++ l₂ := by
    refine sort_eq_of_pairwise_lt ?_ fun z => ?_
    · rw [List.pairwise_append]
      refine ⟨s₁, s₂, fun x hx y hy => ?_⟩
      rw [m₁] at hx
      rw [m₂] at hy
      by_contra hlt
      have hne : x ≠ y := fun h => hx.2 (h ▸ hy.2)
      exact hx.2 (hp y hy.1 x hx.1 (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)) hy.2)
    · rw [List.mem_append, m₁, m₂]
      tauto
  have hsort' : ((chordPoints U).image φ).sort (· ≤ ·) = (l₂ ++ l₁).map φ := by
    refine sort_eq_of_pairwise_lt ?_ fun z => ?_
    · rw [List.pairwise_map, List.pairwise_append]
      refine ⟨s₂.imp_of_mem fun {x y} hx hy h => ?_, s₁.imp_of_mem fun {x y} hx hy h => ?_,
        fun x hx y hy => ?_⟩
      · rw [m₂] at hx hy
        exact hφ x hx.1 y hy.1 h (by simp [hx.2, hy.2])
      · rw [m₁] at hx hy
        exact hφ x hx.1 y hy.1 h (by simp [hx.2, hy.2])
      · rw [m₂] at hx
        rw [m₁] at hy
        exact hφ' y hy.1 x hx.1 hy.2 hx.2
    · simp only [List.mem_map, List.mem_append, m₁, m₂, mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hx with hx | hx
        · exact ⟨x, hx.1, rfl⟩
        · exact ⟨x, hx.1, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        by_cases hpx : p x
        · exact ⟨x, Or.inl ⟨hx, hpx⟩, rfl⟩
        · exact ⟨x, Or.inr ⟨hx, hpx⟩, rfl⟩
  have hmem : ∀ x ∈ l₂ ++ l₁, x ∈ chordPoints U := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ((m₂ x).mp hx).1
    · exact ((m₁ x).mp hx).1
  have hW : lineLetters U = l₁.map (chordsAt U) ++ l₂.map (chordsAt U) := by
    unfold lineLetters
    rw [hsort, List.map_append]
  unfold Space.ofLine
  rw [lineWord_image_of_sort hinj hmem hsort', List.map_append]
  have : Nonempty (Finset (Sym2 K)) := ⟨∅⟩
  rw [Space.ofWords_firstPlaces R _ (lineLetters U).idxOf]
  · apply Space.ofWords_of_isRotated
    intro _
    show (lineLetters U).map (lineLetters U).idxOf ~r _
    rw [hW, List.map_append, List.map_append]
    exact List.isRotated_append
  · intro s hs t ht h
    have hs' : s ∈ lineLetters U := by
      rw [hW]
      exact List.mem_append.mpr (List.mem_append.mp hs).symm
    exact (List.idxOf_inj hs').1 h

/-- Cutting the line in two and exchanging the two pieces, for a set of chords whose end points,
taken in a set `P`, are placed on a line by a map `f`: if `p` marks the end points of the second
piece, and `g` places the end points of each piece in the same order as `f`, but the second piece
before the first, then `g` gives the same class as `f`. -/
theorem Space.ofLine_image_congr_of_cut (R : Type*) [CommRing R] {α : Type*}
    (U : Finset (Sym2 α)) (f : α → K) (g : α → K') (P : Set α) (p : α → Prop) [DecidablePred p]
    (hP : ∀ c ∈ U, ∀ x ∈ c, x ∈ P) (hf : Set.InjOn f P)
    (hp : ∀ x ∈ P, ∀ y ∈ P, f x < f y → p x → p y)
    (h : ∀ x ∈ P, ∀ y ∈ P, f x < f y → (p x ↔ p y) → g x < g y)
    (h' : ∀ x ∈ P, ∀ y ∈ P, ¬ p x → p y → g y < g x) :
    Space.ofLine R (U.image (Sym2.map g)) = Space.ofLine R (U.image (Sym2.map f)) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · rw [Finset.eq_empty_of_isEmpty U, image_empty, image_empty]
    unfold Space.ofLine
    rw [lineWord_empty, lineWord_empty]
  · set ψ : K → α := Function.invFunOn f P with hψ
    have hψf : ∀ x ∈ P, ψ (f x) = x := fun x hx => hf.leftInvOn_invFunOn hx
    have e : U.image (Sym2.map g) = (U.image (Sym2.map f)).image (Sym2.map (g ∘ ψ)) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun c hc => ?_
      rw [Function.comp_apply, Sym2.map_map]
      refine (Sym2.map_congr fun x hx => ?_).symm
      rw [Function.comp_apply, Function.comp_apply, hψf x (hP c hc x hx)]
    have hmem : ∀ z ∈ chordPoints (U.image (Sym2.map f)), ∃ a ∈ P, f a = z := by
      intro z hz
      obtain ⟨c, hc, a, ha, rfl⟩ := mem_chordPoints_image.mp hz
      exact ⟨a, hP c hc a ha, rfl⟩
    rw [e]
    refine Space.ofLine_image_of_cut R (g ∘ ψ) (fun k => p (ψ k)) ?_ ?_ ?_
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := hmem x hx
      obtain ⟨b, hb, rfl⟩ := hmem y hy
      rw [hψf a ha, hψf b hb]
      exact hp a ha b hb hxy
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := hmem x hx
      obtain ⟨b, hb, rfl⟩ := hmem y hy
      rw [Function.comp_apply, Function.comp_apply, hψf a ha, hψf b hb]
      exact h a ha b hb hxy
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := hmem x hx
      obtain ⟨b, hb, rfl⟩ := hmem y hy
      rw [Function.comp_apply, Function.comp_apply, hψf a ha, hψf b hb]
      exact h' a ha b hb

end Image

section FourTerm

/-- The name of an end point in the four-term relation on a line: `0` for the fixed end `X` of
the moving chord, and the place of its chord in the word of `S`, plus one, for the others. -/
def pointName (S : Finset (Sym2 K)) (X z : K) : ℕ :=
  if z = X then 0 else (lineLetters S).idxOf (chordsAt S z) + 1

/-- The name of a letter in the four-term relation on a line: `0` for the moving chord, and the
place of the letter in the word of `S`, plus one, for the others. -/
def letterName (S : Finset (Sym2 K)) (X Y : K) (L : Finset (Sym2 K)) : ℕ :=
  if L = {s(X, Y)} then 0 else (lineLetters S).idxOf L + 1

variable {S : Finset (Sym2 K)} {X Y : K}

/-- Adding a chord between two new points to a chord set gives a chord set. -/
theorem IsChordSet.insert (hS : IsChordSet S) (hXY : X ≠ Y) (hX : X ∉ chordPoints S)
    (hY : Y ∉ chordPoints S) : IsChordSet (insert s(X, Y) S) := by
  have hmem : ∀ c ∈ S, ∀ x, x ∈ c → x ∈ s(X, Y) → False := by
    intro c hc x hx hx'
    rcases Sym2.mem_iff.mp hx' with rfl | rfl
    · exact hX (mem_chordPoints.mpr ⟨c, hc, hx⟩)
    · exact hY (mem_chordPoints.mpr ⟨c, hc, hx⟩)
  refine ⟨fun c hc => ?_, fun c hc c' hc' x hx hx' => ?_⟩
  · rcases mem_insert.mp hc with rfl | hc
    · exact fun h => hXY (Sym2.mk_isDiag_iff.mp h)
    · exact hS.not_isDiag c hc
  · rcases mem_insert.mp hc with rfl | hc <;> rcases mem_insert.mp hc' with rfl | hc'
    · rfl
    · exact (hmem c' hc' x hx' hx).elim
    · exact (hmem c hc x hx hx').elim
    · exact hS.eq_of_mem c hc c' hc' x hx hx'

/-- The names of the letters of a chord set with one more chord `s(X, Y)` between new points:
the word of the points other than `Y`, with the name `0` put at the place of `Y`. -/
private theorem lineLetters_insert_map (hX : X ∉ chordPoints S)
    (hY : Y ∉ insert X (chordPoints S)) {l₁ l₂ : List K}
    (hl : (insert X (chordPoints S)).sort (· ≤ ·) = l₁ ++ l₂) (h₁ : ∀ z ∈ l₁, z < Y)
    (h₂ : ∀ z ∈ l₂, Y < z) :
    (lineLetters (insert s(X, Y) S)).map (letterName S X Y)
      = l₁.map (pointName S X) ++ 0 :: l₂.map (pointName S X) := by
  have hXY : X ≠ Y := fun h => hY (h ▸ mem_insert_self _ _)
  have hYS : Y ∉ chordPoints S := fun h => hY (mem_insert_of_mem h)
  have hc₀ : s(X, Y) ∉ S := fun h => hX (mem_chordPoints.mpr ⟨_, h, Sym2.mem_mk_left X Y⟩)
  have hpts : chordPoints (insert s(X, Y) S) = insert Y (insert X (chordPoints S)) := by
    ext z
    simp only [mem_chordPoints, mem_insert, exists_eq_or_imp, Sym2.mem_iff]
    tauto
  have hs : (l₁ ++ l₂).Pairwise (· < ·) := hl ▸ (sortedLT_sort _).pairwise
  have hmem : ∀ z, z ∈ l₁ ++ l₂ ↔ z ∈ insert X (chordPoints S) := fun z => by
    rw [← hl, mem_sort]
  rw [List.pairwise_append] at hs
  have hsort : (insert Y (insert X (chordPoints S))).sort (· ≤ ·) = l₁ ++ Y :: l₂ := by
    refine sort_eq_of_pairwise_lt ?_ fun z => ?_
    · rw [List.pairwise_append, List.pairwise_cons]
      refine ⟨hs.1, ⟨h₂, hs.2.1⟩, fun x hx y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h₁ x hx
      · exact hs.2.2 x hx y hy
    · rw [mem_insert, ← hmem, List.mem_append, List.mem_append, List.mem_cons]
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
  have key : ∀ z ∈ l₁ ++ l₂, letterName S X Y (chordsAt (insert s(X, Y) S) z)
      = pointName S X z := by
    intro z hz
    rw [hmem, mem_insert] at hz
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
  unfold lineLetters
  rw [hpts, hsort, List.map_map, List.map_append, List.map_cons]
  congr 1
  · exact List.map_congr_left fun z hz => key z (List.mem_append_left _ hz)
  · congr 1
    · show letterName S X Y (chordsAt (insert s(X, Y) S) Y) = 0
      rw [hYl]
      exact if_pos rfl
    · exact List.map_congr_left fun z hz => key z (List.mem_append_right _ hz)

/-- The names of the letters of a chord set with one more chord are different for different
letters. -/
theorem letterName_injOn (hX : X ∉ chordPoints S) (hY : Y ∉ insert X (chordPoints S)) :
    ∀ L ∈ lineLetters (insert s(X, Y) S), ∀ L' ∈ lineLetters (insert s(X, Y) S),
      letterName S X Y L = letterName S X Y L' → L = L' := by
  have hYS : Y ∉ chordPoints S := fun h => hY (mem_insert_of_mem h)
  have hmem : ∀ L ∈ lineLetters (insert s(X, Y) S),
      L = {s(X, Y)} ∨ (L ≠ {s(X, Y)} ∧ L ∈ lineLetters S) := by
    intro L hL
    by_cases hL' : L = {s(X, Y)}
    · exact Or.inl hL'
    · refine Or.inr ⟨hL', ?_⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hL
      rw [mem_sort, mem_chordPoints] at hz
      obtain ⟨c, hc, hzc⟩ := hz
      have hzXY : ¬ z ∈ s(X, Y) := by
        intro h
        apply hL'
        ext c'
        simp only [chordsAt, mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | hc', h'⟩
          · rfl
          · rcases Sym2.mem_iff.mp h with rfl | rfl
            · exact (hX (mem_chordPoints.mpr ⟨c', hc', h'⟩)).elim
            · exact (hYS (mem_chordPoints.mpr ⟨c', hc', h'⟩)).elim
        · rintro rfl
          exact ⟨Or.inl rfl, h⟩
      have hcS : c ∈ S := by
        rcases mem_insert.mp hc with rfl | hc
        · exact absurd hzc hzXY
        · exact hc
      have h1 : chordsAt (insert s(X, Y) S) z = chordsAt S z := by
        unfold chordsAt
        rw [filter_insert, if_neg hzXY]
      rw [h1]
      exact List.mem_map.mpr ⟨z, (mem_sort _).mpr (mem_chordPoints.mpr ⟨c, hcS, hzc⟩), rfl⟩
  intro L hL L' hL' h
  unfold letterName at h
  rcases hmem L hL with rfl | ⟨h1, h2⟩ <;> rcases hmem L' hL' with rfl | ⟨h1', h2'⟩
  · rfl
  · rw [if_pos rfl, if_neg h1'] at h
    omega
  · rw [if_neg h1, if_pos rfl] at h
    omega
  · rw [if_neg h1, if_neg h1'] at h
    exact (List.idxOf_inj h2).1 (Nat.succ_injective h)

/-- The word of a chord set with one more chord `s(X, Y)` between new points is a Gauss code,
and gives the class of the set. -/
private theorem ofLine_insert (R : Type*) [CommRing R] (hS : IsChordSet S)
    (hX : X ∉ chordPoints S) (hY : Y ∉ insert X (chordPoints S)) {l₁ l₂ : List K}
    (hl : (insert X (chordPoints S)).sort (· ≤ ·) = l₁ ++ l₂) (h₁ : ∀ z ∈ l₁, z < Y)
    (h₂ : ∀ z ∈ l₂, Y < z) :
    IsCode (fun _ : Fin 1 => l₁.map (pointName S X) ++ 0 :: l₂.map (pointName S X)) ∧
      Space.ofLine R (insert s(X, Y) S)
        = Space.ofWords R fun _ => l₁.map (pointName S X) ++ 0 :: l₂.map (pointName S X) := by
  have hXY : X ≠ Y := fun h => hY (h ▸ mem_insert_self _ _)
  have hYS : Y ∉ chordPoints S := fun h => hY (mem_insert_of_mem h)
  have hU := hS.insert hXY hX hYS
  have hinj := letterName_injOn hX hY
  have hw := lineLetters_insert_map hX hY hl h₁ h₂
  have : Nonempty (Finset (Sym2 K)) := ⟨∅⟩
  refine ⟨?_, ?_⟩
  · rw [← hw]
    exact isCode_map_of_count _ hinj hU.count_lineLetters
  · unfold Space.ofLine lineWord
    rw [Space.ofWords_firstPlaces R _ _ hinj, hw]

/-- Putting a letter into the word of one circle, between two given pieces. -/
private theorem insertAt_fin_one (l₁ l₂ : List ℕ) (b : ℕ) :
    insertAt (fun _ : Fin 1 => l₁ ++ l₂) 0 l₁.length b = fun _ => l₁ ++ b :: l₂ := by
  funext c
  rw [Subsingleton.elim c 0]
  unfold insertAt
  rw [Function.update_self]
  induction l₁ with
  | nil => simp
  | cons x l₁ ih => simp [List.insertIdx_succ_cons, ih]

/-- **The four-term relation for chords on a line.** Let `s(P, Q)` be a chord of a chord set
`S`, and `X` a point that is not an end point of `S`. Let `Y₁` and `Y₂` be new points just before
and just after `P`, and `Y₃` and `Y₄` new points just before and just after `Q`. Then the
alternating sum of the classes of the four chord sets got from `S` by adding the chord from `X`
to `Y₁`, `Y₂`, `Y₃`, `Y₄` is zero. -/
theorem Space.ofLine_fourTerm (R : Type*) [CommRing R] (hS : IsChordSet S) {P Q : K}
    (hPQ : s(P, Q) ∈ S) (hX : X ∉ chordPoints S) {Y₁ Y₂ Y₃ Y₄ : K}
    (hY₁ : Y₁ ∉ insert X (chordPoints S)) (h₁ : ∀ z ∈ insert X (chordPoints S), z < Y₁ ↔ z < P)
    (hY₂ : Y₂ ∉ insert X (chordPoints S)) (h₂ : ∀ z ∈ insert X (chordPoints S), Y₂ < z ↔ P < z)
    (hY₃ : Y₃ ∉ insert X (chordPoints S)) (h₃ : ∀ z ∈ insert X (chordPoints S), z < Y₃ ↔ z < Q)
    (hY₄ : Y₄ ∉ insert X (chordPoints S)) (h₄ : ∀ z ∈ insert X (chordPoints S), Y₄ < z ↔ Q < z) :
    Space.ofLine R (insert s(X, Y₁) S) - Space.ofLine R (insert s(X, Y₂) S)
      + Space.ofLine R (insert s(X, Y₃) S) - Space.ofLine R (insert s(X, Y₄) S) = 0 := by
  set A := insert X (chordPoints S) with hA
  have hP : P ∈ chordPoints S := mem_chordPoints.mpr ⟨_, hPQ, Sym2.mem_mk_left P Q⟩
  have hQ : Q ∈ chordPoints S := mem_chordPoints.mpr ⟨_, hPQ, Sym2.mem_mk_right P Q⟩
  have hPne : P ≠ Q := fun h => hS.not_isDiag _ hPQ (Sym2.mk_isDiag_iff.mpr h)
  have hsorted : (A.sort (· ≤ ·)).Pairwise (· < ·) := (sortedLT_sort _).pairwise
  -- the two terms at a point `P'` of `S`, for a new point just before it and one just after it
  have terms : ∀ P' ∈ chordPoints S, ∀ Y Y', Y ∉ A → (∀ z ∈ A, z < Y ↔ z < P') → Y' ∉ A →
      (∀ z ∈ A, Y' < z ↔ P' < z) → ∃ l₁ l₂, A.sort (· ≤ ·) = l₁ ++ P' :: l₂ ∧
        IsCode (fun _ : Fin 1 => l₁.map (pointName S X) ++ 0 :: (P' :: l₂).map (pointName S X)) ∧
        Space.ofLine R (insert s(X, Y) S) = Space.ofWords R
          (fun _ => l₁.map (pointName S X) ++ 0 :: (P' :: l₂).map (pointName S X)) ∧
        Space.ofLine R (insert s(X, Y') S) = Space.ofWords R
          (fun _ => (l₁ ++ [P']).map (pointName S X) ++ 0 :: l₂.map (pointName S X)) := by
    intro P' hP' Y Y' hY h hY' h'
    have hP'A : P' ∈ A := mem_insert_of_mem hP'
    have hP's : P' ∈ A.sort (· ≤ ·) := (mem_sort _).mpr hP'A
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hP's
    have hmem : ∀ z, z ∈ l₁ ++ P' :: l₂ ↔ z ∈ A := fun z => by rw [← hl, mem_sort]
    have hs := hsorted
    rw [hl, List.pairwise_append, List.pairwise_cons] at hs
    have hlt₁ : ∀ z ∈ l₁, z < P' := fun z hz => hs.2.2 z hz P' List.mem_cons_self
    have hlt₂ : ∀ z ∈ l₂, P' < z := fun z hz => hs.2.1.1 z hz
    have hz₁ : ∀ z ∈ l₁, z ∈ A := fun z hz => (hmem z).mp (List.mem_append_left _ hz)
    have hz₂ : ∀ z ∈ l₂, z ∈ A := fun z hz =>
      (hmem z).mp (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
    have t := ofLine_insert R hS hX hY hl (fun z hz => (h z (hz₁ z hz)).mpr (hlt₁ z hz))
      (fun z hz => by
        have hzA : z ∈ A := (hmem z).mp (List.mem_append_right _ hz)
        have hz' : ¬ z < P' := by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact lt_irrefl _
          · exact (hlt₂ z hz).not_gt
        have hne : Y ≠ z := fun e => hY (e ▸ hzA)
        exact lt_of_le_of_ne (not_lt.mp fun hlt => hz' ((h z hzA).mp hlt)) hne)
    have hl' : A.sort (· ≤ ·) = (l₁ ++ [P']) ++ l₂ := by
      rw [hl, List.append_assoc, List.singleton_append]
    have t' := ofLine_insert R hS hX hY' hl'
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
    exact ⟨l₁, l₂, hl, t.1, t.2, t'.2⟩
  obtain ⟨l₁, l₂, hl, hcode, e₁, e₂⟩ := terms P hP Y₁ Y₂ hY₁ h₁ hY₂ h₂
  obtain ⟨m₁, m₂, hm, -, e₃, e₄⟩ := terms Q hQ Y₃ Y₄ hY₃ h₃ hY₄ h₄
  set n := pointName S X with hn
  set w : Fin 1 → List ℕ := fun _ => (A.sort (· ≤ ·)).map n with hw
  have hwl : w = fun _ => l₁.map n ++ (P :: l₂).map n := by rw [hw, hl, List.map_append]
  have hwl' : w = fun _ => (l₁ ++ [P]).map n ++ l₂.map n := by
    rw [hw, hl, ← List.map_append, List.append_assoc, List.singleton_append]
  have hwm : w = fun _ => m₁.map n ++ (Q :: m₂).map n := by rw [hw, hm, List.map_append]
  have hwm' : w = fun _ => (m₁ ++ [Q]).map n ++ m₂.map n := by
    rw [hw, hm, ← List.map_append, List.append_assoc, List.singleton_append]
  have i₁ : insertAt w 0 l₁.length 0 = fun _ => l₁.map n ++ 0 :: (P :: l₂).map n := by
    rw [hwl, ← List.length_map (f := n), insertAt_fin_one]
  have i₂ : insertAt w 0 (l₁.length + 1) 0 = fun _ => (l₁ ++ [P]).map n ++ 0 :: l₂.map n := by
    have hlen : l₁.length + 1 = ((l₁ ++ [P]).map n).length := by simp
    rw [hwl', hlen, insertAt_fin_one]
  have i₃ : insertAt w 0 m₁.length 0 = fun _ => m₁.map n ++ 0 :: (Q :: m₂).map n := by
    rw [hwm, ← List.length_map (f := n), insertAt_fin_one]
  have i₄ : insertAt w 0 (m₁.length + 1) 0 = fun _ => (m₁ ++ [Q]).map n ++ 0 :: m₂.map n := by
    have hlen : m₁.length + 1 = ((m₁ ++ [Q]).map n).length := by simp
    rw [hwm', hlen, insertAt_fin_one]
  have hmiss : IsCodeMissing w 0 := by
    refine IsCodeMissing.of_isCode_insertAt (c := 0) (p := l₁.length) ?_ (i₁ ▸ hcode)
    rw [hw, hl]
    simp
  have hnP : n P = n Q := by
    have hPX : P ≠ X := fun h => hX (h ▸ hP)
    have hQX : Q ≠ X := fun h => hX (h ▸ hQ)
    rw [hn]
    unfold pointName
    rw [if_neg hPX, if_neg hQX, hS.chordsAt_eq hPQ (Sym2.mem_mk_left P Q),
      hS.chordsAt_eq hPQ (Sym2.mem_mk_right P Q)]
  have g₁ : (w 0)[l₁.length]? = some (n P) := by
    rw [hwl]
    simp
  have g₂ : (w 0)[m₁.length]? = some (n P) := by
    rw [hwm, hnP]
    simp
  have hne : ((0 : Fin 1), l₁.length) ≠ (0, m₁.length) := by
    intro h
    have hlen : l₁.length = m₁.length := (Prod.mk.inj h).2
    have h' := (List.append_inj (hl.symm.trans hm) hlen).2
    exact hPne (List.cons.inj h').1
  have key := Space.fourTerm_relation R hmiss g₁ g₂ hne
  rw [i₁, i₂, i₃, i₄] at key
  rw [e₁, e₂, e₃, e₄]
  exact key

end FourTerm

end Line

end ChordDiagram
