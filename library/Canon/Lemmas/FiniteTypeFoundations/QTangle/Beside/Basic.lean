/-
The value of two q-tangle diagrams side by side.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Pad
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Congruence

/-!
# The value of two diagrams side by side

The levels of the first diagram with the top word of the second on their right lie above those of
the second with the bottom word of the first on their left. The value of the whole is the product
of the two values, each on its own components, and so it is with powers of `ν` summed on.

## Main definitions and results

* `FiniteTypeFoundations.QTangleDecomposition.IsBeside`: one diagram beside another.
* `FiniteTypeFoundations.QTangleDecomposition.IsBeside.withNu_eq`: the value.
* `FiniteTypeFoundations.QTangleDecomposition.IsBeside.numMinima_eq`: the minima.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Kontsevich
open StrandChord.CompletedChordAlgebra (pull glue)

namespace QTangleDecomposition

variable {X Y Z : Type} {D : QTangleDecomposition (X ⊕ Y)} {A : QTangleDecomposition X} {B : QTangleDecomposition Y}

/-- The place in the picture of `A` beside `B` of a point of `B`. -/
def besideShift (A : QTangleDecomposition X) (s : ℕ × ℕ) : ℕ × ℕ :=
  (A.levels.length + s.1, (Level.signList A.bottom).length + s.2)

/-- The levels of `A` with the top word of `B` on their right, above those of `B` with the bottom
word of `A` on their left. -/
def besideLevels (A : QTangleDecomposition X) (B : QTangleDecomposition Y) : List Level :=
  A.levels.map (Level.onRight B.top) ++ B.levels.map (Level.onLeft A.bottom)

/-- The diagram `D` is the diagram `A` beside the diagram `B`: `A` on the left and above, `B` on
the right and below, every component going through the points of its own. -/
structure IsBeside (D : QTangleDecomposition (X ⊕ Y)) (A : QTangleDecomposition X) (B : QTangleDecomposition Y) :
    Prop where
  /-- The levels are those of `A` beside the top word of `B`, then those of `B` beside the bottom
  word of `A`. -/
  levels : D.levels = besideLevels A B
  /-- The top word. -/
  top : D.top = A.top * B.top
  /-- The bottom word. -/
  bottom : D.bottom = A.bottom * B.bottom
  /-- Circles stay circles. -/
  closed : D.closed = Sum.elim A.closed B.closed
  /-- A component of `A` runs through its points. -/
  walk_left : ∀ x, A.walk x <:+: D.walk (.inl x)
  /-- A component of `B` runs through its points. -/
  walk_right : ∀ y, (B.walk y).map (besideShift A) <:+: D.walk (.inr y)

/-- The last cut carries the bottom word. -/
theorem getElem?_cuts_length (A : QTangleDecomposition Z) :
    (A.top :: A.levels.map Level.bottom)[A.levels.length]? = some A.bottom := by
  rw [← A.joins, List.getElem?_append_right (by simp)]
  simp

/-- The number of signs of a word is the number of places of its bracketing. -/
theorem length_signList (w : NonAssocWord Bool) :
    (Level.signList w).length = (Level.unsigned w).length :=
  WithOne.cases_on w rfl fun u => (Level.length_map_eq u).symm

/-- The cut above a level has the width of the level. -/
theorem width_eq_length_dirs (A : QTangleDecomposition Z) (j : Fin A.levels.length) :
    ((QTangle.dirs A.top A.levels).getD j []).length = A.levels[j].shape.width := by
  have h : (A.top :: A.levels.map Level.bottom)[j.1]? = some A.levels[j.1].top := by
    rw [← A.joins, List.getElem?_append_left (by simp)]
    simp
  simp only [QTangle.dirs, List.getD_eq_getElem?_getD, List.getElem?_map, h, Option.map_some,
    Option.getD_some, length_signList, A.levels[j.1].unsigned_top]
  rfl

theorem IsBeside.length_levels (h : D.IsBeside A B) :
    D.levels.length = A.levels.length + B.levels.length := by
  simp [h.levels, besideLevels]

/-- The words on the cuts of two diagrams side by side. -/
theorem cuts_besideLevels (A : QTangleDecomposition X) (B : QTangleDecomposition Y) :
    (A.top * B.top) :: (besideLevels A B).map Level.bottom =
      (A.top :: A.levels.map Level.bottom).map (· * B.top) ++
        (B.levels.map Level.bottom).map (A.bottom * ·) := by
  rw [besideLevels, List.map_append, List.map_map, List.map_map, List.map_cons, List.map_map,
    List.map_map, List.cons_append]
  refine congrArg _ (congrArg₂ _ ?_ ?_)
  · exact List.map_congr_left fun l _ => (Level.onRight_spec _ l).2.1
  · exact List.map_congr_left fun l _ => (Level.onLeft_spec _ l).2.1

/-- The directions on the upper cuts of two diagrams side by side. -/
theorem dirs_besideLevels_left (A : QTangleDecomposition X) (B : QTangleDecomposition Y) {j : ℕ}
    (hj : j ≤ A.levels.length) :
    (QTangle.dirs (A.top * B.top) (besideLevels A B)).getD j [] =
      (QTangle.dirs A.top A.levels).getD j [] ++ Level.signList B.top := by
  obtain ⟨w, hw⟩ : ∃ w, (A.top :: A.levels.map Level.bottom)[j]? = some w :=
    ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  simp only [QTangle.dirs, List.getD_eq_getElem?_getD, List.getElem?_map, cuts_besideLevels,
    List.getElem?_append_left (show j < ((A.top :: A.levels.map Level.bottom).map
      (· * B.top)).length by simp; omega), hw, Option.map_some, Option.getD_some,
    Level.signList_mul]

/-- The directions on the lower cuts of two diagrams side by side. -/
theorem dirs_besideLevels_right (A : QTangleDecomposition X) (B : QTangleDecomposition Y) {j : ℕ}
    (hj : j ≤ B.levels.length) :
    (QTangle.dirs (A.top * B.top) (besideLevels A B)).getD (A.levels.length + j) [] =
      Level.signList A.bottom ++ (QTangle.dirs B.top B.levels).getD j [] := by
  obtain ⟨w, hw⟩ : ∃ w, (B.top :: B.levels.map Level.bottom)[j]? = some w :=
    ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  have e : ((A.top * B.top) :: (besideLevels A B).map Level.bottom)[A.levels.length + j]? =
      some (A.bottom * w) := by
    rw [cuts_besideLevels]
    rcases j with _ | j
    · obtain rfl : B.top = w := by simpa using hw
      rw [List.getElem?_append_left (by simp), List.getElem?_map, Nat.add_zero,
        getElem?_cuts_length]
      rfl
    · rw [List.getElem?_append_right (by simp)]
      simp only [List.length_map, List.length_cons, List.getElem?_cons_succ] at hw ⊢
      rw [show A.levels.length + (j + 1) - (A.levels.length + 1) = j by omega, List.getElem?_map,
        hw]
      rfl
  simp only [QTangle.dirs, List.getD_eq_getElem?_getD, List.getElem?_map, e, hw, Option.map_some,
    Option.getD_some, Level.signList_mul]

/-- The directions on the cuts of the upper part. -/
theorem IsBeside.dirs_left (h : D.IsBeside A B) {j : ℕ} (hj : j ≤ A.levels.length) :
    (QTangle.dirs D.top D.levels).getD j [] =
      (QTangle.dirs A.top A.levels).getD j [] ++ Level.signList B.top := by
  rw [h.top, h.levels, dirs_besideLevels_left A B hj]

/-- The directions on the cuts of the lower part. -/
theorem IsBeside.dirs_right (h : D.IsBeside A B) {j : ℕ} (hj : j ≤ B.levels.length) :
    (QTangle.dirs D.top D.levels).getD (A.levels.length + j) [] =
      Level.signList A.bottom ++ (QTangle.dirs B.top B.levels).getD j [] := by
  rw [h.top, h.levels, dirs_besideLevels_right A B hj]

theorem IsBeside.mem_points_left (h : D.IsBeside A B) {s : ℕ × ℕ}
    (hs : s ∈ QTangle.points A.top A.levels) : s ∈ QTangle.points D.top D.levels := by
  rw [mem_points_iff] at hs ⊢
  rw [h.length_levels, h.dirs_left hs.1, List.length_append]
  omega

theorem IsBeside.mem_points_right (h : D.IsBeside A B) {s : ℕ × ℕ}
    (hs : s ∈ QTangle.points B.top B.levels) :
    besideShift A s ∈ QTangle.points D.top D.levels := by
  rw [mem_points_iff] at hs ⊢
  simp only [besideShift]
  rw [h.length_levels, h.dirs_right hs.1, List.length_append]
  omega

theorem IsBeside.isUp_left (h : D.IsBeside A B) {s : ℕ × ℕ}
    (hs : s ∈ QTangle.points A.top A.levels) : D.isUp s = A.isUp s := by
  rw [mem_points_iff] at hs
  unfold QTangleDecomposition.isUp QTangle.isUp
  rw [h.dirs_left hs.1, List.getD_append _ _ _ _ hs.2]

theorem IsBeside.isUp_right (h : D.IsBeside A B) {s : ℕ × ℕ}
    (hs : s ∈ QTangle.points B.top B.levels) : D.isUp (besideShift A s) = B.isUp s := by
  rw [mem_points_iff] at hs
  unfold QTangleDecomposition.isUp QTangle.isUp besideShift
  rw [h.dirs_right hs.1, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

variable {R : Type*} [CommRing R] [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3))

/-- A level of a part, seen in a diagram with strands beside it. -/
theorem pull_levelValue_pad {W : Type} [DecidableEq W] {E : QTangleDecomposition Z}
    {F : QTangleDecomposition W} {m o q : ℕ} {f : E.Strand → Option F.Strand}
    (hf : ∀ k i, f k = some i → k.1 = (m + i.1.1, o + i.1.2)) (j : Fin F.levels.length)
    (hf' : ∀ k : E.Strand, k.1.1 = m + j → o ≤ k.1.2 →
      k.1.2 - o < F.levels[j].shape.width → f k ≠ none)
    {j' : Fin E.levels.length} (hj : (j' : ℕ) = m + j)
    (hl : Level.Shape.IsPadding o q F.levels[j].shape E.levels[j'].shape) :
    pull R f (F.levelValue Φ j) = E.levelValue Φ j' := by
  let g : Fin E.levels[j'].shape.width → Option (Fin F.levels[j].shape.width) := fun k =>
    if hk : o ≤ k.1 ∧ k.1 - o < F.levels[j].shape.width then some ⟨k.1 - o, hk.2⟩ else none
  have hg : ∀ k i, g k = some i ↔ (k : ℕ) = o + i := fun k i => by
    simp only [g]
    have := i.2
    split_ifs with hk <;> simp [Fin.ext_iff] <;> omega
  have hw := hl.lengths.1
  unfold QTangleDecomposition.levelValue
  rw [CompletedChordAlgebra.pull_pull, hl.value Φ g hg, CompletedChordAlgebra.pull_pull]
  refine congrArg (fun G => pull R G _) (funext fun k => ?_)
  have hwid : E.levels[j'].shape.width = o + F.levels[j].shape.width + q := hw
  cases hk : f k with
  | none =>
    rw [Option.bind_none]
    by_cases h2 : k.1.1 = (j' : ℕ) ∧ k.1.2 < E.levels[j'].shape.width
    · rw [dif_pos h2, Option.bind_some]
      cases hgk : g ⟨k.1.2, h2.2⟩ with
      | none => rfl
      | some w =>
        have e : k.1.2 = o + w := (hg _ _).mp hgk
        exact absurd hk (hf' k (h2.1.trans hj) (by omega) (by omega))
    · rw [dif_neg h2, Option.bind_none]
  | some i =>
    have e := hf k i hk
    have e1 : k.1.1 = m + i.1.1 := congrArg Prod.fst e
    have e2 : k.1.2 = o + i.1.2 := congrArg Prod.snd e
    rw [Option.bind_some]
    by_cases h1 : i.1.1 = (j : ℕ) ∧ i.1.2 < F.levels[j].shape.width
    · rw [dif_pos h1, dif_pos (show k.1.1 = (j' : ℕ) ∧ k.1.2 < E.levels[j'].shape.width from
        ⟨by omega, by omega⟩), Option.bind_some]
      exact ((hg _ _).mpr (by simp only; omega)).symm
    · rw [dif_neg h1]
      by_cases h2 : k.1.1 = (j' : ℕ) ∧ k.1.2 < E.levels[j'].shape.width
      · rw [dif_pos h2, Option.bind_some]
        cases hgk : g ⟨k.1.2, h2.2⟩ with
        | none => rfl
        | some w =>
          have e : k.1.2 = o + w := (hg _ _).mp hgk
          exact absurd ⟨by omega, by omega⟩ h1
      · rw [dif_neg h2, Option.bind_none]

/-- The number of a point in a renamed list. -/
theorem idxOf_map_of_injective {g : ℕ × ℕ → ℕ × ℕ} (hg : Function.Injective g) (x : ℕ × ℕ)
    (l : List (ℕ × ℕ)) : (l.map g).idxOf (g x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = x
    · subst h; simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (hg.ne h), List.idxOf_cons_ne _ h, ih]

/-- The number of a point in a list with a stretch of points. -/
theorem idxOf_infix {w v : List (ℕ × ℕ)} (h : w <:+: v) (hn : v.Nodup) :
    ∃ c, ∀ a ∈ w, v.idxOf a = c + w.idxOf a := by
  obtain ⟨p, s, rfl⟩ := h
  refine ⟨p.length, fun a ha => ?_⟩
  have hap : a ∉ p := by
    rw [List.append_assoc] at hn
    exact fun hp => (List.nodup_append.mp hn).2.2 a hp a (List.mem_append_left _ ha) rfl
  rw [List.append_assoc, List.idxOf_append_of_notMem hap, List.idxOf_append_of_mem ha]

variable [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem IsBeside.componentOf_left (h : D.IsBeside A B) (s : A.Strand) :
    D.componentOf ⟨s.1, h.mem_points_left s.2⟩ = .inl (A.componentOf s) :=
  (D.componentOf_eq_iff _ _).mpr ((h.walk_left _).subset ((A.componentOf_eq_iff s _).mp rfl))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem IsBeside.componentOf_right (h : D.IsBeside A B) (s : B.Strand) :
    D.componentOf ⟨_, h.mem_points_right s.2⟩ = .inr (B.componentOf s) :=
  (D.componentOf_eq_iff _ _).mpr ((h.walk_right _).subset
    (List.mem_map_of_mem ((B.componentOf_eq_iff s _).mp rfl)))

/-- **The composite value of two diagrams side by side is the product of the two.** -/
theorem IsBeside.compositeValue_eq (h : D.IsBeside A B) :
    D.compositeValue Φ = pull R Sum.getLeft? (A.compositeValue Φ) *
      pull R Sum.getRight? (B.compositeValue Φ) := by
  classical
  set n := A.levels.length with hn
  set a := (Level.signList A.bottom).length with ha
  let toA : D.Strand → Option A.Strand := fun k =>
    if hk : k.1 ∈ QTangle.points A.top A.levels ∧ k.1.1 < n then some ⟨k.1, hk.1⟩ else none
  let toA' : D.Strand → Option A.Strand := fun k =>
    if hk : k.1 ∈ QTangle.points A.top A.levels then some ⟨k.1, hk⟩ else none
  let toB : D.Strand → Option B.Strand := fun k =>
    if hk : n ≤ k.1.1 ∧ a ≤ k.1.2 ∧ (k.1.1 - n, k.1.2 - a) ∈ QTangle.points B.top B.levels then
      some ⟨_, hk.2.2⟩ else none
  let eA : A.Strand → D.Strand := fun i => ⟨i.1, h.mem_points_left i.2⟩
  let eB : B.Strand → D.Strand := fun i => ⟨_, h.mem_points_right i.2⟩
  have heA : ∀ k i, toA' k = some i ↔ eA i = k := by
    intro k i
    constructor
    · intro hk
      simp only [toA'] at hk
      split_ifs at hk
      cases hk
      rfl
    · rintro rfl
      exact dif_pos i.2
  have hshift : ∀ i : ℕ × ℕ, ((besideShift A i).1 - n, (besideShift A i).2 - a) = i := fun i =>
    Prod.ext (Nat.add_sub_cancel_left n _) (Nat.add_sub_cancel_left a _)
  have heB : ∀ k i, toB k = some i ↔ eB i = k := by
    intro k i
    constructor
    · intro hk
      simp only [toB] at hk
      split_ifs at hk with hs
      cases hk
      exact Subtype.ext (Prod.ext (Nat.add_sub_cancel' hs.1) (Nat.add_sub_cancel' hs.2.1))
    · rintro rfl
      simp only [toB, eB]
      rw [dif_pos ⟨Nat.le_add_right n _, Nat.le_add_right a _, by rw [hshift]; exact i.2⟩]
      exact congrArg some (Subtype.ext (hshift i.1))
  have hlen := h.length_levels
  have hlA : ∀ {f : D.Strand → Option A.Strand}, (∀ k i, f k = some i → eA i = k) →
      (∀ k : D.Strand, k.1 ∈ QTangle.points A.top A.levels → k.1.1 < n → f k ≠ none) →
      pull R f (List.ofFn (A.levelValue Φ)).prod =
        (List.ofFn fun j : Fin n => D.levelValue Φ ⟨j, by omega⟩).prod := by
    intro f hf hf'
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
    refine pull_levelValue_pad Φ (m := 0) (o := 0) (q := (Level.signList B.top).length)
      (fun k i hk => by rw [← hf k i hk]; simp [eA]) j (fun k hk _ hw => hf' k ?_ ?_)
      (j' := ⟨j, by omega⟩) (Nat.zero_add _).symm ?_
    · rw [mem_points_iff, show k.1.1 = (j : ℕ) by omega, width_eq_length_dirs]
      exact ⟨j.2.le, by simpa using hw⟩
    · omega
    · simp only [Fin.getElem_fin, h.levels, besideLevels]
      rw [List.getElem_append_left (by simp), List.getElem_map]
      exact (Level.onRight_spec _ _).2.2
  have hlB : pull R toB (List.ofFn (B.levelValue Φ)).prod =
      (List.ofFn fun j : Fin B.levels.length => D.levelValue Φ ⟨n + j, by omega⟩).prod := by
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
    refine pull_levelValue_pad Φ (m := n) (o := a) (q := 0)
      (fun k i hk => by rw [← (heB k i).mp hk]; rfl) j (fun k hk ho hw => ?_)
      (j' := ⟨n + j, by omega⟩) rfl ?_
    · have hp : (k.1.1 - n, k.1.2 - a) ∈ QTangle.points B.top B.levels := by
        rw [mem_points_iff, show k.1.1 - n = (j : ℕ) by omega, width_eq_length_dirs]
        exact ⟨j.2.le, hw⟩
      simp only [toB, dif_pos (show n ≤ k.1.1 ∧ a ≤ k.1.2 ∧ _ from ⟨by omega, ho, hp⟩)]
      exact Option.some_ne_none _
    · simp only [Fin.getElem_fin, h.levels, besideLevels]
      rw [List.getElem_append_right (by simp [hn]), List.getElem_map]
      simp only [List.length_map, hn, Nat.add_sub_cancel_left]
      exact (Level.onLeft_spec _ _).2.2
  have hAA : ∀ k i, toA k = some i → eA i = k := fun k i hk => by
    simp only [toA] at hk
    split_ifs at hk
    cases hk
    rfl
  have hA1 := hlA hAA fun k hk hk' => by simp [toA, hk, hk']
  have hA2 := hlA (fun k i hk => (heA k i).mp hk) fun k hk _ => by simp [toA', hk]
  have hsplit : (List.ofFn (D.levelValue Φ)).prod =
      pull R toA (List.ofFn (A.levelValue Φ)).prod *
        pull R toB (List.ofFn (B.levelValue Φ)).prod := by
    rw [hA1, hlB, ← List.prod_append, ← List.ofFn_fin_append, List.ofFn_congr hlen]
    refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
    induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; rfl
    | right j => rw [Fin.append_right]; rfl
  have part : ∀ {W : Type} [DecidableEq W] {E : QTangleDecomposition W} (ι : W → X ⊕ Y)
      (ι' : X ⊕ Y → Option W), Function.Injective ι → (∀ w y, ι' w = some y ↔ ι y = w) →
      ∀ (f : D.Strand → Option E.Strand) (e : E.Strand → D.Strand)
        (g : ℕ × ℕ → ℕ × ℕ), Function.Injective g → (∀ k i, f k = some i ↔ e i = k) →
      (∀ i, (e i).1 = g i.1) → (∀ i, D.isUp (e i).1 = E.isUp i.1) →
      (∀ w, (E.walk w).map g <:+: D.walk (ι w)) →
      glue R D.piece (fun s => !D.isUp s.1) (pull R f (List.ofFn (E.levelValue Φ)).prod) =
        pull R ι' (E.compositeValue Φ) := by
    intro W _ E ι ι' hι hι' f e g hg hfe heg hup hwalk
    have hcomp : ∀ i : E.Strand, D.componentOf (e i) = ι (E.componentOf i) := fun i =>
      (D.componentOf_eq_iff _ _).mpr ((hwalk _).subset
        (by rw [heg]; exact List.mem_map_of_mem ((E.componentOf_eq_iff i _).mp rfl)))
    have hinj : Function.Injective fun i : E.Strand => (ι (E.piece i).1, (E.piece i).2) :=
      fun u v huv => piece_injective E (Prod.ext (hι (Prod.mk.inj huv).1) (Prod.mk.inj huv).2)
    have hinj' : Function.Injective fun i : E.Strand => D.piece (e i) := fun u v huv => by
      have := congrArg Subtype.val (piece_injective D huv)
      rw [heg, heg] at this
      exact Subtype.ext (hg this)
    rw [CompletedChordAlgebra.glue_pull_of_injective hfe (piece_injective D),
      show E.compositeValue Φ = glue R E.piece (fun s => !E.isUp s.1)
        (List.ofFn (E.levelValue Φ)).prod from rfl,
      CompletedChordAlgebra.pull_glue_of_injective hι' (piece_injective E)]
    refine CompletedChordAlgebra.glue_congr_of_supportedOn hinj hinj' (S := Set.univ)
      (fun u _ => hcomp u) ?_ (fun u _ => by rw [hup]) fun _ => ChordAlgebra.mem_supportedOn_univ _
    intro u _ v _ huv hlt
    obtain ⟨c, hc⟩ := idxOf_infix (hwalk (E.componentOf u)) (D.walk_nodup _).1
    have huv' : E.componentOf u = E.componentOf v := hι huv
    have hval : ∀ w : E.Strand, E.componentOf w = E.componentOf u →
        (D.piece (e w)).2 = c + (E.piece w).2 := fun w hw => by
      show (D.walk (D.componentOf (e w))).idxOf (e w).1 =
        c + (E.walk (E.componentOf w)).idxOf w.1
      rw [hcomp, hw, heg,
        hc _ (List.mem_map_of_mem (hw ▸ (E.componentOf_eq_iff w _).mp rfl)),
        idxOf_map_of_injective hg]
    rw [hval u rfl, hval v huv'.symm]
    simp only at hlt
    omega
  show glue R D.piece (fun s => !D.isUp s.1) (List.ofFn (D.levelValue Φ)).prod = _
  rw [hsplit, CompletedChordAlgebra.glue_mul_of_supportedOn (piece_injective D)
    (S := {k | toA k ≠ none}) (S' := {k | toB k ≠ none}) ?_
    (CompletedChordAlgebra.supportedOn_pull _ _) (CompletedChordAlgebra.supportedOn_pull _ _)]
  · congr 1
    · rw [hA1, ← hA2]
      refine part Sum.inl _ Sum.inl_injective (by rintro (x | y) z <;> simp [eq_comm]) toA' eA id
        Function.injective_id heA (fun _ => rfl) (fun i => h.isUp_left i.2) fun x => ?_
      rw [List.map_id]
      exact h.walk_left x
    · refine part Sum.inr _ Sum.inr_injective (by rintro (x | y) z <;> simp [eq_comm]) toB eB
        (besideShift A) (fun u v huv => ?_) heB (fun _ => rfl) (fun i => h.isUp_right i.2)
        h.walk_right
      rw [← hshift u, huv, hshift]
  · intro k hk k' hk' hkk
    simp only [Set.mem_ofPred_eq, ne_eq] at hk hk'
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hk
    obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.mp hk'
    rw [← hAA k i hi, ← (heB k' i').mp hi'] at hkk
    change D.componentOf _ = D.componentOf _ at hkk
    rw [h.componentOf_left, h.componentOf_right] at hkk
    exact absurd hkk Sum.inl_ne_inr

omit [Algebra ℚ R] in
/-- A series on one component, moved with the components. -/
theorem pull_onComponent {W V : Type} [DecidableEq W] [Fintype W] [DecidableEq V] [Fintype V]
    {ι : W → V} {ι' : V → Option W} (hι : ∀ v w, ι' v = some w ↔ ι w = v) (w : W)
    (x : CompletedChordAlgebra R (Fin 1)) :
    pull R ι' (onComponent w x) = onComponent (ι w) x := by
  unfold onComponent
  rw [CompletedChordAlgebra.pull_pull]
  refine congrArg (fun f => pull R f x) (funext fun v => ?_)
  by_cases hv : v = ι w
  · simp [hv, (hι (ι w) w).mpr rfl]
  · cases e : ι' v with
    | none => simp [hv]
    | some u =>
      rw [Option.bind_some, if_neg hv, if_neg]
      rintro rfl
      exact hv ((hι v u).mp e).symm

/-- **The value of two diagrams side by side, powers of `ν` included.** -/
theorem IsBeside.withNu_eq (h : D.IsBeside A B) (nA : X → ℕ) (nB : Y → ℕ) :
    D.withNu Φ (Sum.elim nA nB) =
      pull R Sum.getLeft? (A.withNu Φ nA) * pull R Sum.getRight? (B.withNu Φ nB) := by
  have hl : ∀ v x, Sum.getLeft? (v : X ⊕ Y) = some x ↔ Sum.inl x = v := by
    rintro (x | y) z <;> simp [eq_comm]
  have hr : ∀ v y, Sum.getRight? (v : X ⊕ Y) = some y ↔ Sum.inr y = v := by
    rintro (x | y) z <;> simp [eq_comm]
  have hc : ∀ (v : X ⊕ Y) (x : CompletedChordAlgebra R (Fin 1)) u,
      Commute (onComponent v x) u := fun v x u =>
    commute_completed_pull_single v x u
  let f : X ⊕ Y → CompletedChordAlgebra R (X ⊕ Y) := fun v =>
    onComponent v (nu Φ ^ Sum.elim nA nB v)
  have hperm : (Finset.univ.toList.map f).Perm
      ((Finset.univ.toList.map fun x => f (.inl x)) ++
        Finset.univ.toList.map fun y => f (.inr y)) := by
    rw [show (Finset.univ.toList.map fun x => f (Sum.inl x)) =
        (Finset.univ.toList.map Sum.inl).map f by rw [List.map_map]; rfl,
      show (Finset.univ.toList.map fun y => f (Sum.inr y)) =
        (Finset.univ.toList.map Sum.inr).map f by rw [List.map_map]; rfl,
      ← List.map_append]
    refine List.Perm.map _ ?_
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr fun v => ?_
    · refine List.nodup_append.mpr ⟨(Finset.nodup_toList _).map Sum.inl_injective,
        (Finset.nodup_toList _).map Sum.inr_injective, ?_⟩
      intro u hu v hv
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hu
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hv
      simp
    · rcases v with x | y <;> simp
  have hpair : (Finset.univ.toList.map f).Pairwise Commute := by
    refine List.pairwise_of_forall_mem_list fun u hu v _ => ?_
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hu
    exact hc _ _ _
  unfold QTangleDecomposition.withNu
  rw [hperm.prod_eq' hpair, List.prod_append, h.compositeValue_eq Φ, map_mul, map_mul,
    map_list_prod, map_list_prod, List.map_map, List.map_map]
  simp only [Function.comp_def, pull_onComponent hl, pull_onComponent hr]
  have hcomm : Commute (Finset.univ.toList.map fun y => f (Sum.inr y)).prod
      (pull R Sum.getLeft? (A.compositeValue Φ)) :=
    Commute.list_prod_left _ _ fun u hu => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hu
      exact hc _ _ _
  exact hcomm.mul_mul_mul_comm _ _

/-- The minima among levels with strands beside them. -/
theorem cupPoints_map_pad {F : Level → Level} {o q : ℕ}
    (hF : ∀ l, Level.Shape.IsPadding o q l.shape (F l).shape) (ls : List Level) :
    cupPoints (ls.map F) = (cupPoints ls).map fun s => (s.1, o + s.2) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons, cupPoints, cupPoints, List.map_append, ih, List.map_map, List.map_map]
    refine congrArg₂ _ ?_ rfl
    generalize hs : (F l).shape = s'
    generalize hs' : l.shape = s
    have h := hF l
    rw [hs, hs'] at h
    cases h <;> rfl

theorem mem_points_of_mem_cupPoints (A : QTangleDecomposition Z) {s : ℕ × ℕ}
    (hs : s ∈ cupPoints A.levels) : s ∈ QTangle.points A.top A.levels := by
  have key : ∀ {ls : List Level} {s : ℕ × ℕ}, s ∈ cupPoints ls →
      ∃ hj : s.1 < ls.length, s.2 < (ls[s.1]).shape.width := by
    intro ls
    induction ls with
    | nil => intro s hs; simp [cupPoints] at hs
    | cons l ls ih =>
      intro s hs
      rcases List.mem_append.mp hs with h | h
      · generalize hl : l.shape = t at h
        cases t with
        | @crossing pos t i hi => simp at h
        | @cap t i hi => simp at h
        | @move rev t i A B C hi => simp at h
        | @cup t i hi =>
          obtain rfl : s = (0, i) := by simpa using h
          refine ⟨Nat.succ_pos _, ?_⟩
          obtain ⟨e, -⟩ := Level.Shape.width_cup t i hi
          show i < l.shape.width
          rw [hl, Level.Shape.width, e]
          omega
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
        obtain ⟨hj, hw⟩ := ih hu
        exact ⟨by simpa using hj, by simpa using hw⟩
  obtain ⟨hj, hw⟩ := key hs
  rw [mem_points_iff]
  refine ⟨hj.le, ?_⟩
  rw [show s.1 = ((⟨s.1, hj⟩ : Fin A.levels.length) : ℕ) from rfl, width_eq_length_dirs]
  exact hw

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- The minima of the components are those of the parts. -/
theorem IsBeside.numMinima_eq (h : D.IsBeside A B) :
    D.numMinima = Sum.elim A.numMinima B.numMinima := by
  have key : ∀ (W : Type) (E : QTangleDecomposition W) (w : W), E.numMinima w =
      (cupPoints E.levels).countP fun s => decide (s ∈ E.walk w) := fun W E w =>
    countP_finRange_cupPoints E.levels fun s => decide (s ∈ E.walk w)
  have inA : ∀ (x : X) {s}, s ∈ QTangle.points A.top A.levels →
      (s ∈ D.walk (.inl x) ↔ s ∈ A.walk x) := fun x s hs => by
    refine ⟨fun hm => ?_, fun hm => (h.walk_left x).subset hm⟩
    obtain ⟨x', hx', -⟩ := A.covers s hs
    rwa [Sum.inl.inj ((D.covers s (h.mem_points_left hs)).unique hm ((h.walk_left x').subset hx'))]
  have inB : ∀ (y : Y) {s}, s ∈ QTangle.points B.top B.levels →
      (besideShift A s ∈ D.walk (.inr y) ↔ s ∈ B.walk y) := fun y s hs => by
    refine ⟨fun hm => ?_, fun hm => (h.walk_right y).subset (List.mem_map_of_mem hm)⟩
    obtain ⟨y', hy', -⟩ := B.covers s hs
    rwa [Sum.inr.inj ((D.covers _ (h.mem_points_right hs)).unique hm
      ((h.walk_right y').subset (List.mem_map_of_mem hy')))]
  have eA := cupPoints_map_pad (fun l => (Level.onRight_spec B.top l).2.2) A.levels
  have eB := cupPoints_map_pad (fun l => (Level.onLeft_spec A.bottom l).2.2) B.levels
  funext v
  rw [key, h.levels, besideLevels, cupPoints_append, List.countP_append, eA, eB, List.map_map]
  simp only [Nat.zero_add, List.map_id', List.countP_map, List.length_map]
  have hleft : ∀ {s}, s ∈ cupPoints A.levels → ∀ y, s ∉ D.walk (.inr y) := fun hs y hm => by
    obtain ⟨x', hx', -⟩ := A.covers _ (mem_points_of_mem_cupPoints A hs)
    exact Sum.inr_ne_inl ((D.covers _ (h.mem_points_left (mem_points_of_mem_cupPoints A hs))).unique
      hm ((h.walk_left x').subset hx'))
  have hright : ∀ {s}, s ∈ cupPoints B.levels → ∀ x, besideShift A s ∉ D.walk (.inl x) :=
    fun hs x hm => by
      obtain ⟨y', hy', -⟩ := B.covers _ (mem_points_of_mem_cupPoints B hs)
      exact Sum.inl_ne_inr ((D.covers _ (h.mem_points_right
        (mem_points_of_mem_cupPoints B hs))).unique hm
          ((h.walk_right y').subset (List.mem_map_of_mem hy')))
  rcases v with x | y
  · rw [Sum.elim_inl, key]
    refine (congrArg₂ (· + ·) ?_ (List.countP_eq_zero.mpr fun s hs => ?_)).trans (Nat.add_zero _)
    · refine List.countP_congr fun s hs => ?_
      simp only [decide_eq_true_eq]
      exact inA x (mem_points_of_mem_cupPoints A hs)
    · simpa [besideShift] using hright hs x
  · rw [Sum.elim_inr, key]
    refine (congrArg₂ (· + ·) (List.countP_eq_zero.mpr fun s hs => ?_) ?_).trans (Nat.zero_add _)
    · simpa using hleft hs y
    · refine List.countP_congr fun s hs => ?_
      simp only [Function.comp_apply, decide_eq_true_eq]
      exact inB y (mem_points_of_mem_cupPoints B hs)

end QTangleDecomposition

end FiniteTypeFoundations

end
