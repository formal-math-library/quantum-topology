/-
Words that draw the same crossings round a disc, in different orders.
-/
import Canon.JonesUnknot.Proofs.Halves.ExchangeLetters
import Mathlib.Data.List.GetD

/-!
# Words with the same drawing

The crossings that a word adds round a disc can be drawn although nothing is known of the disc but
the number of arcs that leave it.  Two words with the same drawing make the same disc.  So many
relations between words need no other proof than a comparison of two small lists.

## Main definitions

* `RefinedNotions.JonesUnknot.blackBox`: a disc of which only the rim is given.
* `RefinedNotions.JonesUnknot.AreSameDrawing`: two words with the same drawing.

## Main result

* `RefinedNotions.JonesUnknot.isRelation_of_areSameDrawing`: they make the same disc of every disc.
-/

namespace RefinedNotions.JonesUnknot

open Disc

instance decidableFits : ∀ (m : ℕ) (w : List ℕ), Decidable (Fits m w)
  | _, [] => .isTrue trivial
  | m, i :: w => @instDecidableAnd _ _ _ (decidableFits (m + 2 - 2 * (i % 6 / 2)) w)

/-- A disc of which nothing is known but that `m` arcs leave it: they are the darts `0`, …, `m - 1`,
and the crossings that are added get the numbers from `m` on. -/
def blackBox (m : ℕ) : Disc := ⟨m, .replicate m false, [], .range m⟩

namespace Disc

/-- The name of a dart of a drawing when the disc `A` stands in place of the black box. -/
def fill (A : Disc) (d : ℕ) : ℕ :=
  if d < 4 * A.rim.length then A.rim.getD d 0 else 4 * A.size + (d - 4 * A.rim.length)

/-- The disc `X` arises from the drawing `P` when the disc `A` takes the place of the black box. -/
structure IsFilled (A P X : Disc) : Prop where
  /-- The crossings of the drawing that do not belong to the black box are added to the disc. -/
  size_add : X.size + A.rim.length = A.size + P.size
  /-- The black box is a part of the drawing. -/
  le_size : A.rim.length ≤ P.size
  /-- Each crossing of the drawing has a label. -/
  length_over : P.over.length = P.size
  /-- The labels of the added crossings are those of the drawing. -/
  over : X.over = A.over ++ P.over.drop A.rim.length
  /-- The added arcs are those of the drawing. -/
  edges : X.edges = A.edges ++ P.edges.map (Prod.map A.fill A.fill)
  /-- The rim is that of the drawing. -/
  rim : X.rim = P.rim.map A.fill

variable {A P Q X Y : Disc}

/-- At first the drawing is the black box alone. -/
theorem isFilled_blackBox (A : Disc) : A.IsFilled (blackBox A.rim.length) A := by
  refine ⟨rfl, le_rfl, by simp [blackBox], by simp [blackBox], by simp [blackBox], ?_⟩
  refine List.ext_getElem (by simp [blackBox]) fun i h1 h2 => ?_
  simp [blackBox, fill, h1, show i < 4 * A.rim.length by lia]

/-- The names of the darts of a crossing that is added. -/
theorem IsFilled.fill_add (h : A.IsFilled P X) (j : ℕ) :
    A.fill (4 * P.size + j) = 4 * X.size + j := by
  have h1 := h.size_add
  have h2 := h.le_size
  rw [fill, if_neg (by lia)]
  lia

/-- The rims of the drawing and of the disc may be read from another place. -/
theorem IsFilled.rotate (h : A.IsFilled P X) (p : ℕ) : A.IsFilled (P.rotate p) (X.rotate p) where
  __ := h
  rim := by rw [Disc.rotate, Disc.rotate, h.rim, List.map_rotate]

/-- A letter adds the same crossing to the drawing and to the disc. -/
theorem IsFilled.act (h : A.IsFilled P X) (i : ℕ) : A.IsFilled (P.act i) (X.act i) := by
  have hr : ∀ s n, (List.range' (4 * P.size + s) n).map A.fill = List.range' (4 * X.size + s) n :=
    fun s n => List.ext_getElem (by simp) fun j _ _ => by simp [add_assoc, h.fill_add]
  have hr0 := hr 0
  rw [add_zero, add_zero] at hr0
  have e := (h.rotate (i / 6)).rim
  constructor
  · change X.size + 1 + _ = _ + (P.size + 1)
    have := h.size_add
    lia
  · exact h.le_size.trans (Nat.le_succ _)
  · simp [Disc.act, attach, Disc.rotate, h.length_over]
  · change X.over ++ _ = _ ++ (P.over ++ _).drop _
    rw [List.drop_append_of_le_length (by rw [h.length_over]; exact h.le_size), h.over,
      List.append_assoc]
  · change X.edges ++ ((X.rotate _).rim.take _).zip _ = _ ++ (P.edges ++ _).map _
    rw [List.map_append, ← List.append_assoc, ← h.edges, ← List.zip_map, List.map_take, ← e,
      List.map_reverse]
    exact congrArg (fun l => X.edges ++ (List.take _ _).zip (List.reverse l)) (hr0 _).symm
  · change _ ++ (X.rotate _).rim.drop _ = (_ ++ (P.rotate _).rim.drop _).map _
    rw [List.map_append, List.map_drop, ← e]
    exact congrArg (· ++ _) (hr _ _).symm

/-- A word adds the same crossings to the drawing and to the disc. -/
theorem IsFilled.foldl : ∀ (w : List ℕ) {P X : Disc}, A.IsFilled P X →
    A.IsFilled (w.foldl Disc.act P) (w.foldl Disc.act X)
  | [], _, _, h => h
  | i :: w, _, _, h => IsFilled.foldl w (h.act i)

/-- The name of a dart in another drawing round the same black box with `m` arcs.  The number
`4 * j + k` at the place `i` of the list `π` tells that the crossing `i` of the first drawing is the
crossing `j` of the second one, and that its first dart is the dart `k` there. -/
def newDart (m : ℕ) (π : List ℕ) (d : ℕ) : ℕ :=
  if d < 4 * m then d else
    let p := π.getD (d / 4 - m) (4 * (d / 4 - m))
    4 * (m + p / 4) + (p % 4 + d % 4) % 4

/-- The drawings differ by the order in which the crossings are added, and by the choice of their
first darts. -/
structure IsReordered (m : ℕ) (π : List ℕ) (Q P : Disc) : Prop where
  /-- The first drawing has as many crossings as the list. -/
  size_left : Q.size = m + π.length
  /-- So does the second one. -/
  size_right : P.size = m + π.length
  /-- Each crossing of the second drawing is one of the first one. -/
  exists_div : ∀ j < π.length, ∃ i < π.length, π.getD i 0 / 4 = j
  /-- The upper strands are the same. -/
  over : ∀ i < π.length, P.over[m + π.getD i 0 / 4]? =
    Q.over[m + i]?.map (· ^^ decide (π.getD i 0 % 2 = 1))
  /-- The arcs of the first drawing are arcs of the second one. -/
  edge : ∀ e ∈ Q.edges, (newDart m π e.1, newDart m π e.2) ∈ P.edges ∨
    (newDart m π e.2, newDart m π e.1) ∈ P.edges
  /-- The arcs of the second drawing are arcs of the first one. -/
  exists_edge : ∀ e ∈ P.edges, ∃ e' ∈ Q.edges, (newDart m π e'.1, newDart m π e'.2) = e ∨
    (newDart m π e'.2, newDart m π e'.1) = e
  /-- The rims are the same. -/
  rim : Q.rim.map (newDart m π) = P.rim

/-- The numbers of the crossings in the other drawing, if `n` crossings stay where they are. -/
theorem exists_perm {π : List ℕ} (h : ∀ j < π.length, ∃ i < π.length, π.getD i 0 / 4 = j) (n : ℕ) :
    ∃ f : Equiv.Perm ℕ, (∀ c < n, f c = c) ∧
      (∀ i < π.length, f (n + i) = n + π.getD i 0 / 4 ∧ π.getD i 0 / 4 < π.length) ∧
        ∀ c, n + π.length ≤ c → f c = c := by
  obtain ⟨l, hl⟩ : ∃ l, π.length = l := ⟨_, rfl⟩
  rw [hl] at h ⊢
  let q : ℕ → ℕ := fun i => π.getD i 0 / 4
  have him : Finset.range l = (Finset.range l).image q :=
    Finset.eq_of_subset_of_card_le (fun j hj => by
      obtain ⟨i, hi, e⟩ := h j (Finset.mem_range.1 hj)
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, e⟩) Finset.card_image_le
  have hinj : Set.InjOn q (Finset.range l) := Finset.card_image_iff.1 (by rw [← him])
  have hlt : ∀ i < l, q i < l := fun i hi => Finset.mem_range.1 (by
    rw [him]
    exact Finset.mem_image_of_mem q (Finset.mem_range.2 hi))
  let g : ℕ → ℕ := fun c => if c < n then c else if c < n + l then n + q (c - n) else c
  have g1 : ∀ c < n, g c = c := fun c hc => if_pos hc
  have g2 : ∀ i < l, g (n + i) = n + q i := fun i hi => by
    simp only [g, if_neg (show ¬ n + i < n by lia), if_pos (show n + i < n + l by omega),
      Nat.add_sub_cancel_left]
  have g3 : ∀ c, n + l ≤ c → g c = c := fun c hc => by
    simp only [g, if_neg (show ¬ c < n by lia), if_neg (show ¬ c < n + l by lia)]
  have hcases : ∀ c, c < n ∨ (∃ i < l, c = n + i) ∨ n + l ≤ c := fun c => by
    rcases lt_or_ge c n with h1 | h1
    · exact .inl h1
    · rcases lt_or_ge c (n + l) with h2 | h2
      · exact .inr (.inl ⟨c - n, by lia, by lia⟩)
      · exact .inr (.inr h2)
  refine ⟨Equiv.ofBijective g ⟨fun a b hab => ?_, fun c => ?_⟩, g1,
    fun i hi => ⟨g2 i hi, hlt i hi⟩, g3⟩
  · rcases hcases a with ha | ⟨i, hi, rfl⟩ | ha <;> rcases hcases b with hb | ⟨j, hj, rfl⟩ | hb
    · rwa [g1 a ha, g1 b hb] at hab
    · rw [g1 a ha, g2 j hj] at hab
      lia
    · rw [g1 a ha, g3 b hb] at hab
      omega
    · rw [g2 i hi, g1 b hb] at hab
      lia
    · rw [g2 i hi, g2 j hj] at hab
      rw [hinj (Finset.mem_coe.2 (Finset.mem_range.2 hi)) (Finset.mem_coe.2 (Finset.mem_range.2 hj))
        (by lia)]
    · rw [g2 i hi, g3 b hb] at hab
      have := hlt i hi
      lia
    · rw [g3 a ha, g1 b hb] at hab
      omega
    · rw [g3 a ha, g2 j hj] at hab
      have := hlt j hj
      lia
    · rwa [g3 a ha, g3 b hb] at hab
  · rcases hcases c with hc | ⟨j, hj, rfl⟩ | hc
    · exact ⟨c, g1 c hc⟩
    · obtain ⟨i, hi, e⟩ := h j hj
      exact ⟨n + i, (g2 i hi).trans (congrArg (n + ·) e)⟩
    · exact ⟨c, g3 c hc⟩

/-- **Discs with the same drawing can take each other's place.** -/
theorem IsReordered.equiv {π : List ℕ} (h : IsReordered A.rim.length π Q P) (hA : A.IsWellFormed)
    (hX : A.IsFilled P X) (hY : A.IsFilled Q Y) (hXw : X.IsWellFormed) (hYw : Y.IsWellFormed) :
    Y ≈ X := by
  obtain ⟨f, f1, f2, f3⟩ := exists_perm h.exists_div A.size
  let k : ℕ → ℕ := fun c => if c < A.size then 0 else π.getD (c - A.size) 0
  have hXs : X.size = A.size + π.length := by
    have := hX.size_add
    rw [h.size_right] at this
    lia
  have hYs : Y.size = A.size + π.length := by
    have := hY.size_add
    rw [h.size_left] at this
    lia
  have r1 : ∀ d < 4 * A.size, rename f k d = d := fun d hd => by
    rw [rename, f1 _ (by lia), show k (d / 4) = 0 from if_pos (by omega)]
    lia
  have r2 : ∀ i < π.length, ∀ j < 4, rename f k (4 * (A.size + i) + j) =
      4 * (A.size + π.getD i 0 / 4) + (π.getD i 0 % 4 + j) % 4 := fun i hi j hj => by
    rw [rename_add hj, (f2 i hi).1, show k (A.size + i) = π.getD i 0 by simp [k]]
    lia
  have r3 : ∀ d, 4 * (A.size + π.length) ≤ d → rename f k d = d := fun d hd => by
    have h1 : k (d / 4) = 0 := by
      simp only [k]
      rw [if_neg (by lia), List.getD_eq_default _ _ (by omega)]
    rw [rename, f3 _ (by lia), h1]
    lia
  have hfill : ∀ d, rename f k (A.fill d) = A.fill (newDart A.rim.length π d) := by
    intro d
    by_cases hd : d < 4 * A.rim.length
    · rw [newDart, if_pos hd, fill, if_pos hd]
      refine r1 _ ?_
      have h0 := hA.rim_lt _ (List.getElem_mem (show 0 < A.rim.length by lia))
      by_cases h1 : d < A.rim.length
      · rw [List.getD_eq_getElem _ _ h1]
        exact hA.rim_lt _ (List.getElem_mem h1)
      · rw [List.getD_eq_default _ _ (not_lt.1 h1)]
        lia
    · obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < 4 ∧ d = 4 * (A.rim.length + i) + j :=
        ⟨d / 4 - A.rim.length, d % 4, Nat.mod_lt _ four_pos, by omega⟩
      rw [newDart, if_neg hd, show (4 * (A.rim.length + i) + j) / 4 - A.rim.length = i by lia,
        show (4 * (A.rim.length + i) + j) % 4 = j by lia]
      dsimp only
      have e : A.fill (4 * (A.rim.length + i) + j) = 4 * (A.size + i) + j := by
        rw [fill, if_neg hd]
        lia
      rw [e]
      by_cases hi : i < π.length
      · rw [r2 i hi j hj, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi, fill,
          if_neg (by lia)]
        lia
      · rw [r3 _ (by lia), List.getD_eq_default _ _ (not_lt.1 hi), fill, if_neg (by lia)]
        lia
  have hinj : Function.Injective (rename f k) := Function.LeftInverse.injective rename_symm_rename
  have hcases : ∀ c, c < A.size ∨ (∃ i < π.length, c = A.size + i) ∨ A.size + π.length ≤ c :=
    fun c => by
      rcases lt_or_ge c A.size with h1 | h1
      · exact .inl h1
      · rcases lt_or_ge c (A.size + π.length) with h2 | h2
        · exact .inr (.inl ⟨c - A.size, by lia, by lia⟩)
        · exact .inr (.inr h2)
  have hold : ∀ x y, (rename f k x, rename f k y) ∈ A.edges ↔ (x, y) ∈ A.edges := fun x y => by
    have h1 : A.edges.map (Prod.map (rename f k) (rename f k)) = A.edges :=
      (List.map_congr_left fun e he => Prod.ext (r1 _ (hA.edge_lt e he).1)
        (r1 _ (hA.edge_lt e he).2)).trans (List.map_id' _)
    conv_lhs => rw [← h1]
    exact List.mem_map_of_injective (hinj.prodMap hinj) (a := (x, y))
  refine IsRenamed.equiv (f := f) (k := k) ⟨hYs.trans hXs.symm, fun c => ?_, fun c => ?_,
    fun x y => ?_, ?_⟩ hXw hYw
  · rw [hXs]
    rcases hcases c with hc | ⟨i, hi, rfl⟩ | hc
    · rw [f1 c hc]
    · have := f2 i hi
      exact iff_of_true (by lia) (by lia)
    · rw [f3 c hc]
  · have ho := hA.length_over
    rw [hX.over, hY.over]
    rcases hcases c with hc | ⟨i, hi, rfl⟩ | hc
    · rw [f1 c hc, show k c = 0 from if_pos hc, List.getElem?_append_left (by omega),
        List.getElem?_append_left (by omega)]
      simp
    · rw [(f2 i hi).1, show k (A.size + i) = π.getD i 0 by simp [k], ← ho,
        List.getElem?_append_right (Nat.le_add_right _ _),
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        Nat.add_sub_cancel_left, List.getElem?_drop, List.getElem?_drop, h.over i hi]
    · rw [f3 c hc, List.getElem?_eq_none, List.getElem?_eq_none, Option.map_none]
      · rw [List.length_append, List.length_drop, hY.length_over, h.size_left]
        lia
      · rw [List.length_append, List.length_drop, hX.length_over, h.size_right]
        omega
  · rw [hX.edges, hY.edges]
    simp only [List.mem_append, hold, List.mem_map, Prod.map, Prod.mk.injEq, Prod.exists]
    have back : ∀ a b x y, (a, b) ∈ P.edges → A.fill a = rename f k x → A.fill b = rename f k y →
        (∃ a b, (a, b) ∈ Q.edges ∧ A.fill a = x ∧ A.fill b = y) ∨
          ∃ a b, (a, b) ∈ Q.edges ∧ A.fill a = y ∧ A.fill b = x := by
      intro a b x y hab e1 e2
      obtain ⟨⟨a', b'⟩, h1, h2 | h2⟩ := h.exists_edge _ hab <;>
        simp only [Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2 <;> rw [← hfill] at e1 e2
      · exact .inl ⟨a', b', h1, hinj e1, hinj e2⟩
      · exact .inr ⟨a', b', h1, hinj e2, hinj e1⟩
    have forth : ∀ a b, (a, b) ∈ Q.edges →
        (∃ a' b', (a', b') ∈ P.edges ∧ A.fill a' = rename f k (A.fill a) ∧
          A.fill b' = rename f k (A.fill b)) ∨
        ∃ a' b', (a', b') ∈ P.edges ∧ A.fill a' = rename f k (A.fill b) ∧
          A.fill b' = rename f k (A.fill a) := by
      intro a b hab
      rcases h.edge _ hab with h1 | h1
      · exact .inl ⟨_, _, h1, (hfill a).symm, (hfill b).symm⟩
      · exact .inr ⟨_, _, h1, (hfill b).symm, (hfill a).symm⟩
    constructor
    · rintro ((h1 | ⟨a, b, h1, e1, e2⟩) | (h1 | ⟨a, b, h1, e1, e2⟩))
      · exact .inl (.inl h1)
      · exact (back a b x y h1 e1 e2).imp .inr .inr
      · exact .inr (.inl h1)
      · exact (back a b y x h1 e1 e2).symm.imp .inr .inr
    · rintro ((h1 | ⟨a, b, h1, rfl, rfl⟩) | (h1 | ⟨a, b, h1, rfl, rfl⟩))
      · exact .inl (.inl h1)
      · exact (forth a b h1).imp .inr .inr
      · exact .inr (.inl h1)
      · exact (forth a b h1).symm.imp .inr .inr
  · rw [hY.rim, hX.rim, ← h.rim, List.map_map, List.map_map]
    exact List.map_congr_left fun d _ => hfill d

end Disc

/-- The list that compares two drawings round a black box with `m` arcs, found from the first arc of
each crossing.  The word is read on the disc `Q`, and `E` are the arcs of the other drawing. -/
def compareDrawings (m : ℕ) (E : List (ℕ × ℕ)) : Disc → List ℕ → List ℕ → List ℕ
  | _, π, [] => π
  | Q, π, i :: v =>
    let x := newDart m π ((Q.rotate (i / 6)).rim.headD 0)
    let y := ((E.find? fun e => e.1 == x || e.2 == x).map fun e => e.1 + e.2 - x).getD 0
    compareDrawings m E (Q.act i) (π ++ [4 * (y / 4 - m) + (y + 4 - i % 6 / 2) % 4]) v

instance (m : ℕ) (π : List ℕ) (Q P : Disc) : Decidable (IsReordered m π Q P) :=
  decidable_of_iff (Q.size = m + π.length ∧ P.size = m + π.length ∧
    (∀ j < π.length, ∃ i < π.length, π.getD i 0 / 4 = j) ∧
    (∀ i < π.length, P.over[m + π.getD i 0 / 4]? =
      Q.over[m + i]?.map (· ^^ decide (π.getD i 0 % 2 = 1))) ∧
    (∀ e ∈ Q.edges, (newDart m π e.1, newDart m π e.2) ∈ P.edges ∨
      (newDart m π e.2, newDart m π e.1) ∈ P.edges) ∧
    (∀ e ∈ P.edges, ∃ e' ∈ Q.edges, (newDart m π e'.1, newDart m π e'.2) = e ∨
      (newDart m π e'.2, newDart m π e'.1) = e) ∧ Q.rim.map (newDart m π) = P.rim)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- The words `u` and `v` draw the same crossings round every disc with `m` arcs on its rim, and the
disc that arises is the picture `s` of itself if `v` is read. -/
def AreSameDrawing (m : ℕ) (u v : List ℕ) (s : ℕ) : Prop :=
  Fits m u ∧ Fits m v ∧ s < 32 ∧ s % 4 = 0 ∧
    IsReordered m (compareDrawings m (u.foldl act (blackBox m)).edges (blackBox m) [] v)
      ((v.foldl act (blackBox m)).rotate (s / 4)) (u.foldl act (blackBox m))

instance (m : ℕ) (u v : List ℕ) (s : ℕ) : Decidable (AreSameDrawing m u v s) := by
  unfold AreSameDrawing
  infer_instance

/-- **Words with the same drawing make the same disc** of every disc. -/
theorem isRelation_of_areSameDrawing {m : ℕ} {u : List ℕ} {g : ℕ} {v : List ℕ} {s : ℕ}
    (h : AreSameDrawing m (u ++ [g]) v s) : IsRelation m u g v s := by
  rintro A _ hA rfl
  obtain ⟨hu, hv, hs, hs', h⟩ := h
  refine ⟨hu, hv, fun _ => ?_, fun h => absurd hs h.not_gt⟩
  have hw := hA.isWellFormed
  have h1 := (A.isFilled_blackBox.foldl v).rotate (s / 4)
  have h2 := h.equiv hw (A.isFilled_blackBox.foldl (u ++ [g])) h1 (hw.foldl _)
    ((hw.foldl v).rotate _)
  rw [show s = 4 * (s / 4) by lia, turn_four_mul]
  rw [List.foldl_append] at h2
  exact Setoid.symm h2

end RefinedNotions.JonesUnknot
