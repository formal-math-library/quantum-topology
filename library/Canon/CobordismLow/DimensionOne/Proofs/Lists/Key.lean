import Canon.CobordismLow.DimensionOne.Proofs.Lists.Words
import Mathlib.Data.Prod.Lex

/-!
# The stage of a component

The core of a component forgets the slabs without a turn.  A core that starts upwards whose first
turn is alone in its slab is a parent; removing the level above that slab gives its child, which
starts upwards with a shared first turn, or, when that slab is the top one, leaves a straight
piece and a child that starts downwards.  A component gets the stage of its parent: weight,
number of slabs with turns, and place of the first turn.  Pieces never have a higher stage, and
have the same one only when they keep the core or are the child.

## Main definitions

* `Lists.rank t x`: the place of a slab among those of `t`.
* `Lists.stage`: the stage of a component.
* `Lists.coreWord`, `Lists.childWord`, `Lists.IsParentWord`: cores, children, parents.

## Main results

* `Lists.stage_pieces`, `Lists.stage_pieces_le`: the stages of pieces.
-/

namespace CobordismLow.DimensionOne.Lists

variable {α : Type*} {k k' : ℕ}

/-- The stages: weight, number of slabs, first slab, ordered lexicographically. -/
abbrev Stage : Type := ℕ ×ₗ (ℕ ×ₗ ℕ)

/-- A stage from its three entries. -/
def mkStage (a b c : ℕ) : Stage := toLex (a, toLex (b, c))

/-- Stages are compared by weight, then by slabs, then by the first slab. -/
theorem mkStage_lt_iff {a b c a' b' c' : ℕ} :
    mkStage a b c < mkStage a' b' c' ↔ a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ c < c') := by
  simp [mkStage, Prod.Lex.toLex_lt_toLex]

/-- Stages with the same three entries only are equal. -/
theorem mkStage_inj {a b c a' b' c' : ℕ} :
    mkStage a b c = mkStage a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  simp [mkStage]

/-- The place of `x` among the slabs of `t`. -/
def rank (t : List ℕ) (x : ℕ) : ℕ := (t.toFinset.filter (· ≤ x)).card

/-- The stage of a word. -/
def wordStage (up : Bool) : List ℕ → Stage
  | [] => mkStage 0 0 0
  | x :: r =>
    let n := r.length + 1
    let c := (x :: r).toFinset.card
    if up then if x ∈ r then mkStage n (c + 1) (rank (x :: r) x) else mkStage n c (rank (x :: r) x)
    else mkStage (n + 1) (c + 1) (c + 1)

/-- The stage of a component. -/
def stage (l : List (Crossing k α)) : Stage := wordStage (startsUp l) (turns l)

/-- A word without the slabs that have no turn. -/
def coreWord (up : Bool) (t : List ℕ) : Bool × List ℕ := (up, t.map (rank t))

/-- The core of a component. -/
def core (l : List (Crossing k α)) : Bool × List ℕ := coreWord (startsUp l) (turns l)

/-- A word starting upwards, with at least two turns, whose first slab is used once. -/
def IsParentWord : Bool × List ℕ → Prop
  | (up, x :: r) => up = true ∧ x ∉ r ∧ r ≠ []
  | (_, []) => False

/-- The child of a parent word. -/
def childWord : Bool × List ℕ → Bool × List ℕ
  | (up, x :: r) =>
    if x < (x :: r).toFinset.card then (up, (x :: r).map fun y => if x < y then y - 1 else y)
    else (false, r)
  | p => p

/-- A map of slabs closes the first slab with a higher one, or with the top. -/
def Collapses (g : ℕ → ℕ) (top : ℕ) : List ℕ → Prop
  | x :: r => g x = top ∨ ∃ y ∈ r, x < y ∧ g x = g y
  | [] => False

variable {g : ℕ → ℕ} {t : List ℕ} {x : ℕ}

/-- The slabs of a mapped word. -/
theorem toFinset_map (g : ℕ → ℕ) (t : List ℕ) : (t.map g).toFinset = t.toFinset.image g := by
  ext z
  simp

/-- An injective monotone change keeps the place among the slabs. -/
theorem card_filter_image {T : Finset ℕ} (hg : Monotone g) (hinj : Set.InjOn g T) (hx : x ∈ T) :
    ((T.image g).filter (· ≤ g x)).card = (T.filter (· ≤ x)).card := by
  have h : (T.image g).filter (· ≤ g x) = (T.filter (· ≤ x)).image g := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      refine ⟨w, ⟨hw, ?_⟩, rfl⟩
      by_contra hlt
      have : g x = g w := le_antisymm (hg (not_le.1 hlt).le) hz
      exact absurd (hinj hx hw this) (by omega)
    · rintro ⟨w, ⟨hw, hwx⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, hg hwx⟩
  rw [h, Finset.card_image_of_injOn (hinj.mono fun z hz => (Finset.mem_filter.1 hz).1)]

/-- An injective monotone change keeps the core. -/
theorem coreWord_map (hg : Monotone g) (hinj : Set.InjOn g t.toFinset) (up : Bool) :
    coreWord up (t.map g) = coreWord up t := by
  refine Prod.ext rfl ?_
  simp only [coreWord, List.map_map]
  refine List.map_congr_left fun y hy => ?_
  simp only [Function.comp_apply, rank, toFinset_map]
  exact card_filter_image hg hinj (List.mem_toFinset.2 hy)

/-- Places are monotone. -/
theorem rank_mono (t : List ℕ) : Monotone (rank t) := fun a b h =>
  Finset.card_le_card fun z hz => by
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans h⟩

/-- Places are strictly monotone at the slabs of the list. -/
theorem rank_lt_rank {y : ℕ} (hy : y ∈ t) (h : x < y) : rank t x < rank t y := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (fun z hz => ?_) |>.2 ⟨y, ?_, ?_⟩)
  · simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans h.le⟩
  · simp [hy]
  · simp [not_le.2 h]

/-- Places are injective on the slabs. -/
theorem injOn_rank (t : List ℕ) : Set.InjOn (rank t) t.toFinset := by
  intro a ha b hb e
  simp only [Finset.mem_coe, List.mem_toFinset] at ha hb
  rcases lt_trichotomy a b with h | h | h
  · exact absurd e (rank_lt_rank hb h).ne
  · exact h
  · exact absurd e.symm (rank_lt_rank ha h).ne

/-- A slab of the list has a place between one and the number of slabs. -/
theorem rank_mem (h : x ∈ t) : 1 ≤ rank t x ∧ rank t x ≤ t.toFinset.card :=
  ⟨Finset.card_pos.2 ⟨x, by simp [h]⟩, Finset.card_filter_le _ _⟩

/-- The number of slabs of a core. -/
theorem card_toFinset_map_rank (t : List ℕ) :
    (t.map (rank t)).toFinset.card = t.toFinset.card := by
  rw [toFinset_map, Finset.card_image_of_injOn (injOn_rank t)]

/-- The stage depends on the core only. -/
theorem wordStage_map (hg : Monotone g) (hinj : Set.InjOn g t.toFinset) (up : Bool) :
    wordStage up (t.map g) = wordStage up t := by
  cases t with
  | nil => rfl
  | cons x r =>
    have hcard : ((x :: r).map g).toFinset.card = (x :: r).toFinset.card := by
      rw [toFinset_map, Finset.card_image_of_injOn hinj]
    have hrank : rank ((x :: r).map g) (g x) = rank (x :: r) x := by
      simp only [rank, toFinset_map]
      exact card_filter_image hg hinj (by simp)
    have hmem : g x ∈ r.map g ↔ x ∈ r := by
      constructor
      · intro h
        obtain ⟨y, hy, e⟩ := List.mem_map.1 h
        rwa [hinj (by simp) (by simp [hy]) e.symm]
      · exact List.mem_map_of_mem
    simp only [List.map_cons] at hcard hrank
    simp only [wordStage, List.map_cons, List.length_map, hcard, hrank, hmem]

/-- When only the first slab collides, the change is injective on the others and counts their
places among them. -/
theorem rank_map_of_one_collision {r : List ℕ} {y : ℕ} (hg : Monotone g) (hy : y ∈ r)
    (hyx : y ≠ x) (hxy : g y = g x)
    (hone : ((x :: r).toFinset.image g).card + 1 = (x :: r).toFinset.card) :
    Set.InjOn g ((x :: r).toFinset.erase x) ∧ ∀ w ∈ (x :: r).toFinset, w ≠ x →
      rank (g x :: r.map g) (g w) = (((x :: r).toFinset.erase x).filter (· ≤ w)).card := by
  set T := (x :: r).toFinset with hT
  have hyT : y ∈ T := by simp [hT, hy]
  have himg : (g x :: r.map g).toFinset = T.image g := toFinset_map g (x :: r)
  have himg' : (T.erase x).image g = T.image g := by
    refine le_antisymm (Finset.image_subset_image (Finset.erase_subset _ _)) fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    by_cases hwx : w = x
    · exact Finset.mem_image.2 ⟨y, by simp [hyx, hyT], hwx ▸ hxy⟩
    · exact Finset.mem_image.2 ⟨w, by simp [hwx, hw], rfl⟩
  have hinj' : Set.InjOn g (T.erase x) := by
    refine Finset.card_image_iff.1 ?_
    rw [himg', Finset.card_erase_of_mem (by simp [hT])]
    omega
  have hrank : ∀ w ∈ T, w ≠ x →
      rank (g x :: r.map g) (g w) = ((T.erase x).filter (· ≤ w)).card := by
    intro w hw hwx
    simp only [rank, himg, ← himg']
    exact card_filter_image hg hinj' (by simp [hw, hwx])
  exact ⟨hinj', hrank⟩

/-- When the first slab of a word meets the next higher one, its place is kept and the core of
the changed word is the child. -/
theorem coreWord_map_eq_childWord {r : List ℕ} {y : ℕ} (hg : Monotone g) (hshared : x ∉ r)
    (hy : y ∈ r) (hxy : g y = g x) (hgt : x < y)
    (hone : ((x :: r).toFinset.image g).card + 1 = (x :: r).toFinset.card) :
    rank (g x :: r.map g) (g x) = rank (x :: r) x ∧
      coreWord true ((x :: r).map g) = childWord (coreWord true (x :: r)) := by
  obtain ⟨hinj', hrank⟩ := rank_map_of_one_collision hg hy hgt.ne' hxy hone
  set T := (x :: r).toFinset with hT
  have hyx : y ≠ x := hgt.ne'
  have hyT : y ∈ T := by simp [hT, hy]
  have hrx : rank (g x :: r.map g) (g x) = ((T.erase x).filter (· ≤ y)).card :=
    hxy ▸ hrank y hyT hyx
  have hbetween : ∀ w ∈ T, x < w → y ≤ w := by
    intro w hw hxw
    by_contra hwy
    have h₁ : g w = g y := le_antisymm (hg (not_le.1 hwy).le)
      (hxy ▸ hg hxw.le : g y ≤ g w)
    exact absurd (hinj' (by simp [hw, ne_of_gt hxw]) (by simp [hyx, hyT]) h₁) (by omega)
  have herase : ∀ w ∈ T, x ≤ w →
      ((T.erase x).filter (· ≤ w)).card + 1 = rank (x :: r) w := by
    intro w _ hxw
    rw [Finset.filter_erase, Finset.card_erase_add_one (by simp [hT, hxw])]
    rfl
  have hrankxy : rank (x :: r) y = rank (x :: r) x + 1 := by
    have : T.filter (· ≤ y) = insert y (T.filter (· ≤ x)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hw, hwy⟩
        rcases le_or_gt w x with h | h
        · exact Or.inr ⟨hw, h⟩
        · exact Or.inl (le_antisymm hwy (hbetween w hw h))
      · rintro (rfl | ⟨hw, hwx⟩)
        · exact ⟨hyT, le_rfl⟩
        · exact ⟨hw, by omega⟩
    simp only [rank, ← hT, this]
    rw [Finset.card_insert_of_notMem (by simp [not_le.2 hgt])]
  have hrx' : rank (g x :: r.map g) (g x) = rank (x :: r) x := by
    have := herase y hyT hgt.le
    omega
  refine ⟨hrx', ?_⟩
  have hcnt : rank (x :: r) x < (((x :: r).map (rank (x :: r))).toFinset).card := by
    rw [card_toFinset_map_rank]
    have := (rank_mem (t := x :: r) (x := y) (List.mem_cons_of_mem _ hy)).2
    omega
  simp only [coreWord, List.map_cons] at hcnt ⊢
  simp only [childWord, if_pos hcnt, List.map_cons, List.map_map, lt_irrefl, if_false, hrx']
  refine Prod.ext rfl ?_
  simp only [List.cons.injEq, true_and]
  refine List.map_congr_left fun w hw => ?_
  have hwT : w ∈ T := by simp [hT, hw]
  have hwx : w ≠ x := fun e => hshared (e ▸ hw)
  simp only [Function.comp_apply]
  rw [hrank w hwT hwx]
  rcases lt_or_gt_of_ne hwx with h | h
  · rw [if_neg (not_lt.2 (rank_mono _ h.le))]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_erase, ← hT]
    constructor
    · exact fun hz => ⟨hz.1.2, hz.2⟩
    · exact fun hz => ⟨⟨by omega, hz.1⟩, hz.2⟩
  · rw [if_pos (rank_lt_rank (List.mem_cons_of_mem _ hw) h)]
    have := herase w hwT h.le
    omega

/-- A word starting upwards whose first slab is used once and which has a second turn is a
parent. -/
theorem isParentWord_coreWord {r : List ℕ} {y : ℕ} (hshared : x ∉ r) (hy : y ∈ r) :
    IsParentWord (coreWord true (x :: r)) := by
  change IsParentWord (true, rank (x :: r) x :: r.map (rank (x :: r)))
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩
  · obtain ⟨w, hw, e⟩ := List.mem_map.1 h
    exact hshared (injOn_rank (x :: r) (by simp [hw]) (by simp) e ▸ hw)
  · simp only [List.map_eq_nil_iff] at h
    simp [h] at hy

/-- Mapping a word never raises its stage, and keeps it only without collisions, or when the
first slab of a parent meets the one above it. -/
theorem wordStage_map_cases (hg : Monotone g) (up : Bool) (t : List ℕ) :
    (wordStage up (t.map g) < wordStage up t) ∨
      (Set.InjOn g t.toFinset) ∨
      (wordStage up (t.map g) = wordStage up t ∧ IsParentWord (coreWord up t) ∧
        coreWord up (t.map g) = childWord (coreWord up t) ∧
        ∀ top, Collapses g top t) := by
  cases t with
  | nil => exact Or.inr (Or.inl (by simp))
  | cons x r =>
    set T := (x :: r).toFinset with hT
    by_cases hinj : Set.InjOn g T
    · exact Or.inr (Or.inl hinj)
    have hlt : (T.image g).card < T.card :=
      lt_of_le_of_ne Finset.card_image_le fun e => hinj (Finset.card_image_iff.1 e)
    have himg : (g x :: r.map g).toFinset = T.image g := toFinset_map g (x :: r)
    cases up with
    | false =>
      refine Or.inl ?_
      simp only [List.map_cons, wordStage, himg, ← hT, List.length_map, Bool.false_eq_true,
        if_false, mkStage_lt_iff, true_and]
      omega
    | true =>
      by_cases hshared : x ∈ r
      · refine Or.inl ?_
        simp only [List.map_cons, wordStage, himg, ← hT, List.length_map, if_true,
          if_pos (List.mem_map_of_mem hshared), if_pos hshared, mkStage_lt_iff, true_and]
        omega
      by_cases hmem : g x ∈ r.map g
      swap
      · refine Or.inl ?_
        simp only [List.map_cons, wordStage, himg, ← hT, List.length_map, if_true,
          if_neg hmem, if_neg hshared, mkStage_lt_iff, true_and]
        omega
      have hval : wordStage true ((x :: r).map g) =
          mkStage (r.length + 1) ((T.image g).card + 1) (rank (g x :: r.map g) (g x)) := by
        simp only [List.map_cons, wordStage, himg, List.length_map, if_true, if_pos hmem]
      have hval' : wordStage true (x :: r) = mkStage (r.length + 1) T.card (rank (x :: r) x) := by
        simp only [wordStage, ← hT, if_true, if_neg hshared]
      by_cases hone : (T.image g).card + 1 = T.card
      swap
      · refine Or.inl ?_
        rw [hval, hval', mkStage_lt_iff]
        omega
      obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hmem
      have hyx : y ≠ x := fun e => hshared (e ▸ hy)
      have hyT : y ∈ T := by simp [hT, hy]
      obtain ⟨hinj', hrank⟩ := rank_map_of_one_collision hg hy hyx hxy hone
      have hrx : rank (g x :: r.map g) (g x) = ((T.erase x).filter (· ≤ y)).card := by
        rw [← hxy]
        have := hrank y hyT hyx
        rwa [← hxy] at this
      rcases lt_or_gt_of_ne hyx with hlt' | hgt
      · -- the first slab meets a lower one
        refine Or.inl ?_
        rw [hval, hval', mkStage_lt_iff]
        refine Or.inr ⟨rfl, Or.inr ⟨hone, ?_⟩⟩
        rw [hrx]
        refine lt_of_lt_of_le ?_ (le_refl (rank (x :: r) x))
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun z hz => ?_) |>.2
          ⟨x, by simp, by simp⟩)
        simp only [Finset.mem_filter, Finset.mem_erase] at hz ⊢
        exact ⟨hz.1.2, hz.2.trans hlt'.le⟩
      -- it meets the next higher one
      obtain ⟨hrx', hchild⟩ := coreWord_map_eq_childWord hg hshared hy hxy hgt hone
      refine Or.inr (Or.inr ⟨?_, isParentWord_coreWord hshared hy, hchild,
        fun top => Or.inr ⟨y, hy, hgt, hxy.symm⟩⟩)
      rw [hval, hval', hone, hrx']

/-- A piece with fewer turns, and fewer by two if it starts downwards and the component upwards,
has a lower stage. -/
theorem stage_lt_of_turns_lt {l : List (Crossing k α)} {c : List (Crossing k' α)}
    (hn : (turns c).length < (turns l).length)
    (hn' : startsUp l = true → startsUp c = false → (turns c).length + 1 < (turns l).length) :
    stage c < stage l := by
  cases ht : turns l with
  | nil => simp [ht] at hn
  | cons x r =>
    rw [ht, List.length_cons] at hn hn'
    cases htc : turns c with
    | nil =>
      simp only [stage, ht, htc, wordStage]
      cases startsUp l <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
        (try split_ifs) <;> rw [mkStage_lt_iff] <;> omega
    | cons y s =>
      rw [htc, List.length_cons] at hn hn'
      simp only [stage, ht, htc, wordStage]
      cases hul : startsUp l <;> cases huc : startsUp c <;>
        simp only [Bool.false_eq_true, if_false, if_true] <;>
        (try split_ifs) <;> rw [mkStage_lt_iff] <;>
        first | omega | (have := hn' hul huc; omega)

/-- The stage of a piece is at most that of the component, and equal to it only for a piece with
the same core, or for the child of a parent whose first slab collapses upwards. -/
theorem stage_pieces (θ : Fin (k' + 1) →o Fin (k + 1)) {l : List (Crossing k α)}
    (hl : IsList l) {c : List (Crossing k' α)} (hc : c ∈ pieces θ l) :
    stage c < stage l ∨
      (stage c = stage l ∧ (core c = core l ∨
        (IsParentWord (core l) ∧ core c = childWord (core l) ∧
          Collapses (slabMap θ) (k' + 1) (turns l)))) := by
  have hmono := slabMap_mono θ
  rcases pieces_cases hl θ with ⟨-, c₀, hp, hs, ht⟩ |
      ⟨hup, x, r, htl, hx, hz, c₁, c₂, hp, hs₁, ht₁, hs₂, ht₂⟩ | hsmall
  · rw [hp, List.mem_singleton] at hc
    subst hc
    simp only [stage, core, hs, ht]
    rcases wordStage_map_cases hmono (startsUp l) (turns l) with h | h | ⟨he, hpar, hch, hcol⟩
    · exact Or.inl h
    · exact Or.inr ⟨wordStage_map hmono h _, Or.inl (coreWord_map hmono h _)⟩
    · exact Or.inr ⟨he, Or.inr ⟨hpar, hch, hcol _⟩⟩
  · have hbelow : ∀ y ∈ r, slabMap θ y ≤ k' := fun y hy =>
      (hz.mem_bounds (List.mem_map_of_mem hy)).2
    have hlt : ∀ y ∈ r, y < x := fun y hy => by
      by_contra h
      have := hmono (not_lt.1 h)
      have := hbelow y hy
      omega
    have hxr : x ∉ r := fun h => lt_irrefl x (hlt x h)
    have hrankx : rank (x :: r) x = (x :: r).toFinset.card := by
      refine congrArg Finset.card (Finset.filter_true_of_mem fun z hz => ?_)
      simp only [List.mem_toFinset, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact le_rfl
      · exact (hlt z hz).le
    have hstage : stage l = mkStage (r.length + 1) (x :: r).toFinset.card
        (x :: r).toFinset.card := by
      simp only [stage, hup, htl, wordStage, if_true, if_neg hxr, hrankx]
    rw [hp] at hc
    rcases List.mem_cons.1 hc with rfl | hc
    · left
      simp only [stage] at hstage ⊢
      rw [hstage, ht₁, wordStage, mkStage_lt_iff]
      omega
    rw [List.mem_singleton] at hc
    subst hc
    cases hr : r with
    | nil =>
      left
      simp only [stage] at hstage ⊢
      rw [hstage, ht₂, hr, List.map_nil, wordStage, mkStage_lt_iff]
      simp
    | cons y r' =>
      have hcard : (x :: r).toFinset.card = r.toFinset.card + 1 := by
        rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using hxr)]
      have hstagec : stage c = mkStage (r.length + 1) ((r.toFinset.image (slabMap θ)).card + 1)
          ((r.toFinset.image (slabMap θ)).card + 1) := by
        simp only [stage, hs₂, ht₂, ← toFinset_map]
        subst hr
        simp only [List.map_cons, wordStage, List.length_map, List.length_cons,
          Bool.false_eq_true, if_false]
      by_cases hinj : Set.InjOn (slabMap θ) r.toFinset
      · refine Or.inr ⟨?_, Or.inr ⟨?_, ?_, ?_⟩⟩
        · rw [hstagec, hstage, Finset.card_image_of_injOn hinj, hcard]
        · simp only [core, coreWord, hup, htl, List.map_cons]
          refine ⟨rfl, fun h => ?_, by simp [hr]⟩
          obtain ⟨w, hw, e⟩ := List.mem_map.1 h
          exact hxr (injOn_rank (x :: r) (by simp [hw]) (by simp) e ▸ hw)
        · have hn : ¬rank (x :: r) x < ((x :: r).map (rank (x :: r))).toFinset.card := by
            rw [card_toFinset_map_rank, hrankx]
            exact lt_irrefl _
          simp only [List.map_cons] at hn
          simp only [core, coreWord, hs₂, ht₂, hup, htl, List.map_cons, childWord, if_neg hn]
          refine Prod.ext rfl ?_
          simp only [List.map_map]
          refine List.map_congr_left fun w hw => ?_
          simp only [Function.comp_apply, rank, toFinset_map]
          rw [card_filter_image hmono hinj (by simpa using hw)]
          congr 1
          ext z
          simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons]
          constructor
          · exact fun hz => ⟨Or.inr hz.1, hz.2⟩
          · rintro ⟨rfl | hz, hzw⟩
            · exact absurd (hlt w hw) (by omega)
            · exact ⟨hz, hzw⟩
        · rw [htl]
          exact Or.inl hx
      · left
        have hlt' : (r.toFinset.image (slabMap θ)).card < r.toFinset.card :=
          lt_of_le_of_ne Finset.card_image_le fun e => hinj (Finset.card_image_iff.1 e)
        rw [hstagec, hstage, hcard, mkStage_lt_iff]
        omega
  · exact Or.inl (stage_lt_of_turns_lt (hsmall c hc).1 (hsmall c hc).2)

/-- Pieces never have a higher stage: the components up to a stage are closed under maps of
levels. -/
theorem stage_pieces_le (θ : Fin (k' + 1) →o Fin (k + 1)) {l : List (Crossing k α)}
    (hl : IsList l) {c : List (Crossing k' α)} (hc : c ∈ pieces θ l) : stage c ≤ stage l :=
  (stage_pieces θ hl hc).elim le_of_lt fun h => h.1.le

end CobordismLow.DimensionOne.Lists
