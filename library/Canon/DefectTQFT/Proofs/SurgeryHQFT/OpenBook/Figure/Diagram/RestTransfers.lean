/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookWindows
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BendBlocks

/-!
# The transfers of the excursions at rest

At a flip at rest every strand of the stage and every slot is a spectator of the bend of the flip:
in each band it stands in a run left or right of the triangles of the flip in that band.  So the
rows and the word beside the bend are those of the blocks: of the four legs only the one that
changes its band passes anybody, a whole fan at a corner and the slot or one strand beside it
with one slit.  The middle flip without slits passes nobody.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.RestKind.odd`, `RestKind.home`, `RestKind.first`: the
  leg that changes its band, the band of the bend and the left leg of each side.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.restRun`: the runs of spectators.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.isBend_rest`: every spectator.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.isRuns_rest`: the runs are beside the ends.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.across_restEnd_lt`: the order of the legs of a side.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.restTransfer`: the rows, the word and who is in front.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.across_middle`: the middle flip.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.exists_restStage`: the stages of the windows at rest.
-/

open Finset
open DefectTQFT.SurgeryHQFT.BendTransfer (InBand IsBend IsRuns across bandLevel)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex position mid halfWide peak slitDir)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Flip Ordered Index number rowTable after slots
  classWeight oddOf row rowSides isUpperIndex gapLeft gapRight re_gapLeft re_gapRight)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

namespace Stages

/-- The triangles of the fan at an extremity but the corner, from left to right. -/
def fanList (n : ℕ) (b : Bool) : List (Index n) :=
  (List.finRange (n + 1)).flatMap fun g =>
    .inr (.inl (g, b)) :: if h : g.val < n then [.inl (⟨g, h⟩, b)] else []

theorem mem_fanList {n : ℕ} {b : Bool} {x : Index n} :
    x ∈ fanList n b ↔ isUpperIndex x = b ∧ x ≠ .inr (.inr b) := by
  rcases x with ⟨k, c⟩ | ⟨g, c⟩ | c
  · simp only [fanList, List.mem_flatMap, List.mem_cons, reduceCtorEq, false_or,
      isUpperIndex, ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨g, -, h⟩
      split_ifs at h with hg <;> simp_all
    · rintro rfl
      exact ⟨k.castSucc, List.mem_finRange _, by simp⟩
  · simp only [fanList, List.mem_flatMap, List.mem_cons, isUpperIndex, ne_eq, Sum.inr.injEq,
      reduceCtorEq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨g', -, h | h⟩
      · simp_all
      · split_ifs at h <;> simp_all
    · rintro rfl
      exact ⟨g, List.mem_finRange _, .inl rfl⟩
  · simp only [fanList, List.mem_flatMap, List.mem_cons, isUpperIndex, ne_eq, Sum.inr.injEq]
    constructor
    · rintro ⟨g', -, h | h⟩
      · simp at h
      · split_ifs at h <;> simp at h
    · rintro ⟨rfl, h⟩
      exact absurd rfl h

/-- A fan runs from left to right. -/
theorem pairwise_fanList (n : ℕ) (b : Bool) :
    (fanList n b).Pairwise fun x y => fanPlace x < fanPlace y := by
  refine List.pairwise_flatMap.2 ⟨fun g _ => ?_,
    (List.pairwise_lt_finRange _).imp fun {g g'} hg x hx y hy => ?_⟩
  · split_ifs
    · simp [fanPlace, column]
    · simp
  · have hcol : ∀ {g : Fin (n + 1)} {x : Index n},
        x ∈ (.inr (.inl (g, b)) :: if h : g.val < n then [.inl (⟨g, h⟩, b)] else [] :
          List (Index n)) →
        4 * g.val + 1 ≤ fanPlace x ∧ fanPlace x ≤ 4 * g.val + 4 := by
      intro g x hx
      split_ifs at hx <;> simp at hx
      · rcases hx with rfl | rfl <;> cases b <;> simp [fanPlace, column]
      · subst hx
        cases b <;> simp [fanPlace, column]
    have := hcol hx
    have := hcol hy
    simp only [Fin.lt_def] at hg
    omega

theorem isUpperIndex_of_mem_fanList {n : ℕ} {b : Bool} {x : Index n} (h : x ∈ fanList n b) :
    isUpperIndex x = b :=
  (mem_fanList.1 h).1

end Stages

namespace Cell

open Stages (fanList)

variable {n : ℕ}

namespace RestKind

/-- The flips before a flip at rest on its way out. -/
def prep : {n : ℕ} → RestKind n → List (Flip (Vertex n) (4 * (n + 1)))
  | _, .sideLeft | _, .lowLeft => [Stages.cornerLeft 1]
  | _, .sideRight | _, .highRight => [Stages.cornerRight 1]
  | _, _ => []

/-- The leg that changes its band, on the way out. -/
def odd : RestKind n → Bool × Bool
  | .cornerLeft _ | .lowRight | .lowLeft => (true, false)
  | .middle | .sideLeft | .sideRight => (false, false)
  | _ => (true, true)

/-- The band of a bend at rest. -/
def home : RestKind n → ℤ
  | .cornerLeft _ | .lowRight | .lowLeft | .sideRight => -1
  | .middle => 0
  | _ => 1

/-- The band of an end, on the way out. -/
def endLevel (s : RestKind n) (e : Bool × Bool) : ℤ :=
  match s with
  | .middle => bif e.1 then 0 else bif e.2 then 1 else -1
  | s => if e = s.odd then 0 else s.home

/-- The left one of the two legs of a side, on the way out. -/
def first : RestKind n → Bool → Bool
  | .cornerLeft _, a | .lowRight, a | .lowLeft, a => a
  | .middle, _ | .sideLeft, _ => false
  | .sideRight, a => !a
  | _, _ => true

end RestKind

/-- The end on the way out of an end of a flip at rest or its inverse. -/
def turnEnd (back : Bool) (e : Bool × Bool) : Bool × Bool :=
  (xor back e.1, e.2)

/-- The end of a leg of a flip at rest. -/
def restEnd (s : RestKind n) (back : Bool) (e : Bool × Bool) : ℂ :=
  centroid (slots n)
    (bif e.1 then (restFlip s back).upper e.2 else (restFlip s back).lower e.2)

theorem restEnd_eq (s : RestKind n) (back : Bool) (e : Bool × Bool) :
    restEnd s back e = restEnd s false (turnEnd back e) := by
  obtain ⟨a, b⟩ := e
  cases back <;> cases a <;>
    simp [restEnd, restFlip, turnEnd, Flip.lower_back, Flip.upper_back]

theorem flipLevel_restFlip_eq (s : RestKind n) (back : Bool) (e : Bool × Bool) :
    flipLevel (restFlip s back) e = flipLevel s.flip (turnEnd back e) := by
  obtain ⟨a, b⟩ := e
  cases back <;> cases a <;>
    simp [flipLevel, restFlip, turnEnd, Flip.lower_back, Flip.upper_back]

/-- **The bands of the triangles of a flip at rest.** -/
theorem flipLevel_restFlip (s : RestKind n) (back : Bool) :
    flipLevel (restFlip s back) = fun e => s.endLevel (turnEnd back e) := by
  funext e
  rw [flipLevel_restFlip_eq]
  generalize turnEnd back e = e'
  obtain ⟨a, b⟩ := e'
  cases s <;> cases a <;> cases b <;>
    simp [flipLevel, RestKind.flip, RestKind.endLevel, RestKind.odd, RestKind.home,
      Flip.lower, Flip.upper, upperFace, lowerFace, Stages.cornerLeft, Stages.cornerRight,
      Stages.middleFlip, Stages.lowRightFlip, Stages.highLeftFlip, Stages.sideLeftFlip,
      Stages.lowLeftFlip, Stages.sideRightFlip, Stages.highRightFlip, Stages.quadFlip,
      Fin.sum_univ_three, Fin.succAbove, vertexLevel] <;>
    simp only [gapLeft, gapRight] <;> split_ifs <;> rfl

/-! ### The bands -/

/-- A corner is near its band. -/
theorem position_band (v : Vertex n) :
    |(position (slots n) v).im - vertexLevel v * peak n| ≤ 1 ∧
      |(position (slots n) v).re - mid n| ≤ halfWide n := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  cases v with
  | leftEnd k | rightEnd k =>
    have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have : (0 : ℝ) ≤ k.val := k.val.cast_nonneg
    simp [position, vertexLevel, slots, slitDir, mid, halfWide, abs_le]
    constructor
    · norm_num
    · constructor <;> linarith
  | _ => simp [position, vertexLevel, mid, halfWide, abs_le] <;> linarith

/-- **A triangle lies in the band of its corners.** -/
theorem inBand_centroid (t : Ordered (Vertex n)) :
    InBand (mid n) (peak n) (∑ l, vertexLevel (t.1 l)) (centroid (slots n) t) := by
  have h := fun l => position_band (t.1 l)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨a₀, b₀⟩ := h 0
  obtain ⟨a₁, b₁⟩ := h 1
  obtain ⟨a₂, b₂⟩ := h 2
  rw [abs_le] at a₀ a₁ a₂ b₀ b₁ b₂
  simp only [InBand, centroid, Fin.sum_univ_three, abs_le, Complex.smul_re, Complex.smul_im,
    Complex.add_re, Complex.add_im, smul_eq_mul, Int.cast_add]
  simp only [halfWide, peak] at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem inBand_slot (k : Fin n) : InBand (mid n) (peak n) 0 (slots n k) := by
  have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have : (0 : ℝ) ≤ k.val := k.val.cast_nonneg
  simp [InBand, slots, mid, peak, abs_le]
  constructor <;> linarith

theorem re_centroid (t : Ordered (Vertex n)) :
    (centroid (slots n) t).re = (∑ l, (position (slots n) (t.1 l)).re) / 3 := by
  simp [centroid, Fin.sum_univ_three]
  ring

/-! ### The spectators -/

/-- The strands of a stage: the triangles and the slots. -/
abbrev RestStrand (n : ℕ) : Type :=
  Index n ⊕ Fin n

/-- The triangle at a place of the stage at which a kind of flip at rest is made. -/
def restTable (s : RestKind n) (x : Index n) : Ordered (Vertex n) :=
  after (rowTable n) s.prep (number n x)

/-- The point of a strand. -/
def restPoint (s : RestKind n) : RestStrand n → ℂ
  | .inl x => centroid (slots n) (restTable s x)
  | .inr k => slots n k

/-- The band of a strand. -/
def restLevel (s : RestKind n) : RestStrand n → ℤ
  | .inl x => ∑ l, vertexLevel ((restTable s x).1 l)
  | .inr _ => 0

theorem inBand_restPoint (s : RestKind n) (c : RestStrand n) :
    InBand (mid n) (peak n) (restLevel s c) (restPoint s c) := by
  rcases c with x | k
  exacts [inBand_centroid _, inBand_slot k]

/-- **The runs of spectators** of a flip at rest. -/
def restRun : {n : ℕ} → RestKind n → Fin 3 → Bool → List (RestStrand n)
  | _, .cornerLeft n, 0, true => (fanList n false).tail.map .inl
  | _, .cornerLeft n, 1, true => (List.finRange n).map .inr
  | _, .cornerLeft n, 2, true => (fanList n true ++ [(.inr (.inr true) : Index n)]).map .inl
  | _, .cornerRight n, 0, false => ((.inr (.inr false) : Index n) :: fanList n false).map .inl
  | _, .cornerRight n, 1, false => (List.finRange n).map .inr
  | _, .cornerRight n, 2, false => (fanList n true).dropLast.map .inl
  | _, .middle, 0, false => [.inl (.inr (.inr false))]
  | _, .middle, 2, true => [.inl (.inr (.inr true))]
  | _, .lowRight, 0, false => [.inl (.inr (.inr false)), .inl (.inr (.inl (0, false)))]
  | _, .lowRight, 1, false => [.inr 0]
  | _, .lowRight, 2, false => (fanList 1 true ++ [(.inr (.inr true) : Index 1)]).map .inl
  | _, .highLeft, 0, true => ((.inr (.inr false) : Index 1) :: fanList 1 false).map .inl
  | _, .highLeft, 1, true => [.inr 0]
  | _, .highLeft, 2, true => [.inl (.inr (.inl (1, true))), .inl (.inr (.inr true))]
  | _, .sideLeft, 0, true => (fanList 1 false).map .inl
  | _, .sideLeft, 1, true => [.inr 0]
  | _, .sideLeft, 2, true =>
    [.inl (.inl (0, true)), .inl (.inr (.inl (1, true))), .inl (.inr (.inr true))]
  | _, .lowLeft, 0, true => [.inl (.inr (.inl (1, false)))]
  | _, .lowLeft, 1, false => [.inl (.inr (.inr false))]
  | _, .lowLeft, 1, true => [.inr 0]
  | _, .lowLeft, 2, true => (fanList 1 true ++ [(.inr (.inr true) : Index 1)]).map .inl
  | _, .sideRight, 0, false =>
    [.inl (.inr (.inr false)), .inl (.inr (.inl (0, false))), .inl (.inl (0, false))]
  | _, .sideRight, 1, false => [.inr 0]
  | _, .sideRight, 2, false => (fanList 1 true).dropLast.map .inl ++ [.inl (.inr (.inr true))]
  | _, .highRight, 0, false => ((.inr (.inr false) : Index 1) :: fanList 1 false).map .inl
  | _, .highRight, 1, false => [.inr 0]
  | _, .highRight, 1, true => [.inl (.inr (.inl (1, true)))]
  | _, .highRight, 2, false => [.inl (.inr (.inl (0, true)))]
  | _, _, _, _ => []

/-- A strand that a flip at rest leaves alone. -/
abbrev RestSpectator (s : RestKind n) : Type :=
  {c : RestStrand n // ∀ b x, c = .inl x → s.flip.pair b ≠ number n x}

/-! ### The stages at rest -/

theorem sum_rowTable {M : Type*} [AddCommMonoid M] (f : Vertex n → M) (x : Index n) :
    ∑ l, f ((rowTable n (number n x)).1 l) =
      f (bif isUpperIndex x then .top else .bottom) + f (rowSides x).1 + f (rowSides x).2 := by
  rw [Stages.rowTable_number]
  exact (Equiv.sum_comp (Stages.turnover (Stages.rowClockwise x)) fun m => f (row x m)).trans
    (Stages.sum_row f x)

theorem restTable_of_prep_nil {s : RestKind n} (h : s.prep = []) (x : Index n) :
    restTable s x = rowTable n (number n x) := by
  simp [restTable, h]

/-- The band of a triangle of the row. -/
theorem sum_vertexLevel_row (x : Index n) :
    ∑ l, vertexLevel ((rowTable n (number n x)).1 l) = if isUpperIndex x then 1 else -1 := by
  rw [sum_rowTable]
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b <;> cases b <;>
    simp only [isUpperIndex, rowSides, cond_true, cond_false, gapLeft, gapRight] <;>
    (try split_ifs) <;> simp_all [vertexLevel]

theorem re_centroid_row (x : Index n) :
    (centroid (slots n) (rowTable n (number n x))).re =
      (mid n + (position (slots n) (rowSides x).1).re +
        (position (slots n) (rowSides x).2).re) / 3 := by
  rw [re_centroid, sum_rowTable fun v => (position (slots n) v).re]
  cases isUpperIndex x <;> rfl

theorem sides_bottom {x : Index n} (hx : isUpperIndex x = false) (h₀ : x ≠ .inr (.inr false))
    (h₁ : x ≠ .inr (.inl (0, false))) :
    0 < n ∧ 0 ≤ (position (slots n) (rowSides x).1).re + (position (slots n) (rowSides x).2).re := by
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b <;> cases b <;> simp [isUpperIndex] at hx h₀ h₁
  · have : (0 : ℝ) ≤ k.val := k.val.cast_nonneg
    refine ⟨k.pos, ?_⟩
    simp [rowSides, position, slots, slitDir]
  · have hg : g.val ≠ 0 := fun e => h₁ (Fin.ext e)
    have hg' : (1 : ℝ) ≤ g.val := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hg
    refine ⟨by omega, ?_⟩
    simp only [rowSides, re_gapLeft, re_gapRight, hg, if_false]
    split_ifs <;> linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem sides_top {x : Index n} (hx : isUpperIndex x = true) (h₀ : x ≠ .inr (.inr true))
    (h₁ : x ≠ .inr (.inl (Fin.last n, true))) :
    0 < n ∧ (position (slots n) (rowSides x).1).re + (position (slots n) (rowSides x).2).re ≤
      2 * ((n : ℝ) - 1) := by
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b <;> cases b <;> simp [isUpperIndex] at hx h₀ h₁
  · have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    refine ⟨k.pos, ?_⟩
    simp [rowSides, position, slots, slitDir]
    linarith
  · have hg : g.val ≠ n := fun e => h₁ (Fin.ext e)
    have hg' : (g.val : ℝ) + 1 ≤ n := by
      exact_mod_cast (by omega : g.val + 1 ≤ n)
    refine ⟨by omega, ?_⟩
    simp only [rowSides, re_gapLeft, re_gapRight, hg, if_false]
    split_ifs <;> linarith [(g.val.cast_nonneg : (0 : ℝ) ≤ g.val)]

theorem mem_tail_fanList {b : Bool} {x : Index n} :
    x ∈ (fanList n b).tail ↔
      isUpperIndex x = b ∧ x ≠ .inr (.inr b) ∧ x ≠ .inr (.inl (0, b)) := by
  have hnd : (fanList n b).Nodup := (Stages.pairwise_fanList n b).imp fun h e => by
    simp [e] at h
  obtain ⟨t, ht⟩ : ∃ t, fanList n b = .inr (.inl (0, b)) :: t :=
    ⟨_, by rw [fanList, List.finRange_succ, List.flatMap_cons, List.cons_append]⟩
  rw [ht, List.nodup_cons] at hnd
  rw [ht, List.tail_cons, ← and_assoc, ← Stages.mem_fanList, ht]
  constructor
  · exact fun h => ⟨List.mem_cons_of_mem _ h, fun e => hnd.1 (e ▸ h)⟩
  · exact fun ⟨h, h'⟩ => (List.mem_cons.1 h).resolve_left h'

theorem mem_dropLast_fanList {b : Bool} {x : Index n} :
    x ∈ (fanList n b).dropLast ↔
      isUpperIndex x = b ∧ x ≠ .inr (.inr b) ∧ x ≠ .inr (.inl (Fin.last n, b)) := by
  have hnd : (fanList n b).Nodup := (Stages.pairwise_fanList n b).imp fun h e => by
    simp [e] at h
  obtain ⟨t, ht⟩ : ∃ t, fanList n b = t ++ [.inr (.inl (Fin.last n, b))] :=
    ⟨_, by rw [fanList, List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton,
      dif_neg (by simp)]⟩
  rw [ht, List.nodup_append'] at hnd
  rw [ht, List.dropLast_concat, ← and_assoc, ← Stages.mem_fanList, ht]
  constructor
  · exact fun h => ⟨List.mem_append_left _ h, fun e => hnd.2.2 h (by simp [e])⟩
  · exact fun ⟨h, h'⟩ => (List.mem_append.1 h).resolve_right (by simpa using h')

theorem restTable_sideLeft (x : Index 1) :
    restTable RestKind.sideLeft x = (Stages.cornerLeft 1).apply (rowTable 1) (number 1 x) := rfl

theorem restTable_lowLeft (x : Index 1) :
    restTable RestKind.lowLeft x = (Stages.cornerLeft 1).apply (rowTable 1) (number 1 x) := rfl

theorem restTable_sideRight (x : Index 1) :
    restTable RestKind.sideRight x = (Stages.cornerRight 1).apply (rowTable 1) (number 1 x) := rfl

theorem restTable_highRight (x : Index 1) :
    restTable RestKind.highRight x = (Stages.cornerRight 1).apply (rowTable 1) (number 1 x) := rfl

theorem restTable_lowRight (x : Index 1) :
    restTable RestKind.lowRight x = rowTable 1 (number 1 x) := rfl

theorem restTable_highLeft (x : Index 1) :
    restTable RestKind.highLeft x = rowTable 1 (number 1 x) := rfl

theorem restTable_middle (x : Index 0) :
    restTable RestKind.middle x = rowTable 0 (number 0 x) := rfl

theorem cornerLeft_apply_middle :
    (Stages.cornerLeft 1).apply (rowTable 1) (number 1 (.inr (.inr false))) =
      (Stages.cornerLeft 1).upper false :=
  Flip.apply_pair (Stages.valid_cornerLeft 1).pair_ne _ false

theorem cornerRight_apply_middle :
    (Stages.cornerRight 1).apply (rowTable 1) (number 1 (.inr (.inl (1, true)))) =
      (Stages.cornerRight 1).upper true :=
  Flip.apply_pair (Stages.valid_cornerRight 1).pair_ne _ true

theorem cornerLeft_apply_bottom :
    (Stages.cornerLeft 1).apply (rowTable 1) (number 1 (.inr (.inl (0, false)))) =
      (Stages.cornerLeft 1).upper true :=
  Flip.apply_pair (Stages.valid_cornerLeft 1).pair_ne _ true

theorem cornerRight_apply_top :
    (Stages.cornerRight 1).apply (rowTable 1) (number 1 (.inr (.inr true))) =
      (Stages.cornerRight 1).upper false :=
  Flip.apply_pair (Stages.valid_cornerRight 1).pair_ne _ false

theorem cornerLeft_apply_rest {x : Index 1} (h₀ : x ≠ .inr (.inr false))
    (h₁ : x ≠ .inr (.inl (0, false))) :
    (Stages.cornerLeft 1).apply (rowTable 1) (number 1 x) = rowTable 1 (number 1 x) :=
  Stages.apply_number _ h₀.symm h₁.symm

theorem cornerRight_apply_rest {x : Index 1} (h₀ : x ≠ .inr (.inr true))
    (h₁ : x ≠ .inr (.inl (1, true))) :
    (Stages.cornerRight 1).apply (rowTable 1) (number 1 x) = rowTable 1 (number 1 x) :=
  Stages.apply_number _ h₀.symm h₁.symm

/-! ### The runs -/

/-- The abscissae of the corners of the page. -/
theorem re_position_corners (n : ℕ) :
    (position (slots n) .bottom).re = mid n ∧ (position (slots n) .top).re = mid n ∧
      (position (slots n) .leftUp).re = -2 ∧ (position (slots n) .leftDown).re = -2 ∧
      (position (slots n) .rightUp).re = n + 1 ∧ (position (slots n) .rightDown).re = n + 1 := by
  simp [position, mid, halfWide]
  constructor <;> ring

set_option synthInstance.maxSize 1000 in
-- the finite searches through nested sums need larger instance terms
/-- **The runs are the spectators.** -/
theorem exists_mem_restRun (s : RestKind n) (c : RestStrand n) :
    (∃ k r, c ∈ restRun s k r) ↔ ∀ b x, c = .inl x → s.flip.pair b ≠ number n x := by
  cases s with
  | cornerLeft =>
    rcases c with x | i
    · simp [-List.map_tail, Fin.exists_fin_succ, restRun, mem_tail_fanList, Stages.mem_fanList, RestKind.flip,
        Stages.cornerLeft, Stages.quadFlip, Bool.forall_bool, EmbeddingLike.apply_eq_iff_eq]
      rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b <;> cases b <;>
        simp [isUpperIndex, eq_comm (a := (0 : Fin (n + 1)))]
    · simp [Fin.exists_fin_succ, restRun]
  | cornerRight =>
    rcases c with x | i
    · simp [-List.map_dropLast, Fin.exists_fin_succ, restRun, mem_dropLast_fanList, Stages.mem_fanList, RestKind.flip,
        Stages.cornerRight, Stages.quadFlip, Bool.forall_bool, EmbeddingLike.apply_eq_iff_eq]
      rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b <;> cases b <;>
        simp [isUpperIndex, eq_comm (a := Fin.last n)]
    · simp [Fin.exists_fin_succ, restRun]
  | _ =>
    rcases c with c | c <;> simp only [← List.mem_toFinset, Sum.inl.injEq, forall_eq', reduceCtorEq, IsEmpty.forall_iff,
      implies_true, RestKind.flip, Stages.middleFlip, Stages.lowRightFlip, Stages.highLeftFlip,
      Stages.sideLeftFlip, Stages.lowLeftFlip, Stages.sideRightFlip, Stages.highRightFlip,
      Stages.quadFlip, ne_eq, EmbeddingLike.apply_eq_iff_eq] <;>
      revert c <;> decide +kernel

/-- **A run stands in its band, on its side of the ends in this band.** -/
theorem restRun_spec (s : RestKind n) (k : Fin 3) (r : Bool) (c : RestStrand n)
    (hc : c ∈ restRun s k r) : restLevel s c = bandLevel k ∧
      ∀ e, s.endLevel e = bandLevel k →
        (r = false → (restPoint s c).re + 1 / 8 ≤ (restEnd s false e).re) ∧
        (r = true → (restEnd s false e).re + 1 / 8 ≤ (restPoint s c).re) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  cases s with
  | cornerLeft =>
    fin_cases k <;> cases r <;> (try exact absurd hc List.not_mem_nil) <;>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    · rw [mem_tail_fanList] at hx
      obtain ⟨hn', hs⟩ := sides_bottom hx.1 hx.2.1 hx.2.2
      refine ⟨by simp [restLevel, restTable_of_prep_nil (s := .cornerLeft n) rfl,
        sum_vertexLevel_row, hx.1, bandLevel], fun e he => ⟨by simp, fun _ => ?_⟩⟩
      have hg := re_gapRight (0 : Fin (n + 1))
      rw [if_neg (by simp; omega)] at hg
      simp only [restPoint, restTable_of_prep_nil (s := .cornerLeft n) rfl, re_centroid_row]
      obtain ⟨a, b⟩ := e
      cases a <;> cases b <;>
        simp [RestKind.endLevel, RestKind.odd, bandLevel] at he <;>
        simp [restEnd, restFlip, re_centroid, RestKind.flip, Stages.cornerLeft, Stages.quadFlip,
          Flip.lower, Flip.upper, upperFace, lowerFace, Fin.sum_univ_three, Fin.succAbove,
          re_position_corners, mid] at hg ⊢ <;>
        linarith
    · refine ⟨by simp [restLevel, bandLevel], fun e he => ⟨by simp, fun _ => ?_⟩⟩
      have hg := re_gapRight (0 : Fin (n + 1))
      rw [if_neg (by simp; exact x.pos.ne)] at hg
      have : (0 : ℝ) ≤ x.val := x.val.cast_nonneg
      obtain ⟨a, b⟩ := e
      cases a <;> cases b <;>
        simp [RestKind.endLevel, RestKind.odd, RestKind.home, bandLevel] at he <;>
        simp [restPoint, slots, restEnd, restFlip, re_centroid, RestKind.flip, Stages.cornerLeft,
          Stages.quadFlip, Flip.lower, Flip.upper, upperFace, lowerFace, Fin.sum_univ_three,
          re_position_corners] at hg ⊢ <;>
        linarith
    · have hu : isUpperIndex x = true := by
        rcases List.mem_append.1 hx with h | h
        · exact Stages.isUpperIndex_of_mem_fanList h
        · simp at h; subst h; rfl
      refine ⟨by simp [restLevel, restTable_of_prep_nil (s := .cornerLeft n) rfl,
        sum_vertexLevel_row, hu, bandLevel], fun e he => ?_⟩
      simp [RestKind.endLevel, RestKind.home, bandLevel] at he
      split_ifs at he <;> simp at he
  | cornerRight =>
    fin_cases k <;> cases r <;> (try exact absurd hc List.not_mem_nil) <;>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    · have hu : isUpperIndex x = false := by
        rcases List.mem_cons.1 hx with rfl | h
        · rfl
        · exact Stages.isUpperIndex_of_mem_fanList h
      refine ⟨by simp [restLevel, restTable_of_prep_nil (s := .cornerRight n) rfl,
        sum_vertexLevel_row, hu, bandLevel], fun e he => ?_⟩
      simp [RestKind.endLevel, RestKind.home, bandLevel] at he
      split_ifs at he
    · refine ⟨by simp [restLevel, bandLevel], fun e he => ⟨fun _ => ?_, by simp⟩⟩
      have hg := re_gapLeft (Fin.last n)
      rw [if_neg (by simp; exact x.pos.ne')] at hg
      have : (x.val : ℝ) + 1 ≤ n := by exact_mod_cast x.isLt
      obtain ⟨a, b⟩ := e
      cases a <;> cases b <;>
        simp [RestKind.endLevel, RestKind.odd, RestKind.home, bandLevel] at he <;>
        simp [restPoint, slots, restEnd, restFlip, re_centroid, RestKind.flip, Stages.cornerRight,
          Stages.quadFlip, Flip.lower, Flip.upper, upperFace, lowerFace, Fin.sum_univ_three,
          Fin.succAbove, re_position_corners] at hg ⊢ <;>
        linarith
    · rw [mem_dropLast_fanList] at hx
      obtain ⟨hn', hs⟩ := sides_top hx.1 hx.2.1 hx.2.2
      refine ⟨by simp [restLevel, restTable_of_prep_nil (s := .cornerRight n) rfl,
        sum_vertexLevel_row, hx.1, bandLevel], fun e he => ⟨fun _ => ?_, by simp⟩⟩
      have hg := re_gapLeft (Fin.last n)
      rw [if_neg (by simp; omega)] at hg
      simp only [restPoint, restTable_of_prep_nil (s := .cornerRight n) rfl, re_centroid_row]
      obtain ⟨a, b⟩ := e
      cases a <;> cases b <;>
        simp [RestKind.endLevel, RestKind.odd, bandLevel] at he <;>
        simp [restEnd, restFlip, re_centroid, RestKind.flip, Stages.cornerRight, Stages.quadFlip,
          Flip.lower, Flip.upper, upperFace, lowerFace, Fin.sum_univ_three, Fin.succAbove,
          re_position_corners, mid] at hg ⊢ <;>
        linarith
  | middle =>
    fin_cases k <;> cases r <;> simp [restRun] at hc <;> subst hc <;>
      refine ⟨by simp [restLevel, restTable_middle,
        sum_vertexLevel_row, isUpperIndex, bandLevel], fun e he => ?_⟩ <;>
      obtain ⟨a, b⟩ := e <;> cases a <;> cases b <;>
      simp [RestKind.endLevel, bandLevel] at he <;>
      simp only [restPoint, restTable_middle, re_centroid_row] <;>
      simp [rowSides,
        restEnd, restFlip, re_centroid, RestKind.flip, Stages.middleFlip, Stages.quadFlip,
        Flip.lower, Flip.upper, upperFace, lowerFace, Fin.sum_univ_three, Fin.succAbove,
        position, mid, halfWide] <;> norm_num
  | _ =>
    fin_cases k <;> cases r <;>
      simp [restRun, fanList, List.finRange_succ] at hc <;>
      (try rcases hc with rfl | rfl | rfl | rfl) <;>
      refine ⟨?_, fun e he => ?_⟩
    all_goals
      try obtain ⟨a, b⟩ := e
      try (cases a <;> cases b <;>
        simp [RestKind.endLevel, RestKind.odd, RestKind.home, bandLevel] at he)
    all_goals
      simp (disch := decide) only [restPoint, restLevel, restTable_lowRight, restTable_highLeft,
        restTable_sideLeft, restTable_lowLeft, restTable_sideRight, restTable_highRight,
        cornerLeft_apply_middle, cornerRight_apply_middle, cornerLeft_apply_bottom,
        cornerRight_apply_top, cornerLeft_apply_rest, cornerRight_apply_rest, re_centroid_row,
        sum_vertexLevel_row]
    all_goals
      simp [isUpperIndex, bandLevel, rowSides, re_centroid, restEnd, restFlip, RestKind.flip,
        Stages.lowRightFlip, Stages.highLeftFlip, Stages.sideLeftFlip, Stages.lowLeftFlip,
        Stages.sideRightFlip, Stages.highRightFlip, Stages.cornerLeft, Stages.cornerRight,
        Stages.quadFlip, Flip.lower, Flip.upper, upperFace, lowerFace, Fin.sum_univ_three,
        Fin.succAbove, vertexLevel, gapLeft, gapRight, slots, Stages.position_slots_one, mid] <;>
        norm_num

/-- Across the page is the real part with a twentieth of the imaginary part, as for slanted
points. -/
theorem across_eq_slant (z : ℂ) : across z = (Coordinates.slant z).re :=
  (Coordinates.slant_re z).symm

/-- The fans are in their order across. -/
theorem pairwise_across_fan {b : Bool} {l : List (Index n)}
    (hb : ∀ x ∈ l, isUpperIndex x = b) (hl : l.Pairwise fun x y => Stages.fanPlace x < Stages.fanPlace y)
    {s : RestKind n} (hs : s.prep = []) :
    (l.map Sum.inl).Pairwise fun c c' => across (restPoint s c) < across (restPoint s c') := by
  refine List.pairwise_map.2 (hl.imp_of_mem fun {x y} hx hy hxy => ?_)
  simp only [across_eq_slant, restPoint, restTable_of_prep_nil hs]
  exact Stages.across_row_lt (fun _ => rfl) (fun _ => rfl) ((hb x hx).trans (hb y hy).symm) hxy

/-- The slots are in their order across. -/
theorem pairwise_across_slots (s : RestKind n) :
    ((List.finRange n).map Sum.inr).Pairwise fun c c' =>
      across (restPoint s c) < across (restPoint s c') := by
  refine List.pairwise_map.2 ((List.pairwise_lt_finRange n).imp fun {k k'} h => ?_)
  simp [restPoint, across, slots]
  exact_mod_cast h

/-- **The runs of a band stand from left to right.** -/
theorem pairwise_restRun (s : RestKind n) (k : Fin 3) :
    (restRun s k false ++ restRun s k true).Pairwise fun c c' =>
      across (restPoint s c) < across (restPoint s c') := by
  have hfan := Stages.pairwise_fanList n
  have hmem := fun b x (h : x ∈ fanList n b) => Stages.isUpperIndex_of_mem_fanList h
  cases s with
  | cornerLeft =>
    fin_cases k <;> simp only [restRun, List.nil_append]
    · exact pairwise_across_fan (fun x hx => hmem false x (List.mem_of_mem_tail hx))
        (hfan false).tail rfl
    · exact pairwise_across_slots _
    · refine pairwise_across_fan (b := true) (fun x hx => ?_)
        (List.pairwise_append.2 ⟨hfan true, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩) rfl
      · rcases List.mem_append.1 hx with h | h
        · exact hmem true x h
        · simp at h; subst h; rfl
      · obtain rfl := List.mem_singleton.1 hy
        obtain ⟨hu, hne⟩ := Stages.mem_fanList.1 hx
        rcases x with ⟨i, b⟩ | ⟨i, b⟩ | b <;> cases b <;>
          simp [isUpperIndex, Stages.fanPlace, Stages.column] at hu hne ⊢ <;> omega
  | cornerRight =>
    fin_cases k <;> simp only [restRun, List.append_nil]
    · refine pairwise_across_fan (b := false) (fun x hx => ?_)
        (List.pairwise_cons.2 ⟨fun x hx => ?_, hfan false⟩) rfl
      · rcases List.mem_cons.1 hx with rfl | h
        · rfl
        · exact hmem false x h
      · obtain ⟨hu, hne⟩ := Stages.mem_fanList.1 hx
        rcases x with ⟨i, b⟩ | ⟨i, b⟩ | b <;> cases b <;>
          simp [isUpperIndex, Stages.fanPlace] at hu hne ⊢
    · exact pairwise_across_slots _
    · exact pairwise_across_fan (fun x hx => hmem true x (List.dropLast_subset _ hx))
        ((hfan true).sublist (List.dropLast_sublist _)) rfl
  | middle => fin_cases k <;> simp [restRun]
  | _ =>
    fin_cases k <;> simp [restRun, fanList, List.finRange_succ] <;>
      (repeat' constructor) <;>
      simp (disch := decide) only [restPoint, restTable_lowRight, restTable_highLeft,
        restTable_sideLeft, restTable_lowLeft, restTable_sideRight, restTable_highRight,
        cornerLeft_apply_middle, cornerRight_apply_middle, cornerLeft_apply_bottom,
        cornerRight_apply_top, cornerLeft_apply_rest, cornerRight_apply_rest, across,
        re_centroid, centroid_im,
        fun x : Index 1 => sum_rowTable (fun v => (position (slots 1) v).re) x,
        fun x : Index 1 => sum_rowTable (fun v => (position (slots 1) v).im) x] <;>
      simp [isUpperIndex, rowSides, Stages.cornerLeft, Stages.cornerRight,
        Stages.quadFlip, Flip.upper, upperFace, Fin.sum_univ_three, Fin.succAbove, gapLeft,
        gapRight, slots, Stages.position_slots_one] <;>
      norm_num

/-- **The left leg of a side.** -/
theorem across_restEnd_lt (s : RestKind n) (back a : Bool) :
    across (restEnd s back (a, s.first (xor back a))) <
      across (restEnd s back (a, !s.first (xor back a))) := by
  rw [restEnd_eq, restEnd_eq s back (a, !_)]
  show across (restEnd s false (xor back a, _)) < across (restEnd s false (xor back a, _))
  generalize xor back a = a
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  cases s with
  | cornerLeft =>
    obtain ⟨hi, hhi, hlo⟩ := Stages.gapRight_mem (c := slots n) (0 : Fin (n + 1)) fun _ => rfl
    rw [abs_le] at hi
    cases a <;>
      simp [RestKind.first, across, restEnd, restFlip, re_centroid, centroid_im, RestKind.flip,
        Stages.cornerLeft, Stages.quadFlip, Flip.lower, Flip.upper, upperFace, lowerFace,
        Fin.sum_univ_three, Fin.succAbove, position, mid, halfWide, peak] at hi hlo hhi ⊢ <;>
      linarith
  | cornerRight =>
    obtain ⟨hi, hlo, hhi⟩ := Stages.gapLeft_mem (c := slots n) (Fin.last n) fun _ => rfl
    rw [abs_le] at hi
    cases a <;>
      simp [RestKind.first, across, restEnd, restFlip, re_centroid, centroid_im, RestKind.flip,
        Stages.cornerRight, Stages.quadFlip, Flip.lower, Flip.upper, upperFace, lowerFace,
        Fin.sum_univ_three, Fin.succAbove, position, mid, halfWide, peak] at hi hlo hhi ⊢ <;>
      linarith
  | middle =>
    cases a <;>
      simp [RestKind.first, across, restEnd, restFlip, re_centroid, centroid_im, RestKind.flip,
        Stages.middleFlip, Stages.quadFlip, Flip.lower, Flip.upper, upperFace, lowerFace,
        Fin.sum_univ_three, Fin.succAbove, position, mid, halfWide, peak] <;>
      norm_num
  | _ =>
    cases a <;>
      simp [RestKind.first, across, restEnd, restFlip, re_centroid, centroid_im, RestKind.flip,
        Stages.lowRightFlip, Stages.highLeftFlip, Stages.sideLeftFlip, Stages.lowLeftFlip,
        Stages.sideRightFlip, Stages.highRightFlip, Stages.quadFlip, Flip.lower, Flip.upper,
        upperFace, lowerFace, Fin.sum_univ_three, Fin.succAbove, Stages.position_slots_one] <;>
      norm_num

/-! ### The bend -/

/-- A leg that stays and one that changes its band are in neighbouring bands. -/
theorem endLevel_spec (s : RestKind n) (e : Bool × Bool) :
    |s.endLevel e| ≤ 1 ∧ |s.home| ≤ 1 ∧ |s.endLevel e - s.home| ≤ 1 := by
  obtain ⟨a, b⟩ := e
  cases s <;> cases a <;> cases b <;> simp [RestKind.endLevel, RestKind.odd, RestKind.home]

/-- The weights at a flip at rest are those of the leg that changes its band. -/
theorem oddOf_restFlip (s : RestKind n) (back : Bool) (hs : s.home ≠ 0) :
    oddOf (flipLevel (restFlip s back)) = some (turnEnd back s.odd) := by
  rw [flipLevel_restFlip]
  cases s <;> first | exact absurd rfl hs | (cases back <;> rfl)

variable {ε : ℝ}

/-- **Every strand that a flip at rest leaves alone is a spectator of its bend.** -/
theorem isBend_rest (s : RestKind n) (back : Bool) (hs : s.home ≠ 0) (hε : 0 ≤ ε)
    (hε' : ε * peak n ≤ 1 / 10) (c : RestSpectator s) :
    IsBend (mid n) (peak n) (classWeight (flipLevel (restFlip s back)) ε) (restEnd s back)
      (flipLevel (restFlip s back)) s.home (restPoint s c.1) (restLevel s c.1) := by
  have hpk : 1000 ≤ peak n := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    simp only [peak]
    linarith
  have hε2 : ε ≤ 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_left hpk hε]
  have hL := flipLevel_restFlip s back
  obtain ⟨k, r, hc⟩ := (exists_mem_restRun s c.1).2 c.2
  obtain ⟨hlev, hgap⟩ := restRun_spec s k r c.1 hc
  refine
    { high := hpk
      nonneg := Stages.classWeight_nonneg _ hε hε2
      total := Stages.sum_classWeight _ ε
      small := (mul_le_mul_of_nonneg_right ?_ (by linarith)).trans hε'
      level := fun e => by rw [hL]; exact (endLevel_spec s _).1
      spectator_level := ?_
      ends := fun e => inBand_centroid _
      spectator := inBand_restPoint s c.1
      apart := ?_ }
  · calc _ ≤ ∑ e ∈ ({turnEnd back s.odd} : Finset (Bool × Bool)),
          classWeight (flipLevel (restFlip s back)) ε e := by
          refine sum_le_sum_of_subset_of_nonneg (fun e he => mem_singleton.2 ?_) fun e _ _ =>
            Stages.classWeight_nonneg _ hε hε2 e
          have he' := (mem_filter.1 he).2
          rw [hL] at he'
          by_contra hne
          refine he' ?_
          have : turnEnd back e ≠ s.odd := fun h => hne (by
            rw [← h]; obtain ⟨x, y⟩ := e; cases back <;> simp [turnEnd])
          cases s <;> simp_all [RestKind.endLevel, RestKind.home]
      _ = ε := by
        rw [sum_singleton, classWeight, oddOf_restFlip s back hs]
        simp
  · rw [hlev, abs_le, bandLevel]
    omega
  · rw [hlev, hL]
    cases r
    · exact .inr fun e he => restEnd_eq s back e ▸ (hgap _ he).1 rfl
    · exact .inl fun e he => restEnd_eq s back e ▸ (hgap _ he).2 rfl

/-- A run of spectators. -/
def spectatorRun (s : RestKind n) (k : Fin 3) (r : Bool) : List (RestSpectator s) :=
  (restRun s k r).attach.map fun c => ⟨c.1, (exists_mem_restRun s c.1).1 ⟨k, r, c.2⟩⟩

theorem map_val_spectatorRun (s : RestKind n) (k : Fin 3) (r : Bool) :
    (spectatorRun s k r).map Subtype.val = restRun s k r := by
  rw [spectatorRun, List.map_map]
  exact List.attach_map_subtype_val _

/-- **The runs are beside the ends.** -/
theorem isRuns_rest (s : RestKind n) (back : Bool) :
    IsRuns (restEnd s back) (flipLevel (restFlip s back)) (fun c : RestSpectator s => restPoint s c.1)
      (fun c => restLevel s c.1) (spectatorRun s) := by
  have hval : ∀ {k r} {c : RestSpectator s}, c ∈ spectatorRun s k r → c.1 ∈ restRun s k r :=
    fun {k r c} hc => map_val_spectatorRun s k r ▸ List.mem_map_of_mem hc
  have hre : ∀ {k r} {c : RestSpectator s}, c ∈ spectatorRun s k r → ∀ e,
      flipLevel (restFlip s back) e = bandLevel k →
        InBand (mid n) (peak n) (bandLevel k) (restEnd s back e) ∧
          InBand (mid n) (peak n) (bandLevel k) (restPoint s c.1) ∧
          (r = false → (restPoint s c.1).re + 1 / 8 ≤ (restEnd s back e).re) ∧
          (r = true → (restEnd s back e).re + 1 / 8 ≤ (restPoint s c.1).re) := by
    intro k r c hc e he
    obtain ⟨hlev, hgap⟩ := restRun_spec s k r c.1 (hval hc)
    refine ⟨he ▸ inBand_centroid _, hlev ▸ inBand_restPoint s c.1, ?_⟩
    rw [flipLevel_restFlip] at he
    rw [restEnd_eq]
    exact hgap _ he
  refine
    { mem := fun c => ?_
      level := fun k r c hc => (restRun_spec s k r c.1 (hval hc)).1
      left_lt := fun k c hc e he => ?_
      lt_right := fun k c hc e he => ?_
      sorted := fun k => ?_ }
  · obtain ⟨k, r, hc⟩ := (exists_mem_restRun s c.1).2 c.2
    exact ⟨k, r, List.mem_map.2 ⟨⟨c.1, hc⟩, List.mem_attach _ _, rfl⟩⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hre hc e he
    exact h₂.across_lt_of_re h₁ (h₃ rfl)
  · obtain ⟨h₁, h₂, -, h₄⟩ := hre hc e he
    exact h₁.across_lt_of_re h₂ (h₄ rfl)
  · have h := pairwise_restRun s k
    rw [← map_val_spectatorRun, ← map_val_spectatorRun, ← List.map_append,
      List.pairwise_map] at h
    exact h

/-- The band of a level. -/
def levelBand (ℓ : ℤ) : Fin 3 :=
  if ℓ < 0 then 0 else if ℓ = 0 then 1 else 2

theorem bandLevel_levelBand {ℓ : ℤ} (h : |ℓ| ≤ 1) : bandLevel (levelBand ℓ) = ℓ := by
  rw [abs_le] at h
  obtain rfl | rfl | rfl : ℓ = -1 ∨ ℓ = 0 ∨ ℓ = 1 := by omega
  all_goals rfl

/-- The bands of the two legs of a side. -/
def restBand (s : RestKind n) (back a j : Bool) : Fin 3 :=
  levelBand (s.endLevel (turnEnd back (a, j)))

theorem restBand_spec (s : RestKind n) (back a : Bool) :
    bandLevel (levelBand s.home) = s.home ∧
    (∀ j, bandLevel (restBand s back a j) = flipLevel (restFlip s back) (a, j)) ∧
    (∀ j, (restBand s back a j : ℕ) ≤ levelBand s.home + 1 ∧
      (levelBand s.home : ℕ) ≤ restBand s back a j + 1) ∧
    restBand s back a (s.first (xor back a)) ≤ restBand s back a (!s.first (xor back a)) := by
  refine ⟨bandLevel_levelBand (endLevel_spec s (a, a)).2.1,
    fun j => by rw [flipLevel_restFlip]; exact bandLevel_levelBand (endLevel_spec s _).1,
    fun j => ?_, ?_⟩
  · cases s <;> cases back <;> cases a <;> cases j <;>
      simp [restBand, turnEnd, RestKind.endLevel, RestKind.odd, RestKind.home, levelBand]
  · cases s <;> cases back <;> cases a <;>
      simp [restBand, turnEnd, RestKind.endLevel, RestKind.odd, RestKind.home, RestKind.first,
        levelBand]

/-- The row of blocks of a side near the mean or, for `true`, near the ends. -/
def restRowBlocks (s : RestKind n) (back a out : Bool) : List BendTransfer.BendBlock :=
  BendTransfer.bendList (bif out then restBand s back a else fun _ => levelBand s.home)
    (s.first (xor back a))

/-- The row of points of a side near the mean or, for `true`, near the ends. -/
def restRow (s : RestKind n) (back a out : Bool) : List (Bool ⊕ RestSpectator s) :=
  Autonomous.flatMap' (BendTransfer.blockPoints (spectatorRun s)) (restRowBlocks s back a out)

/-- The word of a side, from the mean to the ends. -/
def restWord (s : RestKind n) (back a : Bool) : List (ℕ × Bool) :=
  Autonomous.expandWord (BendTransfer.blockPoints (spectatorRun s))
    (BendTransfer.bendWord (levelBand s.home) (restBand s back a) (s.first (xor back a)))
    (restRowBlocks s back a false)

/-- The depths of the points of a side. -/
def restDepth (s : RestKind n) (back a : Bool) : Bool ⊕ RestSpectator s → ℕ :=
  BendTransfer.pointDepth (levelBand s.home) (restBand s back a) fun c => restLevel s c.1

/-- **The transfer of a side of a flip at rest**: the rows in the order across at both ends, the
word between them, layered for depths that say who is in front. -/
theorem restTransfer (s : RestKind n) (back a : Bool) (hs : s.home ≠ 0) (hε : 0 ≤ ε)
    (hε' : ε * peak n ≤ 1 / 10) :
    let μ := classWeight (flipLevel (restFlip s back)) ε
    let leg : Bool → Bool × Bool := fun j => (a, j)
    let p : RestSpectator s → ℂ := fun c => restPoint s c.1
    Autonomous.braidList (restWord s back a) (restRow s back a false) = restRow s back a true ∧
    Autonomous.IsLayered (restDepth s back a) (restWord s back a) (restRow s back a false) = true ∧
    (restRow s back a false).Pairwise (fun x y =>
      BendTransfer.innerPlace (∑ e, μ e • restEnd s back e) (restEnd s back ∘ leg) p x <
        BendTransfer.innerPlace (∑ e, μ e • restEnd s back e) (restEnd s back ∘ leg) p y) ∧
    (restRow s back a true).Pairwise (fun x y =>
      across (Sum.elim (restEnd s back ∘ leg) p x) <
        across (Sum.elim (restEnd s back ∘ leg) p y)) ∧
    (∀ out x, x ∈ restRow s back a out) ∧
    ∀ j (c : RestSpectator s), flipLevel (restFlip s back) (a, j) ≠ s.home →
      (s.home + flipLevel (restFlip s back) (a, j) < 2 * restLevel s c.1 →
        restDepth s back a (.inl j) < restDepth s back a (.inr c)) ∧
      (2 * restLevel s c.1 ≤ s.home + flipLevel (restFlip s back) (a, j) →
        restDepth s back a (.inr c) < restDepth s back a (.inl j)) := by
  intro μ leg p
  obtain ⟨hh, hl, hnext, hfirst⟩ := restBand_spec s back a
  have hR := isRuns_rest s back
  have hbend := fun c => isBend_rest s back hs hε hε' c
  rw [← hh] at hbend
  have hlegs := across_restEnd_lt s back a
  refine ⟨BendTransfer.braidList_bendPoints hnext hfirst,
    BendTransfer.isLayered_bendPoints hR hnext hfirst,
    hR.pairwise_inner (leg := leg) hbend hlegs,
    hR.pairwise_outer (leg := leg) hbend (fun j => (hl j).symm) hfirst hlegs,
    fun out x => hR.mem_points _ _ x, fun j c hne => ?_⟩
  have h := BendTransfer.pointDepth_front (kc := fun c : RestSpectator s => restLevel s c.1)
    (fun c => (hbend c).spectator_level) (hnext j) (by rw [hl, hh]; exact hne) c
  rwa [hl, hh] at h

/-- **The middle flip passes nobody**: all its ends, and so every mean of them, are between the
two corners. -/
theorem across_middle (back : Bool) (e : Bool × Bool) :
    across (restPoint RestKind.middle (.inl (.inr (.inr false)))) <
        across (restEnd RestKind.middle back e) ∧
      across (restEnd RestKind.middle back e) <
        across (restPoint RestKind.middle (.inl (.inr (.inr true)))) := by
  rw [restEnd_eq]
  obtain ⟨a, b⟩ := turnEnd back e
  cases a <;> cases b <;>
    simp only [across, restPoint, restTable_middle, re_centroid, centroid_im,
      fun x : Index 0 => sum_rowTable (fun v => (position (slots 0) v).re) x,
      fun x : Index 0 => sum_rowTable (fun v => (position (slots 0) v).im) x] <;>
    simp [isUpperIndex, rowSides, restEnd, restFlip, RestKind.flip, Stages.middleFlip,
      Stages.quadFlip, Flip.lower, Flip.upper, upperFace, lowerFace, re_centroid, centroid_im,
      Fin.sum_univ_three, Fin.succAbove, position, mid, halfWide, peak] <;>
    norm_num

/-- The mean of a middle flip is between the two corners. -/
theorem across_middle_mean (back : Bool) (μ : Bool × Bool → ℝ) (h₀ : ∀ e, 0 ≤ μ e)
    (h₁ : ∑ e, μ e = 1) :
    across (restPoint RestKind.middle (.inl (.inr (.inr false)))) <
        across (∑ e, μ e • restEnd RestKind.middle back e) ∧
      across (∑ e, μ e • restEnd RestKind.middle back e) <
        across (restPoint RestKind.middle (.inl (.inr (.inr true)))) := by
  have hsum : across (∑ e, μ e • restEnd RestKind.middle back e) =
      ∑ e, μ e • across (restEnd RestKind.middle back e) := by
    simp [across, Complex.re_sum, Complex.im_sum, mul_add, Finset.sum_add_distrib,
      Finset.sum_div, mul_div_assoc]
  rw [hsum]
  have hz := across_middle back
  exact ⟨Set.mem_Ioi.1 ((convex_Ioi (𝕜 := ℝ) _).sum_mem (t := univ)
      (z := fun e => across (restEnd RestKind.middle back e)) (fun e _ => h₀ e) h₁
      fun e _ => (hz e).1),
    Set.mem_Iio.1 ((convex_Iio (𝕜 := ℝ) _).sum_mem (t := univ)
      (z := fun e => across (restEnd RestKind.middle back e)) (fun e _ => h₀ e) h₁
      fun e _ => (hz e).2)⟩

/-! ### The windows at rest -/

/-- A way out and back makes each flip at its stage on the way out, each inverse after it. -/
theorem exists_way_there_and_back {m N : ℕ} {T : Fin N → Ordered (Vertex m)}
    {E : List (Flip (Vertex m) N)}
    (hv : ∀ j (hj : j < E.length), (E[j]).Valid (after T (E.take j))) {j : ℕ}
    (hj : j < (E ++ E.reverse.map Flip.back).length) :
    ∃ i, ∃ hi : i < E.length, ∃ back : Bool,
      (E ++ E.reverse.map Flip.back)[j] = (bif back then E[i].back else E[i]) ∧
        after T ((E ++ E.reverse.map Flip.back).take j) =
          after T (E.take (i + back.toNat)) := by
  have hlen : (E ++ E.reverse.map Flip.back).length = E.length + E.length := by simp
  rw [hlen] at hj
  by_cases hjE : j < E.length
  · exact ⟨j, hjE, false, List.getElem_append_left hjE,
      by rw [List.take_append_of_le_length hjE.le]; rfl⟩
  have hback : ∀ i ≤ E.length, after T (E ++ (E.reverse.map Flip.back).take i) =
      after T (E.take (E.length - i)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hp : E.length - 1 - i < E.length := by omega
      rw [List.take_succ_eq_append_getElem (by simpa using hi), ← List.append_assoc,
        Stages.after_append, ih (by omega), Stages.after_cons, Stages.after_nil,
        List.getElem_map, List.getElem_reverse,
        show E.length - i = E.length - 1 - i + 1 by omega,
        List.take_succ_eq_append_getElem hp, Stages.after_append, Stages.after_cons,
        Stages.after_nil, Flip.back_apply (hv _ hp),
        show E.length - (i + 1) = E.length - 1 - i by omega]
  refine ⟨E.length - 1 - (j - E.length), by omega, true, ?_, ?_⟩
  · rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_reverse]
    rfl
  · rw [List.take_append, List.take_of_length_le (le_of_not_gt hjE), hback _ (by omega),
      show (true : Bool).toNat = 1 from rfl,
      show E.length - 1 - (j - E.length) + 1 = E.length - (j - E.length) by omega]

/-- **The strands beside a flip at rest** are those of the stage of its kind. -/
theorem exists_restStage {j : ℕ} (hj : j < (Stages.staticFlips n).length) :
    ∃ s back, (Stages.staticFlips n)[j] = restFlip s back ∧
      ∀ x, (∀ b, s.flip.pair b ≠ number n x) →
        after (rowTable n) ((Stages.staticFlips n).take j) (number n x) = restTable s x := by
  have key : ∀ E ∈ Stages.staticWalks n, ∀ i (hi : i < E.length), ∃ s : RestKind n,
      E[i] = s.flip ∧ after (rowTable n) (E.take i) = after (rowTable n) s.prep := by
    intro E hE i hi
    match n with
    | 0 =>
      simp only [Stages.staticWalks, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl | rfl <;>
        (obtain rfl : i = 0 := by simpa using hi)
      exacts [⟨.cornerLeft 0, rfl, rfl⟩, ⟨.cornerRight 0, rfl, rfl⟩, ⟨.middle, rfl, rfl⟩]
    | 1 =>
      simp only [Stages.staticWalks, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.length_cons, List.length_nil] at hi <;> interval_cases i
      exacts [⟨.cornerLeft 1, rfl, rfl⟩, ⟨.cornerRight 1, rfl, rfl⟩, ⟨.lowRight, rfl, rfl⟩,
        ⟨.highLeft, rfl, rfl⟩, ⟨.cornerLeft 1, rfl, rfl⟩, ⟨.sideLeft, rfl, rfl⟩,
        ⟨.cornerLeft 1, rfl, rfl⟩, ⟨.lowLeft, rfl, rfl⟩, ⟨.cornerRight 1, rfl, rfl⟩,
        ⟨.sideRight, rfl, rfl⟩, ⟨.cornerRight 1, rfl, rfl⟩, ⟨.highRight, rfl, rfl⟩]
    | m + 2 =>
      simp only [Stages.staticWalks, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl <;> (obtain rfl : i = 0 := by simpa using hi)
      exacts [⟨.cornerLeft _, rfl, rfl⟩, ⟨.cornerRight _, rfl, rfl⟩]
  have run : ∀ L : List (List (Flip (Vertex n) (4 * (n + 1)))),
      (∀ E ∈ L, E ∈ Stages.staticWalks n) → ∀ {j} (hj : j <
        (L.flatMap fun E => E ++ E.reverse.map Flip.back).length),
      ∃ s back, (L.flatMap fun E => E ++ E.reverse.map Flip.back)[j] = restFlip s back ∧
        ∀ x, (∀ b, s.flip.pair b ≠ number n x) →
          after (rowTable n) ((L.flatMap fun E => E ++ E.reverse.map Flip.back).take j)
            (number n x) = restTable s x := by
    intro L hL
    induction L with
    | nil => intro j hj; simp at hj
    | cons E L ih =>
      intro j hj
      have hE := hL E List.mem_cons_self
      have hr := Stages.runs_staticWalks n E hE
      simp only [List.flatMap_cons]
      rw [List.flatMap_cons] at hj
      by_cases hjE : j < (E ++ E.reverse.map Flip.back).length
      · obtain ⟨-, -, -, -, -, hv⟩ := hr.exists_depth
        obtain ⟨i, hi, back, hf, ht⟩ := exists_way_there_and_back hv hjE
        obtain ⟨s, hs, hp⟩ := key E hE i hi
        refine ⟨s, back, ?_, fun x hx => ?_⟩
        · rw [List.getElem_append_left hjE, hf, hs]
          rfl
        · rw [List.take_append_of_le_length hjE.le, ht]
          cases back
          · exact congrFun hp _
          · rw [Bool.toNat_true, List.take_succ_eq_append_getElem hi, Stages.after_append,
              Stages.after_cons, Stages.after_nil, hs, Flip.apply_of_ne _ _ hx]
            exact congrFun hp _
      · obtain ⟨s, back, hf, hx⟩ := ih (fun E' hE' => hL E' (List.mem_cons_of_mem E hE'))
          (j := j - (E ++ E.reverse.map Flip.back).length)
          (by simp only [List.length_append] at hj hjE ⊢; omega)
        refine ⟨s, back, (List.getElem_append_right (le_of_not_gt hjE)).trans hf, fun x hx' => ?_⟩
        rw [List.take_append, List.take_of_length_le (le_of_not_gt hjE), Stages.after_append,
          Stages.after_append, hr.reverse.2]
        exact hx x hx'
  exact run _ (fun E hE => hE) hj

end Cell

end DefectTQFT.SurgeryHQFT.OpenBook

end
