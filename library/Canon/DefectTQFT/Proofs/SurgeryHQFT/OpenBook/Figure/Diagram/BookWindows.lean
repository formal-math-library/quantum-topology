/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BendRows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LaneBlocks
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.StaticPlan
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowMoves

/-!
# The windows of the open book of a word

A flip of the open book of a word is a flip at rest or the flip at some place of a letter, after
the slits have been renamed by the letters before it.  So it has the rows of a flip of the table,
and at a letter its legs end at the lanes of the bend.  The middle of every window moves to the
mean of the ends with the weights of the bands of the four triangles, and these moves stay in the
windows.

## Main definitions

* `Cell.flipLevel`, `Cell.bookWeight`: the bands of the triangles of a flip and the weights of
  the shift in its window.

## Main results

* `Cell.exists_letterWindow`, `Cell.exists_restWindow`: the two kinds of windows.
* `Cell.isTabled_letterWindow`, `Cell.isTabled_restWindow`: their rows.
* `Cell.legEnd_letterWindow`, `Cell.sum_bookWeight_legEnd`: the ends of their legs.
* `Cell.exists_bookWindowBounds`: the moves stay in the windows.
-/

open Set Function RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Flip staticFlips wordFlips letterFlips bookFlips
  bookWord bookSchedule bendWeight classWeight)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {n : ℕ}

namespace Stages

/-- **The flips of a word within a letter** are those of the letter, renamed by the letters
before it. -/
theorem getElem_wordFlips : ∀ (u : List (Fin (n - 1) × Bool)) (a : Fin (n - 1) × Bool)
    (v : List (Fin (n - 1) × Bool)) {j : ℕ} (hj : j < (letterFlips a).length)
    (h : 9 * u.length + j < (wordFlips (u ++ a :: v)).length),
    (wordFlips (u ++ a :: v))[9 * u.length + j] = ((letterFlips a)[j]).map
      (Model.rename (Braid.strandPerm u).symm) (wordIndex u).symm
  | [], a, v, j, hj, h => by
    simp [wordFlips, List.getElem_append_left hj, wordIndex, Braid.strandPerm_nil, Flip.map,
      ← Equiv.Perm.inv_def, rename_one]
  | c :: u, a, v, j, hj, h => by
    have hl := length_letterFlips c
    have hu : 9 * u.length + j < (wordFlips (u ++ a :: v)).length := by
      simp only [List.cons_append, length_wordFlips, List.length_cons, List.length_append] at h ⊢
      omega
    simp only [List.cons_append, wordFlips, List.length_cons]
    rw [List.getElem_append_right (by omega), List.getElem_map]
    simp only [show 9 * (u.length + 1) + j - (letterFlips c).length = 9 * u.length + j by omega]
    rw [getElem_wordFlips u a v hj hu]
    simp only [Flip.map, wordIndex, Braid.strandPerm_cons, ← comp_assoc, ← rename_mul]
    rfl

theorem turnTime_nonneg (b : Bool) (j : ℕ) : 0 ≤ turnTime b j :=
  le_of_eq_of_le (by simp [turnTime]) (monotone_nat_of_le_succ (turnTime_le_succ b) (Nat.zero_le j))

/-- The share of the bend that a triangle changing its band gets. -/
def bendShare (n : ℕ) : ℝ :=
  1 / (10000 * ((n : ℝ) + 1))

theorem bendShare_pos (n : ℕ) : 0 < bendShare n := by
  unfold bendShare
  positivity

theorem bendShare_mul_peak (n : ℕ) : bendShare n * peak n ≤ 1 / 10 := by
  rw [bendShare, peak]
  field_simp
  norm_num

theorem bendShare_le (n : ℕ) : bendShare n ≤ 1 / 2 := by
  rw [bendShare, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- The direction from the left to the right slit at a flip of a letter. -/
def letterDirection (b : Bool) (j : Fin 9) : ℂ :=
  bif b then -direction (1 - Real.smoothTransition (turnTime b (j + 1)))
    else direction (Real.smoothTransition (turnTime b (j + 1)))

end Stages

namespace Cell

open DualModel (vertex)
open MoveBall (solid)
open Stages (bendShare)

/-! ### The faces of a flip -/

/-- The face of a flip, before it or, for `true`, after it. -/
def flipFace (ρ : Equiv.Perm (Fin 4)) (e : Bool × Bool) : Fin 4 :=
  bif e.1 then upperFace ρ e.2 else lowerFace ρ e.2

theorem flipFace_bijective (ρ : Equiv.Perm (Fin 4)) : Bijective (flipFace ρ) := by
  have h : flipFace ρ = ρ ∘ flipFace 1 := funext fun e => by
    obtain ⟨_ | _, _ | _⟩ := e <;> simp [flipFace, upperFace, lowerFace]
  rw [h]
  refine ρ.bijective.comp ?_
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide, rfl⟩

/-- Weights on the faces of a flip as weights on the corners opposite. -/
def faceWeight (ρ : Equiv.Perm (Fin 4)) (x : Bool × Bool → ℝ) (m : Fin 4) : ℝ :=
  x ((Equiv.ofBijective _ (flipFace_bijective ρ)).symm m)

theorem faceWeight_flipFace (ρ : Equiv.Perm (Fin 4)) (x : Bool × Bool → ℝ) (e : Bool × Bool) :
    faceWeight ρ x (flipFace ρ e) = x e :=
  congrArg x ((Equiv.ofBijective _ (flipFace_bijective ρ)).symm_apply_apply e)

theorem sum_faceWeight_smul {M : Type*} [AddCommMonoid M] [Module ℝ M] (ρ : Equiv.Perm (Fin 4))
    (x : Bool × Bool → ℝ) (y : Fin 4 → M) :
    ∑ m, faceWeight ρ x m • y m = ∑ e, x e • y (flipFace ρ e) :=
  ((Equiv.ofBijective _ (flipFace_bijective ρ)).sum_comp fun m => faceWeight ρ x m • y m).symm.trans
    (Finset.sum_congr rfl fun e _ => congrArg (· • y _) (faceWeight_flipFace ρ x e))

/-- The end of a leg is the middle of the triangle over its face. -/
theorem legEnd_flipFace {N : ℕ} {W : List (Fin (n - 1) × Bool)}
    {T : Fin N → Stages.Ordered (Vertex n)} {l : List (Flip (Vertex n) N)}
    (hr : Stages.Schedule W T l) (k : Fin l.length) (e : Bool × Bool) :
    legEnd hr k (flipFace l[k.1].order e) = centroid (centres W (hr.depth (k.1 + 1)))
      (bif e.1 then l[k.1].upper e.2 else l[k.1].lower e.2) := by
  obtain ⟨a, b⟩ := e
  cases a <;> exact (centroid_eq_legEnd hr k _ _).symm

/-! ### The two kinds of windows -/

variable {w : List (Fin (n - 1) × Bool)} (k : Fin (bookFlips w).length)

/-- **A window at rest.** -/
theorem exists_restWindow (hk : k.1 < (staticFlips n).length) :
    ∃ s back, (bookFlips w)[k.1] = restFlip s back := by
  simp only [bookFlips, List.getElem_append_left hk]
  exact exists_restFlip (List.getElem_mem hk)

/-- **A window of a letter.** -/
theorem exists_letterWindow (hk : (staticFlips n).length ≤ k.1) :
    ∃ u a v, ∃ j : Fin 9, bookWord w = u ++ a :: v ∧
      k.1 = (staticFlips n).length + (9 * u.length + j.1) := by
  have h : k.1 - (staticFlips n).length < 9 * (bookWord w).length := by
    have := k.isLt
    simp only [bookFlips, List.length_append, Stages.length_wordFlips] at this
    omega
  set p := (k.1 - (staticFlips n).length) / 9
  have hp : p < (bookWord w).length := Nat.div_lt_of_lt_mul h
  refine ⟨(bookWord w).take p, (bookWord w)[p], (bookWord w).drop (p + 1),
    ⟨(k.1 - (staticFlips n).length) % 9, Nat.mod_lt _ (by norm_num)⟩, ?_, ?_⟩
  · rw [List.getElem_cons_drop, List.take_append_drop]
  · rw [List.length_take, min_eq_left hp.le]
    show k.1 = _ + (9 * p + (k.1 - (staticFlips n).length) % 9)
    omega

variable {k}

theorem depth_restWindow (hk : k.1 < (staticFlips n).length) :
    centres (bookWord w) ((bookSchedule w).depth (k.1 + 1)) = Stages.slots n := by
  show centres (bookWord w) (Stages.wordDepth (bookWord w) (k.1 + 1 - (staticFlips n).length)) = _
  rw [Nat.sub_eq_zero_of_le hk, Stages.wordDepth_zero]
  exact funext fun i => Braid.strand_zero _ i

/-- **The rows of a window at rest.** -/
theorem isTabled_restWindow (hk : k.1 < (staticFlips n).length) {s : RestKind n} {back : Bool}
    (hf : (bookFlips w)[k.1] = restFlip s back) :
    IsTabled (bookSchedule w) k s.planIndex (s.planBack back) := by
  have hq : position (centres (bookWord w) ((bookSchedule w).depth (k.1 + 1))) ∘
      (bookFlips w)[k.1].vertex = restCorner s := by
    rw [depth_restWindow hk, hf]
    exact position_restFlip s back
  refine ⟨by rw [hf, restFlip_positive], by rw [hf, heightForm_restFlip],
    fun t ht => by rw [hq]; exact rowDet_rest s back ht, fun j => ?_⟩
  rw [hq]
  exact right_ne_zero_of_mul (depth_rest_pos s j).ne'

variable {u v : List (Fin (n - 1) × Bool)} {a : Fin (n - 1) × Bool} {j : Fin 9}

/-- The flip of a window of a letter and the centres at its depth. -/
theorem letterWindow_eq (hW : bookWord w = u ++ a :: v)
    (hk : k.1 = (staticFlips n).length + (9 * u.length + j.1)) :
    (bookFlips w)[k.1] = ((letterFlips a)[j.1]'(by
        rw [Stages.length_letterFlips]; exact j.isLt)).map
      (Model.rename (Braid.strandPerm u).symm) (Stages.wordIndex u).symm ∧
      centres (bookWord w) ((bookSchedule w).depth (k.1 + 1)) =
        Stages.letterPath a (Stages.turnTime a.2 (j.1 + 1)) ∘ Braid.strandPerm u := by
  have hlen : 9 * u.length + j.1 < (wordFlips (u ++ a :: v)).length := by
    rw [Stages.length_wordFlips, List.length_append, List.length_cons]
    omega
  refine ⟨?_, ?_⟩
  · rw [← Stages.getElem_wordFlips u a v _ hlen]
    refine Option.some_injective _ ?_
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    show (staticFlips n ++ wordFlips (bookWord w))[k.1]? = _
    rw [List.getElem?_append_right (by omega), hW]
    congr 1
    omega
  · show centres (bookWord w)
      (Stages.wordDepth (bookWord w) (k.1 + 1 - (staticFlips n).length)) = _
    rw [hk, show (staticFlips n).length + (9 * u.length + j.1) + 1 - (staticFlips n).length =
      9 * u.length + (j.1 + 1) by omega, hW,
      Stages.wordDepth_append_cons u a v (Nat.succ_pos _) j.isLt,
      Stages.centres_wordStage u a v, add_sub_cancel_left]
    constructor <;> linarith [Stages.turnTime_le_one a.2 (j.1 + 1),
      Stages.turnTime_nonneg a.2 (j.1 + 1)]

/-- The corners of a window of a letter are those of the letter. -/
theorem position_letterWindow (hW : bookWord w = u ++ a :: v)
    (hk : k.1 = (staticFlips n).length + (9 * u.length + j.1)) :
    position (centres (bookWord w) ((bookSchedule w).depth (k.1 + 1))) ∘
        (bookFlips w)[k.1].vertex =
      position (Stages.letterPath a (Stages.turnTime a.2 (j.1 + 1))) ∘
        ((letterFlips a)[j.1]'(by rw [Stages.length_letterFlips]; exact j.isLt)).vertex := by
  obtain ⟨hf, hc⟩ := letterWindow_eq hW hk
  rw [hc, hf]
  funext m
  simp only [Flip.map, comp_apply, Model.position_rename]
  congr 1
  funext i
  simp

/-- **The rows of a window of a letter.** -/
theorem isTabled_letterWindow (hW : bookWord w = u ++ a :: v)
    (hk : k.1 = (staticFlips n).length + (9 * u.length + j.1)) :
    IsTabled (bookSchedule w) k (letterPlace a.2 j) a.2 := by
  obtain ⟨hf, -⟩ := letterWindow_eq hW hk
  have hp : letterPlace a.2 (letterPlace a.2 j) = j := by
    cases a.2 <;> simp [letterPlace, Fin.rev_rev]
  have hlt : (letterPlace a.2 (letterPlace a.2 j)).val < (letterFlips a).length := by
    rw [hp, Stages.length_letterFlips]
    exact j.isLt
  obtain ⟨h₁, h₂, h₃⟩ := letterFlips_plan a.1 a.2 (letterPlace a.2 j) hlt
  simp only [hp] at h₁ h₂ h₃
  have hq := (position_letterWindow hW hk).trans h₁
  refine ⟨by rw [hf]; exact h₃, ?_, fun t ht => by
    rw [hq]; exact rowDet_plan a.1 _ a.2 ht, fun i => ?_⟩
  · rw [hf]
    exact (congrArg heightForm h₂).trans (heightForm_planFlip _ _)
  · rw [hq]
    exact right_ne_zero_of_mul (depth_leg_pos a.1 _ i).ne'

/-- **Every window has the rows of a flip of the table.** -/
theorem exists_isTabled (k : Fin (bookFlips w).length) :
    ∃ kk back, IsTabled (bookSchedule w) k kk back := by
  rcases lt_or_ge k.1 (staticFlips n).length with hk | hk
  · obtain ⟨s, back, hf⟩ := exists_restWindow k hk
    exact ⟨_, _, isTabled_restWindow hk hf⟩
  · obtain ⟨u, a, v, j, hW, hj⟩ := exists_letterWindow k hk
    exact ⟨_, _, isTabled_letterWindow hW hj⟩

/-- **The ends of the legs of a window of a letter** are the lanes of the bend. -/
theorem legEnd_letterWindow (hW : bookWord w = u ++ a :: v)
    (hk : k.1 = (staticFlips n).length + (9 * u.length + j.1)) (e : Bool × Bool) :
    legEnd (bookSchedule w) k (flipFace (bookFlips w)[k.1].order e) =
      Stages.legEnd a.1 a.2 j (Stages.letterDirection a.2 j) e := by
  obtain ⟨hf, hc⟩ := letterWindow_eq hW hk
  have hj : j.1 < (Stages.windowFlips a.2).length := by
    rw [Stages.length_windowFlips]
    exact j.isLt
  have hpath : Stages.letterPath a (Stages.turnTime a.2 (j.1 + 1)) =
      Stages.crossingCentres a.1 (Stages.letterDirection a.2 j) :=
    Stages.centres_letter a.1 a.2 _
  rw [legEnd_flipFace, hc, hf, hpath, Stages.legEnd, Stages.windowFlip]
  obtain ⟨e₁, e₂⟩ := e
  cases e₁ <;>
    simp [centroid, Flip.map, Flip.lower, Flip.upper, Stages.renameTri, letterFlips,
      Model.position_rename, Function.comp_def]

/-! ### The weights -/

/-- The band of a corner: below or above the others at the bottom or at the top. -/
def vertexLevel : Vertex n → ℤ
  | .bottom => -1
  | .top => 1
  | _ => 0

theorem vertexLevel_rename (σ : Equiv.Perm (Fin n)) (x : Vertex n) :
    vertexLevel (Model.rename σ x) = vertexLevel x := by
  cases x <;> rfl

/-- **The bands of the four triangles of a flip**, before it or, for `true`, after it: the corners
at the top less those at the bottom. -/
def flipLevel {N : ℕ} (f : Flip (Vertex n) N) (e : Bool × Bool) : ℤ :=
  ∑ x, vertexLevel ((bif e.1 then f.upper e.2 else f.lower e.2).1 x)

/-- **The weights of the shift in a window**: those of the bands of its four triangles. -/
def bookWeight (w : List (Fin (n - 1) × Bool)) (k : Fin (bookFlips w).length) : Fin 4 → ℝ :=
  faceWeight (bookFlips w)[k.1].order (classWeight (flipLevel (bookFlips w)[k.1]) (bendShare n))

theorem bookWeight_nonneg (k : Fin (bookFlips w).length) (m : Fin 4) : 0 ≤ bookWeight w k m :=
  Stages.classWeight_nonneg _ (Stages.bendShare_pos n).le (Stages.bendShare_le n) _

theorem bookWeight_le (k : Fin (bookFlips w).length) (m : Fin 4) : bookWeight w k m ≤ 1 / 2 :=
  Stages.classWeight_le _ (Stages.bendShare_pos n).le (Stages.bendShare_le n) _

theorem sum_bookWeight (k : Fin (bookFlips w).length) : ∑ m, bookWeight w k m = 1 := by
  have h := sum_faceWeight_smul (bookFlips w)[k.1].order (y := fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  rw [bookWeight, h, Stages.sum_classWeight]

theorem vertexLevel_embed (i : Fin (n - 1)) (x : Stages.Local) :
    vertexLevel (Stages.embed i x) =
      (if x = .top then 1 else 0) - if x = .bot then 1 else 0 := by
  cases x <;> simp [Stages.embed, Stages.gapLeft, Stages.gapRight] <;> (try split_ifs) <;>
    simp [vertexLevel]

/-- A band of a window is read by six corners. -/
theorem sum_vertexLevel_embed (i : Fin (n - 1)) (t : Fin 3 → Stages.Local) :
    ∑ x, vertexLevel (Stages.embed i (t x)) = Stages.levelOf (Stages.twice t) := by
  have twice (a b c : ℤ) : a + b + c + a + b + c = 2 * (a + b + c) := by ring
  have h (u : Stages.Local) :
      Stages.countOf (Stages.twice t) u = 2 * ∑ x, if t x = u then 1 else 0 := by
    rw [Stages.countOf, Fin.sum_univ_six, Fin.sum_univ_three]
    exact twice _ _ _
  simp only [vertexLevel_embed, Finset.sum_sub_distrib, Stages.levelOf, h]
  omega

/-- **The bands at a window of a letter** are those of the bend. -/
theorem flipLevel_letterWindow (hW : bookWord w = u ++ a :: v)
    (hk : k.1 = (staticFlips n).length + (9 * u.length + j.1)) :
    flipLevel (bookFlips w)[k.1] = Stages.endLevel a.2 j := by
  obtain ⟨hf, -⟩ := letterWindow_eq hW hk
  have hj : j.1 < (Stages.windowFlips a.2).length := by
    rw [Stages.length_windowFlips]
    exact j.isLt
  rw [hf]
  funext ⟨e₁, e₂⟩
  rw [Stages.endLevel, Stages.flipEnd, ← sum_vertexLevel_embed a.1]
  cases e₁ <;>
    simp [flipLevel, Flip.map, Flip.lower, Flip.upper, letterFlips, Stages.windowFlip,
      vertexLevel_rename, Function.comp_def]

/-- **The middle of a window of a letter moves to the mean of the bend.** -/
theorem sum_bookWeight_legEnd (hW : bookWord w = u ++ a :: v)
    (hk : k.1 = (staticFlips n).length + (9 * u.length + j.1)) :
    ∑ m, bookWeight w k m • legEnd (bookSchedule w) k m =
      ∑ e, bendWeight a.2 j (bendShare n) e •
        Stages.legEnd a.1 a.2 j (Stages.letterDirection a.2 j) e := by
  rw [bookWeight, sum_faceWeight_smul, flipLevel_letterWindow hW hk]
  exact Finset.sum_congr rfl fun e _ => by rw [legEnd_letterWindow hW hk]; rfl

/-- **The moves stay in the windows** for straightenings near the identity, small ranges and
small corners. -/
theorem exists_bookWindowBounds (w : List (Fin (n - 1) × Bool)) :
    ∃ η > 0, ∃ ε > 0, ∀ S : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      (∀ i, ∀ p ∈ solid, S i p ∈ solid) → (∀ i, ∀ p ∈ solid, ‖S i p - p‖ ≤ η) → ∀ k,
        windowPart (bookSchedule w) S k ⊆ windowRoom (bookSchedule w) k (1 / 10) ∧
        ∀ B : Coordinates.SpiderMove, IsWindowMove (bookSchedule w) k (bookWeight w k) B →
          B.range < ε → B.corner < ε → ∀ r ∈ Icc (0 : ℝ) 1,
            ∀ p ∈ windowPart (bookSchedule w) S k,
              B.apply r p ∈ windowRoom (bookSchedule w) k (1 / 20) ∨ p ∈ B.still :=
  exists_windowBounds _ bookWeight_le sum_bookWeight fun k _ => by
    obtain ⟨_, _, h⟩ := exists_isTabled k
    exact legEnd_im_ne _ (h.depth_ne _)

end Cell

end DefectTQFT.SurgeryHQFT.OpenBook

end
