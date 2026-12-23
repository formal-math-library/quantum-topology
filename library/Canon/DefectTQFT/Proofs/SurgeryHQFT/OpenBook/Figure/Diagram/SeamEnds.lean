/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Drawing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SeamRows

/-!
# The ends of a book at the seam

When a run of the row closes up by the permutation of a word, the centres near the two ends of a
turn stand at the slots, and the faces without a partner are those of the first and of the last
flips at the triangles of the row.  So on the flattened screen they end vertically at the points
of the row, framed towards the viewer, and the slots run from the row to the row.

## Main definitions

* `Cell.EndsAt`: a face ends at a triangle of the row.
* `Cell.endScale`: the scales of the framings at the faces.
* `Cell.seamSlot`: the slots on the screen.

## Main results

* `Cell.exists_seamTime`, `Cell.slot_far`: the slots near the seam.
* `Cell.exists_free_end`, `Cell.exists_slot_end`, `Cell.exists_covered`, `Cell.contDiff_seamSlot`,
  `Cell.seamSlot_mem`: the conditions of `Cell.IsShownBy` at the seam.
-/

open Set Filter Function Topology RibbonGraphB
open scoped ContDiff

universe u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open Coordinates (screen flatScreen columnScreen columnDepth seamPoint seamPlace seamSlope
  viewerScale seamEnd seamBoundary slant straightPos straightScale)
open Model (Vertex centres rename)
open Stages (Ordered Flip Schedule after rowTable slots renameTri PageStrand restPath)

variable {n : ℕ} {W : List (Fin (n - 1) × Bool)}
  {l : List (Flip (Vertex n) (4 * (n + 1)))} (hr : Schedule W (rowTable n) l)

/-- **Near the seam the centres stand at the slots.** -/
theorem exists_seamTime : ∃ δ₀ > 0, ∀ t,
    (t ≤ δ₀ → (centres W ∘ hr.time) t = slots n) ∧
      (1 - δ₀ ≤ t → (centres W ∘ hr.time) t = slots n ∘ Braid.strandPerm W) := by
  obtain ⟨-, -, δ₀, hδ, h₀, h₁⟩ := time_ends hr
  have e : centres W 0 = slots n := funext fun k => Braid.strand_zero W k
  refine ⟨δ₀, hδ, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · rw [comp_apply, h₀ t ht, e]
  · rw [comp_apply, h₁ t ht, centres_length, e]

variable {δ₀ : ℝ} (hδ : ∀ t, (t ≤ δ₀ → (centres W ∘ hr.time) t = slots n) ∧
    (1 - δ₀ ≤ t → (centres W ∘ hr.time) t = slots n ∘ Braid.strandPerm W))

include hδ in
/-- **The seam stands still at the slots.** -/
theorem slot_far {ε' ρ' : ℝ} (hρ' : 0 < ρ') (hε' : 2 * ε' ≤ δ₀)
    (hq : Pairwise fun x y : PageStrand n => 3 * ρ' ≤ |(seamPoint n x).re - (seamPoint n y).re|)
    (k : Fin n) (t : ℝ) : t ∈ Icc (2 * ε') (1 - 2 * ε') ∨
      ∀ i, 2 * ρ' ≤ |(slant (straightPos n ((centres W ∘ hr.time) t k))).re -
        (seamPoint n (.inl i)).re| := by
  by_cases h : t ∈ Icc (2 * ε') (1 - 2 * ε')
  · exact Or.inl h
  refine Or.inr fun i => ?_
  obtain ⟨j, e⟩ : ∃ j, (centres W ∘ hr.time) t k = restPath n (.inr j) := by
    rcases not_and_or.1 h with h | h <;> rw [not_le] at h
    · exact ⟨k, by rw [(hδ t).1 (by linarith)]; rfl⟩
    · exact ⟨Braid.strandPerm W k, by rw [(hδ t).2 (by linarith)]; rfl⟩
  rw [e, ← seamPoint]
  linarith [hq (show (.inr j : PageStrand n) ≠ .inl i by simp)]

/-- The scales of the framings at the faces: towards the viewer at the seam, else one. -/
def endScale (c : ℝ → Fin n → ℂ) {N : ℕ} (l : List (Flip (Vertex n) N)) (ε : ℝ)
    (a : Fin l.length × Fin 4) : ℝ :=
  if partner l a = none then
    viewerScale n (laneFraming (c (faceLevel l ε a)) (faceCorners l[a.1.1] a.2, true))
  else 1

/-! ### The faces at the seam -/

variable (S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) {ε : ℝ}

/-- **A face ends at the triangle `i` of the row**, at the top or at the bottom of the screen. -/
structure EndsAt (δ₀ ε : ℝ) (a : Fin l.length × Fin 4) (top : Bool) (i : Fin (4 * (n + 1))) :
    Prop where
  partner_eq : partner l a = none
  level_eq : faceLevel l ε a = if top then ε else 1 - ε
  dir_eq : (leaves l[a.1.1] a.2 == top) = !(rowTable n i).2
  shape_eq : ∀ s, (if top then s ≤ δ₀ else 1 - δ₀ ≤ s) →
    centroid ((centres W ∘ hr.time) s) (faceCorners l[a.1.1] a.2, true) =
        centroid (slots n) (rowTable n i) ∧
      laneFraming ((centres W ∘ hr.time) s) (faceCorners l[a.1.1] a.2, true) =
        laneFraming (slots n) (rowTable n i)
  mem_support : laneMap (centres W ∘ hr.time) (faceCorners l[a.1.1] a.2)
    (axisPoint (faceLevel l ε a)) ∈ straightSupport hr S

/-- The permutation of the triangles by which the run closes. -/
abbrev ClosesBy (W : List (Fin (n - 1) × Bool)) (l : List (Flip (Vertex n) (4 * (n + 1))))
    (g : Equiv.Perm (Fin (4 * (n + 1)))) : Prop :=
  ∀ x, rowTable n (g x) = renameTri (rename (Braid.strandPerm W)) (after (rowTable n) l x)

variable {g : Equiv.Perm (Fin (4 * (n + 1)))} (hclose : ClosesBy W l g)
  (hε : 0 ≤ ε) (hεl : ε ≤ 1 / (4 * l.length))

include hδ hε hεl in
/-- **The lower face of a first flip ends at its triangle**, at the top of the screen. -/
theorem endsAt_lowerFace {m : Fin l.length} {b : Bool}
    (hfirst : ∀ p (hp : p < l.length) b', p < m.1 → l[p].pair b' ≠ l[m.1].pair b) :
    EndsAt hr S δ₀ ε (m, lowerFace l[m.1].order b) true (l[m.1].pair b) := by
  have hvalid : ∀ m : Fin l.length, l[m.1].Valid (after (rowTable n) (l.take m.1)) :=
    fun m => hr.valid m.2
  have hF : (1 : ℝ) ≤ l.length := Nat.one_le_cast.2 m.pos
  have hp : partner l (m, lowerFace l[m.1].order b) = none := by
    rcases partner_lowerFace hvalid m b with ⟨h, -⟩ | ⟨p, b', hn, -⟩
    · exact h
    · exact absurd hn.2.1.symm (hfirst p p.2 b' hn.1)
  have hlev : faceLevel l ε (m, lowerFace l[m.1].order b) = ε := by
    simp [faceLevel, hp, sense_lowerFace]
  have e : l[m.1].lower b = rowTable n (l[m.1].pair b) := by
    rw [← after_eq_lower hvalid m b (Nat.zero_le _) fun p hp b' _ h => hfirst p hp b' h]
    rfl
  refine ⟨hp, by rw [hlev]; rfl, ?_, fun s hs => ?_, ?_⟩
  · have h := outward_lower (l := l) m b
    rw [e, sense_lowerFace, mul_one] at h
    revert h
    dsimp only
    cases leaves l[m.1] (lowerFace l[m.1].order b) <;> cases (rowTable n (l[m.1].pair b)).2 <;>
      norm_num [outward]
  · have hfc : faceCorners l[m.1] (lowerFace l[m.1].order b) = (rowTable n (l[m.1].pair b)).1 :=
      congrArg Prod.fst e
    dsimp only
    rw [hfc, (hδ s).1 hs]
    exact ⟨rfl, rfl⟩
  · dsimp only
    rw [show faceCorners l[m.1] (lowerFace l[m.1].order b) = (rowTable n (l[m.1].pair b)).1 from
      congrArg Prod.fst e, hlev, axisPoint, laneMap_axis]
    refine Or.inr (mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨l[m.1].pair b, ε, ?_, rfl⟩⟩)
    have hr₀ : MoveBall.rate / 12 ≤ 1 / 600 := by norm_num [MoveBall.rate]
    have hr₁ : (0 : ℝ) ≤ MoveBall.rate / 12 := by norm_num [MoveBall.rate]
    rw [le_div_iff₀ (by positivity)] at hεl
    refine ⟨⟨hε, by nlinarith⟩, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      simp only [Fin.val_zero, Nat.cast_zero, lt_irrefl, false_and, exists_false, if_false]
      nlinarith
    · rw [le_div_iff₀ (by positivity)]
      split_ifs <;> simp only [Fin.val_zero, Nat.cast_zero] <;> nlinarith

include hδ hclose hε hεl in
/-- **The upper face of a last flip ends at the image of its triangle**, at the bottom of the
screen. -/
theorem endsAt_upperFace {m : Fin l.length} {b : Bool}
    (hlast : ∀ p (hp : p < l.length) b', m.1 < p → l[p].pair b' ≠ l[m.1].pair b) :
    EndsAt hr S δ₀ ε (m, upperFace l[m.1].order b) false (g (l[m.1].pair b)) := by
  have hvalid : ∀ m : Fin l.length, l[m.1].Valid (after (rowTable n) (l.take m.1)) :=
    fun m => hr.valid m.2
  have hF : (1 : ℝ) ≤ l.length := Nat.one_le_cast.2 m.pos
  have hp : partner l (m, upperFace l[m.1].order b) = none := by
    rcases partner_upperFace hvalid m b with ⟨h, -⟩ | ⟨p, b', hn, -⟩
    · exact h
    · exact absurd hn.2.1 (hlast p p.2 b' hn.1)
  have hlev : faceLevel l ε (m, upperFace l[m.1].order b) = 1 - ε := by
    simp [faceLevel, hp, sense_upperFace, show (-1 : ℝ) ≠ 1 by norm_num]
  have e : l[m.1].upper b = after (rowTable n) (l.take l.length) (l[m.1].pair b) :=
    (after_eq_upper hvalid m b m.2 le_rfl fun p hp b' h _ => hlast p hp b' h).symm
  have hg := hclose (l[m.1].pair b)
  refine ⟨hp, by rw [hlev]; rfl, ?_, fun s hs => ?_, ?_⟩
  · have h := outward_upper (l := l) m b
    rw [e, sense_upperFace, List.take_length] at h
    rw [hg]
    revert h
    dsimp only [renameTri]
    cases leaves l[m.1] (upperFace l[m.1].order b) <;>
      cases (after (rowTable n) l (l[m.1].pair b)).2 <;> norm_num [outward]
  · have hfc : faceCorners l[m.1] (upperFace l[m.1].order b) =
        (after (rowTable n) l (l[m.1].pair b)).1 := by
      rw [List.take_length] at e
      exact congrArg Prod.fst e
    dsimp only
    rw [hfc, (hδ s).2 hs, hg]
    simp [centroid, laneFraming, renameTri, Model.position_rename]
  · dsimp only
    rw [show faceCorners l[m.1] (upperFace l[m.1].order b) =
        (after (rowTable n) (l.take l.length) (l[m.1].pair b)).1 from congrArg Prod.fst e,
      hlev, axisPoint, laneMap_axis]
    refine Or.inr (mem_iUnion.2 ⟨Fin.last _, mem_iUnion.2 ⟨l[m.1].pair b, 1 - ε, ?_, rfl⟩⟩)
    have hr₀ : MoveBall.rate / 12 ≤ 1 / 600 := by norm_num [MoveBall.rate]
    have hr₁ : (0 : ℝ) ≤ MoveBall.rate / 12 := by norm_num [MoveBall.rate]
    rw [le_div_iff₀ (by positivity)] at hεl
    refine ⟨⟨by nlinarith, by linarith⟩, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      split_ifs <;> simp only [Fin.val_last] <;> nlinarith
    · rw [le_div_iff₀ (by positivity)]
      simp only [Fin.val_last, lt_irrefl, IsEmpty.exists_iff, if_false]
      nlinarith

variable {C : Type u} (col : PageStrand n → C) (obj : Fin l.length → Fin 4 → C)

include hδ hclose hε hεl in
/-- **A face without a partner ends at the row**, in the colour of the row. -/
theorem exists_endsAt
    (hfirst : ∀ (m : Fin l.length) b,
      (∀ p (hp : p < l.length) b', p < m.1 → l[p].pair b' ≠ l[m.1].pair b) →
      obj m (lowerFace l[m.1].order b) = col (.inl (l[m.1].pair b)))
    (hlast : ∀ (m : Fin l.length) b,
      (∀ p (hp : p < l.length) b', m.1 < p → l[p].pair b' ≠ l[m.1].pair b) →
      obj m (upperFace l[m.1].order b) = col (.inl (g (l[m.1].pair b))))
    {a : Fin l.length × Fin 4} (ha : partner l a = none) :
    ∃ top i, EndsAt hr S δ₀ ε a top i ∧ obj a.1 a.2 = col (.inl i) := by
  obtain ⟨m, j⟩ := a
  have hvalid : ∀ m : Fin l.length, l[m.1].Valid (after (rowTable n) (l.take m.1)) :=
    fun m => hr.valid m.2
  rcases eq_lowerFace_or_eq_upperFace l[m.1].order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rcases partner_lowerFace hvalid m b with ⟨-, h⟩ | ⟨p, b', -, hn⟩
    · exact ⟨_, _, endsAt_lowerFace hr hδ S hε hεl h, hfirst m b h⟩
    · simp [hn] at ha
  · rcases partner_upperFace hvalid m b with ⟨-, h⟩ | ⟨p, b', -, hn⟩
    · exact ⟨_, _, endsAt_upperFace hr hδ S hclose hε hεl h, hlast m b h⟩
    · simp [hn] at ha

include hδ hclose hε hεl in
/-- **At every triangle of the row a face ends**, above and below. -/
theorem exists_endsAt_of (hcover : ∀ i, ∃ (m : Fin l.length) (b : Bool), l[m.1].pair b = i)
    (top : Bool) (i : Fin (4 * (n + 1))) : ∃ a, EndsAt hr S δ₀ ε a top i := by
  classical
  cases top
  · obtain ⟨j, rfl⟩ := g.surjective i
    obtain ⟨m₀, b₀, h₀⟩ := hcover j
    obtain ⟨m, ⟨-, b, hb⟩, hmax⟩ := exists_last_of_lt (k := l.length)
      (P := fun p : Fin l.length => ∃ b, l[p.1].pair b = j) ⟨m₀, m₀.2, b₀, h₀⟩
    rw [← hb]
    exact ⟨_, endsAt_upperFace hr hδ S hclose hε hεl fun p hp b' h e =>
      hmax ⟨p, hp⟩ h hp ⟨b', e.trans hb⟩⟩
  · obtain ⟨m₀, b₀, h₀⟩ := hcover i
    obtain ⟨m, ⟨hm, b, hb⟩, hmin⟩ := Nat.findX
      (p := fun p => ∃ (hp : p < l.length) (b : Bool), l[p].pair b = i) ⟨m₀, m₀.2, b₀, h₀⟩
    rw [← hb]
    exact ⟨_, endsAt_lowerFace hr hδ S hε hεl (m := ⟨m, hm⟩) fun p hp b' h e =>
      hmin p h ⟨hp, b', e.trans hb⟩⟩

/-! ### On the flattened screen -/

variable {S} {Bm : Fin l.length → Coordinates.SpiderMove} {M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  (hM : IsMoved hr S Bm M)
  {κ : Type} [Fintype κ] {ε' ρ' η : ℝ} {qc : κ → ℂ} {t₀ : κ → ℝ} {sl : κ → ℝ × ℝ} {ρ v : ℝ}
  (hε'₀ : 0 < ε') (hε'δ : 2 * ε' ≤ δ₀) (hεε' : ε < ε' / 2) (hε'4 : ε' ≤ 1 / 4)
  (hρ' : 0 < ρ') (hη : 0 < η) (hv₀ : 0 < v) (hv : v < 1 / 4)
  (hq : Pairwise fun x y : PageStrand n => 3 * ρ' ≤ |(seamPoint n x).re - (seamPoint n y).re|)
  (hcol : ∀ t x, |columnDepth qc t₀ sl ρ v t x| ≤ 1 / 4 ∧
    ((∃ j : ℤ, |t - j| < 2 * ε') → columnDepth qc t₀ sl ρ v t x = 0))

include hM hε hεl hε'₀ hε'δ hεε' hε'4 hρ' hη hv₀ hv hq hcol in
/-- **A face that ends at the row is shown vertical there**, framed towards the viewer. -/
theorem EndsAt.shown {a : Fin l.length × Fin 4} {top : Bool} {i : Fin (4 * (n + 1))}
    (h : EndsAt hr S δ₀ ε a top i) :
    let G := flatScreen n ε (fun i => seamPoint n (.inl i)) (seamSlope n) ε' ρ' η qc t₀ sl ρ v ∘
      screen n ε ∘ M
    let Λ := laneMap (centres W ∘ hr.time) (faceCorners l[a.1.1] a.2)
    let p := seamPlace n (.inl i)
    G (Λ (axisPoint (faceLevel l ε a))) = (p.1, p.2, RibbonGraphB.level top) ∧
      ∀ᶠ s in 𝓝 (faceLevel l ε a), (G (Λ (axisPoint s))).1 = p.1 ∧
        (G (Λ (axisPoint s))).2.1 = p.2 ∧
        fderiv ℝ G (Λ (axisPoint s))
          (fderiv ℝ Λ (axisPoint s) (endScale (centres W ∘ hr.time) l ε a, 0, 0)) = (1, 0, 0) := by
  intro G Λ p
  set c := centres W ∘ hr.time
  set L := faceLevel l ε a
  set F := laneFraming (slots n) (rowTable n i)
  set G₀ := fun z => flatScreen n ε (fun i => seamPoint n (.inl i)) (seamSlope n) ε' ρ' η qc t₀ sl
    ρ v (screen n ε z) with hG₀
  set j : ℤ := if top then 0 else 1 with hj
  have hne : (1 : ℝ) - 2 * ε ≠ 0 := by linarith
  have hL : |L - j| = ε := by
    rw [show L = _ from h.level_eq, hj]
    cases top <;> simp [abs_of_nonneg hε]
  have hΛ : ∀ s : ℝ, |s - j| < ε' / 2 → Λ (axisPoint s) = toSpace (restPath n (.inl i)) s ∧
      fderiv ℝ Λ (axisPoint s) (1, 0, 0) = toSpace F 0 ∧
      laneFraming (c s) (faceCorners l[a.1.1] a.2, true) = F ∧
      ∀ x, columnDepth qc t₀ sl ρ v s x = 0 := fun s hs => by
    obtain ⟨hs₀, hs₁⟩ := abs_lt.1 hs
    have hs' : if top then s ≤ δ₀ else 1 - δ₀ ≤ s := by
      rw [hj] at hs₀ hs₁
      cases top <;> simp at hs₀ hs₁ ⊢ <;> linarith
    obtain ⟨e₁, e₂⟩ := h.shape_eq s hs'
    refine ⟨?_, ?_, e₂, fun x => (hcol s x).2 ⟨j, by linarith⟩⟩
    · rw [show Λ (axisPoint s) = _ from laneMap_axis c (faceCorners l[a.1.1] a.2, true) s, e₁]
      rfl
    · rw [show fderiv ℝ Λ (axisPoint s) (1, 0, 0) = _ from fderiv_laneMap_fst
        (contDiff_centres_time hr) (faceCorners l[a.1.1] a.2, true) s, e₂]
  have hLj : |L - j| < ε' / 2 := hL ▸ hεε'
  have he : endScale c l ε a = viewerScale n F := by
    rw [endScale, if_pos h.partner_eq, (hΛ L hLj).2.2.1]
  -- the move is the identity about the point
  have hMp : M =ᶠ[𝓝 (Λ (axisPoint L))] id := by
    have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 a.1.pos
    refine hM.eventually_end h.mem_support ?_
    change (l.length : ℝ) * L < _ ∨ _ < l.length * L
    rw [le_div_iff₀ (by positivity)] at hεl
    rw [show L = _ from h.level_eq]
    cases top <;> simp only [if_true, if_false, Bool.false_eq_true]
    · exact Or.inr (by nlinarith)
    · exact Or.inl (by nlinarith)
  have hΛc : Continuous fun s => Λ (axisPoint s) :=
    (contDiff_laneMap (contDiff_centres_time hr) _).continuous.comp (by unfold axisPoint; fun_prop)
  have key : ∀ s : ℝ, |s - j| < ε' / 2 → M =ᶠ[𝓝 (Λ (axisPoint s))] id →
      G (Λ (axisPoint s)) = (p.1, p.2, (1 - ε - s) / (1 - 2 * ε)) ∧
        fderiv ℝ G (Λ (axisPoint s))
          (fderiv ℝ Λ (axisPoint s) (endScale c l ε a, 0, 0)) = (1, 0, 0) := fun s hs hMs => by
    obtain ⟨e₁, e₂, -, e₄⟩ := hΛ s hs
    have hG : G =ᶠ[𝓝 (Λ (axisPoint s))] G₀ := hMs.mono fun z hz => by
      simp only [G, comp_apply, hz, id, G₀]
    obtain ⟨g₁, g₂⟩ := Coordinates.flatScreen_seam (n := n) (ε := ε) (η := η) (qc := qc) (t₀ := t₀)
      (a := sl) (ρ := ρ) (i := i) (p := toSpace (restPath n (.inl i)) s) (j := j)
      hε'₀ hε'4 hρ' hη hv₀ hv hq hne rfl hs e₄
    refine ⟨by rw [hG.eq_of_nhds, e₁]; exact g₁, ?_⟩
    rw [hG.fderiv_eq, show ((endScale c l ε a, 0, 0) : ℝ × ℝ × ℝ) =
      endScale c l ε a • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by simp, map_smul, e₂, he, e₁]
    exact g₂
  refine ⟨?_, ?_⟩
  · rw [(key L hLj hMp).1, show L = _ from h.level_eq]
    cases top <;> simp only [RibbonGraphB.level, if_true, if_false, Bool.false_eq_true,
      Prod.mk.injEq, true_and] <;> rw [div_eq_iff hne] <;> ring
  · filter_upwards [hΛc.continuousAt.eventually hMp.eventuallyEq_nhds,
      ((continuous_id.sub continuous_const).abs.continuousAt (x := L)).eventually_lt
        continuousAt_const hLj] with s hMs hs
    obtain ⟨e₁, e₂⟩ := key s hs hMs
    exact ⟨by rw [e₁], by rw [e₁], e₂⟩

private theorem abs_level_sub {ε : ℝ} (hε : 0 ≤ ε) (top : Bool) :
    |1 - ε - (1 - 2 * ε) * RibbonGraphB.level top - if top then 0 else 1| = ε := by
  cases top <;> simp only [RibbonGraphB.level, if_true, if_false, Bool.false_eq_true]
  · rw [show 1 - ε - (1 - 2 * ε) * 0 - 1 = -ε by ring, abs_neg, abs_of_nonneg hε]
  · rw [show 1 - ε - (1 - 2 * ε) * 1 - 0 = ε by ring, abs_of_nonneg hε]

/-- **The slots on the screen**, run from the bottom to the top. -/
def seamSlot (c : ℝ → Fin n → ℂ) (ε : ℝ) (qc : κ → ℂ) (t₀ : κ → ℝ) (sl : κ → ℝ × ℝ) (ρ v : ℝ)
    (k : Fin n) (s : ℝ) : ℝ × ℝ × ℝ :=
  columnScreen n ε qc t₀ sl ρ v
    (screen n ε (toSpace (c (1 - ε - (1 - 2 * ε) * s) k) (1 - ε - (1 - 2 * ε) * s)))

include hv₀ hv in
/-- The slots are smooth. -/
theorem contDiff_seamSlot (k : Fin n) :
    ContDiff ℝ ∞ (seamSlot (centres W ∘ hr.time) ε qc t₀ sl ρ v k) := by
  have ht : ContDiff ℝ ∞ fun s : ℝ => 1 - ε - (1 - 2 * ε) * s := by fun_prop
  have hc := (contDiff_pi.1 (contDiff_centres_time hr) k).comp ht
  exact (Coordinates.contDiff_columnScreen n ε qc t₀ sl ρ v hv₀ hv).comp
    ((Coordinates.contDiff_screen n ε).comp ((Complex.reCLM.contDiff.comp hc).prodMk
      ((Complex.imCLM.contDiff.comp hc).prodMk ht)))

include hε hεε' hε'4 hcol in
/-- **The slots are inside the cube.** -/
theorem seamSlot_mem (k : Fin n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    seamSlot (centres W ∘ hr.time) ε qc t₀ sl ρ v k s ∈ openCube := by
  set t := 1 - ε - (1 - 2 * ε) * s with ht
  set z := (centres W ∘ hr.time) t k
  have hne : (1 : ℝ) - 2 * ε ≠ 0 := by linarith
  have hcen := Model.isCentres_strand W (hr.time t)
  have hz : z ∈ Coordinates.openHexagon n :=
    Coordinates.mem_openHexagon_of_near hcen (k := k) (by simp [z])
  obtain ⟨-, hY⟩ := Coordinates.screen_mem (n := n) (ε := ε) (p := toSpace z t) hz
  have him : |(straightPos n z).im| ≤ 1 / 16 := by
    have e : (straightPos n z).im = straightScale n * z.im := by
      simp [Coordinates.straightPos_eq]
    have hp := Model.one_lt_peak n
    have hz' : |z.im| ≤ 1 / 2 := hcen.abs_im_le k
    rw [e, abs_mul, abs_of_pos (Coordinates.straightScale_pos n)]
    calc straightScale n * |z.im| ≤ 1 / 8 * (1 / 2) := by
          refine mul_le_mul ?_ hz' (abs_nonneg _) (by norm_num)
          rw [straightScale, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
      _ = 1 / 16 := by norm_num
  obtain ⟨hd₀, hd₁⟩ := abs_le.1 (hcol (1 - ε - (1 - 2 * ε) * (screen n ε (toSpace z t)).2.2)
    (Model.mid n + 3 / 4 * ((screen n ε (toSpace z t)).2.1 - 1 / 2))).1
  obtain ⟨hi₀, hi₁⟩ := abs_le.1 him
  have hH : (screen n ε (toSpace z t)).2.2 = s := by
    show (1 - ε - t) / (1 - 2 * ε) = s
    rw [div_eq_iff hne, ht]
    ring
  have hX : (screen n ε (toSpace z t)).1 = 1 / 2 - (straightPos n z).im := by
    simp [screen, slant, straightPoint, toSpace]
  refine ⟨⟨?_, show (screen n ε (toSpace z t)).2.1 ∈ Ioo (0 : ℝ) 1 from
    ⟨by linarith [hY.1], by linarith [hY.2]⟩⟩, ?_⟩
  · simp only [seamSlot, columnScreen, ← ht]
    rw [hX]
    constructor <;> linarith
  · show (screen n ε (toSpace z t)).2.2 ∈ Ioo (0 : ℝ) 1
    rw [hH]
    exact hs

include hδ hεε' hε'₀ hε'δ hε'4 hcol in
/-- At an end a slot is at the place of a slot of the row. -/
theorem seamSlot_eq (k : Fin n) (top : Bool) {s : ℝ}
    (hs : |1 - ε - (1 - 2 * ε) * s - if top then 0 else 1| < ε' / 2) :
    let p := seamPlace n (.inr (if top then k else Braid.strandPerm W k))
    seamSlot (centres W ∘ hr.time) ε qc t₀ sl ρ v k s = (p.1, p.2, s) := by
  intro p
  set t := 1 - ε - (1 - 2 * ε) * s with ht
  have hne : (1 : ℝ) - 2 * ε ≠ 0 := by linarith
  obtain ⟨hs₀, hs₁⟩ := abs_lt.1 hs
  have hc : (centres W ∘ hr.time) t k =
      restPath n (.inr (if top then k else Braid.strandPerm W k)) := by
    cases top <;> simp only [if_true, if_false, Bool.false_eq_true] at hs₀ hs₁ ⊢
    · rw [(hδ t).2 (by linarith)]
      rfl
    · rw [(hδ t).1 (by linarith)]
      rfl
  set j := if top then k else Braid.strandPerm W k
  have hX : screen n ε (toSpace (restPath n (.inr j)) t) = (p.1, p.2, s) := by
    have h0 : (straightPos n (restPath n (.inr j))).im = 0 := by
      simp [Coordinates.straightPos_eq, restPath, slots]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp [screen, slant, straightPoint, toSpace, p, seamPlace, h0]
    · show (1 - ε - t) / (1 - 2 * ε) = s
      rw [div_eq_iff hne, ht]
      ring
  rw [seamSlot, ← ht, hc, hX, columnScreen]
  refine Prod.ext ?_ rfl
  rw [show 1 - ε - (1 - 2 * ε) * (p.1, p.2, s).2.2 = t from ht.symm,
    (hcol t _).2 ⟨if top then 0 else 1, ?_⟩, add_zero]
  cases top <;> simp only [if_true, if_false, Bool.false_eq_true, Int.cast_zero, Int.cast_one,
    abs_lt] at hs₀ hs₁ ⊢ <;> constructor <;> linarith

include hδ hclose hM hε hεl hε'₀ hε'δ hεε' hε'4 hρ' hη hv₀ hv hq hcol in
/-- **A free face ends vertically at the boundary of the row.** -/
theorem exists_free_end
    (hfirst : ∀ (m : Fin l.length) b,
      (∀ p (hp : p < l.length) b', p < m.1 → l[p].pair b' ≠ l[m.1].pair b) →
      obj m (lowerFace l[m.1].order b) = col (.inl (l[m.1].pair b)))
    (hlast : ∀ (m : Fin l.length) b,
      (∀ p (hp : p < l.length) b', m.1 < p → l[p].pair b' ≠ l[m.1].pair b) →
      obj m (upperFace l[m.1].order b) = col (.inl (g (l[m.1].pair b))))
    {a : Fin l.length × Fin 4} (ha : partner l a = none) :
    let c := centres W ∘ hr.time
    let G := flatScreen n ε (fun i => seamPoint n (.inl i)) (seamSlope n) ε' ρ' η qc t₀ sl ρ v ∘
      screen n ε ∘ M
    let e := endScale c l ε
    ∃ top, ∃ p ∈ (if top then seamBoundary col else seamBoundary col).pts,
      obj a.1 a.2 = p.2.2.1 ∧ p.2.2.2 = (leaves l[a.1.1] a.2 == top) ∧ p.2.1 = (1, 0) ∧
      G (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint (faceLevel l ε a))) =
        (p.1.1, p.1.2, RibbonGraphB.level top) ∧
      ∀ᶠ s in 𝓝 (faceLevel l ε a),
        (G (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint s))).1 = p.1.1 ∧
        (G (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint s))).2.1 = p.1.2 ∧
        fderiv ℝ G (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint s))
          (fderiv ℝ (laneMap c (faceCorners l[a.1.1] a.2)) (axisPoint s) (e a, 0, 0)) =
            (1, 0, 0) := by
  intro c G e
  obtain ⟨top, i, h, hobj⟩ := exists_endsAt hr hδ S hclose hε hεl col obj hfirst hlast ha
  obtain ⟨h₁, h₂⟩ :=
    h.shown hr hε hεl hM hε'₀ hε'δ hεε' hε'4 hρ' hη hv₀ hv hq hcol
  exact ⟨top, seamEnd col (.inl i), by simp [seamBoundary], hobj, h.dir_eq.symm, rfl, h₁, h₂⟩

include hδ hε hεε' hε'₀ hε'δ hε'4 hcol in
/-- **A slot ends vertically at the boundary of the row.** -/
theorem exists_slot_end (hslot : ∀ k, col (.inr (Braid.strandPerm W k)) = col (.inr k))
    (k : Fin n) (top : Bool) :
    ∃ p ∈ (if top then seamBoundary col else seamBoundary col).pts,
      col (.inr k) = p.2.2.1 ∧ p.2.2.2 = false ∧ p.2.1 = (1, 0) ∧
        IsVerticalEnd (seamSlot (centres W ∘ hr.time) ε qc t₀ sl ρ v k) (fun _ => (1, 0, 0))
          top top p.1 (1, 0) := by
  refine ⟨seamEnd col (.inr (if top then k else Braid.strandPerm W k)), by simp [seamBoundary],
    ?_, rfl, rfl, ?_⟩
  · cases top <;> simp [seamEnd, hslot]
  have key : ∀ s : ℝ, |1 - ε - (1 - 2 * ε) * s - if top then 0 else 1| < ε' / 2 →
      seamSlot (centres W ∘ hr.time) ε qc t₀ sl ρ v k s = _ :=
    fun s hs => seamSlot_eq hr hδ hε'₀ hε'δ hεε' hε'4 hcol k top hs
  have h₀ := (abs_level_sub hε top).trans_lt hεε'
  refine ⟨by rw [key _ h₀]; rfl, rfl, nhdsWithin_le_nhds ?_⟩
  have hc : ContinuousAt (fun s : ℝ => |1 - ε - (1 - 2 * ε) * s - if top then 0 else 1|)
      (RibbonGraphB.level top) := by fun_prop
  filter_upwards [hc.eventually_lt continuousAt_const h₀] with s hs
  rw [key s hs]
  exact ⟨rfl, rfl, rfl⟩

include hδ hclose hM hε hεl hε'₀ hε'δ hεε' hε'4 hρ' hη hv₀ hv hq hcol in
/-- **The boundary of the row is covered** by the free faces and the slots. -/
theorem exists_covered (hcover : ∀ i, ∃ (m : Fin l.length) (b : Bool), l[m.1].pair b = i)
    (top : Bool) {p : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (hp : p ∈ (if top then seamBoundary col else seamBoundary col).pts) :
    let c := centres W ∘ hr.time
    let G := flatScreen n ε (fun i => seamPoint n (.inl i)) (seamSlope n) ε' ρ' η qc t₀ sl ρ v ∘
      screen n ε ∘ M
    (∃ a, partner l a = none ∧ G (laneMap c (faceCorners l[a.1.1] a.2)
      (axisPoint (faceLevel l ε a))) = (p.1.1, p.1.2, RibbonGraphB.level top)) ∨
    ∃ k, seamSlot c ε qc t₀ sl ρ v k (RibbonGraphB.level top) =
      (p.1.1, p.1.2, RibbonGraphB.level top) := by
  intro c G
  rw [ite_self] at hp
  obtain ⟨x, rfl⟩ := hp
  rcases x with i | j
  · obtain ⟨a, h⟩ := exists_endsAt_of hr hδ S hclose hε hεl hcover top i
    exact Or.inl ⟨a, h.partner_eq,
      (h.shown hr hε hεl hM hε'₀ hε'δ hεε' hε'4 hρ' hη hv₀ hv hq hcol).1⟩
  · refine Or.inr ⟨if top then j else (Braid.strandPerm W).symm j, ?_⟩
    rw [seamSlot_eq hr hδ hε'₀ hε'δ hεε' hε'4 hcol _ top ((abs_level_sub hε top).trans_lt hεε')]
    cases top <;> simp [seamEnd]

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
