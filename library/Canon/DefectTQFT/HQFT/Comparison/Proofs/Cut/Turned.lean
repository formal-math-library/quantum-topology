/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.FirstFlips
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Quotient
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Book

/-!
# The turned layering of an open book

The gaps of the row are quadrilaterals.  A flip of each before the layering of the book of a word,
and its undoing after it, give a layering whose first stage cuts every gap by a side from the
bottom to the top, broken at the middle of the side across, so that the slits of neighbouring slots
are apart: every slot has a cell of four triangles of its own between two such sides.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.gapFlip`: the flip from a turned gap to a gap.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.gapQuad`: the quadrilateral of a gap on the page.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.turnedLayering`: the turned layering.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.segmentTriangles`: the triangles of neighbouring slots.

## Main results

* `turnedLayering_gap`, `turnedLayering_of_notGap`: the first stage.
* `turnedLayering_middle`: the middle stages are those of the layering of the book.
-/

open Set Function Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {n : ℕ}

/-- The monodromy is a bijection of the page. -/
theorem bijective_pageMonodromy (w : List (Fin (n - 1) × Bool)) : Bijective (pageMonodromy w) := by
  refine ⟨pageMonodromy_injective w,
    fun p => ⟨⟨turnInv w w.length p, ?_⟩, Subtype.ext (turn_turnInv w _ _)⟩⟩
  refine (monodromy_mem_page_iff (w := w)).1 ?_
  rw [monodromy, turn_turnInv]
  exact p.2

namespace Stages

open Model (Vertex rimEdges weight spread)

/-! ### The flip of a gap -/

/-- The corners of a gap in increasing order. -/
def gapCorners (g : Fin (n + 1)) : Fin 4 → Vertex n :=
  ![.bottom, gapRight g, gapLeft g, .top]

/-- The places of the corners of a gap round it, the side from the bottom to the top removed. -/
def turnOrder : Equiv.Perm (Fin 4) :=
  ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩

/-- **The flip from a turned gap to the gap of the row.** -/
def gapFlip (g : Fin (n + 1)) : Flip (Vertex n) (4 * (n + 1)) :=
  quadFlip (.inr (.inl (g, true))) (.inr (.inl (g, false))) (gapCorners g) turnOrder false

/-- The diagonals of a turned gap halve each other. -/
def evenRatios : Ratios where
  coeff _ := 1 / 2
  pos _ := by norm_num
  sum₀ := by norm_num
  sum₁ := by norm_num

theorem gapFlip_pair_injective :
    Injective fun x : Fin (n + 1) × Bool => (gapFlip x.1).pair x.2 := by
  rintro ⟨g, b⟩ ⟨g', b'⟩ h
  have h' := (number n).injective h
  cases b <;> cases b' <;> simp_all

/-- After the flip a gap has the triangles of the row. -/
theorem rowTable_gapFlip (g : Fin (n + 1)) (b : Bool) :
    rowTable n ((gapFlip g).pair b) = (gapFlip g).upper b := by
  cases b <;> refine (rowTable_number _).trans (Prod.ext (funext fun l => ?_) ?_)
  all_goals first | rfl | (fin_cases l <;> rfl)

theorem gapCorners_injective (g : Fin (n + 1)) : Injective (gapCorners g) := by
  intro x y e
  fin_cases x <;> fin_cases y <;> simp [gapCorners, gapLeft, gapRight] at e ⊢ <;> split_ifs at e

/-- The two ends across a gap are no slit. -/
theorem not_slit_gap (g : Fin (n + 1)) (k : Fin n) :
    ¬ ((Vertex.leftEnd k = gapRight g ∨ Vertex.leftEnd k = gapLeft g) ∧
      (Vertex.rightEnd k = gapRight g ∨ Vertex.rightEnd k = gapLeft g)) := by
  rintro ⟨h₁, h₂⟩
  simp only [gapLeft, gapRight] at h₁ h₂
  split_ifs at h₁ h₂ with a b <;> simp [Fin.ext_iff] at h₁ h₂
  all_goals
    have : g.val ≠ 0 := fun e => ‹¬g = 0› (Fin.ext e)
    omega

/-- The two ends across a gap are no edge of the rim. -/
theorem not_rim_gap (g : Fin (n + 1)) {e : Vertex n × Vertex n} (he : e ∈ rimEdges n) :
    ¬ ((gapRight g = e.1 ∨ gapRight g = e.2) ∧ (gapLeft g = e.1 ∨ gapLeft g = e.2)) := by
  rintro ⟨h₁, h₂⟩
  simp only [rimEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [gapLeft, gapRight] at h₁ h₂ <;>
    split_ifs at h₁ h₂ <;> simp at h₁ h₂

/-- The right end across a gap is a left end of a slit or the right lower corner. -/
theorem gapRight_cases (g : Fin (n + 1)) : (g = Fin.last n ∧ gapRight g = .rightDown) ∨
    ∃ k : Fin n, g = k.castSucc ∧ gapRight g = .leftEnd k := by
  unfold gapRight
  split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨_, (Fin.castSucc_castPred g h).symm, rfl⟩

/-- The left end across a gap is a right end of a slit or the left upper corner. -/
theorem gapLeft_cases (g : Fin (n + 1)) : (g = 0 ∧ gapLeft g = .leftUp) ∨
    ∃ k : Fin n, g = k.succ ∧ gapLeft g = .rightEnd k := by
  unfold gapLeft
  split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨_, (Fin.succ_pred g h).symm, rfl⟩

/-- Only the triangles of a gap have both ends across it. -/
theorem eq_gap_of_corners (g : Fin (n + 1)) {x : Index n} (hR : gapRight g ∈ range (row x))
    (hL : gapLeft g ∈ range (row x)) : ∃ b, x = .inr (.inl (g, b)) := by
  rcases x with ⟨k, c⟩ | ⟨g', c⟩ | c
  · exfalso
    have h : ∀ u ∈ range (row (.inl (k, c))),
        u = .bottom ∨ u = .top ∨ u = .leftEnd k ∨ u = .rightEnd k := by
      rintro _ ⟨l, rfl⟩
      cases c <;> fin_cases l <;> simp [row]
    rcases gapRight_cases g with ⟨-, e⟩ | ⟨j, hj, e⟩ <;>
      rcases gapLeft_cases g with ⟨-, e'⟩ | ⟨i, hi, e'⟩
    all_goals
      have hR := h _ hR
      have hL := h _ hL
      simp [e, e'] at hR hL
    subst hR hL
    exact not_slit_gap g _ ⟨Or.inl e.symm, Or.inr e'.symm⟩
  · refine ⟨c, ?_⟩
    have h : ∀ u ∈ range (row (.inr (.inl (g', c)))),
        u = .bottom ∨ u = .top ∨ u = gapLeft g' ∨ u = gapRight g' := by
      rintro _ ⟨l, rfl⟩
      cases c <;> fin_cases l <;> simp [row]
    suffices g' = g by rw [this]
    have hR := h _ hR
    rcases gapRight_cases g with ⟨hg, e⟩ | ⟨j, hg, e⟩ <;>
      rcases gapRight_cases g' with ⟨hg', e'⟩ | ⟨j', hg', e'⟩ <;>
      rcases gapLeft_cases g' with ⟨-, e''⟩ | ⟨i', -, e''⟩
    all_goals simp [e, e', e''] at hR
    all_goals first | exact hg'.trans hg.symm | (subst hR; exact hg'.trans hg.symm)
  · exfalso
    have h : ∀ u ∈ range (row (.inr (.inr c) : Index n)), u = .bottom ∨ u = .leftUp ∨
        u = .leftDown ∨ u = .rightDown ∨ u = .rightUp ∨ u = .top := by
      rintro _ ⟨l, rfl⟩
      cases c <;> fin_cases l <;> simp [row]
    rcases gapRight_cases g with ⟨hg, e⟩ | ⟨j, -, e⟩
    · rcases gapLeft_cases g with ⟨-, e'⟩ | ⟨i, -, e'⟩
      · rw [e] at hR
        rw [e'] at hL
        obtain ⟨l, hl⟩ := hR
        obtain ⟨l', hl'⟩ := hL
        cases c <;> fin_cases l <;> fin_cases l' <;> simp [row] at hl hl'
      · simpa [e'] using h _ hL
    · simpa [e] using h _ hR

/-! ### The first stage of the book -/

variable (w : List (Fin (n - 1) × Bool))

/-- The corners of the row in increasing order. -/
abbrev rowCorners (n : ℕ) : Fin (4 * (n + 1)) → Fin 3 → Vertex n :=
  fun i => (rowTable n i).1

/-- A renumbering of the corners keeps the weights. -/
theorem weight_anticlockwise (i : Fin (4 * (n + 1))) (q : stdSimplex ℝ (Fin 3)) :
    weight (fun j => anticlockwise (rowTable n j)) i
        (stdSimplex.map (turnover (rowTable n i).2) q) = weight (rowCorners n) i q := by
  funext u
  have e : ∀ (t : Fin (4 * (n + 1)) → Fin 3 → Vertex n) q', weight t i q' u =
      ∑ l, (q' : stdSimplex ℝ (Fin 3)) l • if t i l = u then (1 : ℝ) else 0 := fun t q' =>
    Finset.sum_congr rfl fun l _ => by split <;> simp
  rw [e, e, Model.sum_map_smul (turnover (rowTable n i).2) q
    fun l => if anticlockwise (rowTable n i) l = u then (1 : ℝ) else 0]
  simp only [anticlockwise_turnover]

/-- A triangle of the first stage of the book. -/
theorem tri_zero_eq (i : Fin (4 * (n + 1))) (q : stdSimplex ℝ (Fin 3)) :
    (bookSchedule w).tri 0 i q = Model.stage ((bookSchedule w).isStage_start (Nat.zero_le _)) i
      (stdSimplex.map (turnover (rowTable n i).2) q) := by
  exact ((bookSchedule w).motion_zero (1, (bookSchedule w).tri 0 i q)).symm.trans
    ((bookSchedule w).motion_tri (Nat.zero_le _) i q)

/-- **Points of the first stage are one only with the same weights.** -/
theorem weight_eq_of_tri_eq {i j : Fin (4 * (n + 1))} {q q' : stdSimplex ℝ (Fin 3)}
    (h : (bookSchedule w).tri 0 i q = (bookSchedule w).tri 0 j q') :
    weight (rowCorners n) i q = weight (rowCorners n) j q' := by
  rw [tri_zero_eq, tri_zero_eq] at h
  rw [← weight_anticlockwise i q, ← weight_anticlockwise j q']
  exact ((Model.stage_eq_iff _ _ _ _ _).1 h).1

/-- Points of the first stage with the same weights are one off the slits. -/
theorem tri_eq_of_weight_eq {i j : Fin (4 * (n + 1))} {q q' : stdSimplex ℝ (Fin 3)}
    (h : weight (rowCorners n) i q = weight (rowCorners n) j q')
    (hs : ∀ k, weight (rowCorners n) i q (.leftEnd k) = 0 ∨
      weight (rowCorners n) i q (.rightEnd k) = 0) :
    (bookSchedule w).tri 0 i q = (bookSchedule w).tri 0 j q' := by
  rw [tri_zero_eq, tri_zero_eq]
  refine (Model.stage_eq_iff _ _ _ _ _).2 ⟨?_, fun k hk => ?_⟩
  · exact (weight_anticlockwise i q).trans (h.trans (weight_anticlockwise j q').symm)
  · rcases hs k with h₀ | h₀
    · exact absurd ((congrFun (weight_anticlockwise i q) _).trans h₀) hk.2.1
    · exact absurd ((congrFun (weight_anticlockwise i q) _).trans h₀) hk.2.2

/-- A point of the first stage is off the boundary if its weights are not on the rim or a slit. -/
theorem tri_mem_innerPage {i : Fin (4 * (n + 1))} {q : stdSimplex ℝ (Fin 3)}
    (hrim : ∀ e ∈ rimEdges n,
      weight (rowCorners n) i q e.1 + weight (rowCorners n) i q e.2 ≠ 1)
    (hslit : ∀ k, weight (rowCorners n) i q (.leftEnd k) +
      weight (rowCorners n) i q (.rightEnd k) ≠ 1) :
    (bookSchedule w).tri 0 i q ∈ innerPage n := by
  rw [tri_zero_eq]
  by_contra hn
  have ew := weight_anticlockwise i q
  rcases (Model.isBound_iff_notMem ((bookSchedule w).isStage_start (Nat.zero_le _)) i
    (stdSimplex.map (turnover (rowTable n i).2) q)).2 hn with ⟨e, he, h⟩ | ⟨k, h⟩
  · exact hrim e he (by rw [← ew]; exact h)
  · exact hslit k (by rw [← ew]; exact h)

/-! ### The quadrilateral of a gap on the page -/

/-- The weights of a point of a gap are its coordinates in the quadrilateral. -/
theorem weight_gap (g : Fin (n + 1)) (b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    weight (rowCorners n) ((gapFlip g).pair b) q =
      spread (gapCorners g) (stdSimplex.map (upperFace turnOrder b).succAbove q) := by
  have h := Model.weight_face (tri := rowCorners n) (v := gapCorners g) (i := (gapFlip g).pair b)
    (σ := 1) (a := upperFace turnOrder b) (fun l => by
      show (rowTable n ((gapFlip g).pair b)).1 l = _
      rw [rowTable_gapFlip]
      rfl) q
  rwa [show stdSimplex.map (⇑(1 : Equiv.Perm (Fin 3))) q = q from stdSimplex.map_id_apply q] at h

/-- Inside a gap the weights at its two ends across are positive. -/
theorem weight_gap_pos {g : Fin (n + 1)} {b : Bool} {q : stdSimplex ℝ (Fin 3)}
    (h : proj turnOrder evenRatios (stdSimplex.map (upperFace turnOrder b).succAbove q) ∈
      innerSquare) :
    0 < weight (rowCorners n) ((gapFlip g).pair b) q (gapRight g) ∧
      0 < weight (rowCorners n) ((gapFlip g).pair b) q (gapLeft g) := by
  rw [proj_mem_innerSquare, Model.highWeight_face, add_zero, lowWeight, lt_min_iff] at h
  set y := stdSimplex.map (upperFace turnOrder b).succAbove q
  have h' : ∀ m, 0 < y m → 0 < weight (rowCorners n) ((gapFlip g).pair b) q (gapCorners g m) :=
    fun m hm => by rwa [weight_gap, Model.spread_apply (gapCorners_injective g)]
  refine ⟨h' 1 ?_, h' 2 ?_⟩
  · exact (div_pos_iff_of_pos_right (evenRatios.pos 2)).1 h.2
  · exact (div_pos_iff_of_pos_right (evenRatios.pos 0)).1 h.1

/-- A point of the upper faces is known from its projection. -/
theorem eq_of_proj_upperFace_eq {ρ : Equiv.Perm (Fin 4)} {r : Ratios} {b b' : Bool}
    {q q' : stdSimplex ℝ (Fin 3)}
    (e : proj ρ r (stdSimplex.map (upperFace ρ b).succAbove q) =
      proj ρ r (stdSimplex.map (upperFace ρ b').succAbove q')) :
    stdSimplex.map (upperFace ρ b).succAbove q = stdSimplex.map (upperFace ρ b').succAbove q' := by
  refine Model.eq_of_proj_eq_of_weight e ?_
  have h : ∀ y,
      |(proj ρ r y).1.1| + |(proj ρ r y).1.2| = 1 - (lowWeight ρ r y + highWeight ρ r y) :=
    abs_add_abs_proj ρ r
  have h₁ := h (stdSimplex.map (upperFace ρ b).succAbove q)
  have h₂ := h (stdSimplex.map (upperFace ρ b').succAbove q')
  rw [Model.highWeight_face, add_zero] at h₁ h₂
  rw [e] at h₁
  linarith

/-- **The identifications of the triangles of a gap.** -/
theorem tri_gap_eq (g : Fin (n + 1)) {b b' : Bool} {q q' : stdSimplex ℝ (Fin 3)}
    (e : proj turnOrder evenRatios (stdSimplex.map (upperFace turnOrder b).succAbove q) =
      proj turnOrder evenRatios (stdSimplex.map (upperFace turnOrder b').succAbove q')) :
    (bookSchedule w).tri 0 ((gapFlip g).pair b) q =
      (bookSchedule w).tri 0 ((gapFlip g).pair b') q' := by
  have hy := eq_of_proj_upperFace_eq e
  by_cases hb : b = b'
  · subst hb
    refine congrArg (fun q => (bookSchedule w).tri 0 ((gapFlip g).pair b) q) ?_
    exact stdSimplex.ext (funext fun l =>
      ((stdSimplex.map_succAbove_apply _ q l).symm.trans
        (congrArg (fun y : stdSimplex ℝ (Fin 4) => y ((upperFace turnOrder b).succAbove l))
          hy)).trans (stdSimplex.map_succAbove_apply _ q' l))
  refine tri_eq_of_weight_eq w (by rw [weight_gap, weight_gap, hy]) fun k => ?_
  by_contra hne
  push Not at hne
  set y := stdSimplex.map (upperFace turnOrder b).succAbove q
  have z₁ : y (upperFace turnOrder b) = 0 := Model.map_succAbove_apply_self _ _
  have z₂ : y (upperFace turnOrder b') = 0 := by
    rw [hy]
    exact Model.map_succAbove_apply_self _ _
  have z : y 0 = 0 ∧ y 3 = 0 := by
    cases b <;> cases b' <;>
      first | exact absurd rfl hb | exact ⟨z₁, z₂⟩ | exact ⟨z₂, z₁⟩
  have supp : ∀ u, weight (rowCorners n) ((gapFlip g).pair b) q u ≠ 0 →
      u = gapRight g ∨ u = gapLeft g := fun u hu => by
    rw [weight_gap, spread, Fin.sum_univ_four, z.1, z.2, zero_smul, zero_smul, zero_add,
      add_zero] at hu
    by_contra hn
    push Not at hn
    rw [show gapCorners g 1 = gapRight g from rfl, show gapCorners g 2 = gapLeft g from rfl,
      if_neg (Ne.symm hn.1), if_neg (Ne.symm hn.2), smul_zero, smul_zero, add_zero] at hu
    exact hu rfl
  exact not_slit_gap g k ⟨supp _ hne.1, supp _ hne.2⟩

/-- The two triangles of a gap make one map of the square. -/
theorem exists_gapQuad (g : Fin (n + 1)) : ∃ Q : C(Square, page n), ∀ b q,
    (bookSchedule w).tri 0 ((gapFlip g).pair b) q =
      Q (proj turnOrder evenRatios (stdSimplex.map (upperFace turnOrder b).succAbove q)) := by
  have hP : Continuous fun x : Bool × stdSimplex ℝ (Fin 3) =>
      proj turnOrder evenRatios (stdSimplex.map (upperFace turnOrder x.1).succAbove x.2) :=
    continuous_prod_of_discrete_left.2 fun b => by
      exact (continuous_proj turnOrder evenRatios).comp
        (stdSimplex.continuous_map (upperFace turnOrder b).succAbove)
  have hG : Continuous fun x : Bool × stdSimplex ℝ (Fin 3) =>
      (bookSchedule w).tri 0 ((gapFlip g).pair x.1) x.2 :=
    continuous_prod_of_discrete_left.2 fun b =>
      ((bookSchedule w).tri 0 ((gapFlip g).pair b)).continuous
  let f : C(Bool × stdSimplex ℝ (Fin 3), Square) := ⟨_, hP⟩
  let G : C(Bool × stdSimplex ℝ (Fin 3), page n) := ⟨_, hG⟩
  have hq : IsQuotientMap f := f.continuous.isClosedMap.isQuotientMap f.continuous fun x => by
    obtain ⟨b, q, e⟩ := Model.exists_proj_upperFace turnOrder evenRatios x
    exact ⟨(b, q), e⟩
  have hfac : FactorsThrough G f := fun x x' e =>
    tri_gap_eq w g (b := x.1) (b' := x'.1) (q := x.2) (q' := x'.2) e
  exact ⟨hq.lift G hfac, fun b q => (DFunLike.congr_fun (hq.lift_comp G hfac) (b, q)).symm⟩

variable {w} in
/-- **A gap of the row is a quadrilateral on the page**, apart from the other triangles. -/
theorem gap_isQuad {g : Fin (n + 1)} {Q : C(Square, page n)} (hQ : ∀ b q,
    (bookSchedule w).tri 0 ((gapFlip g).pair b) q =
      Q (proj turnOrder evenRatios (stdSimplex.map (upperFace turnOrder b).succAbove q))) :
    Injective Q ∧ (∀ x ∈ innerSquare, Q x ∈ innerPage n) ∧
      ∀ i, (∀ b, (gapFlip g).pair b ≠ i) → ∀ q,
        (bookSchedule w).tri 0 i q ∉ Q '' innerSquare := by
  have hne : gapRight g ≠ gapLeft g :=
    (gapCorners_injective g).ne (show (1 : Fin 4) ≠ 2 by decide)
  refine ⟨fun x x' e => ?_, fun x hx => ?_, fun i hi q ⟨x, hx, e⟩ => ?_⟩
  · obtain ⟨b, q, rfl⟩ := Model.exists_proj_upperFace turnOrder evenRatios x
    obtain ⟨b', q', rfl⟩ := Model.exists_proj_upperFace turnOrder evenRatios x'
    rw [← hQ, ← hQ] at e
    have hw := weight_eq_of_tri_eq w e
    rw [weight_gap, weight_gap] at hw
    exact congrArg _ (stdSimplex.ext (funext fun m => by
      rw [← Model.spread_apply (gapCorners_injective g) _ m, hw,
        Model.spread_apply (gapCorners_injective g)]))
  · obtain ⟨b, q, rfl⟩ := Model.exists_proj_upperFace turnOrder evenRatios x
    obtain ⟨hR, hL⟩ := weight_gap_pos (g := g) hx
    rw [← hQ]
    refine tri_mem_innerPage w (fun e he h => ?_) fun k h => ?_
    · exact not_rim_gap g he
        ⟨Model.eq_or_eq_of_onEdge (Model.ne_of_mem_rimEdges he) h hR.ne',
          Model.eq_or_eq_of_onEdge (Model.ne_of_mem_rimEdges he) h hL.ne'⟩
    · have a := Model.eq_or_eq_of_onEdge (show Vertex.leftEnd k ≠ .rightEnd k by simp) h hR.ne'
      have c := Model.eq_or_eq_of_onEdge (show Vertex.leftEnd k ≠ .rightEnd k by simp) h hL.ne'
      rcases a with a | a <;> rcases c with c | c
      · exact hne (a.trans c.symm)
      · exact not_slit_gap g k ⟨Or.inl a.symm, Or.inr c.symm⟩
      · exact not_slit_gap g k ⟨Or.inr c.symm, Or.inl a.symm⟩
      · exact hne (a.trans c.symm)
  · obtain ⟨b, q', rfl⟩ := Model.exists_proj_upperFace turnOrder evenRatios x
    obtain ⟨hR, hL⟩ := weight_gap_pos (g := g) hx
    rw [← hQ] at e
    rw [weight_eq_of_tri_eq w e] at hR hL
    obtain ⟨l, hl, -⟩ := Model.exists_corner hR.ne'
    obtain ⟨l', hl', -⟩ := Model.exists_corner hL.ne'
    obtain ⟨c, hc⟩ := eq_gap_of_corners g (x := (number n).symm i) ⟨_, hl⟩ ⟨_, hl'⟩
    have hi' : number n (.inr (.inl (g, c))) = i := by rw [← hc, Equiv.apply_symm_apply]
    cases c
    · exact hi true hi'
    · exact hi false hi'

/-- **The quadrilateral of a gap on the page.** -/
def gapQuad (g : Fin (n + 1)) : C(Square, page n) :=
  (exists_gapQuad w g).choose

theorem gapQuad_spec (g : Fin (n + 1)) : Injective (gapQuad w g) ∧
    (∀ x ∈ innerSquare, gapQuad w g x ∈ innerPage n) ∧
    (∀ b q, (bookSchedule w).tri 0 ((gapFlip g).pair b) q =
      gapQuad w g (proj turnOrder evenRatios
        (stdSimplex.map (upperFace turnOrder b).succAbove q))) ∧
    ∀ i, (∀ b, (gapFlip g).pair b ≠ i) → ∀ q,
      (bookSchedule w).tri 0 i q ∉ gapQuad w g '' innerSquare :=
  have h := (exists_gapQuad w g).choose_spec
  ⟨(gap_isQuad h).1, (gap_isQuad h).2.1, h, (gap_isQuad h).2.2⟩

/-! ### The layering -/

/-- The turns of all gaps, as flips onto the first stage of the book. -/
def turnFlips : (bookLayering w).FirstFlips (n + 1) where
  pair g := (gapFlip g).pair
  order _ := turnOrder
  ratios _ := evenRatios
  positive _ := false
  quad := gapQuad w
  pair_injective := gapFlip_pair_injective
  tri_upper g b q := (gapQuad_spec w g).2.2.1 b q
  rising_upper g b := congrArg Prod.snd (rowTable_gapFlip g b)
  quad_eq g _ _ _ e := (gapQuad_spec w g).1 e
  quad_mem g := (gapQuad_spec w g).2.1
  notMem g := (gapQuad_spec w g).2.2.2

/-- The monodromy after the isotopy of the book, as a homeomorphism. -/
def bookHomeomorph : page n ≃ₜ page n :=
  ((bookSchedule w).isFixedIsotopy_isotopy.homeomorph 1).trans
    ((continuous_pageMonodromy w).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ (bijective_pageMonodromy w)))

theorem bookHomeomorph_apply (p : page n) :
    pageMonodromy w ((bookSchedule w).isotopy (1, p)) = bookHomeomorph w p :=
  rfl

/-- **The turned layering**: the gaps turned to the row, the layering of the book, the gaps
turned back through the monodromy. -/
def turnedLayering :
    Layering (page n) (innerPage n) fun p =>
      pageMonodromy w ((bookSchedule w).isotopy (1, p)) :=
  (turnFlips w).layering ((bookSchedule w).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph w)
    (bookHomeomorph_apply w) fun p =>
      (Model.pageMonodromy_mem_innerPage_iff w _).trans
        ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p)

/-- **A turned gap in the first stage**: half of its quadrilateral on either side of the side from
the bottom to the top, of the sign of the flip. -/
theorem turnedLayering_gap (g : Fin (n + 1)) (b : Bool) :
    (∀ q, (turnedLayering w).tri 0 ((gapFlip g).pair b) q = gapQuad w g
        (proj turnOrder evenRatios (stdSimplex.map (lowerFace turnOrder b).succAbove q))) ∧
      (turnedLayering w).rising 0 ((gapFlip g).pair b) = ((gapFlip g).lower b).2 := by
  obtain ⟨a, a'⟩ := (turnFlips w).stage_first (bookHomeomorph w)
    (Nat.zero_le _) ((gapFlip g).pair b)
  obtain ⟨c, c'⟩ := (turnFlips w).mixed_pair
    (P := fun h : Fin (n + 1) => 0 ≤ (h : ℕ)) b (Nat.zero_le g.val)
  exact ⟨fun q => by
      show (turnFlips w).stage (bookHomeomorph w) 0 _ q = _
      rw [a]
      exact congrArg (fun t : C(stdSimplex ℝ (Fin 3), page n) => t q) c,
    a'.trans c'⟩

/-- Off the gaps the first stage is that of the book. -/
theorem turnedLayering_of_notGap {i : Fin (4 * (n + 1))} (h : ∀ g b, (gapFlip g).pair b ≠ i) :
    (turnedLayering w).tri 0 i = (bookLayering w).tri 0 i ∧
      (turnedLayering w).rising 0 i = (rowTable n i).2 := by
  obtain ⟨a, a'⟩ := (turnFlips w).stage_first (bookHomeomorph w) (Nat.zero_le _) i
  obtain ⟨c, c'⟩ := (turnFlips w).mixed_of_notMem (P := fun h : Fin (n + 1) => 0 ≤ (h : ℕ))
    (i := i) fun g b _ => h g b
  exact ⟨a.trans c, a'.trans c'⟩

/-- **The middle stages are those of the book.** -/
theorem turnedLayering_middle {k : ℕ} (hk : k ≤ (bookLayering w).flips) (i : Fin (4 * (n + 1))) :
    (turnedLayering w).tri (n + 1 + k) i = (bookLayering w).tri k i ∧
      (turnedLayering w).rising (n + 1 + k) i = (bookLayering w).rising k i :=
  (turnFlips w).stage_middle (bookHomeomorph w) hk i

/-! ### The triangles of neighbouring slots -/

/-- The four triangles of a slot in the turned stage: two at its slit and the halves of the gaps
on either side of it. -/
def slotCell (k : Fin n) : Finset (Index n) :=
  {.inl (k, false), .inl (k, true), .inr (.inl (k.castSucc, true)), .inr (.inl (k.succ, false))}

/-- **The triangles of the `r` slots from `p` on.** -/
def segmentTriangles (n p r : ℕ) : Finset (Fin (4 * (n + 1))) :=
  ((Finset.univ.filter fun k : Fin n => p ≤ k ∧ (k : ℕ) < p + r).biUnion slotCell).map
    (number n).toEmbedding

end Stages

end DefectTQFT.SurgeryHQFT.OpenBook

end
