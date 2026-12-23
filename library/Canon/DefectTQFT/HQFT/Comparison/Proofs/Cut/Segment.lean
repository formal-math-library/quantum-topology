/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Turned

/-!
# The segments of the turned stage

A turned gap is folded onto the gap of the row, the side from the bottom to the top going through
the middle of the side across.  Neighbouring slots so have a region of the page of their own, open
in the page, that is the part outside the other triangles.  It contains the rectangle about these
slots and meets the boundary of the page only on their circles.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.foldCoords`: the fold of a turned gap.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.segmentOpen`: the region of neighbouring slots.

## Main results

* `tri_mem_segmentOpen_iff`: its open triangles.
* `mem_segmentOpen_of_rect`: the rectangle about the slots lies in it.
* `exists_circle_of_mem_segmentOpen`: its points of the boundary.
-/

open Set Function Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model (Vertex rimEdges weight spread position point push straighten mid halfWide peak slitDir)

variable {n : ℕ}

/-! ### The fold of a turned gap -/

/-- The point of the gap over which a point of the tetrahedron of its turn lies. -/
def foldCoords (y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨![y 0 - min (y 0) (y 3), y 1 + min (y 0) (y 3), y 2 + min (y 0) (y 3), y 3 - min (y 0) (y 3)],
    fun m => by
      have h₀ : 0 ≤ min (y 0) (y 3) := le_min (y.2.1 0) (y.2.1 3)
      fin_cases m
      · exact sub_nonneg.2 (min_le_left _ _)
      · exact add_nonneg (y.2.1 1) h₀
      · exact add_nonneg (y.2.1 2) h₀
      · exact sub_nonneg.2 (min_le_right _ _), by
      have h : y 0 + y 1 + y 2 + y 3 = 1 := (Fin.sum_univ_four _).symm.trans y.2.2
      simp [Fin.sum_univ_four]
      linarith⟩

theorem foldCoords_apply (y : stdSimplex ℝ (Fin 4)) :
    foldCoords y 0 = y 0 - min (y 0) (y 3) ∧ foldCoords y 1 = y 1 + min (y 0) (y 3) ∧
      foldCoords y 2 = y 2 + min (y 0) (y 3) ∧ foldCoords y 3 = y 3 - min (y 0) (y 3) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The fold keeps the projection. -/
theorem proj_foldCoords (y : stdSimplex ℝ (Fin 4)) :
    proj turnOrder evenRatios (foldCoords y) = proj turnOrder evenRatios y := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := foldCoords_apply y
  have e₀ : turnOrder 0 = 2 := rfl
  have e₁ : turnOrder 1 = 0 := rfl
  have e₂ : turnOrder 2 = 1 := rfl
  have e₃ : turnOrder 3 = 3 := rfl
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
    · show sided _ _ _ = sided _ _ _
      congr 1
      simp only [scaled, e₀, e₁, e₂, e₃, h₀, h₁, h₂, h₃, evenRatios]
      ring

/-- The fold lies on an upper face. -/
theorem highWeight_foldCoords (y : stdSimplex ℝ (Fin 4)) :
    highWeight turnOrder evenRatios (foldCoords y) = 0 := by
  obtain ⟨h₀, -, -, h₃⟩ := foldCoords_apply y
  refine le_antisymm ?_ (highWeight_nonneg ..)
  rcases le_total (y 0) (y 3) with h | h
  · refine (min_le_left _ _).trans_eq ?_
    rw [scaled_eq_zero_iff, show turnOrder 1 = 0 from rfl, h₀, min_eq_left h, sub_self]
  · refine (min_le_right _ _).trans_eq ?_
    rw [scaled_eq_zero_iff, show turnOrder 3 = 3 from rfl, h₃, min_eq_right h, sub_self]

variable (w : List (Fin (n - 1) × Bool))

/-- **A turned gap is folded onto the gap of the row.** -/
theorem exists_turned_eq (g : Fin (n + 1)) (b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    ∃ c q', (turnedLayering w).tri 0 ((gapFlip g).pair b) q =
        (bookSchedule w).tri 0 ((gapFlip g).pair c) q' ∧
      weight (rowCorners n) ((gapFlip g).pair c) q' =
        spread (gapCorners g)
          (foldCoords (stdSimplex.map (lowerFace turnOrder b).succAbove q)) := by
  obtain ⟨c, q', hy⟩ := exists_upperFace turnOrder evenRatios _
    (highWeight_foldCoords (stdSimplex.map (lowerFace turnOrder b).succAbove q))
  refine ⟨c, q', ?_, by rw [weight_gap, hy]⟩
  rw [(gapQuad_spec w g).2.2.1, hy, proj_foldCoords]
  exact (turnedLayering_gap w g b).1 q

/-- A point of the first stage from its straight point. -/
theorem tri_zero_coe (i : Fin (4 * (n + 1))) (q : stdSimplex ℝ (Fin 3)) :
    ∃ s : Fin n → Bool, ((bookSchedule w).tri 0 i q : ℂ) =
      straighten n (push (slots n) s (point (position (slots n)) (rowCorners n) i q)) := by
  refine ⟨Model.side (fun j => anticlockwise (after (rowTable n)
    ((bookFlips w).take 0) j)) i, ?_⟩
  have hc : Model.centres (bookWord w) 0 = slots n := funext fun k => Braid.strand_zero _ k
  rw [tri_zero_eq, Model.stage_apply, Model.stagePoint, (bookSchedule w).depth_zero,
    turnInv_of_nonpos _ le_rfl, hc, Model.lift]
  refine congrArg (fun z => straighten n (push (slots n) _ z)) ?_
  refine (Model.sum_map_smul (turnover (rowTable n i).2) q
    fun l => position (slots n) (anticlockwise (rowTable n i) l)).trans ?_
  exact Finset.sum_congr rfl fun l _ =>
    congrArg (fun v => q l • position (slots n) v) (anticlockwise_turnover _ l)

/-- The straight point of a point of a gap. -/
theorem point_gap (g : Fin (n + 1)) {c : Bool} {q : stdSimplex ℝ (Fin 3)}
    {y : stdSimplex ℝ (Fin 4)}
    (h : weight (rowCorners n) ((gapFlip g).pair c) q = spread (gapCorners g) y) :
    point (position (slots n)) (rowCorners n) ((gapFlip g).pair c) q =
      ∑ m, y m • position (slots n) (gapCorners g m) := by
  rw [weight_gap] at h
  have hy : stdSimplex.map (upperFace turnOrder c).succAbove q = y :=
    stdSimplex.ext (funext fun m => by
      rw [← Model.spread_apply (gapCorners_injective g) _ m, h,
        Model.spread_apply (gapCorners_injective g)])
  have hσ : ∀ l, rowCorners n ((gapFlip g).pair c) ((1 : Equiv.Perm (Fin 3)) l) =
      gapCorners g ((upperFace turnOrder c).succAbove l) := fun l => by
    show (rowTable n ((gapFlip g).pair c)).1 l = _
    rw [rowTable_gapFlip]
    rfl
  have e := Model.point_face hσ (position (slots n)) q
  rwa [show stdSimplex.map (⇑(1 : Equiv.Perm (Fin 3))) q = q from stdSimplex.map_id_apply q, hy]
    at e

/-- **Near the axis a point of a triangle with the bottom or the top is near the others.** -/
theorem re_band {a t u v : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hat : a = 0 ∨ t = 0) (hs : a + t + u + v = 1) {P P' z : ℂ} (hP : |P.im| ≤ 1)
    (hP' : |P'.im| ≤ 1)
    (hz : z = a • position (slots n) .bottom + t • position (slots n) .top + u • P + v • P')
    (him : |z.im| ≤ 1 / 8) {M : ℝ} (hM₀ : -2 ≤ M) (hM₁ : M ≤ n + 1) :
    (u * P.re + v * P'.re ≤ (u + v) * M → z.re ≤ M + 1 / 100) ∧
      ((u + v) * M ≤ u * P.re + v * P'.re → M - 1 / 100 ≤ z.re) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨p₁, p₂⟩ := abs_le.1 hP
  obtain ⟨q₁, q₂⟩ := abs_le.1 hP'
  obtain ⟨i₁, i₂⟩ := abs_le.1 him
  have hre : z.re = (a + t) * mid n + (u * P.re + v * P'.re) := by
    rw [hz]
    simp [position]
    ring
  have hzim : z.im = (t - a) * peak n + (u * P.im + v * P'.im) := by
    rw [hz]
    simp [position]
    ring
  have hbound : |u * P.im + v * P'.im| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hu (sub_nonneg.2 p₁), mul_nonneg hu (sub_nonneg.2 p₂),
      mul_nonneg hv (sub_nonneg.2 q₁), mul_nonneg hv (sub_nonneg.2 q₂)]
  obtain ⟨b₁, b₂⟩ := abs_le.1 hbound
  have hsmall : (a + t) * (1000 * ((n : ℝ) + 1)) ≤ 9 / 8 := by
    rw [hzim] at i₁ i₂
    unfold peak at i₁ i₂
    rcases hat with rfl | rfl <;> linarith
  have hmid : |mid n - M| ≤ 5 * ((n : ℝ) + 1) := by
    rw [abs_le]
    unfold mid
    constructor <;> linarith
  obtain ⟨m₁, m₂⟩ := abs_le.1 hmid
  have h₁ := mul_le_mul_of_nonneg_left m₂ (add_nonneg ha ht)
  have h₂ := mul_le_mul_of_nonneg_left m₁ (add_nonneg ha ht)
  have huv : u + v = 1 - (a + t) := by linarith
  constructor <;> intro h <;> rw [hre] <;> rw [huv] at h <;> nlinarith

/-! ### The region of a segment -/

/-- **The region of the `r` slots from `p` on**: the page outside the other triangles. -/
def segmentOpen (p r : ℕ) : Set (page n) :=
  (⋃ i ∈ {i | i ∉ segmentTriangles n p r}, range ((turnedLayering w).tri 0 i))ᶜ

variable {p r : ℕ}

theorem isOpen_segmentOpen : IsOpen (segmentOpen w p r) :=
  ((Set.toFinite _).isClosed_biUnion fun _ _ =>
    (isCompact_range ((turnedLayering w).tri 0 _).continuous).isClosed).isOpen_compl

theorem notMem_segmentOpen_iff {x : page n} : x ∉ segmentOpen w p r ↔
    ∃ i ∉ segmentTriangles n p r, x ∈ range ((turnedLayering w).tri 0 i) := by
  simp [segmentOpen]

/-- **The open triangles of the region** are those of its slots. -/
theorem tri_mem_segmentOpen_iff {i : Fin (4 * (n + 1))} {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ l, 0 < q l) :
    (turnedLayering w).tri 0 i q ∈ segmentOpen w p r ↔ i ∈ segmentTriangles n p r := by
  constructor
  · intro h
    by_contra hi
    exact (notMem_segmentOpen_iff w).2 ⟨i, hi, mem_range_self q⟩ h
  · intro hi
    by_contra h
    obtain ⟨j, hj, q', e⟩ := (notMem_segmentOpen_iff w).1 h
    obtain rfl := ((turnedLayering w).tri_eq 0 (Nat.zero_le _) i j q q' hq e.symm).1
    exact hj hi

theorem slot_mem_segmentTriangles {k : Fin n} {b : Bool} :
    number n (.inl (k, b)) ∈ segmentTriangles n p r ↔ p ≤ k ∧ (k : ℕ) < p + r := by
  simp [segmentTriangles, slotCell]
  cases b <;> simp

theorem gap_mem_segmentTriangles {g : Fin (n + 1)} {b : Bool} :
    number n (.inr (.inl (g, b))) ∈ segmentTriangles n p r ↔ ∃ k : Fin n,
      (p ≤ k ∧ (k : ℕ) < p + r) ∧ g = if b then k.castSucc else k.succ := by
  simp [segmentTriangles, slotCell]
  cases b <;> simp

theorem corner_notMem_segmentTriangles {b : Bool} :
    number n (.inr (.inr b)) ∉ segmentTriangles n p r := by
  simp [segmentTriangles, slotCell]

/-- Separate slots have separate triangles. -/
theorem disjoint_segmentTriangles {p' r' : ℕ} (h : p + r ≤ p' ∨ p' + r' ≤ p) :
    Disjoint (segmentTriangles n p r) (segmentTriangles n p' r') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  obtain ⟨x, rfl⟩ := (number n).surjective i
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b
  · rw [slot_mem_segmentTriangles] at hi hi'
    omega
  · rw [gap_mem_segmentTriangles] at hi hi'
    obtain ⟨k, hk, rfl⟩ := hi
    obtain ⟨k', hk', e⟩ := hi'
    obtain rfl : k = k' := by cases b <;> simpa [Fin.ext_iff] using e
    omega
  · exact corner_notMem_segmentTriangles hi

/-- **The turned stage covers the page.** -/
theorem exists_turned_tri_eq (x : page n) : ∃ i q, (turnedLayering w).tri 0 i q = x := by
  obtain ⟨i, q, e⟩ := (bookSchedule w).exists_tri_eq (Nat.zero_le _) x
  by_cases hi : ∃ g b, (gapFlip g).pair b = i
  · obtain ⟨g, b, rfl⟩ := hi
    obtain ⟨hy, hl, -⟩ := exists_proj_eq turnOrder evenRatios
      (proj turnOrder evenRatios (stdSimplex.map (upperFace turnOrder b).succAbove q)) 0
    obtain ⟨c, q', hq'⟩ := exists_lowerFace turnOrder evenRatios _ (by simpa using hl)
    refine ⟨(gapFlip g).pair c, q', ?_⟩
    rw [(turnedLayering_gap w g c).1, hq', hy, ← (gapQuad_spec w g).2.2.1]
    exact e
  · push Not at hi
    refine ⟨i, q, ?_⟩
    rw [(turnedLayering_of_notGap w hi).1]
    exact e

/-- A triangle that is no gap is a slot or a corner. -/
theorem slot_or_corner_of_notGap {x : Index n} (h : ∀ g b, (gapFlip g).pair b ≠ number n x) :
    (∃ k b, x = .inl (k, b)) ∨ ∃ b, x = .inr (.inr b) := by
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b
  · exact Or.inl ⟨k, b, rfl⟩
  · cases b
    · exact absurd rfl (h g true)
    · exact absurd rfl (h g false)
  · exact Or.inr ⟨b, rfl⟩

theorem re_leftEnd (k : Fin n) :
    (position (slots n) (.leftEnd k)).re = k - 9999 / 200020 := by
  simp [position, slots, slitDir]
  norm_num

theorem re_rightEnd (k : Fin n) :
    (position (slots n) (.rightEnd k)).re = k + 9999 / 200020 := by
  simp [position, slots, slitDir]
  norm_num

theorem abs_im_end (k : Fin n) : |(position (slots n) (.leftEnd k)).im| ≤ 1 ∧
    |(position (slots n) (.rightEnd k)).im| ≤ 1 := by
  constructor <;> (rw [abs_le]; simp [position, slots, slitDir]; constructor <;> norm_num)

/-- The corners of the triangles at a slot in increasing order. -/
theorem rowCorners_slot (k : Fin n) :
    rowCorners n (number n (.inl (k, false))) = ![.bottom, .leftEnd k, .rightEnd k] ∧
    rowCorners n (number n (.inl (k, true))) = ![.leftEnd k, .rightEnd k, .top] := by
  refine ⟨?_, ?_⟩ <;>
  · refine (congrArg Prod.fst (rowTable_number _)).trans (funext fun l => ?_)
    fin_cases l <;> rfl

/-- The straight points of the triangles at another slot avoid the rectangle. -/
theorem slot_notMem_rect (hpr : p + r ≤ n) {k : Fin n} (hk : ¬ (p ≤ k ∧ (k : ℕ) < p + r)) (b : Bool)
    (q : stdSimplex ℝ (Fin 3)) :
    ¬ ((point (position (slots n)) (rowCorners n) (number n (.inl (k, b))) q).re ∈
        Icc ((p : ℝ) - 3 / 8) ((p : ℝ) + r - 5 / 8) ∧
      |(point (position (slots n)) (rowCorners n) (number n (.inl (k, b))) q).im| ≤ 1 / 8) := by
  rintro ⟨⟨x₁, x₂⟩, hy⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hprR : (p : ℝ) + r ≤ n := by exact_mod_cast hpr
  have hk0 : (0 : ℝ) ≤ k.val := k.val.cast_nonneg
  have hkn : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hq : q 0 + q 1 + q 2 = 1 := Model.sum_simplex q
  have hq0 : (0 : ℝ) ≤ q 0 := q.2.1 0
  have hq1 : (0 : ℝ) ≤ q 1 := q.2.1 1
  have hq2 : (0 : ℝ) ≤ q 2 := q.2.1 2
  obtain ⟨iL, iR⟩ := abs_im_end k
  set z := point (position (slots n)) (rowCorners n) (number n (.inl (k, b))) q with hz
  obtain ⟨a, t, u, v, ha, ht, hu, hv, hat, hsum, e⟩ : ∃ a t u v : ℝ, 0 ≤ a ∧ 0 ≤ t ∧ 0 ≤ u ∧
      0 ≤ v ∧ (a = 0 ∨ t = 0) ∧ a + t + u + v = 1 ∧
      z = a • position (slots n) .bottom + t • position (slots n) .top +
        u • position (slots n) (.leftEnd k) + v • position (slots n) (.rightEnd k) := by
    cases b
    · refine ⟨q 0, 0, q 1, q 2, hq0, le_rfl, hq1, hq2, Or.inr rfl, by linarith, ?_⟩
      rw [hz, point, Fin.sum_univ_three, (rowCorners_slot k).1, zero_smul, add_zero]
      rfl
    · refine ⟨0, q 2, q 0, q 1, le_rfl, hq2, hq0, hq1, Or.inl rfl, by linarith, ?_⟩
      rw [hz, point, Fin.sum_univ_three, (rowCorners_slot k).2, zero_smul, zero_add]
      show q 0 • position (slots n) (.leftEnd k) + q 1 • position (slots n) (.rightEnd k) +
        q 2 • position (slots n) .top = _
      abel
  rcases Nat.lt_or_ge k.val p with h | h
  · have hk' : (k.val : ℝ) + 1 ≤ p := by exact_mod_cast h
    have := (re_band (n := n) ha ht hu hv hat hsum iL iR e hy (M := (k : ℝ) + 1 / 20) (by linarith)
      (by linarith)).1 (by rw [re_leftEnd, re_rightEnd]; nlinarith)
    linarith
  · have hk' : (p : ℝ) + r ≤ k.val := by exact_mod_cast (show p + r ≤ k.val by omega)
    have := (re_band (n := n) ha ht hu hv hat hsum iL iR e hy (M := (k : ℝ) - 1 / 20) (by linarith)
      (by linarith)).2 (by rw [re_leftEnd, re_rightEnd]; nlinarith)
    linarith

/-- The straight points of the two corner triangles avoid the rectangle. -/
theorem corner_notMem_rect (hpr : p + r ≤ n) (b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    ¬ ((point (position (slots n)) (rowCorners n) (number n (.inr (.inr b))) q).re ∈
        Icc ((p : ℝ) - 3 / 8) ((p : ℝ) + r - 5 / 8) ∧
      |(point (position (slots n)) (rowCorners n) (number n (.inr (.inr b))) q).im| ≤ 1 / 8) := by
  rintro ⟨⟨x₁, x₂⟩, hy⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hprR : (p : ℝ) + r ≤ n := by exact_mod_cast hpr
  have hp0 : (0 : ℝ) ≤ p := p.cast_nonneg
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hq : q 0 + q 1 + q 2 = 1 := Model.sum_simplex q
  have hq0 : (0 : ℝ) ≤ q 0 := q.2.1 0
  have hq1 : (0 : ℝ) ≤ q 1 := q.2.1 1
  have hq2 : (0 : ℝ) ≤ q 2 := q.2.1 2
  have hl : mid n - halfWide n = -2 := by simp [mid, halfWide]; ring
  have hh : mid n + halfWide n = n + 1 := by simp [mid, halfWide]; ring
  cases b
  · have e : point (position (slots n)) (rowCorners n) (number n (.inr (.inr false))) q =
        q 0 • position (slots n) .bottom + (0 : ℝ) • position (slots n) .top +
          q 1 • position (slots n) .leftDown + q 2 • position (slots n) .leftUp := by
      rw [point, Fin.sum_univ_three, (show rowCorners _ (number _ (.inr (.inr false))) = _ from
          (congrArg Prod.fst (rowTable_number _))), zero_smul, add_zero]
      rfl
    have := (re_band (n := n) hq0 le_rfl hq1 hq2 (Or.inr rfl) (by linarith)
      (by simp [position]) (by simp [position]) e hy (M := -2) le_rfl (by linarith)).1
      (by simp [position, hl]; linarith)
    linarith
  · have e : point (position (slots n)) (rowCorners n) (number n (.inr (.inr true))) q =
        (0 : ℝ) • position (slots n) .bottom + q 2 • position (slots n) .top +
          q 0 • position (slots n) .rightDown + q 1 • position (slots n) .rightUp := by
      rw [point, Fin.sum_univ_three, (show rowCorners _ (number _ (.inr (.inr true))) = _ from
          (congrArg Prod.fst (rowTable_number _))), zero_smul, zero_add]
      show q 0 • position (slots n) .rightDown + q 1 • position (slots n) .rightUp +
        q 2 • position (slots n) .top = _
      abel
    have := (re_band (n := n) le_rfl hq2 hq0 hq1 (Or.inl rfl) (by linarith)
      (by simp [position]) (by simp [position]) e hy (M := (n : ℝ) + 1) (by linarith) le_rfl).2
      (by simp [position, hh]; linarith)
    linarith

/-- **The straight points of the other triangles avoid the rectangle.** -/
theorem straight_notMem_rect (hpr : p + r ≤ n) {i : Fin (4 * (n + 1))}
    (hi : i ∉ segmentTriangles n p r) (q : stdSimplex ℝ (Fin 3)) :
    ∃ j q', (turnedLayering w).tri 0 i q = (bookSchedule w).tri 0 j q' ∧
      ¬ ((point (position (slots n)) (rowCorners n) j q').re ∈
          Icc ((p : ℝ) - 3 / 8) ((p : ℝ) + r - 5 / 8) ∧
        |(point (position (slots n)) (rowCorners n) j q').im| ≤ 1 / 8) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hq : q 0 + q 1 + q 2 = 1 := Model.sum_simplex q
  have hq0 : (0 : ℝ) ≤ q 0 := q.2.1 0
  have hq1 : (0 : ℝ) ≤ q 1 := q.2.1 1
  have hq2 : (0 : ℝ) ≤ q 2 := q.2.1 2
  have hprR : (p : ℝ) + r ≤ n := by exact_mod_cast hpr
  have hp0 : (0 : ℝ) ≤ p := p.cast_nonneg
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  by_cases hg : ∃ g b, (gapFlip g).pair b = i
  · obtain ⟨g, b, rfl⟩ := hg
    obtain ⟨c, q', e, hw⟩ := exists_turned_eq w g b q
    refine ⟨_, q', e, ?_⟩
    rintro ⟨⟨x₁, x₂⟩, hy⟩
    have hr : 1 ≤ r := by
      by_contra h0
      rw [show r = 0 by omega, Nat.cast_zero] at x₂
      linarith
    rw [point_gap g hw] at x₁ x₂ hy
    set y := stdSimplex.map (lowerFace turnOrder b).succAbove q with hy₀
    obtain ⟨f₀, f₁, f₂, f₃⟩ := foldCoords_apply y
    have hy1 : (0 : ℝ) ≤ y 1 := y.2.1 1
    have hy2 : (0 : ℝ) ≤ y 2 := y.2.1 2
    have hside : (b = false → y 2 = 0) ∧ (b = true → y 1 = 0) := by
      constructor <;> rintro rfl <;> exact Model.map_succAbove_apply_self _ _
    have hm : 0 ≤ min (y 0) (y 3) := le_min (y.2.1 0) (y.2.1 3)
    set z := ∑ m, foldCoords y m • position (slots n) (gapCorners g m) with hz
    obtain ⟨hR, -, hRlo⟩ := gapRight_mem (c := slots n) g fun _ => rfl
    obtain ⟨hL, -, hLhi⟩ := gapLeft_mem (c := slots n) g fun _ => rfl
    have hgn : (g : ℝ) ≤ n := by exact_mod_cast Fin.is_le g
    have band := fun M (h₀ : -2 ≤ M) (h₁ : M ≤ (n : ℝ) + 1) => re_band (n := n)
      (show (0 : ℝ) ≤ foldCoords y 0 from (foldCoords y).2.1 0)
      (show (0 : ℝ) ≤ foldCoords y 3 from (foldCoords y).2.1 3)
      (show (0 : ℝ) ≤ foldCoords y 1 from (foldCoords y).2.1 1)
      (show (0 : ℝ) ≤ foldCoords y 2 from (foldCoords y).2.1 2)
      (by
        show foldCoords y 0 = 0 ∨ foldCoords y 3 = 0
        rcases le_total (y 0) (y 3) with h | h
        · exact Or.inl (by rw [f₀, min_eq_left h, sub_self])
        · exact Or.inr (by rw [f₃, min_eq_right h, sub_self]))
      (by
        exact (by linarith [show foldCoords y 0 + foldCoords y 1 + foldCoords y 2 + foldCoords y 3 =
          (1 : ℝ) from (Fin.sum_univ_four _).symm.trans (foldCoords y).2.2]))
      hR hL (z := z) (by
        rw [hz, Fin.sum_univ_four]
        show foldCoords y 0 • position (slots n) .bottom +
          foldCoords y 1 • position (slots n) (gapRight g) +
          foldCoords y 2 • position (slots n) (gapLeft g) +
          foldCoords y 3 • position (slots n) .top = _
        abel) hy h₀ h₁
    have n1 : (0 : ℝ) ≤ foldCoords y 1 := (foldCoords y).2.1 1
    have n2 : (0 : ℝ) ≤ foldCoords y 2 := (foldCoords y).2.1 2
    cases b
    · -- the right half
      have huv : foldCoords y 2 ≤ foldCoords y 1 := by
        rw [f₁, f₂, hside.1 rfl]
        linarith
      have hi' : ¬ (p ≤ g ∧ (g : ℕ) < p + r) := fun h => hi (gap_mem_segmentTriangles.2
        ⟨⟨g, by omega⟩, h, by simp⟩)
      rcases Nat.lt_or_ge g.val p with h | h
      · have hR' : (position (slots n) (gapRight g)).re ≤ g := by
          rcases gapRight_cases g with ⟨rfl, -⟩ | ⟨k, rfl, e'⟩
          · simp at h; omega
          · rw [e', re_leftEnd]
            simp
            norm_num
        have hg : (g : ℝ) + 1 ≤ p := by exact_mod_cast h
        have := (band g (by linarith [(g.val.cast_nonneg : (0 : ℝ) ≤ _)]) (by linarith)).1 (by
          nlinarith [mul_le_mul_of_nonneg_left hR' n1,
            mul_le_mul_of_nonneg_left
              (show (position (slots n) (gapLeft g)).re ≤ g by linarith) n2])
        linarith
      · have hL' : (g : ℝ) - 96 / 100 ≤ (position (slots n) (gapLeft g)).re := by
          rcases gapLeft_cases g with ⟨rfl, -⟩ | ⟨k, rfl, e'⟩
          · exfalso
            simp at h hi'
            omega
          · rw [e', re_rightEnd]
            simp
            linarith
        have hg : (p : ℝ) + r ≤ g := by
          exact_mod_cast (show p + r ≤ g.val by omega)
        have := (band ((g : ℝ) - 56 / 100) (by linarith) (by linarith)).2 (by
          nlinarith [mul_le_mul_of_nonneg_left hRlo n1, mul_le_mul_of_nonneg_left hL' n2])
        linarith
    · -- the left half
      have huv : foldCoords y 1 ≤ foldCoords y 2 := by
        rw [f₁, f₂, hside.2 rfl]
        linarith
      have hi' : ¬ (p < g ∧ (g : ℕ) ≤ p + r) := fun h => hi (gap_mem_segmentTriangles.2
        ⟨⟨g - 1, by omega⟩, ⟨by simp; omega, by simp; omega⟩, by simp [Fin.ext_iff]; omega⟩)
      rcases Nat.lt_or_ge p g.val with h | h
      · have hL' : (g : ℝ) - 96 / 100 ≤ (position (slots n) (gapLeft g)).re := by
          rcases gapLeft_cases g with ⟨rfl, -⟩ | ⟨k, rfl, e'⟩
          · simp at h
          · rw [e', re_rightEnd]
            simp
            linarith
        have hg : (p : ℝ) + r + 1 ≤ g := by
          exact_mod_cast (show p + r + 1 ≤ g.val by omega)
        have := (band ((g : ℝ) - 96 / 100) (by linarith) (by linarith)).2 (by
          nlinarith [mul_le_mul_of_nonneg_left hRlo n1, mul_le_mul_of_nonneg_left hL' n2])
        linarith
      · have hR' : (position (slots n) (gapRight g)).re ≤ g := by
          rcases gapRight_cases g with ⟨rfl, -⟩ | ⟨k, rfl, e'⟩
          · simp at h; omega
          · rw [e', re_leftEnd]
            simp
            norm_num
        have hg : (g : ℝ) ≤ p := by exact_mod_cast h
        have := (band ((g : ℝ) - 425 / 1000) (by linarith [(g.val.cast_nonneg : (0 : ℝ) ≤ _)])
          (by linarith)).1 (by
          nlinarith [mul_le_mul_of_nonneg_left hR' n1, mul_le_mul_of_nonneg_left hLhi n2])
        linarith
  · push Not at hg
    refine ⟨i, q, by rw [(turnedLayering_of_notGap w hg).1]; rfl, ?_⟩
    obtain ⟨x, rfl⟩ := (number n).surjective i
    rcases slot_or_corner_of_notGap hg with ⟨k, b, rfl⟩ | ⟨b, rfl⟩
    · exact slot_notMem_rect hpr (fun h => hi (slot_mem_segmentTriangles.2 h)) b q
    · exact corner_notMem_rect hpr b q

/-- **The rectangle about the slots lies in their region.** -/
theorem mem_segmentOpen_of_rect (hpr : p + r ≤ n) {x : page n}
    (hre : (x : ℂ).re ∈ Icc ((p : ℝ) - 3 / 8) ((p : ℝ) + r - 5 / 8))
    (him : |(x : ℂ).im| ≤ 1 / 8) : x ∈ segmentOpen w p r := by
  by_contra hx
  obtain ⟨i, hi, q, e⟩ := (notMem_segmentOpen_iff w).1 hx
  obtain ⟨j, q', e', hout⟩ := straight_notMem_rect w hpr hi q
  obtain ⟨s, hs⟩ := tri_zero_coe w j q'
  rw [← e', e] at hs
  set z := point (position (slots n)) (rowCorners n) j q'
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hprR : (p : ℝ) + r ≤ n := by exact_mod_cast hpr
  have hp0 : (0 : ℝ) ≤ p := p.cast_nonneg
  obtain ⟨i₁, i₂⟩ := abs_le.1 him
  have hpush : push (slots n) s z = x := by
    refine Model.straighten_injective n ?_
    rw [← hs]
    refine (Model.straighten_of_rect n (max_le ?_ ?_)).symm <;>
      rw [div_le_one (by positivity), abs_le] <;>
      simp [mid] <;> constructor <;> linarith [hre.1, hre.2]
  by_cases hk : ∃ k, ‖z - slots n k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := hk
    have hc : Model.IsCentres (slots n) := isCentres_slots
    have h₁ := Model.norm_push_sub_lt hc s hk
    rw [hpush] at h₁
    have a₁ := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h₁)
    have a₂ := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hk)
    have a₃ := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hk)
    simp [slots] at a₁ a₂ a₃
    have hkp : p ≤ k.val := by
      by_contra h
      have : (k.val : ℝ) + 1 ≤ p := by exact_mod_cast not_le.1 h
      linarith [hre.1]
    have hkr : k.val < p + r := by
      by_contra h
      have : (p : ℝ) + r ≤ k.val := by exact_mod_cast not_lt.1 h
      linarith [hre.2]
    have h₃ : (p : ℝ) ≤ k.val := by exact_mod_cast hkp
    have h₄ : (k.val : ℝ) + 1 ≤ p + r := by exact_mod_cast hkr
    exact hout ⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · push Not at hk
    rw [Model.push_of_far s hk] at hpush
    rw [hpush] at hout
    exact hout ⟨hre, him⟩

/-- A point with all its weight at one vertex has none at another. -/
theorem weight_eq_zero_of_eq_one {i : Fin (4 * (n + 1))} {q : stdSimplex ℝ (Fin 3)}
    {u v : Vertex n} (h : weight (rowCorners n) i q u = 1) (hv : v ≠ u) :
    weight (rowCorners n) i q v = 0 := by
  have hs := (Model.sum_weight (tri := rowCorners n) (fun _ => 0) i q
    (s := insert u (insert v (Finset.univ.image (rowCorners n i)))) fun l _ => by simp).1
  have hle : ∑ a ∈ ({u, v} : Finset (Vertex n)), weight (rowCorners n) i q a ≤
      ∑ a ∈ insert u (insert v (Finset.univ.image (rowCorners n i))),
        weight (rowCorners n) i q a :=
    Finset.sum_le_sum_of_subset_of_nonneg (by simp [Finset.insert_subset_iff])
      fun a _ _ => Model.weight_nonneg i q a
  rw [hs, Finset.sum_pair hv.symm, h] at hle
  linarith [Model.weight_nonneg (tri := rowCorners n) i q v]

/-- The bottom and the top are outside every region. -/
theorem notMem_segmentOpen_of_pole {i : Fin (4 * (n + 1))} {q : stdSimplex ℝ (Fin 3)}
    (b : Bool) (h : weight (rowCorners n) i q (bif b then .top else .bottom) = 1) :
    (bookSchedule w).tri 0 i q ∉ segmentOpen w p r := by
  set u : Vertex n := bif b then .top else .bottom with hu
  let l : Fin 3 := bif b then 2 else 0
  let q' : stdSimplex ℝ (Fin 3) := ⟨Pi.single l 1, single_mem_stdSimplex ℝ l⟩
  have hgap : ∀ g c, (gapFlip g).pair c ≠ number n (.inr (.inr b)) := fun g c e => by
    have := (number n).injective e
    cases c <;> simp at this
  have hl : rowCorners n (number n (.inr (.inr b))) l = u := by
    show (rowTable n _).1 l = u
    rw [rowTable_number]
    cases b <;> rfl
  have hw : ∀ v, weight (rowCorners n) (number n (.inr (.inr b))) q' v =
      if u = v then 1 else 0 := fun v => by
    rw [Model.weight, Finset.sum_eq_single l]
    · rw [hl]
      exact if_congr Iff.rfl (Pi.single_eq_same l 1) rfl
    · intro m _ hm
      exact ite_eq_right_iff.2 fun _ => Pi.single_eq_of_ne (M := fun _ => ℝ) hm 1
    · simp
  refine (notMem_segmentOpen_iff w).2 ⟨_, corner_notMem_segmentTriangles (b := b), q', ?_⟩
  rw [(turnedLayering_of_notGap w hgap).1]
  refine tri_eq_of_weight_eq w (funext fun v => ?_) fun k => Or.inl ?_
  · rw [hw]
    split_ifs with hv
    · rw [← hv, h]
    · exact (weight_eq_zero_of_eq_one h (Ne.symm hv)).symm
  · rw [hw, if_neg]
    cases b <;> simp [u]

/-- **A point of a segment is at one of the slots, or is the bottom or the top.** -/
theorem exists_slot_of_mem {i : Fin (4 * (n + 1))} (hi : i ∈ segmentTriangles n p r)
    (q : stdSimplex ℝ (Fin 3)) : ∃ (k : Fin n) (j : Fin (4 * (n + 1))) (q' : stdSimplex ℝ (Fin 3)),
      (p ≤ k ∧ (k : ℕ) < p + r) ∧ (turnedLayering w).tri 0 i q = (bookSchedule w).tri 0 j q' ∧
      (weight (rowCorners n) j q' (.leftEnd k) = 0 → weight (rowCorners n) j q' (.rightEnd k) = 0 →
        ∃ b : Bool, weight (rowCorners n) j q' (bif b then .top else .bottom) = 1) := by
  by_cases hg : ∃ g b, (gapFlip g).pair b = i
  · obtain ⟨g, b, rfl⟩ := hg
    obtain ⟨c, q', e, hw⟩ := exists_turned_eq w g b q
    set y := stdSimplex.map (lowerFace turnOrder b).succAbove q with hy₀
    obtain ⟨f₀, f₁, f₂, f₃⟩ := foldCoords_apply y
    have hy1 : (0 : ℝ) ≤ y 1 := y.2.1 1
    have hy2 : (0 : ℝ) ≤ y 2 := y.2.1 2
    have hv : ∀ m, weight (rowCorners n) ((gapFlip g).pair c) q' (gapCorners g m) =
        foldCoords y m := fun m => by rw [hw, Model.spread_apply (gapCorners_injective g)]
    have hmem : ∃ k : Fin n, (p ≤ k ∧ (k : ℕ) < p + r) ∧
        ((b = false ∧ gapRight g = .leftEnd k) ∨ (b = true ∧ gapLeft g = .rightEnd k)) := by
      cases b <;> obtain ⟨k, hk, rfl⟩ := gap_mem_segmentTriangles.1 hi
      · exact ⟨k, hk, Or.inl ⟨rfl, by simp [gapRight]⟩⟩
      · exact ⟨k, hk, Or.inr ⟨rfl, by simp [gapLeft]⟩⟩
    obtain ⟨k, hk, hends⟩ := hmem
    refine ⟨k, _, q', hk, e, fun hl hr => ?_⟩
    have h12 : foldCoords y 1 = 0 ∧ foldCoords y 2 = 0 := by
      have n₁ : (0 : ℝ) ≤ foldCoords y 1 := (foldCoords y).2.1 1
      have n₂ : (0 : ℝ) ≤ foldCoords y 2 := (foldCoords y).2.1 2
      rcases hends with ⟨rfl, hR⟩ | ⟨rfl, hL⟩
      · have hz : y 2 = 0 := Model.map_succAbove_apply_self _ _
        have h1 : foldCoords y 1 = 0 := by
          rw [← hv 1]
          exact (congrArg _ hR).trans hl
        exact ⟨h1, le_antisymm (by rw [f₁] at h1; rw [f₂, hz]; linarith) n₂⟩
      · have hz : y 1 = 0 := Model.map_succAbove_apply_self _ _
        have h2 : foldCoords y 2 = 0 := by
          rw [← hv 2]
          exact (congrArg _ hL).trans hr
        exact ⟨le_antisymm (by rw [f₂] at h2; rw [f₁, hz]; linarith) n₁, h2⟩
    have hsum : foldCoords y 0 + foldCoords y 1 + foldCoords y 2 + foldCoords y 3 = 1 :=
      (Fin.sum_univ_four _).symm.trans (foldCoords y).2.2
    rcases le_total (y 0) (y 3) with h | h
    · have : foldCoords y 0 = 0 := by rw [f₀, min_eq_left h, sub_self]
      exact ⟨true, (hv 3).trans (by linarith [h12.1, h12.2])⟩
    · have : foldCoords y 3 = 0 := by rw [f₃, min_eq_right h, sub_self]
      exact ⟨false, (hv 0).trans (by linarith [h12.1, h12.2])⟩
  · push Not at hg
    obtain ⟨x, rfl⟩ := (number n).surjective i
    rcases slot_or_corner_of_notGap hg with ⟨k, b, rfl⟩ | ⟨b, rfl⟩
    · refine ⟨k, _, q, slot_mem_segmentTriangles.1 hi,
        by rw [(turnedLayering_of_notGap w hg).1]; rfl, fun hl hr => ⟨b, ?_⟩⟩
      have hs := Model.sum_simplex q
      simp only [Model.weight, rowCorners, rowTable_number, Fin.sum_univ_three] at hl hr ⊢
      cases b <;> simp [row, rowClockwise, turnover, Equiv.swap_apply_def] at hl hr ⊢ <;> linarith
    · exact absurd hi corner_notMem_segmentTriangles

/-- **On the boundary of the page the region has only the circles of its slots.** -/
theorem exists_circle_of_mem_segmentOpen {x : page n} (hx : x ∈ segmentOpen w p r)
    (hb : x ∉ innerPage n) : ∃ k : Fin n, (p ≤ k ∧ (k : ℕ) < p + r) ∧
      ‖(x : ℂ) - k.val‖ = 1 / 20 := by
  obtain ⟨i₀, q₀, rfl⟩ := exists_turned_tri_eq w x
  have hi₀ : i₀ ∈ segmentTriangles n p r := by
    by_contra hi
    exact (notMem_segmentOpen_iff w).2 ⟨i₀, hi, mem_range_self q₀⟩ hx
  obtain ⟨k, i, q, hk, e, hends⟩ := exists_slot_of_mem w hi₀ q₀
  rw [e] at hx hb ⊢
  have hpole : ∀ b : Bool, weight (rowCorners n) i q (bif b then .top else .bottom) ≠ 1 :=
    fun b h => notMem_segmentOpen_of_pole w b h hx
  have ew := weight_anticlockwise i q
  have hno : ∀ u v : Vertex n, u ≠ v → weight (rowCorners n) i q u +
      weight (rowCorners n) i q v = 1 → (Vertex.leftEnd k = u ∨ Vertex.leftEnd k = v) ∨
        (Vertex.rightEnd k = u ∨ Vertex.rightEnd k = v) := fun u v huv h => by
    by_contra hne
    rw [not_or] at hne
    have z : ∀ a, (¬ (a = u ∨ a = v)) → weight (rowCorners n) i q a = 0 := fun a ha =>
      by_contra fun h0 => ha (Model.eq_or_eq_of_onEdge huv h h0)
    obtain ⟨b, hb'⟩ := hends (z _ hne.1) (z _ hne.2)
    exact hpole b hb'
  rw [tri_zero_eq] at hb
  rcases (Model.isBound_iff_notMem ((bookSchedule w).isStage_start (Nat.zero_le _)) i
    (stdSimplex.map (turnover (rowTable n i).2) q)).2 hb with ⟨a, ha, h⟩ | ⟨k', h⟩
  · have := hno a.1 a.2 (Model.ne_of_mem_rimEdges ha) (by rw [← ew]; exact h)
    simp [rimEdges] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at this
  · obtain rfl : k = k' := by
      simpa using hno (.leftEnd k') (.rightEnd k') (by simp) (by rw [← ew]; exact h)
    refine ⟨k, hk, ?_⟩
    obtain ⟨-, hnorm⟩ :=
      ((bookSchedule w).isStage_start (Nat.zero_le (bookFlips w).length)).lift_of_slit h
    have hc : Model.centres (bookWord w) 0 = slots n := funext fun k => Braid.strand_zero _ k
    rw [tri_zero_eq, Model.stage_apply, Model.stagePoint, (bookSchedule w).depth_zero,
      turnInv_of_nonpos _ le_rfl, hc]
    rw [(bookSchedule w).depth_zero, hc] at hnorm
    exact hnorm

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
