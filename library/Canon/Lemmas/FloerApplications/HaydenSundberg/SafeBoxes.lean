/-
Boxes with integer corners in the slab of the sheet of the pair.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetInstance
import Canon.Lemmas.Knot.PolygonChain.Isotopy

/-!
# Safe triangles of the sheet of the pair

The thin sheet of the pair rises to the diagram over four windows only.  Each window is cut into
three intervals with a range of the sheet on it, and the middle one lies over a hole.  A triangle
with integer vertices in units of `1/200000` is safe if it is above the sheet, or above its band and
over each interval its box, rounded outwards to hundredths, is on one side of the sheet or inside
the hole, or a slanted plane separates them.  This is decided by comparisons of integers
and puts the triangle into the slab.

## Main definitions and results

* `FarFloer.HaydenSundberg.SafeTriangle`, `FarFloer.HaydenSundberg.slabFun_eq_half_of_box`;
* `FarFloer.HaydenSundberg.slabFun_eq_half_of_inHole`: no sheet over a box in a hole;
* `FarFloer.HaydenSundberg.convexHull_subset_slab_of_safe`.
-/

open Set Knot.PolygonChain

noncomputable section

namespace FarFloer.HaydenSundberg

/-! ### The sheet over the windows -/

/-- Up to a fifth of the way the transition is at most a fifth. -/
theorem smoothTransition_le_fifth {t : ℝ} (h : t ≤ 1/5) : Real.smoothTransition t ≤ 1/5 := by
  rcases le_or_gt t 0 with h0 | h0
  · rw [Real.smoothTransition.zero_of_nonpos h0]; norm_num
  have h1 : 0 < 1 - t := by linarith
  have hgap : (15 : ℝ) / 4 ≤ t⁻¹ - (1 - t)⁻¹ := by
    have a : (5 : ℝ) ≤ t⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ h0]; linarith
    have b : (1 - t)⁻¹ ≤ (5/4 : ℝ) := by
      rw [inv_eq_one_div, div_le_iff₀ h1]; linarith
    linarith
  have hfour : 4 * expNegInvGlue t ≤ expNegInvGlue (1 - t) := by
    simp only [expNegInvGlue, not_le.2 h0, not_le.2 h1, if_false]
    have : Real.exp (-(1 - t)⁻¹) = Real.exp (t⁻¹ - (1 - t)⁻¹) * Real.exp (-t⁻¹) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (t⁻¹ - (1 - t)⁻¹)]) (Real.exp_pos _).le
  rw [Real.smoothTransition, div_le_iff₀ (Real.smoothTransition.pos_denom t)]
  linarith

/-- From four fifths of the way on it is at least four fifths. -/
theorem four_fifths_le_smoothTransition {t : ℝ} (h : 4/5 ≤ t) :
    4/5 ≤ Real.smoothTransition t := by
  have := smoothTransition_le_fifth (t := 1 - t) (by linarith)
  have hd := Real.smoothTransition.pos_denom t
  rw [Real.smoothTransition, sub_sub_cancel, div_le_iff₀ (by linarith)] at this
  rw [Real.smoothTransition, le_div_iff₀ hd]
  linarith

/-- An interval of heights along the sheet in hundredths, a range of the sheet over it and the
hole under it, if there is one. -/
structure SheetPiece where
  /-- The lower end. -/
  lo : ℤ
  /-- The upper end. -/
  hi : ℤ
  /-- A lower bound of the sheet. -/
  below : ℤ
  /-- An upper bound of the sheet. -/
  above : ℤ
  /-- The hole. -/
  hole : Option (Fin 4)

/-- The intervals over the four windows. -/
def sheetPieces : List SheetPiece :=
  [⟨79700, 80200, 31000, 35000, none⟩, ⟨80200, 80800, 15000, 35000, some 0⟩,
    ⟨80800, 81300, 15000, 19000, none⟩,
    ⟨299700, 300200, 55000, 59000, none⟩, ⟨300200, 300800, 55000, 75000, some 1⟩,
    ⟨300800, 301300, 71000, 75000, none⟩,
    ⟨324400, 324700, 33300, 36100, none⟩, ⟨324700, 325300, 33300, 47000, some 3⟩,
    ⟨325300, 325600, 44200, 47000, none⟩,
    ⟨354400, 354700, -5000, 7000, none⟩, ⟨354700, 355300, -5000, 55000, some 2⟩,
    ⟨355300, 355600, 43000, 55000, none⟩]

/-- The sheet over an interval is in its range. -/
theorem pairX_mem_of_piece {P : SheetPiece} (hP : P ∈ sheetPieces) {y : ℝ}
    (hy : (P.lo : ℝ) ≤ 100 * y ∧ 100 * y ≤ P.hi) :
    (P.below : ℝ) ≤ 100 * pairX y ∧ 100 * pairX y ≤ P.above := by
  have hrise : ∀ a b, rise a b y = Real.smoothTransition ((y - a) / (b - a)) := fun a b => by
    rw [rise, hump, sub_sub_cancel]
  have h₀ : ∀ a b, 0 ≤ rise a b y := fun a b => by
    rw [hrise]; exact Real.smoothTransition.nonneg _
  have h₁ : ∀ a b, rise a b y ≤ 1 := fun a b => by
    rw [hrise]; exact Real.smoothTransition.le_one _
  have hz : ∀ a b, a < b → y ≤ a → rise a b y = 0 := fun a b hab h => by
    rw [rise, hump_eq_one hab h, sub_self]
  have ho : ∀ a b, a < b → b ≤ y → rise a b y = 1 := fun a b hab h => by
    rw [rise, hump_eq_zero hab h, sub_zero]
  have hsmall : ∀ a b, a < b → 5 * (y - a) ≤ b - a → rise a b y ≤ 1/5 := fun a b hab h => by
    rw [hrise]
    refine smoothTransition_le_fifth ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hbig : ∀ a b, a < b → 4 * (b - a) ≤ 5 * (y - a) → 4/5 ≤ rise a b y := fun a b hab h => by
    rw [hrise]
    refine four_fifths_le_smoothTransition ?_
    rw [le_div_iff₀ (by linarith)]
    linarith
  simp only [sheetPieces, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    push_cast at hy ⊢ <;> obtain ⟨hu, hv⟩ := hy <;> simp only [pairX]
  all_goals
    try rw [hz 801 809 (by norm_num) (by linarith)]
    try rw [ho 801 809 (by norm_num) (by linarith)]
    try rw [hz 820 830 (by norm_num) (by linarith)]
    try rw [ho 820 830 (by norm_num) (by linarith)]
    try rw [hz 3001 3009 (by norm_num) (by linarith)]
    try rw [ho 3001 3009 (by norm_num) (by linarith)]
    try rw [hz 3100 3110 (by norm_num) (by linarith)]
    try rw [ho 3100 3110 (by norm_num) (by linarith)]
    try rw [hz 3245 3255 (by norm_num) (by linarith)]
    try rw [ho 3245 3255 (by norm_num) (by linarith)]
    try rw [hz 3400 3410 (by norm_num) (by linarith)]
    try rw [ho 3400 3410 (by norm_num) (by linarith)]
    try rw [hz 3545 3555 (by norm_num) (by linarith)]
    try rw [ho 3545 3555 (by norm_num) (by linarith)]
  all_goals
    first
    | (constructor <;>
        linarith [h₀ 801 809, h₁ 801 809, h₀ 3001 3009, h₁ 3001 3009, h₀ 3245 3255,
          h₁ 3245 3255, h₀ 3545 3555, h₁ 3545 3555])
    | (have := hsmall 801 809 (by norm_num) (by linarith)
       constructor <;> linarith [h₀ 801 809])
    | (have := hsmall 3001 3009 (by norm_num) (by linarith)
       constructor <;> linarith [h₀ 3001 3009])
    | (have := hsmall 3245 3255 (by norm_num) (by linarith)
       constructor <;> linarith [h₀ 3245 3255])
    | (have := hsmall 3545 3555 (by norm_num) (by linarith)
       constructor <;> linarith [h₀ 3545 3555])
    | (have := hbig 801 809 (by norm_num) (by linarith)
       constructor <;> linarith [h₁ 801 809])
    | (have := hbig 3001 3009 (by norm_num) (by linarith)
       constructor <;> linarith [h₁ 3001 3009])
    | (have := hbig 3245 3255 (by norm_num) (by linarith)
       constructor <;> linarith [h₁ 3245 3255])
    | (have := hbig 3545 3555 (by norm_num) (by linarith)
       constructor <;> linarith [h₁ 3545 3555])

/-- A height over a window is over one of its intervals; elsewhere the lobes vanish. -/
theorem exists_piece_or_lobes_eq_zero (y : ℝ) :
    (∃ P ∈ sheetPieces, (P.lo : ℝ) ≤ 100 * y ∧ 100 * y ≤ P.hi) ∨ pairLobes y = 0 := by
  refine Classical.or_iff_not_imp_left.2 fun hn => ?_
  have key : ∀ (c w s : ℝ) (i : ℕ) (A B C : SheetPiece), sheetPieces[i]? = some A →
      sheetPieces[i + 1]? = some B → sheetPieces[i + 2]? = some C → A.hi = B.lo → B.hi = C.lo →
      0 < w → s ≤ w ^ 2 → (A.lo : ℝ) = 100 * (c - w) → (C.hi : ℝ) = 100 * (c + w) →
      s ≤ (y - c) ^ 2 := by
    intro c w s i A B C hA hB hC e₁ e₂ hw hs e₃ e₄
    by_contra! h
    have h' : (y - c) ^ 2 < w ^ 2 := h.trans_le hs
    obtain ⟨ha, hb⟩ := abs_lt.1 ((sq_lt_sq₀ (abs_nonneg _) hw.le).1 (by rwa [sq_abs]))
    rcases le_or_gt (100 * y) A.hi with g | g
    · exact hn ⟨A, List.mem_of_getElem? hA, by linarith, g⟩
    rcases le_or_gt (100 * y) B.hi with g' | g'
    · exact hn ⟨B, List.mem_of_getElem? hB, e₁ ▸ g.le, g'⟩
    · exact hn ⟨C, List.mem_of_getElem? hC, e₂ ▸ g'.le, by linarith⟩
  rw [pairLobes,
    hump_eq_zero (by norm_num) (key 805 8 64 0 _ _ _ rfl rfl rfl rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)),
    hump_eq_zero (by norm_num) (key 3005 8 64 3 _ _ _ rfl rfl rfl rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)),
    hump_eq_zero (by norm_num) (key 3550 6 36 9 _ _ _ rfl rfl rfl rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)),
    hump_eq_zero (by norm_num) (key 3250 6 36 6 _ _ _ rfl rfl rfl rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))]
  norm_num

/-- The lobes are at most one. -/
theorem pairLobes_le_one (y : ℝ) : pairLobes y ≤ 1 := by
  have h := fun a b c => hump_le_one a b ((y - c) ^ 2)
  have z : ∀ c, 10 ≤ |y - c| → hump 30 64 ((y - c) ^ 2) = 0 ∧ hump 20 36 ((y - c) ^ 2) = 0 :=
    fun c hc => by
      have : 100 ≤ (y - c) ^ 2 := by rw [← sq_abs]; nlinarith
      exact ⟨hump_eq_zero (by norm_num) (by linarith), hump_eq_zero (by norm_num) (by linarith)⟩
  have far : ∀ c c', 20 ≤ |c' - c| → |y - c'| < 10 → 10 ≤ |y - c| := fun c c' hcc hy => by
    have := abs_sub_le c' y c
    rw [abs_sub_comm c' y] at this
    linarith
  rw [pairLobes]
  rcases lt_or_ge |y - 805| 10 with a | a
  · rw [(z 3005 (far _ 805 (by norm_num) a)).1, (z 3550 (far _ 805 (by norm_num) a)).2,
      (z 3250 (far _ 805 (by norm_num) a)).2]
    linarith [h 30 64 805]
  rcases lt_or_ge |y - 3005| 10 with b | b
  · rw [(z 805 a).1, (z 3550 (far _ 3005 (by norm_num) b)).2,
      (z 3250 (far _ 3005 (by norm_num) b)).2]
    linarith [h 30 64 3005]
  rcases lt_or_ge |y - 3550| 10 with c | c
  · rw [(z 805 a).1, (z 3005 b).1, (z 3250 (far _ 3550 (by norm_num) c)).2]
    linarith [h 20 36 3550]
  · rw [(z 805 a).1, (z 3005 b).1, (z 3550 c).2]
    linarith [h 20 36 3250]

/-! ### Safe boxes -/

/-- The centres and half axes of the data of the holes, in hundredths.  The holes of the thin sheet
are `√3` times as large as the ellipses with these half axes. -/
def holeSize : Fin 4 → ℤ × ℤ × ℤ :=
  ![(80500, 220, 150), (300500, 220, 150), (355000, 200, 50), (325000, 200, 50)]

/-- Heights `u` to `v` and depths `z₀` to `z₁` make a box inside the hole `i` of the thin sheet: its
points are at squared distance at most three from the centre, in the half axes of `holeSize`. -/
abbrev InHole (i : Fin 4) (u v z₀ z₁ : ℤ) : Prop :=
  max ((u - (holeSize i).1) ^ 2) ((v - (holeSize i).1) ^ 2) * (holeSize i).2.2 ^ 2 +
      max (z₀ ^ 2) (z₁ ^ 2) * (holeSize i).2.1 ^ 2 ≤
    3 * (holeSize i).2.1 ^ 2 * (holeSize i).2.2 ^ 2

/-- The box is over none of the interval `P`, on one side of the sheet there, or in the hole. -/
def SheetPiece.Misses (P : SheetPiece) (lo hi : Point) : Prop :=
  hi.2.1 < P.lo ∨ P.hi < lo.2.1 ∨ P.above + 200 ≤ lo.1 ∨ hi.1 ≤ P.below - 200 ∨
    ∃ i ∈ P.hole, InHole i (max P.lo lo.2.1) (min P.hi hi.2.1) lo.2.2 hi.2.2

instance (P : SheetPiece) (lo hi : Point) : Decidable (P.Misses lo hi) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The points, in units of `1/200000`, are on one side of a slanted plane, the sheet over the
interval on the other. -/
def SheetPiece.Slanted (P : SheetPiece) (A B C : Point) : Prop :=
  (∀ D ∈ [A, B, C], D.1 - 4 * D.2.1 ≤ 2000 * (P.below - 200 - 4 * P.hi)) ∨
    ∀ D ∈ [A, B, C], 2000 * (P.above + 200 - 4 * P.lo) ≤ D.1 - 4 * D.2.1

instance (P : SheetPiece) (A B C : Point) : Decidable (P.Slanted A B C) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The least coordinates of three points in units of `1/200000`, in hundredths rounded down. -/
def lowCorner (A B C : Point) : Point :=
  (min A.1 (min B.1 C.1) / 2000, min A.2.1 (min B.2.1 C.2.1) / 2000,
    min A.2.2 (min B.2.2 C.2.2) / 2000)

/-- The greatest coordinates of three points in units of `1/200000`, in hundredths rounded up. -/
def highCorner (A B C : Point) : Point :=
  (max A.1 (max B.1 C.1) / 2000 + 1, max A.2.1 (max B.2.1 C.2.1) / 2000 + 1,
    max A.2.2 (max B.2.2 C.2.2) / 2000 + 1)

/-- The triangle with integer vertices in units of `1/200000` is safe: it is above the sheet, or
above its
band and, over each interval, its box or a slanted plane keeps it off the sheet. -/
def SafeTriangle (A B C : Point) : Prop :=
  1100 ≤ (lowCorner A B C).2.2 ∨ -700 ≤ (lowCorner A B C).2.2 ∧
    ∀ P ∈ sheetPieces, P.Misses (lowCorner A B C) (highCorner A B C) ∨ P.Slanted A B C

instance (A B C : Point) : Decidable (SafeTriangle A B C) :=
  inferInstanceAs (Decidable (_ ∨ _ ∧ ∀ P ∈ sheetPieces, _))

/-- The points of a triangle keep the affine inequalities of the vertices. -/
theorem le_of_mem_triangle {A B C : Point} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ convexHull ℝ {point (1/200000) A, point (1/200000) B, point (1/200000) C}) {u v w : ℝ}
    {m : ℤ} (h : ∀ D ∈ [A, B, C], (m : ℝ) ≤ u * D.1 + v * D.2.1 + w * D.2.2) :
    (m : ℝ) ≤ 200000 * (u * p 0 + v * p 1 + w * p 2) := by
  have hconv : Convex ℝ
      {p : (EuclideanSpace ℝ (Fin 3)) | (m : ℝ) / 200000 ≤ u * p 0 + v * p 1 + w * p 2} := by
    refine convex_halfSpace_ge ⟨fun x y => ?_, fun c x => ?_⟩ _
    · simp; ring
    · simp; ring
  have := convexHull_min (fun q hq => ?_) hconv hp
  · simp only [mem_ofPred_eq] at this
    linarith
  have aux : ∀ D ∈ [A, B, C], point (1/200000) D ∈
      {p : (EuclideanSpace ℝ (Fin 3)) | (m : ℝ) / 200000 ≤ u * p 0 + v * p 1 + w * p 2} :=
      fun D hD => by
    have := h D hD
    simp only [mem_ofPred_eq, point_zero, point_one, point_two]
    linarith
  rcases hq with rfl | rfl | rfl
  exacts [aux A (by simp), aux B (by simp), aux C (by simp)]

/-- A point above the band by one and a half of its half height is beyond twice the domain. -/
theorem two_le_outerQ_of_above {p : EuclideanSpace ℝ (Fin 3)}
    (hd : 3/2 * (2 + 8 * pairLobes (p 1)) ≤ p 2 - (-10 + 6 * pairLobes (p 1))) :
    2 ≤ pairSheet.outerQ (p 1, p 2) := by
  simp only [SheetData.outerQ, pairSheet]
  have h2 : 3/2 ≤ (p 2 - (-10 + 6 * pairLobes (p 1))) / (2 + 8 * pairLobes (p 1)) := by
    rwa [le_div_iff₀ (by linarith [pairLobes_nonneg (p 1)])]
  nlinarith [sq_nonneg ((p 1 - 2150) / 3500)]

/-- The slab is flat at a point across from the thin sheet, beyond its domain or in a hole. -/
theorem slabFun_eq_half_of {p : EuclideanSpace ℝ (Fin 3)} (he : 2 ≤ pairSheet.across p ^ 2 ∨
    2 ≤ pairSheet.outerQ (p 1, p 2) ∨ ∃ i, pairSheet.holeQ i (p 1, p 2) ≤ 3) :
    pairSheet.slabFun p = 1/2 := by
  have hP : pairSheet.slabPlanar (p 1, p 2) = 0 ∨
      hump 1 2 (pairSheet.across p ^ 2) = 0 := by
    have hpos : 0 < pairSheet.slabPlanar (p 1, p 2) →
        pairSheet.outerQ (p 1, p 2) < 2 ∧ ∀ i, 3 < pairSheet.holeQ i (p 1, p 2) :=
      of_holed_pos (by norm_num) (fun _ => by norm_num) pairSheet_isGood.inside
        pairSheet_isGood.apart
    have hmem := (pairSheet_isGood.slabPlanar_mem (p 1, p 2)).1
    rcases he with he | he | ⟨i, he⟩
    · exact Or.inr (hump_eq_zero (by norm_num) he)
    · exact Or.inl (le_antisymm (not_lt.1 fun h' => not_lt.2 he (hpos h').1) hmem)
    · exact Or.inl (le_antisymm (not_lt.1 fun h' => not_lt.2 he ((hpos h').2 i)) hmem)
  simp only [SheetData.slabFun, sheetBump, Function.comp_apply, sheetPlane_apply]
  rcases hP with hP | hP <;> rw [hP] <;> norm_num

/-- **A box in a hole of the thin sheet**: the slab is flat over it. -/
theorem slabFun_eq_half_of_inHole {i : Fin 4} {u v z₀ z₁ : ℤ} (h : InHole i u v z₀ z₁)
    {p : EuclideanSpace ℝ (Fin 3)} (hy : (u : ℝ) ≤ 100 * p 1 ∧ 100 * p 1 ≤ v)
    (hz : (z₀ : ℝ) ≤ 100 * p 2 ∧ 100 * p 2 ≤ z₁) : pairSheet.slabFun p = 1/2 := by
  refine slabFun_eq_half_of (Or.inr (Or.inr ⟨i, ?_⟩))
  have hc : (pairSheet.centre i).1 = ((holeSize i).1 : ℝ) / 100 ∧ (pairSheet.centre i).2 = 0 ∧
      (pairSheet.axes i).1 = ((holeSize i).2.1 : ℝ) / 100 ∧
      (pairSheet.axes i).2 = ((holeSize i).2.2 : ℝ) / 100 ∧ 0 < (holeSize i).2.1 ∧
      0 < (holeSize i).2.2 := by
    fin_cases i <;> simp [pairSheet, holeSize] <;> norm_num
  obtain ⟨c₁, c₂, a₁, a₂, hA, hC⟩ := hc
  simp only [SheetData.holeQ, c₁, c₂, a₁, a₂]
  simp only [InHole] at h
  rify at h hA hC
  set c : ℝ := ((holeSize i).1 : ℝ)
  set A : ℝ := ((holeSize i).2.1 : ℝ)
  set C : ℝ := ((holeSize i).2.2 : ℝ)
  have sqmax : ∀ {u v t : ℝ}, u ≤ t → t ≤ v → t ^ 2 ≤ max (u ^ 2) (v ^ 2) :=
    fun {u v t} hu hv => by
      rcases le_total 0 t with ht | ht
      · exact le_max_of_le_right (pow_le_pow_left₀ ht hv 2)
      · exact le_max_of_le_left (by nlinarith)
  have d₁ := sqmax (t := 100 * p 1 - c) (sub_le_sub_right hy.1 c) (sub_le_sub_right hy.2 c)
  have d₂ := sqmax hz.1 hz.2
  have e₁ := mul_le_mul_of_nonneg_right d₁ (sq_nonneg C)
  have e₂ := mul_le_mul_of_nonneg_right d₂ (sq_nonneg A)
  field_simp
  nlinarith

/-- **A box off the sheet**: where its box misses the intervals of the sheet, or a slanted plane
keeps the point from them, the slab is flat. -/
theorem slabFun_eq_half_of_box {p : EuclideanSpace ℝ (Fin 3)} {lo hi : Point}
    (hx : (lo.1 : ℝ) ≤ 100 * p 0 ∧ 100 * p 0 ≤ hi.1)
    (hy : (lo.2.1 : ℝ) ≤ 100 * p 1 ∧ 100 * p 1 ≤ hi.2.1)
    (hz : (lo.2.2 : ℝ) ≤ 100 * p 2 ∧ 100 * p 2 ≤ hi.2.2) (hband : -700 ≤ lo.2.2)
    (h : ∀ P ∈ sheetPieces, P.Misses lo hi ∨
      100 * (p 0 - 4 * p 1) ≤ (P.below - 200 - 4 * P.hi : ℤ) ∨
      ((P.above + 200 - 4 * P.lo : ℤ) : ℝ) ≤ 100 * (p 0 - 4 * p 1)) :
    pairSheet.slabFun p = 1/2 := by
  rify at hband
  rcases exists_piece_or_lobes_eq_zero (p 1) with ⟨P, hP, hy'⟩ | h0
  swap
  · exact slabFun_eq_half_of (Or.inr (Or.inl (two_le_outerQ_of_above (by
      rw [h0]; linarith [hz.1]))))
  obtain ⟨hb, ha⟩ := pairX_mem_of_piece hP hy'
  have hac : pairSheet.across p = p 0 - pairX (p 1) := by
    simp [SheetData.across, pairSheet]
  rcases h P hP with (g | g | g | g | ⟨i, -, g⟩) | g
  · rify at g; linarith [hy.2, hy'.1]
  · rify at g; linarith [hy.1, hy'.2]
  · rify at g
    exact slabFun_eq_half_of (Or.inl (by rw [hac]; nlinarith [hx.1]))
  · rify at g
    exact slabFun_eq_half_of (Or.inl (by rw [hac]; nlinarith [hx.2]))
  · exact slabFun_eq_half_of_inHole g ⟨by push_cast; exact max_le hy'.1 hy.1,
      by push_cast; exact le_min hy'.2 hy.2⟩ hz
  · push_cast at g
    rcases g with g | g <;>
      exact slabFun_eq_half_of (Or.inl (by rw [hac]; nlinarith [hy'.1, hy'.2]))

/-- **A safe triangle lies in the slab.** -/
theorem convexHull_subset_slab_of_safe {A B C : Point} (h : SafeTriangle A B C) :
    convexHull ℝ {point (1/200000) A, point (1/200000) B, point (1/200000) C} ⊆
      {p | pairSheet.slabFun p < 2} := by
  intro p hp
  show pairSheet.slabFun p < 2
  set lo := lowCorner A B C
  set hi := highCorner A B C
  have le := fun {u v w : ℝ} {m : ℤ} => le_of_mem_triangle (u := u) (v := v) (w := w) (m := m) hp
  have box : ∀ D ∈ [A, B, C], (2000 * lo.1 ≤ D.1 ∧ D.1 ≤ 2000 * hi.1) ∧
      (2000 * lo.2.1 ≤ D.2.1 ∧ D.2.1 ≤ 2000 * hi.2.1) ∧
      2000 * lo.2.2 ≤ D.2.2 ∧ D.2.2 ≤ 2000 * hi.2.2 := fun D hD => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl <;> simp only [lo, hi, lowCorner, highCorner] <;> omega
  have cast' : ∀ {a b : ℤ}, a ≤ b → (a : ℝ) ≤ b := fun hab => Int.cast_le.2 hab
  have hx₀ := le (u := 1) (v := 0) (w := 0) (m := 2000 * lo.1) fun D hD => by
    simpa using cast' (box D hD).1.1
  have hx₁ := le (u := -1) (v := 0) (w := 0) (m := -(2000 * hi.1)) fun D hD => by
    simpa using cast' (box D hD).1.2
  have hy₀ := le (u := 0) (v := 1) (w := 0) (m := 2000 * lo.2.1) fun D hD => by
    simpa using cast' (box D hD).2.1.1
  have hy₁ := le (u := 0) (v := -1) (w := 0) (m := -(2000 * hi.2.1)) fun D hD => by
    simpa using cast' (box D hD).2.1.2
  have hz₀ := le (u := 0) (v := 0) (w := 1) (m := 2000 * lo.2.2) fun D hD => by
    simpa using cast' (box D hD).2.2.1
  have hz₁ := le (u := 0) (v := 0) (w := -1) (m := -(2000 * hi.2.2)) fun D hD => by
    simpa using cast' (box D hD).2.2.2
  push_cast at hx₀ hx₁ hy₀ hy₁ hz₀ hz₁
  rcases h with h | ⟨hz, h⟩
  · refine lt_of_eq_of_lt (slabFun_eq_half_of (Or.inr (Or.inl
      (two_le_outerQ_of_above ?_)))) (by norm_num)
    rify at h
    linarith [pairLobes_le_one (p 1), pairLobes_nonneg (p 1)]
  refine lt_of_eq_of_lt (slabFun_eq_half_of_box (lo := lo) (hi := hi) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hz fun P hP => ?_) (by norm_num)
  refine (h P hP).imp id fun g => g.imp (fun g => ?_) fun g => ?_
  · have := le (u := -1) (v := 4) (w := 0) (m := -(2000 * (P.below - 200 - 4 * P.hi)))
        fun D hD => by
      have := cast' (g D hD)
      push_cast at this ⊢
      linarith
    push_cast at this ⊢
    linarith
  · have := le (u := 1) (v := -4) (w := 0) (m := 2000 * (P.above + 200 - 4 * P.lo)) fun D hD => by
      have := cast' (g D hD)
      push_cast at this ⊢
      linarith
    push_cast at this ⊢
    linarith

end FarFloer.HaydenSundberg

end
