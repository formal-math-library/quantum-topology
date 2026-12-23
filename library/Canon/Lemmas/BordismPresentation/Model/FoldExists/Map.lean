/-
The map of points of a fold.
-/
import Canon.Lemmas.BordismPresentation.Model.FoldExists.FillSpec
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Sides

/-!
# The map of points of a fold

Given the two planar fillings, the product of the segment and a bordism is mapped onto the space
of the fold: the part of profile at most `5/16` of the incoming collar fills the square over the
incoming end outside the U-turn of radius `3/16`, the part of arctangent at most `π/8` of the
outgoing collar fills the square over the outgoing end inside the U-turn of radius `1/8`, and the
rest goes to the middle piece with the height reversed.

## Main definitions

* `BordismPresentation.Fold.edgeCollar`, `BordismPresentation.Fold.midCollar`,
  `BordismPresentation.Fold.bulk`: the three parts of the bordism.
* `BordismPresentation.Fold.foldMap`: the map of points.

## Main results

* `BordismPresentation.Fold.continuous_foldMap`, `BordismPresentation.Fold.surjective_foldMap`,
  `BordismPresentation.Fold.foldMap_eq_iff`: it is a fold map of points.
* `BordismPresentation.Fold.foldMap_downArm`, `foldMap_bottomArm`, `foldMap_upArm`: the segments
  over the incoming end run along the two sides and the source.
-/

open scoped Manifold ContDiff
open Set Function Topology BordismB
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Fold

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-! ### The three parts of the bordism -/

theorem continuous_collarProfileInv_mul : Continuous
    fun t : Icc (0 : ℝ) 1 => collarProfileInv (5 * (t : ℝ) / 16) :=
  contDiffOn_collarProfileInv.continuousOn.comp_continuous (by fun_prop)
    fun t => show 5 * (t : ℝ) / 16 < 1 / 2 by linarith [t.2.2]

theorem continuous_tan_mul : Continuous fun t : Icc (0 : ℝ) 1 => Real.tan (Real.pi * t / 8) :=
  Real.continuousOn_tan.comp_continuous (by fun_prop) fun t => (Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos, t.2.1], by nlinarith [Real.pi_pos, t.2.2]⟩).ne'

variable (S : BordismB M N)

/-- The incoming collar up to the profile `5/16`. -/
def edgeCollar (p : Icc (0 : ℝ) 1 × M.carrier) : S.carrier :=
  S.inCollar (halfLineMk (collarProfileInv (5 * (p.1 : ℝ) / 16)), p.2)

/-- The outgoing collar up to the arctangent `π/8`. -/
def midCollar (p : Icc (0 : ℝ) 1 × N.carrier) : S.carrier :=
  S.outCollar (halfLineMk (Real.tan (Real.pi * p.1 / 8)), p.2)

/-- The points beyond the profile `5/16` and the arctangent `π/8` of the two collars. -/
def bulk : Set S.carrier :=
  (S.inCollar '' {p | halfLineCoord p.1 < collarProfileInv (5 / 16)} ∪
    S.outCollar '' {p | halfLineCoord p.1 < Real.tan (Real.pi / 8)})ᶜ

theorem edgeTime_nonneg (t : Icc (0 : ℝ) 1) : 0 ≤ collarProfileInv (5 * (t : ℝ) / 16) :=
  collarProfileInv_nonneg (by linarith [t.2.1]) (by linarith [t.2.2])

theorem midTime_nonneg (t : Icc (0 : ℝ) 1) : 0 ≤ Real.tan (Real.pi * t / 8) :=
  Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by nlinarith [Real.pi_pos, t.2.1])
    (by nlinarith [Real.pi_pos, t.2.2])

theorem arctan_midTime (t : Icc (0 : ℝ) 1) :
    Real.arctan (Real.tan (Real.pi * t / 8)) = Real.pi * t / 8 :=
  Real.arctan_tan (by nlinarith [Real.pi_pos, t.2.1]) (by nlinarith [Real.pi_pos, t.2.2])

theorem continuous_edgeCollar : Continuous (edgeCollar S) :=
  S.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
    ((Manifold.continuous_halfLineMk.comp
      (continuous_collarProfileInv_mul.comp continuous_fst)).prodMk continuous_snd)

theorem continuous_midCollar : Continuous (midCollar S) :=
  S.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
    ((Manifold.continuous_halfLineMk.comp
      (continuous_tan_mul.comp continuous_fst)).prodMk continuous_snd)

theorem injective_edgeCollar : Injective (edgeCollar S) := by
  intro p q h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (S.injective_inCollar h)
  have h₃ := congrArg (fun t => collarProfile (halfLineCoord t)) h₁
  simp only [Manifold.halfLineCoord_mk_of_nonneg (edgeTime_nonneg _)] at h₃
  rw [collarProfile_collarProfileInv (by linarith [p.1.2.2]),
    collarProfile_collarProfileInv (by linarith [q.1.2.2])] at h₃
  exact Prod.ext (Subtype.ext (by linarith)) h₂

theorem injective_midCollar : Injective (midCollar S) := by
  intro p q h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (S.injective_outCollar h)
  have h₃ := congrArg (fun t => Real.arctan (halfLineCoord t)) h₁
  simp only [Manifold.halfLineCoord_mk_of_nonneg (midTime_nonneg _), arctan_midTime] at h₃
  exact Prod.ext (Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero (by linarith))) h₂

theorem edgeCollar_ne_midCollar (p : Icc (0 : ℝ) 1 × M.carrier)
    (q : Icc (0 : ℝ) 1 × N.carrier) : edgeCollar S p ≠ midCollar S q := fun h =>
  disjoint_left.1 S.disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩

theorem edgeCollar_zero (x : M.carrier) :
    edgeCollar S (left, x) = S.inCollar (halfLineMk 0, x) := by
  simp [edgeCollar, collarProfileInv]

theorem midCollar_zero (y : N.carrier) :
    midCollar S (left, y) = S.outCollar (halfLineMk 0, y) := by
  simp [midCollar]

theorem eq_one_of_edgeCollar_mem_bulk {p : Icc (0 : ℝ) 1 × M.carrier}
    (h : edgeCollar S p ∈ bulk S) : p.1 = right := by
  refine Subtype.ext (le_antisymm p.1.2.2 (le_of_not_gt fun hlt => h (.inl ⟨_, ?_, rfl⟩)))
  show halfLineCoord (halfLineMk _) < _
  rw [Manifold.halfLineCoord_mk_of_nonneg (edgeTime_nonneg _)]
  by_contra! hle
  have hlt' : (p.1 : ℝ) < 1 := hlt
  rw [collarProfileInv, collarProfileInv, div_le_div_iff₀ (by norm_num) (by linarith)] at hle
  linarith

theorem eq_one_of_midCollar_mem_bulk {p : Icc (0 : ℝ) 1 × N.carrier}
    (h : midCollar S p ∈ bulk S) : p.1 = right := by
  refine Subtype.ext (le_antisymm p.1.2.2 (le_of_not_gt fun hlt => h (.inr ⟨_, ?_, rfl⟩)))
  show halfLineCoord (halfLineMk _) < _
  rw [Manifold.halfLineCoord_mk_of_nonneg (midTime_nonneg _)]
  have hlt' : (p.1 : ℝ) < 1 := hlt
  exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by nlinarith [Real.pi_pos, p.1.2.1])
    (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

theorem isClosed_bulk : IsClosed (bulk S) :=
  ((S.isLocalDiffeomorph_inCollar.isOpenMap _ (isOpen_lt
      (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)).union
    (S.isLocalDiffeomorph_outCollar.isOpenMap _ (isOpen_lt
      (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const))).isClosed_compl

theorem mem_foldCore_of_mem_bulk {p : S.carrier} (hp : p ∈ bulk S) (s : Icc (0 : ℝ) 1) :
    (s, p) ∈ foldCore S := by
  rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
  · refine hp (.inl ⟨c, ?_, rfl⟩)
    show halfLineCoord c.1 < collarProfileInv (5 / 16)
    have h := (collarProfile_le_quarter_iff (Manifold.halfLineCoord_nonneg c.1)).1 hc
    norm_num [collarProfileInv]
    linarith
  · refine hp (.inr ⟨c, ?_, rfl⟩)
    have hπ := Real.pi_pos
    exact lt_of_le_of_lt ((arctan_le_iff_le_tan (by linarith) (by linarith)).1 hc)
      (Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith))

/-- Every point lies in one of the three parts. -/
theorem exists_edgeCollar_or (p : S.carrier) :
    (∃ a, p = edgeCollar S a) ∨ (∃ a, p = midCollar S a) ∨ p ∈ bulk S := by
  by_cases h : p ∈ bulk S
  · exact .inr (.inr h)
  rcases not_not.1 h with ⟨⟨t, x⟩, ht, rfl⟩ | ⟨⟨t, y⟩, ht, rfl⟩
  · have ht0 := Manifold.halfLineCoord_nonneg t
    have ht' : halfLineCoord t < collarProfileInv (5 / 16) := ht
    norm_num [collarProfileInv] at ht'
    refine .inl ⟨(⟨16 / 5 * collarProfile (halfLineCoord t), ?_, ?_⟩, x), ?_⟩
    · unfold collarProfile; positivity
    · rw [collarProfile, ← mul_div_assoc, div_le_one (by linarith)]; linarith
    · simp only [edgeCollar]
      rw [show 5 * (16 / 5 * collarProfile (halfLineCoord t)) / 16 =
        collarProfile (halfLineCoord t) by ring, collarProfileInv_collarProfile (by linarith),
        Manifold.halfLineMk_coord]
  · have hπ := Real.pi_pos
    have h' : Real.arctan (halfLineCoord t) ≤ Real.pi / 8 :=
      (arctan_le_iff_le_tan (by linarith) (by linarith)).2 (show halfLineCoord t ≤ _ from ht.le)
    have h0 : 0 ≤ Real.arctan (halfLineCoord t) := by
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono.monotone (Manifold.halfLineCoord_nonneg t)
    refine .inr (.inl ⟨(⟨8 * Real.arctan (halfLineCoord t) / Real.pi, by positivity,
      (div_le_one hπ).2 (by linarith)⟩, y), ?_⟩)
    simp only [midCollar]
    rw [show Real.pi * (8 * Real.arctan (halfLineCoord t) / Real.pi) / 8 =
      Real.arctan (halfLineCoord t) by field_simp, Real.tan_arctan, Manifold.halfLineMk_coord]

/-! ### The values -/

/-- The point of the product of the square and `Y` at a position over a point. -/
def squarePoint {Y : ClosedOrientedManifold m} (z : ℝ × ℝ) (x : Y.carrier) :
    Icc (0 : ℝ) 1 × (BordismB.cylinder Y).carrier :=
  (projIcc 0 1 zero_le_one z.1,
    (cylinderDiffeomorph Y).symm (projIcc 0 1 zero_le_one z.2, x))

theorem squarePos_squarePoint {Y : ClosedOrientedManifold m} {z : ℝ × ℝ} (hz : z ∈ unitSquare)
    (x : Y.carrier) : squarePos (squarePoint z x) = z := by
  simp [squarePos, squarePoint, projIcc_of_mem _ hz.1, projIcc_of_mem _ hz.2]

theorem squareBase_squarePoint {Y : ClosedOrientedManifold m} (z : ℝ × ℝ) (x : Y.carrier) :
    squareBase (squarePoint z x) = x := by
  simp [squareBase, squarePoint]

theorem squarePoint_squarePos {Y : ClosedOrientedManifold m}
    (q : Icc (0 : ℝ) 1 × (BordismB.cylinder Y).carrier) :
    squarePoint (squarePos q) (squareBase q) = q :=
  square_ext (squarePos_squarePoint (squarePos_mem q) _) (squareBase_squarePoint _ _)

theorem squarePos_mem_unitSquare {Y : ClosedOrientedManifold m}
    (q : Icc (0 : ℝ) 1 × (BordismB.cylinder Y).carrier) : squarePos q ∈ unitSquare :=
  squarePos_mem q

theorem continuous_squarePoint {Y : ClosedOrientedManifold m} :
    Continuous fun p : (ℝ × ℝ) × Y.carrier => squarePoint p.1 p.2 :=
  (continuous_projIcc.comp (continuous_fst.comp continuous_fst)).prodMk
    ((cylinderDiffeomorph Y).symm.continuous.comp
      ((continuous_projIcc.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))

theorem coe_pair_mem_unitSquare (a : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    ((a.1 : ℝ), (a.2 : ℝ)) ∈ unitSquare :=
  ⟨a.1.2, a.2.2⟩

variable {f g : ℝ × ℝ → ℝ × ℝ} (hf : IsEdgeFill f) (hg : IsMidFill g)

include hf in
/-- The values of the filling over the incoming end lie in its piece. -/
theorem squarePoint_edgeFill_mem (a : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (x : M.carrier) :
    squarePoint (f ((a.1 : ℝ), (a.2 : ℝ))) x ∈ foldInEnd M := by
  have h := hf.bijOn.mapsTo (coe_pair_mem_unitSquare a)
  show 1 / 16 < bendRadius _
  rw [squarePos_squarePoint h.1]
  linarith [show 3 / 16 ≤ bendRadius _ from h.2]

include hg in
theorem midFill_mem (a : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    g ((a.1 : ℝ), (a.2 : ℝ)) ∈ unitSquare ∧ bendRadius (g ((a.1 : ℝ), (a.2 : ℝ))) ≤ 1 / 8 := by
  rcases a.2.2.1.eq_or_lt with h | h
  · rw [← h, hg.zero _ a.1.2, bendRadius_of_le (by norm_num)]
    exact ⟨⟨⟨by norm_num, le_rfl⟩, by norm_num, by norm_num⟩, by norm_num⟩
  · exact (hg.bijOn.mapsTo ⟨coe_pair_mem_unitSquare a, h⟩).1

include hg in
/-- The values of the filling over the outgoing end lie in its piece. -/
theorem squarePoint_midFill_mem (a : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (y : N.carrier) :
    squarePoint (g ((a.1 : ℝ), (a.2 : ℝ))) y ∈ foldOutEnd N := by
  show bendRadius _ < 1 / 4
  rw [squarePos_squarePoint (midFill_mem hg a).1]
  linarith [(midFill_mem hg a).2]

/-- The piece over the incoming end, filled by the incoming collar. -/
def edgeFillPoint (a : Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × M.carrier)) : foldInEnd M :=
  ⟨_, squarePoint_edgeFill_mem hf (a.1, a.2.1) a.2.2⟩

/-- The piece over the outgoing end, filled by the outgoing collar. -/
def midFillPoint (a : Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × N.carrier)) : foldOutEnd N :=
  ⟨_, squarePoint_midFill_mem hg (a.1, a.2.1) a.2.2⟩

theorem continuous_edgeFillPoint : Continuous (edgeFillPoint (M := M) hf) :=
  (continuous_squarePoint.comp ((hf.continuousOn.comp_continuous (by fun_prop)
    fun a => coe_pair_mem_unitSquare (a.1, a.2.1)).prodMk
      (continuous_snd.comp continuous_snd))).subtype_mk _

theorem continuous_midFillPoint : Continuous (midFillPoint (N := N) hg) :=
  (continuous_squarePoint.comp ((hg.continuousOn.comp_continuous (by fun_prop)
    fun a => coe_pair_mem_unitSquare (a.1, a.2.1)).prodMk
      (continuous_snd.comp continuous_snd))).subtype_mk _

theorem injective_edgeFillPoint : Injective (edgeFillPoint (M := M) hf) := by
  rintro ⟨s, t, x⟩ ⟨s', t', x'⟩ h
  have h₁ := congrArg (fun z : foldInEnd M => squarePos z.1) h
  have h₂ := congrArg (fun z : foldInEnd M => squareBase z.1) h
  simp only [edgeFillPoint, squarePos_squarePoint
    (hf.bijOn.mapsTo (coe_pair_mem_unitSquare (_, _))).1] at h₁
  simp only [edgeFillPoint, squareBase_squarePoint] at h₂
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hf.bijOn.injOn (coe_pair_mem_unitSquare (s, t))
    (coe_pair_mem_unitSquare (s', t')) h₁)
  obtain rfl : s = s' := Subtype.ext e₁
  obtain rfl : t = t' := Subtype.ext e₂
  rw [h₂]

theorem midFillPoint_eq {a b : Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × N.carrier)}
    (h : midFillPoint hg a = midFillPoint hg b) :
    a = b ∨ a.2.1 = left ∧ b.2.1 = left ∧ a.2.2 = b.2.2 := by
  obtain ⟨s, t, y⟩ := a
  obtain ⟨s', t', y'⟩ := b
  have h₁ := congrArg (fun z : foldOutEnd N => squarePos z.1) h
  have h₂ := congrArg (fun z : foldOutEnd N => squareBase z.1) h
  simp only [midFillPoint, squarePos_squarePoint (midFill_mem hg (_, _)).1] at h₁
  simp only [midFillPoint, squareBase_squarePoint] at h₂
  rcases t.2.1.eq_or_lt with ht | ht
  · rcases t'.2.1.eq_or_lt with ht' | ht'
    · exact .inr ⟨Subtype.ext ht.symm, Subtype.ext ht'.symm, h₂⟩
    · rw [← ht, hg.zero _ s.2] at h₁
      exact ((hg.bijOn.mapsTo ⟨coe_pair_mem_unitSquare (s', t'), ht'⟩).2 h₁.symm).elim
  · rcases t'.2.1.eq_or_lt with ht' | ht'
    · rw [← ht', hg.zero _ s'.2] at h₁
      exact ((hg.bijOn.mapsTo ⟨coe_pair_mem_unitSquare (s, t), ht⟩).2 h₁).elim
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hg.bijOn.injOn
        ⟨coe_pair_mem_unitSquare (s, t), ht⟩ ⟨coe_pair_mem_unitSquare (s', t'), ht'⟩ h₁)
      obtain rfl : s = s' := Subtype.ext e₁
      obtain rfl : t = t' := Subtype.ext e₂
      exact .inl (by rw [h₂])

theorem surjective_edgeFillPoint {q : foldInEnd M} (hq : 3 / 16 ≤ bendRadius (squarePos q.1)) :
    ∃ a, edgeFillPoint hf a = q := by
  obtain ⟨⟨s, t⟩, hst, h⟩ := hf.bijOn.surjOn ⟨squarePos_mem_unitSquare q.1, hq⟩
  refine ⟨(⟨s, hst.1⟩, ⟨t, hst.2⟩, squareBase q.1), Subtype.ext ?_⟩
  show squarePoint (f (s, t)) _ = q.1
  rw [h, squarePoint_squarePos]

theorem surjective_midFillPoint {q : foldOutEnd N} (hq : bendRadius (squarePos q.1) ≤ 1 / 8) :
    ∃ a, midFillPoint hg a = q := by
  by_cases h0 : squarePos q.1 = (1, 1 / 2)
  · refine ⟨(left, left, squareBase q.1), Subtype.ext ?_⟩
    show squarePoint (g (0, 0)) _ = q.1
    rw [hg.zero 0 (left_mem_Icc.2 zero_le_one), ← h0, squarePoint_squarePos]
  · obtain ⟨⟨s, t⟩, hst, h⟩ := hg.bijOn.surjOn ⟨⟨squarePos_mem_unitSquare q.1, hq⟩, h0⟩
    refine ⟨(⟨s, hst.1.1⟩, ⟨t, hst.1.2⟩, squareBase q.1), Subtype.ext ?_⟩
    show squarePoint (g (s, t)) _ = q.1
    rw [h, squarePoint_squarePos]

/-! ### The map of points -/

variable [Nonempty (M.carrier ⊕ N.carrier)]

include hf in
theorem foldIn_edgeFillPoint_top (s : Icc (0 : ℝ) 1) (x : M.carrier)
    (h : (unitInterval.symm s, edgeCollar S (right, x)) ∈ foldCore S) :
    foldIn S (edgeFillPoint hf (s, right, x)) =
      foldMid S ⟨(unitInterval.symm s, edgeCollar S (right, x)), h⟩ := by
  have hmem := (hf.bijOn.mapsTo (coe_pair_mem_unitSquare (s, right))).1
  obtain ⟨hR, hh⟩ := hf.top s s.2
  have hpos : squarePos (edgeFillPoint hf (s, right, x)).1 = f ((s : ℝ), 1) :=
    squarePos_squarePoint hmem x
  refine ((foldMid_eq_foldIn_iff S).2 ⟨?_, ?_⟩).symm
  · rw [hpos]
    exact ⟨by rw [hR]; norm_num, by rw [hR]; norm_num⟩
  · simp only [inShift, inTime, hpos, hR, hh]
    refine Prod.ext ?_ ?_
    · refine Subtype.ext ?_
      rw [projIcc_of_mem _ ⟨by linarith [s.2.2], by linarith [s.2.1]⟩]
      rfl
    · show S.inCollar _ = S.inCollar _
      rw [show squareBase (edgeFillPoint hf (s, right, x)).1 = x from squareBase_squarePoint _ _]
      norm_num

include hg in
theorem foldOut_midFillPoint_top (s : Icc (0 : ℝ) 1) (y : N.carrier)
    (h : (unitInterval.symm s, midCollar S (right, y)) ∈ foldCore S) :
    foldOut S (midFillPoint hg (s, right, y)) =
      foldMid S ⟨(unitInterval.symm s, midCollar S (right, y)), h⟩ := by
  have hmem := (midFill_mem hg (s, right)).1
  obtain ⟨hR, hh⟩ := hg.top s s.2
  have hpos : squarePos (midFillPoint hg (s, right, y)).1 = g ((s : ℝ), 1) :=
    squarePos_squarePoint hmem y
  refine ((foldMid_eq_foldOut_iff S).2 ⟨?_, ?_⟩).symm
  · rw [hpos]
    exact ⟨by rw [hR]; norm_num, by rw [hR]; norm_num⟩
  · simp only [outShift, outTime, hpos, hR, hh]
    refine Prod.ext ?_ ?_
    · refine Subtype.ext ?_
      rw [projIcc_of_mem _ ⟨by linarith [s.2.2], by linarith [s.2.1]⟩]
      rfl
    · show S.outCollar _ = S.outCollar _
      rw [show squareBase (midFillPoint hg (s, right, y)).1 = y from squareBase_squarePoint _ _]
      norm_num [div_eq_mul_inv]

include hf hg in
/-- The three formulas give one continuous map. -/
theorem exists_foldMap :
    ∃ q : Icc (0 : ℝ) 1 × S.carrier → FoldSpace S, Continuous q ∧
      (∀ a, q (a.1, edgeCollar S a.2) = foldIn S (edgeFillPoint hf a)) ∧
      (∀ a, q (a.1, midCollar S a.2) = foldOut S (midFillPoint hg a)) ∧
      ∀ s p (hp : p ∈ bulk S),
        q (s, p) = foldMid S ⟨(unitInterval.symm s, p), mem_foldCore_of_mem_bulk S hp _⟩ := by
  have : CompactSpace (bulk S) := isCompact_iff_compactSpace.1 (isClosed_bulk S).isCompact
  have : Nonempty (FoldSpace S) := by
    obtain ⟨e⟩ := (inferInstance : Nonempty (FoldEnds M N))
    exact ⟨(foldGluing S).inl e⟩
  let P : (Icc (0 : ℝ) 1 × M.carrier) ⊕ ((Icc (0 : ℝ) 1 × N.carrier) ⊕ bulk S) → S.carrier :=
    Sum.elim (edgeCollar S) (Sum.elim (midCollar S) Subtype.val)
  have hPc : Continuous P :=
    (continuous_edgeCollar S).sumElim ((continuous_midCollar S).sumElim continuous_subtype_val)
  have hPs : Surjective P := fun p => by
    rcases exists_edgeCollar_or S p with ⟨a, rfl⟩ | ⟨a, rfl⟩ | hp
    · exact ⟨.inl a, rfl⟩
    · exact ⟨.inr (.inl a), rfl⟩
    · exact ⟨.inr (.inr ⟨p, hp⟩), rfl⟩
  let H : Icc (0 : ℝ) 1 × ((Icc (0 : ℝ) 1 × M.carrier) ⊕
      ((Icc (0 : ℝ) 1 × N.carrier) ⊕ bulk S)) → FoldSpace S := fun q =>
    Sum.elim (fun c => foldIn S (edgeFillPoint hf (q.1, c)))
      (Sum.elim (fun c => foldOut S (midFillPoint hg (q.1, c)))
        fun c => foldMid S ⟨(unitInterval.symm q.1, c.1), mem_foldCore_of_mem_bulk S c.2 _⟩) q.2
  have hH : Continuous H := by
    have e : H = Sum.elim (fun c => foldIn S (edgeFillPoint hf c))
        (Sum.elim (fun c => foldOut S (midFillPoint hg c))
          (fun c : Icc (0 : ℝ) 1 × bulk S =>
            foldMid S ⟨(unitInterval.symm c.1, c.2.1), mem_foldCore_of_mem_bulk S c.2.2 _⟩) ∘
            Homeomorph.prodSumDistrib) ∘ Homeomorph.prodSumDistrib := by
      funext q
      rcases q with ⟨s, c | c | c⟩ <;> rfl
    rw [e]
    exact (Continuous.sumElim ((isOpenEmbedding_foldIn S).continuous.comp
      (continuous_edgeFillPoint hf)) ((Continuous.sumElim
        ((isOpenEmbedding_foldOut S).continuous.comp (continuous_midFillPoint hg))
        ((isOpenEmbedding_foldMid S).continuous.comp (((unitInterval.continuous_symm.comp
          continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _))).comp
        (Homeomorph.continuous _))).comp (Homeomorph.continuous _)
  have hfac : FactorsThrough H (Prod.map id P) := by
    rintro ⟨s, c⟩ ⟨s', c'⟩ he
    obtain ⟨rfl, hP⟩ : s = s' ∧ P c = P c' := Prod.ext_iff.1 he
    have hci : ∀ (d : Icc (0 : ℝ) 1 × M.carrier) (e : bulk S), edgeCollar S d = e →
        H (s, .inl d) = H (s, .inr (.inr e)) := fun d e hde => by
      have h1 := eq_one_of_edgeCollar_mem_bulk S (hde ▸ e.2)
      obtain ⟨t, x⟩ := d
      obtain rfl := h1
      obtain ⟨e, he'⟩ := e
      obtain rfl : edgeCollar S (right, x) = e := hde
      exact foldIn_edgeFillPoint_top S hf s x _
    have hco : ∀ (d : Icc (0 : ℝ) 1 × N.carrier) (e : bulk S), midCollar S d = e →
        H (s, .inr (.inl d)) = H (s, .inr (.inr e)) := fun d e hde => by
      have h1 := eq_one_of_midCollar_mem_bulk S (hde ▸ e.2)
      obtain ⟨t, y⟩ := d
      obtain rfl := h1
      obtain ⟨e, he'⟩ := e
      obtain rfl : midCollar S (right, y) = e := hde
      exact foldOut_midFillPoint_top S hg s y _
    rcases c with c | c | c <;> rcases c' with c' | c' | c' <;>
      simp only [P, Sum.elim_inl, Sum.elim_inr] at hP
    · rw [injective_edgeCollar S hP]
    · exact (edgeCollar_ne_midCollar S c c' hP).elim
    · exact hci c c' hP
    · exact (edgeCollar_ne_midCollar S c' c hP.symm).elim
    · rw [injective_midCollar S hP]
    · exact hco c c' hP
    · exact (hci c' c hP.symm).symm
    · exact (hco c' c hP.symm).symm
    · rw [Subtype.ext hP]
  have hq : IsQuotientMap (Prod.map id P :
      Icc (0 : ℝ) 1 × ((Icc (0 : ℝ) 1 × M.carrier) ⊕ ((Icc (0 : ℝ) 1 × N.carrier) ⊕ bulk S)) → _) :=
    (continuous_id.prodMap hPc).isClosedMap.isQuotientMap (continuous_id.prodMap hPc)
      (surjective_id.prodMap hPs)
  have hv : ∀ c, extend (Prod.map id P) H (fun _ => Classical.arbitrary _) (Prod.map id P c) =
      H c := hfac.extend_apply _
  exact ⟨extend (Prod.map id P) H fun _ => Classical.arbitrary _,
    hq.continuous_iff.2 (hH.congr fun c => (hv c).symm), fun a => hv (a.1, .inl a.2),
    fun a => hv (a.1, .inr (.inl a.2)), fun s p hp => hv (s, .inr (.inr ⟨p, hp⟩))⟩

/-- The map of points of the fold. -/
def foldMap : Icc (0 : ℝ) 1 × S.carrier → FoldSpace S :=
  Classical.choose (exists_foldMap S hf hg)

/-- The map of points is continuous. -/
theorem continuous_foldMap : Continuous (foldMap S hf hg) :=
  (Classical.choose_spec (exists_foldMap S hf hg)).1

/-- The values on the incoming collar. -/
theorem foldMap_edgeCollar (s : Icc (0 : ℝ) 1) (a : Icc (0 : ℝ) 1 × M.carrier) :
    foldMap S hf hg (s, edgeCollar S a) = foldIn S (edgeFillPoint hf (s, a)) :=
  (Classical.choose_spec (exists_foldMap S hf hg)).2.1 (s, a)

/-- The values on the outgoing collar. -/
theorem foldMap_midCollar (s : Icc (0 : ℝ) 1) (a : Icc (0 : ℝ) 1 × N.carrier) :
    foldMap S hf hg (s, midCollar S a) = foldOut S (midFillPoint hg (s, a)) :=
  (Classical.choose_spec (exists_foldMap S hf hg)).2.2.1 (s, a)

/-- The values on the rest. -/
theorem foldMap_bulk (s : Icc (0 : ℝ) 1) {p : S.carrier} (hp : p ∈ bulk S) :
    foldMap S hf hg (s, p) =
      foldMid S ⟨(unitInterval.symm s, p), mem_foldCore_of_mem_bulk S hp _⟩ :=
  (Classical.choose_spec (exists_foldMap S hf hg)).2.2.2 s p hp

/-- A point of the rest which goes into the piece over the incoming end with radius at least
`3/16` is on the incoming collar. -/
theorem exists_edgeCollar_of_foldMap_eq {s : Icc (0 : ℝ) 1} {p : S.carrier} (hp : p ∈ bulk S)
    {a : Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × M.carrier)}
    (h : foldMap S hf hg (s, p) = foldIn S (edgeFillPoint hf a)) :
    ∃ b, p = edgeCollar S b := by
  rw [foldMap_bulk S hf hg s hp, foldMid_eq_foldIn_iff] at h
  obtain ⟨hband, he⟩ := h
  have hR : 3 / 16 ≤ bendRadius (squarePos (edgeFillPoint hf a).1) := by
    have hm := hf.bijOn.mapsTo (coe_pair_mem_unitSquare (a.1, a.2.1))
    simp only [edgeFillPoint, squarePos_squarePoint hm.1]
    exact hm.2
  have h0 := bendRadius_pos_of_mem hband
  refine ⟨(⟨16 / 5 * (1 / 2 - bendRadius (squarePos (edgeFillPoint hf a).1)),
    by linarith [hband.2], by linarith⟩, squareBase (edgeFillPoint hf a).1), ?_⟩
  rw [show p = (inShift S (edgeFillPoint hf a).1).2 from congrArg Prod.snd he]
  simp only [inShift, edgeCollar, inTime]
  ring_nf

/-- A point of the rest which goes into the piece over the outgoing end with radius at most `1/8`
is on the outgoing collar. -/
theorem exists_midCollar_of_foldMap_eq {s : Icc (0 : ℝ) 1} {p : S.carrier} (hp : p ∈ bulk S)
    {a : Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × N.carrier)}
    (h : foldMap S hf hg (s, p) = foldOut S (midFillPoint hg a)) :
    ∃ b, p = midCollar S b := by
  rw [foldMap_bulk S hf hg s hp, foldMid_eq_foldOut_iff] at h
  obtain ⟨hband, he⟩ := h
  have hR : bendRadius (squarePos (midFillPoint hg a).1) ≤ 1 / 8 := by
    simp only [midFillPoint, squarePos_squarePoint (midFill_mem hg (a.1, a.2.1)).1]
    exact (midFill_mem hg (a.1, a.2.1)).2
  refine ⟨(⟨8 * bendRadius (squarePos (midFillPoint hg a).1),
    by linarith [bendRadius_nonneg (squarePos (midFillPoint hg a).1)], by linarith⟩,
    squareBase (midFillPoint hg a).1), ?_⟩
  rw [show p = (outShift S (midFillPoint hg a).1).2 from congrArg Prod.snd he]
  simp only [outShift, midCollar, outTime]
  ring_nf

/-- The map of points is injective but for the segments over the outgoing end. -/
theorem foldMap_eq_iff (a b : Icc (0 : ℝ) 1 × S.carrier) :
    foldMap S hf hg a = foldMap S hf hg b ↔
      a = b ∨ ∃ y, a.2 = S.outCollar (halfLineMk 0, y) ∧ b.2 = S.outCollar (halfLineMk 0, y) := by
  obtain ⟨s, p⟩ := a
  obtain ⟨s', p'⟩ := b
  constructor
  · intro h
    have hII : ∀ c c', p = edgeCollar S c → p' = edgeCollar S c' → (s, p) = (s', p') := by
      rintro c c' rfl rfl
      rw [foldMap_edgeCollar, foldMap_edgeCollar] at h
      obtain ⟨rfl, rfl⟩ :=
        Prod.ext_iff.1 (injective_edgeFillPoint hf ((isOpenEmbedding_foldIn S).injective h))
      rfl
    have hOO : ∀ c c', p = midCollar S c → p' = midCollar S c' → (s, p) = (s', p') ∨
        ∃ y, p = S.outCollar (halfLineMk 0, y) ∧ p' = S.outCollar (halfLineMk 0, y) := by
      rintro c c' rfl rfl
      rw [foldMap_midCollar, foldMap_midCollar] at h
      rcases midFillPoint_eq hg ((isOpenEmbedding_foldOut S).injective h) with e | ⟨e₁, e₂, e₃⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
        exact .inl rfl
      · obtain ⟨t, y⟩ := c
        obtain ⟨t', y'⟩ := c'
        obtain rfl := e₁
        obtain rfl := e₂
        obtain rfl := e₃
        exact .inr ⟨y, midCollar_zero S y, midCollar_zero S y⟩
    rcases exists_edgeCollar_or S p with ⟨c, hc⟩ | ⟨c, hc⟩ | hb <;>
      rcases exists_edgeCollar_or S p' with ⟨c', hc'⟩ | ⟨c', hc'⟩ | hb'
    · exact .inl (hII c c' hc hc')
    · rw [hc, hc', foldMap_edgeCollar, foldMap_midCollar] at h
      exact (foldIn_ne_foldOut S _ _ h).elim
    · obtain ⟨c', hc'⟩ := exists_edgeCollar_of_foldMap_eq S hf hg hb'
        (h.symm.trans (by rw [hc, foldMap_edgeCollar]))
      exact .inl (hII c c' hc hc')
    · rw [hc, hc', foldMap_edgeCollar, foldMap_midCollar] at h
      exact (foldIn_ne_foldOut S _ _ h.symm).elim
    · exact hOO c c' hc hc'
    · obtain ⟨c', hc'⟩ := exists_midCollar_of_foldMap_eq S hf hg hb'
        (h.symm.trans (by rw [hc, foldMap_midCollar]))
      exact hOO c c' hc hc'
    · obtain ⟨c, hc⟩ := exists_edgeCollar_of_foldMap_eq S hf hg hb
        (h.trans (by rw [hc', foldMap_edgeCollar]))
      exact .inl (hII c c' hc hc')
    · obtain ⟨c, hc⟩ := exists_midCollar_of_foldMap_eq S hf hg hb
        (h.trans (by rw [hc', foldMap_midCollar]))
      exact hOO c c' hc hc'
    · rw [foldMap_bulk S hf hg s hb, foldMap_bulk S hf hg s' hb'] at h
      obtain ⟨h₁, h₂⟩ :=
        Prod.ext_iff.1 (congrArg Subtype.val ((isOpenEmbedding_foldMid S).injective h))
      exact .inl (Prod.ext (unitInterval.symm_bijective.injective h₁) h₂)
  · rintro (h | ⟨y, rfl, rfl⟩)
    · rw [h]
    · rw [← midCollar_zero, foldMap_midCollar, foldMap_midCollar]
      refine congrArg (foldOut S) (Subtype.ext ?_)
      simp only [midFillPoint, hg.zero _ s.2, hg.zero _ s'.2]

/-- The map of points is surjective. -/
theorem surjective_foldMap : Surjective (foldMap S hf hg) := by
  have hI : ∀ q : foldInEnd M, 3 / 16 ≤ bendRadius (squarePos q.1) →
      ∃ a, foldMap S hf hg a = foldIn S q := fun q hq => by
    obtain ⟨a, rfl⟩ := surjective_edgeFillPoint hf hq
    exact ⟨_, foldMap_edgeCollar S hf hg a.1 a.2⟩
  have hO : ∀ q : foldOutEnd N, bendRadius (squarePos q.1) ≤ 1 / 8 →
      ∃ a, foldMap S hf hg a = foldOut S q := fun q hq => by
    obtain ⟨a, rfl⟩ := surjective_midFillPoint hg hq
    exact ⟨_, foldMap_midCollar S hf hg a.1 a.2⟩
  have hM : ∀ c : foldCore S, ∃ a, foldMap S hf hg a = foldMid S c := fun c => by
    obtain ⟨⟨s, p⟩, hc⟩ := c
    by_cases hp : p ∈ bulk S
    · exact ⟨(unitInterval.symm s, p), (foldMap_bulk S hf hg _ hp).trans
        (congrArg (foldMid S) (Subtype.ext (Prod.ext (unitInterval.symm_symm s) rfl)))⟩
    rcases not_not.1 hp with ⟨c', hlt, rfl⟩ | ⟨c', hlt, rfl⟩
    · have h0 := Manifold.halfLineCoord_nonneg c'.1
      have h5 : collarProfile (halfLineCoord c'.1) < 5 / 16 := by
        have hlt' : halfLineCoord c'.1 < collarProfileInv (5 / 16) := hlt
        norm_num [collarProfileInv] at hlt'
        rw [collarProfile, div_lt_iff₀ (by linarith)]
        linarith
      obtain ⟨q, hq, hR⟩ :=
        exists_foldIn_eq_foldMid S (c := ⟨(s, _), hc⟩) (p := c') rfl (by linarith)
      exact hq ▸ hI q (by rw [hR]; linarith)
    · have hπ := Real.pi_pos
      have h8 : Real.arctan (halfLineCoord c'.1) ≤ Real.pi / 8 :=
        (arctan_le_iff_le_tan (by linarith) (by linarith)).2
          (show halfLineCoord c'.1 ≤ _ from le_of_lt hlt)
      obtain ⟨q, hq, hR⟩ :=
        exists_foldOut_eq_foldMid S (c := ⟨(s, _), hc⟩) (p := c') rfl (by linarith)
      exact hq ▸ hO q (by rw [hR, div_le_iff₀ hπ]; linarith)
  intro z
  rcases exists_foldIn_or_foldOut_or_foldMid S z with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨c, rfl⟩
  · rcases le_or_gt (3 / 16) (bendRadius (squarePos q.1)) with h | h
    · exact hI q h
    · have hb : squarePos q.1 ∈ bendBand := ⟨q.2, by linarith⟩
      rw [← (foldMid_eq_foldIn_iff S (p := ⟨inShift S q.1, inShift_mem_foldCore S hb⟩)).2 ⟨hb, rfl⟩]
      exact hM _
  · rcases le_or_gt (bendRadius (squarePos q.1)) (1 / 8) with h | h
    · exact hO q h
    · have hb : squarePos q.1 ∈ bendBand := ⟨by linarith, q.2⟩
      rw [← (foldMid_eq_foldOut_iff S
        (p := ⟨outShift S q.1, outShift_mem_foldCore S hb⟩)).2 ⟨hb, rfl⟩]
      exact hM _
  · exact hM c

/-- The first quarters over the incoming end run down the incoming side. -/
theorem foldMap_downArm (u : Icc (0 : ℝ) 1) (x : M.carrier) :
    foldMap S hf hg (downArm u, S.inCollar (halfLineMk 0, x)) =
      foldInCollar S (halfLineMk 0, (cylinderDiffeomorph M).symm (u, x)) := by
  rw [← edgeCollar_zero, foldMap_edgeCollar]
  refine congrArg (foldIn S) (Subtype.ext ?_)
  show squarePoint (f ((downArm u : ℝ), (left : ℝ))) x =
    endLeft M (halfLineMk 0, (cylinderDiffeomorph M).symm (u, x))
  rw [show ((left : Icc (0 : ℝ) 1) : ℝ) = 0 from rfl, hf.down, endLeft,
    Manifold.shrunkCollar_of_lt (by norm_num) (by simp [halfLineMk])]
  refine square_ext ((squarePos_squarePoint ⟨u.2, le_rfl, zero_le_one⟩ x).trans ?_) ?_
  · simp only [squarePos, sideCollar, Diffeomorph.apply_symm_apply]
    exact Prod.ext rfl ((cylinderInCollar_fst_eq_zero_iff (X := M.carrier) (halfLineMk 0, x)).2
      (by simp)).symm
  · simp only [squareBase, squarePoint, sideCollar, Diffeomorph.apply_symm_apply]
    rfl

/-- The middle halves over the incoming end run along the source. -/
theorem foldMap_bottomArm (u : Icc (0 : ℝ) 1) (x : M.carrier) :
    foldMap S hf hg (bottomArm u, S.inCollar (halfLineMk 0, x)) =
      foldSourceCollar S (halfLineMk 0, (cylinderDiffeomorph M).symm (u, x)) := by
  rw [← edgeCollar_zero, foldMap_edgeCollar]
  refine congrArg (foldIn S) (Subtype.ext ?_)
  show squarePoint (f ((bottomArm u : ℝ), (left : ℝ))) x =
    endSource M (halfLineMk 0, (cylinderDiffeomorph M).symm (u, x))
  rw [show ((left : Icc (0 : ℝ) 1) : ℝ) = 0 from rfl, hf.bottom, endSource,
    Manifold.shrunkCollar_of_lt (by norm_num) (by simp [halfLineMk])]
  refine square_ext ((squarePos_squarePoint ⟨⟨le_rfl, zero_le_one⟩, u.2⟩ x).trans ?_) ?_
  · refine Prod.ext ((cylinderInCollar_fst_eq_zero_iff _).2 (by simp)).symm ?_
    show (u : ℝ) = ((cylinderDiffeomorph M ((cylinderDiffeomorph M).symm (u, x))).1 : ℝ)
    rw [Diffeomorph.apply_symm_apply]
  · show _ = (cylinderDiffeomorph M ((cylinderDiffeomorph M).symm (u, x))).2
    rw [squareBase_squarePoint, Diffeomorph.apply_symm_apply]

/-- The last quarters over the incoming end run up the outgoing side. -/
theorem foldMap_upArm (u : Icc (0 : ℝ) 1) (x : M.carrier) :
    foldMap S hf hg (upArm u, S.inCollar (halfLineMk 0, x)) =
      foldOutCollar S (halfLineMk 0, (cylinderDiffeomorph M).symm (u, x)) := by
  rw [← edgeCollar_zero, foldMap_edgeCollar]
  refine congrArg (foldIn S) (Subtype.ext ?_)
  show squarePoint (f ((upArm u : ℝ), (left : ℝ))) x =
    endRight M (halfLineMk 0, (cylinderDiffeomorph M).symm (u, x))
  rw [show ((left : Icc (0 : ℝ) 1) : ℝ) = 0 from rfl, hf.up, endRight,
    Manifold.shrunkCollar_of_lt (by norm_num) (by simp [halfLineMk])]
  refine square_ext ((squarePos_squarePoint ⟨u.2, zero_le_one, le_rfl⟩ x).trans ?_) ?_
  · simp only [squarePos, sideCollar, Diffeomorph.apply_symm_apply]
    exact Prod.ext rfl ((cylinderOutCollar_fst_eq_one_iff (X := M.carrier) (halfLineMk 0, x)).2
      (by simp)).symm
  · simp only [squareBase, squarePoint, sideCollar, Diffeomorph.apply_symm_apply]
    rfl

end BordismPresentation.Fold
