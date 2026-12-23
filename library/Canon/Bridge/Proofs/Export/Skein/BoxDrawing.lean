/-
Drawings in the square read in coordinates with a bounded range of levels.
-/
import Canon.Export.Skein.BoxInsertion
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarMatchings
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.DiagramBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Drawings in the square

A crossingless drawing of a diagram in the square is a planar tangle of its matching without
circles.  Read through levels in `(-2, 2)` that fix `-1` and `1` it is one again, and the straight
lines outside the square stay what they are.

## Main results

* `Export.IsSquareDrawing.isPlanarTangle`, `Export.IsSquareDrawing.abs_fst_lt`
* `Export.boxLevel`, `Export.exists_preimage_boxLevel`
-/

open Set Function
open scoped ContDiff
open Canon.Skein (IsPlanarTangle stripEnd)
open Canon.Skein.BoxAlgebra (flatPt)
open Canon.Skein.BoxAlgebra.TailEnds (stripTails)

noncomputable section

namespace Export

variable {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {D : TemperleyLiebB.Diagram m n}
  {T : Set (ℝ × ℝ)}

/-- The middle plane of the box is the plane of flat points. -/
theorem boxPlane_eq_flatPt : boxPlane = flatPt := by
  funext w
  ext i
  fin_cases i <;> simp [boxPlane, flatPt, Canon.Skein.Encircling.graphPt]

/-- The lines outside the square are the straight tails. -/
theorem boxTails_eq_stripTails : boxTails x y = stripTails x y := rfl

/-- A drawing in the square is a planar tangle without circles. -/
theorem IsSquareDrawing.isPlanarTangle (h : IsSquareDrawing x y D T) :
    IsPlanarTangle x y (-1) 1 T (TemperleyLiebB.Diagram.toMatching D) 0 := by
  obtain ⟨γ, hγ, hsym, hdis, rfl⟩ := h
  have hend : ∀ p, boxEnd x y p = stripEnd x y (-1) 1 p := fun p => rfl
  refine ⟨⟨fun p => γ p '' Icc 0 1, fun i => i.elim0, by simp, fun p => ?_, fun i => i.elim0,
    fun p q h₁ h₂ => hdis p q h₁ h₂, fun _ i => i.elim0, fun i => i.elim0⟩⟩
  obtain ⟨hc, -, h0, h1, hin⟩ := hγ p
  refine ⟨isCompact_Icc.image_of_continuousOn hc, (isConnected_Icc zero_le_one).image _ hc,
    ⟨0, left_mem_Icc.2 zero_le_one, h0.trans (hend p)⟩, hsym p, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hlev : ∀ q, (boxEnd x y q).2 ∈ Icc (-1 : ℝ) 1 := by
    rintro (i | j) <;> norm_num [boxEnd]
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
  · exact ⟨h0 ▸ hlev p, fun _ => .inl (h0.trans (hend p))⟩
  · exact ⟨h1 ▸ hlev _, fun _ => .inr (h1.trans (hend _))⟩
  · obtain ⟨-, h2⟩ := hin hu'
    exact ⟨Ioo_subset_Icc_self h2,
      fun h3 => h3.elim (fun e => absurd e h2.1.ne') fun e => absurd e h2.2.ne⟩

/-- A drawing with ends strictly between the sides of the square stays strictly between them. -/
theorem IsSquareDrawing.abs_fst_lt (h : IsSquareDrawing x y D T) (hx : ∀ i, |x i| < 1)
    (hy : ∀ j, |y j| < 1) : ∀ w ∈ T, |w.1| < 1 := by
  obtain ⟨γ, hγ, -, -, rfl⟩ := h
  rintro w hw
  obtain ⟨p, u, hu, rfl⟩ := mem_iUnion.1 hw
  have hend : ∀ q, |(boxEnd x y q).1| < 1 := by
    rintro (i | j)
    exacts [hx i, hy j]
  obtain ⟨-, -, h0, h1, hin⟩ := hγ p
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
  · exact h0 ▸ hend p
  · exact h1 ▸ hend _
  · exact abs_lt.2 (hin hu').1

/-- Levels in `(-2, 2)` that fix `-1` and `1`. -/
def boxLevel (t : ℝ) : ℝ := 4 / Real.pi * Real.arctan t

/-- The levels in `(-2, 2)` brought back to the line. -/
def boxLevelInv (s : ℝ) : ℝ := Real.tan (s * (Real.pi / 4))

/-- The levels are smooth. -/
lemma contDiff_boxLevel : ContDiff ℝ ∞ boxLevel :=
  contDiff_const.mul Real.contDiff_arctan

/-- The levels have positive derivative. -/
lemma deriv_boxLevel_pos (t : ℝ) : 0 < deriv boxLevel t := by
  rw [show deriv boxLevel t = 4 / Real.pi * (1 / (1 + t ^ 2)) from
    ((Real.hasDerivAt_arctan t).const_mul (4 / Real.pi)).deriv]
  positivity

/-- The levels increase. -/
lemma strictMono_boxLevel : StrictMono boxLevel := strictMono_of_deriv_pos deriv_boxLevel_pos

/-- The level `1` is fixed. -/
lemma boxLevel_one : boxLevel 1 = 1 := by
  rw [boxLevel, Real.arctan_one]
  field_simp

/-- The level `-1` is fixed. -/
lemma boxLevel_neg_one : boxLevel (-1) = -1 := by
  rw [boxLevel, Real.arctan_neg, Real.arctan_one]
  field_simp

/-- The levels stay in `(-2, 2)`. -/
lemma abs_boxLevel_lt (t : ℝ) : |boxLevel t| < 2 := by
  have h1 := Real.arctan_lt_pi_div_two t
  have h2 := Real.neg_pi_div_two_lt_arctan t
  rw [boxLevel, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div,
    div_lt_iff₀ Real.pi_pos]
  nlinarith [abs_lt.2 ⟨h2, h1⟩]

/-- `boxLevelInv` is a right inverse on `[-1, 1]`. -/
lemma boxLevel_boxLevelInv {s : ℝ} (hs : |s| ≤ 1) : boxLevel (boxLevelInv s) = s := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  rw [boxLevel, boxLevelInv, Real.arctan_tan (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])]
  field_simp

/-- `boxLevelInv` is continuous on `[-1, 1]`. -/
lemma continuousOn_boxLevelInv : ContinuousOn boxLevelInv (Icc (-1) 1) :=
  Real.continuousOn_tan_Ioo.comp (by fun_prop) fun s hs => by
    constructor <;> nlinarith [hs.1, hs.2, Real.pi_pos]

/-- **A drawing read in the levels.** -/
theorem exists_preimage_boxLevel (hT : IsPlanarTangle x y (-1) 1 T
      (TemperleyLiebB.Diagram.toMatching D) 0) (hT1 : ∀ w ∈ T, |w.1| < 1) :
    ∃ T', IsPlanarTangle x y (-1) 1 T' (TemperleyLiebB.Diagram.toMatching D) 0 ∧
      (∀ w ∈ T', |w.1| < 1) ∧
      Prod.map id boxLevel ⁻¹' (T ∪ stripTails x y) = T' ∪ stripTails x y := by
  have hlev : ∀ w ∈ T, boxLevel (boxLevelInv w.2) = w.2 := fun w hw =>
    boxLevel_boxLevelInv (abs_le.2 (hT.level_mem hw))
  have hg := strictMono_boxLevel
  refine ⟨Prod.map id boxLevelInv '' T, hT.imageOn ?_ ?_ (fun i => ?_) (fun j => ?_)
    (fun w hw => ?_), ?_, ?_⟩
  · exact continuousOn_fst.prodMk
      (continuousOn_boxLevelInv.comp continuousOn_snd fun w hw => hT.level_mem hw)
  · intro v hv w hw h
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
    refine Prod.ext e1 ?_
    rw [← hlev v hv, ← hlev w hw]
    exact congrArg boxLevel e2
  · refine Prod.ext rfl (hg.injective ?_)
    show boxLevel (boxLevelInv (-1)) = boxLevel (-1)
    rw [boxLevel_boxLevelInv (by norm_num), boxLevel_neg_one]
  · refine Prod.ext rfl (hg.injective ?_)
    show boxLevel (boxLevelInv 1) = boxLevel 1
    rw [boxLevel_boxLevelInv (by norm_num), boxLevel_one]
  · simp only [Prod.map_snd, mem_Icc]
    obtain ⟨h1, h2⟩ := hT.level_mem hw
    refine ⟨⟨hg.le_iff_le.1 ?_, hg.le_iff_le.1 ?_⟩, fun h => ?_, fun h => ?_⟩
    · rwa [boxLevel_neg_one, hlev w hw]
    · rwa [boxLevel_one, hlev w hw]
    · rw [← hlev w hw, h, boxLevel_neg_one]
    · rw [← hlev w hw, h, boxLevel_one]
  · rintro _ ⟨w, hw, rfl⟩
    exact hT1 w hw
  · have h1 : ∀ t, boxLevel t ≤ -1 ↔ t ≤ -1 := fun t => by
      conv_lhs => rw [← boxLevel_neg_one, hg.le_iff_le]
    have h2 : ∀ t, 1 ≤ boxLevel t ↔ 1 ≤ t := fun t => by
      conv_lhs => rw [← boxLevel_one, hg.le_iff_le]
    ext w
    constructor
    · rintro (h | ⟨h, hi⟩ | ⟨h, hj⟩)
      · refine .inl ⟨Prod.map id boxLevel w, h, Prod.ext rfl (hg.injective ?_)⟩
        have h3 := hlev _ h
        simp only [Prod.map_snd] at h3 ⊢
        exact h3
      · exact .inr (.inl ⟨(h1 _).1 h, hi⟩)
      · exact .inr (.inr ⟨(h2 _).1 h, hj⟩)
    · rintro (⟨v, hv, rfl⟩ | ⟨h, hi⟩ | ⟨h, hj⟩)
      · refine .inl ?_
        have h3 : Prod.map id boxLevel (Prod.map id boxLevelInv v) = v := by
          simp only [Prod.map, id, hlev v hv]
        rwa [h3]
      · exact .inr (.inl ⟨(h1 _).2 h, hi⟩)
      · exact .inr (.inr ⟨(h2 _).2 h, hj⟩)

end Export

end
