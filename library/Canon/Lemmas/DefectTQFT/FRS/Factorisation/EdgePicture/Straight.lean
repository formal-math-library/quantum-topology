/-
The straight picture of the edge in the coordinates of the column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.EdgePicture.Value

/-!
# The straight picture of the edge in the column

In the coordinates of the column, a fortieth of the grid, the straight picture of the edge is taken
to the end of the family by an isotopy supported in the open square.

## Main definitions

* `DefectTQFT.FRS.straightCurve`, `DefectTQFT.FRS.straightSquare`: the straight picture.

## Main results

* `DefectTQFT.FRS.exists_isIsotopy_straight`: the isotopy.
-/

open Set Filter RibbonGraphB CompactFamily
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- The ribbons of the straight picture in the coordinates of the column. -/
def straightCurve (r : Fin 6) (s : ℝ) : ℝ × ℝ :=
  ((straightPoint r s).1 / 40, (straightPoint r s).2 / 40)

/-- The coupons of the straight picture: that of the vertex on `M` is upside down. -/
def straightSquare : Fin 3 → ℝ × ℝ → ℝ × ℝ
  | 0 => fun q => ((26 + 6 * q.1) / 40, (19 + 2 * q.2) / 40)
  | 1 => fun q => ((12 - 3 * q.1) / 40, (21 - 2 * q.2) / 40)
  | 2 => fun q => ((37 / 2 + 3 * q.1) / 40, (34 + 2 * q.2) / 40)

theorem contDiff_straightCurve (r : Fin 6) : ContDiff ℝ ∞ (straightCurve r) :=
  ((contDiff_straightPoint r).fst.div_const 40).prodMk
    ((contDiff_straightPoint r).snd.div_const 40)

theorem straightCurve_mem (r : Fin 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    straightCurve r s ∈ unitSquare := by
  have key : (straightPoint r s).1 ∈ Icc (0 : ℝ) 40 ∧ (straightPoint r s).2 ∈ Icc (0 : ℝ) 40 := by
    have H := isEdgeHeight_edgeTurnHeight
    obtain ⟨h1, h2⟩ := hs
    have d := straightDepth_mem ⟨h1, h2⟩
    have d' := straightDepth_mem (s := 1 - s) ⟨by linarith, by linarith⟩
    have e := H.mem (28 - 15 / 2 * s)
    have e' := H.mem (11 + 17 / 2 * s)
    simp only [mem_Icc, mem_Ioo] at d d' e e' ⊢
    fin_cases r <;> simp [straightPoint] <;> refine ⟨?_, ?_, ?_⟩ <;> try constructor
    all_goals linarith
  exact ⟨⟨div_nonneg key.1.1 (by norm_num), (div_le_one (by norm_num)).2 key.1.2⟩,
    div_nonneg key.2.1 (by norm_num), (div_le_one (by norm_num)).2 key.2.2⟩

theorem straightSquare_mem (d : Fin 3) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    straightSquare d q ∈ unitSquare := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  fin_cases d <;> simp [straightSquare, unitSquare] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> first
      | exact div_nonneg (by linarith) (by norm_num)
      | exact (div_le_one (by norm_num)).2 (by linarith)

/-- **The turn of the straight picture.**  An isotopy supported in the open square takes the
straight picture to the turned one. -/
theorem exists_isIsotopy_straight :
    ∃ (K : Set (ℝ × ℝ)) (φ : ℝ → ℝ × ℝ → ℝ × ℝ),
      IsIsotopy K φ ∧ K ⊆ Ioo 0 1 ×ˢ Ioo 0 1 ∧
      (∀ r s, φ 1 (straightCurve r s) = (edgeTurnFamily 1).curve r s) ∧
      ∀ d, ∀ q ∈ unitSquare, φ 1 (straightSquare d q) = (edgeTurnFamily 1).square d q := by
  obtain ⟨K, φ, hφ, hK, hφ₁⟩ := exists_isIsotopy_edgeTurnPoint
  set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 ((40 : ℝ)⁻¹) (by norm_num))
  have hL : ∀ p : ℝ × ℝ, L p = (p.1 / 40, p.2 / 40) := fun p => by
    refine Prod.ext ?_ ?_ <;> simp [L, div_eq_inv_mul, Units.smul_def]
  have hL' : ∀ p : ℝ × ℝ, L.symm (p.1 / 40, p.2 / 40) = p := fun p => by
    rw [← hL, L.symm_apply_apply]
  refine ⟨_, _, hφ.conj L, ?_, fun r s => ?_, fun d q hq => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨⟨a, b⟩, c, d⟩ := hK hp
    rw [hL]
    exact ⟨⟨div_pos (by linarith) (by norm_num), (div_lt_one (by norm_num)).2 (by linarith)⟩,
      div_pos (by linarith) (by norm_num), (div_lt_one (by norm_num)).2 (by linarith)⟩
  · show L (φ 1 (L.symm (straightCurve r s))) = _
    rw [straightCurve, hL', hφ₁, hL]
    exact (edgeTurnFamily_one_curve r s).symm
  · show L (φ 1 (L.symm (straightSquare d q))) = _
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    refine Eq.trans ?_ (edgeTurnFamily_one_square d q).symm
    fin_cases d
    · simp only [straightSquare]
      rw [hL' (26 + 6 * q.1, 19 + 2 * q.2), hφ₁,
        edgeTurnPoint_of_far (by nlinarith [sq_nonneg (19 + 2 * q.2 - 20)]), hL]
      rfl
    · simp only [straightSquare]
      rw [hL' (12 - 3 * q.1, 21 - 2 * q.2), hφ₁, edgeTurnPoint_of_near (by nlinarith), hL]
      refine Prod.ext ?_ ?_ <;> simp [turnBox] <;> ring
    · simp only [straightSquare]
      rw [hL' (37 / 2 + 3 * q.1, 34 + 2 * q.2), hφ₁, edgeTurnPoint_of_far (by nlinarith), hL]
      rfl

end DefectTQFT.FRS

end
