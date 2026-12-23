/-
The straight region at the reference place.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Straightened
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Height
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.SeamPoint

/-!
# The straight region at the reference place

In the row of `g + 2` slots the region from the slot `1`, moved back by one, is a quadrilateral
symmetric about the middle of its slots: its corners are the apexes and the two nearest ends of
the slits beside it.  Its inside is the open quadrilateral off the slits, and each triangle lies
on one side of each slit.

## Main definitions

* `FieldTheoryResults.Orbifold.referenceQuad`, `referenceDomain`: the quadrilateral, its inside.
* `FieldTheoryResults.Orbifold.referencePoint`: the straight points, moved back.

## Main results

* `FieldTheoryResults.Orbifold.regionPoint_reference`: they are the straight points of the region.
* `FieldTheoryResults.Orbifold.exists_referencePoint_eq`: they cover the quadrilateral.
* `FieldTheoryResults.Orbifold.regionInside_reference`: the inside.
-/

open Set Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Index number rowTable rowStage slots turnover
  gapLeft gapRight)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ}

/-- The middle of the slots of a region of `g` slots from the slot `0`. -/
def regionMiddle (g : ℕ) : ℝ :=
  ((g : ℝ) - 1) / 2

/-- From the middle to the nearest end of the slit after the region. -/
def quadSide (g : ℕ) : ℂ :=
  (((g : ℝ) + 1) / 2 : ℝ) - (1 / 20 : ℝ) • slitDir

/-- The height of the apexes at the reference place. -/
def quadHeight (g : ℕ) : ℝ :=
  peak (g + 2)

/-- The coordinate across the quadrilateral: `1` at its right corner, `0` at the apexes. -/
def quadAcross (g : ℕ) (z : ℂ) : ℝ :=
  (z.re - regionMiddle g) / (quadSide g).re

/-- The coordinate up the quadrilateral: `1` at the top, `0` at the two middle corners. -/
def quadUp (g : ℕ) (z : ℂ) : ℝ :=
  (z.im - quadAcross g z * (quadSide g).im) / quadHeight g

/-- The closed quadrilateral. -/
def referenceQuad (g : ℕ) : Set ℂ :=
  {z | |quadAcross g z| + |quadUp g z| ≤ 1}

/-- The inside of the quadrilateral off the slits. -/
def referenceDomain (g : ℕ) : Set ℂ :=
  {z | |quadAcross g z| + |quadUp g z| < 1 ∧
    ∀ k : Fin g, (frame (slots g k) z).im = 0 → 1 / 20 < |(frame (slots g k) z).re|}

/-- The corners of the triangles of the region, in the increasing order, moved back by one. -/
def referenceCorner (g : ℕ) : RegionIndex g → Fin 3 → ℂ
  | .inl (k, false) => ![⟨regionMiddle g, -quadHeight g⟩, (k.val : ℂ) - (1 / 20 : ℝ) • slitDir,
      (k.val : ℂ) + (1 / 20 : ℝ) • slitDir]
  | .inl (k, true) => ![(k.val : ℂ) - (1 / 20 : ℝ) • slitDir,
      (k.val : ℂ) + (1 / 20 : ℝ) • slitDir, ⟨regionMiddle g, quadHeight g⟩]
  | .inr (k, false) => ![⟨regionMiddle g, -quadHeight g⟩, (k.val : ℂ) - (1 / 20 : ℝ) • slitDir,
      (k.val : ℂ) - 1 + (1 / 20 : ℝ) • slitDir]
  | .inr (k, true) => ![(k.val : ℂ) - (1 / 20 : ℝ) • slitDir,
      (k.val : ℂ) - 1 + (1 / 20 : ℝ) • slitDir, ⟨regionMiddle g, quadHeight g⟩]

/-- A straight point of the reference region, moved back by one. -/
def referencePoint (g : ℕ) (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) : ℂ :=
  ∑ l, (q l : ℝ) • referenceCorner g x l

/-- The straight points depend continuously on the weights. -/
theorem continuous_referencePoint (x : RegionIndex g) : Continuous (referencePoint g x) :=
  continuous_finsetSum _ fun l _ =>
    ((continuous_apply l).comp continuous_subtype_val).smul continuous_const

/-- Whether a triangle of the region is above the slots. -/
def regionUpper : RegionIndex g → Bool
  | .inl (_, b) => b
  | .inr (_, b) => b

/-- The reference place is allowed. -/
theorem reference_le (g : ℕ) : 1 + g ≤ g + 2 :=
  by omega

/-- The straight points of the region at the reference place. -/
theorem regionPoint_reference (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) :
    regionPoint (reference_le g) x q = referencePoint g x q + 1 := by
  have hmid : mid (g + 2) = regionMiddle g + 1 := by
    simp only [mid, regionMiddle]
    push_cast
    ring
  have key : ∀ l, position (slots (g + 2)) ((rowTable (g + 2) (regionTri (reference_le g) x)).1 l) =
      referenceCorner g x l + 1 := fun l => by
    rcases x with ⟨⟨k, hk⟩, b⟩ | ⟨⟨k, hk⟩, b⟩ <;> cases b <;> fin_cases l <;>
      simp [regionTri, rowTable, rowStage, Stages.row, Stages.rowClockwise, turnover,
        Equiv.swap_apply_of_ne_of_ne, referenceCorner, position, slots, gapLeft, gapRight,
        Fin.ext_iff, Fin.val_pred, quadHeight] <;>
      first
      | (rw [dif_neg (by omega)]; simp; ring)
      | (apply Complex.ext <;> simp [hmid] <;> ring)
  unfold regionPoint point referencePoint
  simp only [key, Fin.sum_univ_three, Complex.real_smul]
  have h : (q 0 : ℂ) + q 1 + q 2 = 1 := by exact_mod_cast congrArg Complex.ofReal (sum_simplex q)
  linear_combination h

/-- The side of the quadrilateral, in numbers. -/
theorem quadSide_re_im (g : ℕ) :
    (quadSide g).re = ((g : ℝ) + 1) / 2 - 9999 / 200020 ∧ (quadSide g).im = -(10 / 10001) := by
  simp [quadSide, slitDir]
  norm_num

theorem quadSide_re_pos (g : ℕ) : 0 < (quadSide g).re := by
  rw [(quadSide_re_im g).1]
  linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]

theorem quadHeight_eq (g : ℕ) : quadHeight g = 1000 * ((g : ℝ) + 3) := by
  simp only [quadHeight, peak]
  push_cast
  ring

theorem quadHeight_pos (g : ℕ) : 0 < quadHeight g := by
  rw [quadHeight_eq]
  positivity

/-- The two coordinates give back the point. -/
theorem re_im_of_quad (g : ℕ) (z : ℂ) :
    z.re = regionMiddle g + quadAcross g z * (quadSide g).re ∧
      z.im = quadUp g z * quadHeight g + quadAcross g z * (quadSide g).im := by
  constructor
  · rw [quadAcross, div_mul_cancel₀ _ (quadSide_re_pos g).ne', add_sub_cancel]
  · rw [quadUp, div_mul_cancel₀ _ (quadHeight_pos g).ne', sub_add_cancel]

/-- The coordinates are affine. -/
theorem quad_sum (g : ℕ) (c : Fin 3 → ℂ) (q : stdSimplex ℝ (Fin 3)) :
    quadAcross g (∑ l, (q l : ℝ) • c l) = ∑ l, q l * quadAcross g (c l) ∧
      quadUp g (∑ l, (q l : ℝ) • c l) = ∑ l, q l * quadUp g (c l) := by
  have h : q 0 = 1 - q 1 - q 2 := by linarith [sum_simplex q]
  constructor <;> simp [quadUp, quadAcross, Fin.sum_univ_three, h] <;> ring

theorem continuous_quad (g : ℕ) :
    Continuous fun z => |quadAcross g z| + |quadUp g z| := by
  unfold quadUp quadAcross
  fun_prop

/-- The ends of the slits and the apexes of the region are in the quadrilateral. -/
theorem referenceCorner_mem (x : RegionIndex g) (l : Fin 3) :
    referenceCorner g x l ∈ referenceQuad g := by
  obtain ⟨hA, hA'⟩ := quadSide_re_im g
  have hHv := quadHeight_eq g
  have hA0 := quadSide_re_pos g
  have hH0 := quadHeight_pos g
  have apex : ∀ y, |y| = quadHeight g → (⟨regionMiddle g, y⟩ : ℂ) ∈ referenceQuad g :=
    fun y hy => by
    simp [referenceQuad, quadAcross, quadUp, abs_div, hy, abs_of_pos hH0, hH0.ne']
  have key : ∀ x, -(quadSide g).re + 1 / 2 ≤ x → x ≤ (quadSide g).re →
      |x / (quadSide g).re| + |(x / (quadSide g).re - 1) * (10 / 10001) / quadHeight g| ≤ 1 :=
    fun x h₁ h₂ => by
    have e : (x / (quadSide g).re - 1) * (10 / 10001) / quadHeight g =
        -(((quadSide g).re - x) * (10 / 10001) / ((quadSide g).re * quadHeight g)) := by
      field_simp
      ring
    have hAH := mul_pos hA0 hH0
    rw [e, abs_neg, abs_div (((quadSide g).re - x) * _), abs_of_pos hAH,
      abs_of_nonneg (mul_nonneg (sub_nonneg.2 h₂) (by norm_num)), abs_div, abs_of_pos hA0,
      ← mul_div_mul_right |x| _ hH0.ne', ← add_div, div_le_one hAH]
    rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · nlinarith [mul_nonneg (sub_nonneg.2 h₂) (show 0 ≤ quadHeight g - 1 by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h₁) (show 0 ≤ quadHeight g by linarith)]
  have ends : ∀ j : ℕ, j ≤ g → ((j : ℂ) - (1 / 20 : ℝ) • slitDir ∈ referenceQuad g) ∧
      ((j : ℂ) - 1 + (1 / 20 : ℝ) • slitDir ∈ referenceQuad g) := fun j hj => by
    have hj' : (j : ℝ) ≤ g := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    constructor
    · set v : ℂ := (j : ℂ) - (1 / 20 : ℝ) • slitDir
      set x := (j : ℝ) - 9999 / 200020 - regionMiddle g
      have e₁ : quadAcross g v = x / (quadSide g).re := by
        simp [quadAcross, v, x, slitDir]; ring
      have e₂ : quadUp g v = (x / (quadSide g).re - 1) * (10 / 10001) / quadHeight g := by
        rw [quadUp, e₁]; simp [v, slitDir, hA']; ring
      rw [referenceQuad, mem_ofPred_eq, e₁, e₂]
      exact key x (by simp only [x, regionMiddle]; linarith)
        (by simp only [x, regionMiddle]; linarith)
    · set v : ℂ := (j : ℂ) - 1 + (1 / 20 : ℝ) • slitDir
      set x := -((j : ℝ) - 1 + 9999 / 200020 - regionMiddle g)
      have e₁ : quadAcross g v = -(x / (quadSide g).re) := by
        simp [quadAcross, v, x, slitDir]; ring
      have e₂ : quadUp g v = -((x / (quadSide g).re - 1) * (10 / 10001) / quadHeight g) := by
        rw [quadUp, e₁]; simp [v, slitDir, hA']; ring
      rw [referenceQuad, mem_ofPred_eq, e₁, e₂, abs_neg, abs_neg]
      exact key x (by simp only [x, regionMiddle]; linarith)
        (by simp only [x, regionMiddle]; linarith)
  have top := apex (quadHeight g) (abs_of_pos hH0)
  have bot := apex (-quadHeight g) (by rw [abs_neg, abs_of_pos hH0])
  rcases x with ⟨k, b⟩ | ⟨k, b⟩
  · have h₁ := (ends _ k.isLt.le).1
    have h₂ : (k.val : ℂ) + (1 / 20 : ℝ) • slitDir ∈ referenceQuad g := by
      simpa using (ends (k.val + 1) k.isLt).2
    cases b <;> fin_cases l <;> simp [referenceCorner] <;>
      first | exact top | exact bot | simpa using h₁ | simpa using h₂
  · have h₁ := (ends _ (Fin.is_le k)).1
    have h₂ := (ends _ (Fin.is_le k)).2
    cases b <;> fin_cases l <;> simp [referenceCorner] <;>
      first | exact top | exact bot | simpa using h₁ | simpa using h₂

/-- The triangles of the region are in the quadrilateral. -/
theorem referencePoint_mem (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) :
    referencePoint g x q ∈ referenceQuad g := by
  obtain ⟨e₁, e₂⟩ := quad_sum g (referenceCorner g x) q
  have h : ∀ l, |quadAcross g (referenceCorner g x l)| + |quadUp g (referenceCorner g x l)| ≤ 1 :=
    referenceCorner_mem x
  have b₁ := Finset.abs_sum_le_sum_abs (fun l => q l * quadAcross g (referenceCorner g x l))
    Finset.univ
  have b₂ := Finset.abs_sum_le_sum_abs (fun l => q l * quadUp g (referenceCorner g x l))
    Finset.univ
  rw [referenceQuad, mem_ofPred_eq, referencePoint, e₁, e₂]
  simp only [abs_mul, Fin.sum_univ_three, abs_of_nonneg (stdSimplex.zero_le q _)] at b₁ b₂ ⊢
  have hs := sum_simplex q
  linarith [mul_le_mul_of_nonneg_left (h 0) (stdSimplex.zero_le q 0),
    mul_le_mul_of_nonneg_left (h 1) (stdSimplex.zero_le q 1),
    mul_le_mul_of_nonneg_left (h 2) (stdSimplex.zero_le q 2)]

/-- A point of a triangle of the row is that of its numbered stage, with the weights turned. -/
theorem regionPoint_eq_stage {n a : ℕ} (h : a + g ≤ n) (x : RegionIndex g)
    (q : stdSimplex ℝ (Fin 3)) :
    point (position (slots n)) (rowStage n) (regionTri h x)
      (stdSimplex.map (turnover (rowTable n (regionTri h x)).2) q) = regionPoint h x q := by
  rw [← funext (Stages.anticlockwise_rowTable n)]
  exact point_turnover (slots n) (rowTable n) (regionTri h x) q

/-- The slots at the reference place, moved back by one. -/
theorem frame_reference (k : Fin g) (z : ℂ) :
    frame (slots (g + 2) ⟨1 + k.val, by omega⟩) (z + 1) = frame (slots g k) z := by
  simp [frame, slots]
  ring

/-- A triangle beside a slit that is not its own does not meet it inside. -/
theorem le_abs_re_of_ne (x : RegionIndex g) (k : Fin g) (hx : ∀ b, x ≠ .inl (k, b))
    (q : stdSimplex ℝ (Fin 3)) (h₀ : (frame (slots g k) (referencePoint g x q)).im = 0) :
    1 / 20 ≤ |(frame (slots g k) (referencePoint g x q)).re| := by
  by_contra hlt
  push Not at hlt
  rw [← frame_reference, ← regionPoint_reference, ← regionPoint_eq_stage] at h₀ hlt
  have hs := ((Stages.triangulates_rowStage (g + 2)).onEdge_slit_iff _ _ _).2.2 ⟨h₀, hlt⟩
  obtain ⟨l, hl, -⟩ := exists_corner hs.2.1
  obtain ⟨l', hl', -⟩ := exists_corner hs.2.2
  rcases x with ⟨⟨j, hj⟩, b⟩ | ⟨⟨j, hj⟩, b⟩
  · refine hx b ?_
    cases b <;> fin_cases l <;>
      simp [regionTri, rowStage, Stages.row, Fin.ext_iff] at hl <;>
      simp [Fin.ext_iff] <;> omega
  · cases b <;> fin_cases l <;> fin_cases l' <;>
      simp [regionTri, rowStage, Stages.row, gapLeft, gapRight, Fin.ext_iff, Fin.val_pred]
        at hl hl' <;>
      (try split_ifs at hl hl') <;>
      simp [Fin.ext_iff] at hl hl' <;> omega

/-- The slot triangle above a slit is on its upper side, that below on its lower. -/
theorem frame_im_of_slot (k : Fin g) (q : stdSimplex ℝ (Fin 3)) :
    0 ≤ (frame (slots g k) (referencePoint g (.inl (k, true)) q)).im ∧
      (frame (slots g k) (referencePoint g (.inl (k, false)) q)).im ≤ 0 := by
  have hk : (k.val : ℝ) + 1 ≤ g := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k.val := by positivity
  constructor <;>
  · simp [frame, referencePoint, referenceCorner, Fin.sum_univ_three, slots, Complex.div_im,
      slitDir, Complex.normSq_apply, regionMiddle, quadHeight_eq]
    field_simp
    have := sum_simplex q
    nlinarith [stdSimplex.zero_le q 0, stdSimplex.zero_le q 1, stdSimplex.zero_le q 2]

/-- **Each triangle is on one side of each slit.** -/
theorem referencePoint_side (x : RegionIndex g) (k : Fin g) :
    (regionUpper x = true ∧ ∀ q, 0 ≤ (frame (slots g k) (referencePoint g x q)).im) ∨
      (regionUpper x = false ∧ ∀ q, (frame (slots g k) (referencePoint g x q)).im ≤ 0) ∨
      ∀ q, (frame (slots g k) (referencePoint g x q)).im = 0 →
        1 / 20 ≤ |(frame (slots g k) (referencePoint g x q)).re| := by
  by_cases hx : ∀ b, x ≠ .inl (k, b)
  · exact Or.inr (Or.inr fun q => le_abs_re_of_ne x k hx q)
  push Not at hx
  obtain ⟨b, rfl⟩ := hx
  cases b
  · exact Or.inr (Or.inl ⟨rfl, fun q => (frame_im_of_slot k q).2⟩)
  · exact Or.inl ⟨rfl, fun q => (frame_im_of_slot k q).1⟩

/-- Every point of a slit is a point of the slot triangle on each side of it. -/
theorem exists_referencePoint_slit (k : Fin g) (b : Bool) {r : ℝ} (hr : |r| ≤ 1 / 20) :
    ∃ q, referencePoint g (.inl (k, b)) q = (k.val : ℂ) + r • slitDir := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hr
  cases b
  · refine ⟨⟨![0, 1 / 2 - 10 * r, 1 / 2 + 10 * r], fun l => ?_, ?_⟩, ?_⟩
    · fin_cases l <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; norm_num
    · simp [referencePoint, referenceCorner, Fin.sum_univ_three, Complex.real_smul,
        show ∀ (f : Fin 3 → ℝ) (hf), ((⟨f, hf⟩ : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) = f from
          fun _ _ => rfl]
      ring
  · refine ⟨⟨![1 / 2 - 10 * r, 1 / 2 + 10 * r, 0], fun l => ?_, ?_⟩, ?_⟩
    · fin_cases l <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; norm_num
    · simp [referencePoint, referenceCorner, Fin.sum_univ_three, Complex.real_smul,
        show ∀ (f : Fin 3 → ℝ) (hf), ((⟨f, hf⟩ : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) = f from
          fun _ _ => rfl]
      ring

/-- The quadrilateral is inside the hexagon. -/
theorem add_one_mem_hexagon {z : ℂ} (hz : z ∈ referenceQuad g) : z + 1 ∈ hexagon (g + 2) := by
  obtain ⟨hA, hA'⟩ := quadSide_re_im g
  obtain ⟨hre, him⟩ := re_im_of_quad g z
  have hH := quadHeight_eq g
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  change |quadAcross g z| + |quadUp g z| ≤ 1 at hz
  set ξ := quadAcross g z
  set η := quadUp g z
  have hm : mid (g + 2) = regionMiddle g + 1 := by
    simp only [mid, regionMiddle]; push_cast; ring
  have hW : halfWide (g + 2) = ((g : ℝ) + 5) / 2 := by
    simp only [halfWide]; push_cast; ring
  rw [mem_hexagon_iff (slots (g + 2))]
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := cross_rim (slots (g + 2)) (z + 1)
  simp only [rimEdges, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, c₁, c₂, c₃, c₄, c₅, c₆, hm, hW, ← show quadHeight g = peak (g + 2)
      from rfl, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
  rw [hre, him, hA']
  set H := quadHeight g
  set A := (quadSide g).re
  set W := ((g : ℝ) + 5) / 2
  have hAW : A + 2 ≤ W := by simp only [W]; linarith
  have hA0 := quadSide_re_pos g
  have hH1 : W + 1 ≤ H := by simp only [W]; linarith
  have p₁ : 0 ≤ (W * H - ((H - 1) * A + W)) * |ξ| := mul_nonneg (by nlinarith) (abs_nonneg _)
  have p₂ : 0 ≤ W * H * (1 - |ξ| - |η|) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have p₃ : 0 ≤ (H - 1) * A * |ξ| :=
    mul_nonneg (mul_nonneg (by linarith) hA0.le) (abs_nonneg _)
  have p₄ : 0 ≤ W * |ξ| := mul_nonneg (by linarith) (abs_nonneg _)
  have p₅ : 0 ≤ W * H * |η| :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (abs_nonneg _)
  have p₆ : 0 ≤ A * (1 - |ξ|) := mul_nonneg hA0.le (by linarith [abs_nonneg η])
  have p₇ : 0 ≤ A * |ξ| := mul_nonneg hA0.le (abs_nonneg _)
  rcases abs_cases ξ with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases abs_cases η with ⟨e', -⟩ | ⟨e', -⟩ <;>
    rw [e] at p₁ p₂ p₃ p₄ p₆ p₇ <;> rw [e'] at p₂ p₅ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- A vertex of the row on the left or on the right of the region, not an apex. -/
def IsBeside (g : ℕ) : Bool → Vertex (g + 2) → Prop
  | false, v => v = .leftUp ∨ v = .leftDown ∨ v = .leftEnd 0 ∨ v = .rightEnd 0
  | true, v => v = .rightUp ∨ v = .rightDown ∨ v = .leftEnd (Fin.last (g + 1)) ∨
      v = .rightEnd (Fin.last (g + 1))

/-- The other triangles are at an apex and beside the region. -/
theorem exists_isBeside (y : Index (g + 2))
    (hy : number (g + 2) y ∉ range (regionTri (reference_le g))) :
    ∃ b side : Bool, ∀ l,
      Stages.row y l = (bif b then .top else .bottom) ∨ IsBeside g side (Stages.row y l) := by
  rcases y with ⟨⟨j, hj⟩, b⟩ | ⟨⟨j, hj⟩, b⟩ | b
  · have hj' : j = 0 ∨ j = g + 1 := by
      by_contra hne
      refine hy ⟨.inl (⟨j - 1, by omega⟩, b), ?_⟩
      simp [regionTri, Fin.ext_iff]
      omega
    refine ⟨b, decide (j = g + 1), fun l => ?_⟩
    rcases hj' with rfl | rfl <;> cases b <;> fin_cases l <;>
      simp [Stages.row, IsBeside, Fin.ext_iff]
  · have hj' : j = 0 ∨ j = g + 2 := by
      by_contra hne
      refine hy ⟨.inr (⟨j - 1, by omega⟩, b), ?_⟩
      simp [regionTri, Fin.ext_iff]
      omega
    refine ⟨b, decide (j = g + 2), fun l => ?_⟩
    rcases hj' with rfl | rfl <;> cases b <;> fin_cases l <;>
      simp [Stages.row, IsBeside, gapLeft, gapRight, Fin.ext_iff]
  · refine ⟨b, b, fun l => ?_⟩
    cases b <;> fin_cases l <;> simp [Stages.row, IsBeside]

/-- Beside the region the coordinates are past the sides. -/
theorem le_of_isBeside {side : Bool} {v : Vertex (g + 2)} (hv : IsBeside g side v) {τ : ℝ}
    (hτ : |τ| = 1) : 1 ≤ (bif side then 1 else -1) * quadAcross g (position (slots (g + 2)) v - 1) +
      τ * quadUp g (position (slots (g + 2)) v - 1) := by
  obtain ⟨hA, hA'⟩ := quadSide_re_im g
  have hH := quadHeight_eq g
  have hA0 := quadSide_re_pos g
  have hH0 := quadHeight_pos g
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  obtain ⟨τ₁, τ₂⟩ := abs_le.1 hτ.le
  set w := position (slots (g + 2)) v - 1
  set σ : ℝ := bif side then 1 else -1
  -- the two coordinates of the vertex, measured outwards from the corner beside it
  obtain ⟨x, y, hx, hy, h⟩ : ∃ x y, σ * (w.re - regionMiddle g) = (quadSide g).re + x ∧
      σ * w.im = y ∧ (x = 0 ∧ y = -(10 / 10001) ∨ 9 / 100 ≤ x ∧ |y| ≤ 1) := by
    refine ⟨_, _, (add_sub_cancel _ _).symm, rfl, ?_⟩
    simp only [σ, w]
    cases side <;> rcases hv with rfl | rfl | rfl | rfl <;>
      simp [position, slots, slitDir, mid, halfWide, regionMiddle, hA] <;>
      first
      | (exact Or.inr ⟨by linarith, by norm_num⟩)
      | (exact Or.inr (by linarith))
      | (left; constructor <;> linarith)
  have hξ : σ * quadAcross g w * (quadSide g).re = (quadSide g).re + x := by
    rw [quadAcross, mul_assoc, div_mul_cancel₀ _ hA0.ne', hx]
  have hη : quadUp g w * quadHeight g = w.im + quadAcross g w * (10 / 10001) := by
    rw [quadUp, div_mul_cancel₀ _ hH0.ne', hA']; ring
  refine le_of_mul_le_mul_right ?_ (mul_pos hA0 hH0)
  have hσ : σ = 1 ∨ σ = -1 := by cases side <;> simp [σ]
  have e : (σ * quadAcross g w + τ * quadUp g w) * ((quadSide g).re * quadHeight g) =
      σ * quadAcross g w * (quadSide g).re * quadHeight g +
        τ * σ * (σ * w.im * (quadSide g).re +
          σ * quadAcross g w * (quadSide g).re * (10 / 10001)) := by
    have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    linear_combination (τ * (quadSide g).re) * hη + (-(τ * w.im * (quadSide g).re) -
      τ * quadAcross g w * (quadSide g).re * (10 / 10001)) * hσσ
  rw [e, hξ, hy, one_mul]
  have hτσ : |τ * σ| ≤ 1 := by rcases hσ with h | h <;> rw [h] <;> simp [hτ]
  rcases h with ⟨rfl, rfl⟩ | ⟨h₁, h₂⟩
  · exact le_of_eq (by ring)
  · have k₁ : |y * (quadSide g).re + ((quadSide g).re + x) * (10 / 10001)| ≤
        (quadSide g).re + ((quadSide g).re + x) * (10 / 10001) := by
      obtain ⟨y₁, y₂⟩ := abs_le.1 h₂
      rw [abs_le]
      constructor <;> nlinarith
    have k₂ := (neg_abs_le ((τ * σ) * (y * (quadSide g).re +
      ((quadSide g).re + x) * (10 / 10001))))
    rw [abs_mul] at k₂
    have k₃ := mul_le_mul hτσ k₁ (abs_nonneg _) zero_le_one
    nlinarith [mul_le_mul_of_nonneg_right h₁ hH0.le]

/-- A triangle of the row that is not in the region is past a side of the quadrilateral. -/
theorem le_of_not_regionTri (i : Fin (4 * (g + 2 + 1)))
    (hi : i ∉ range (regionTri (reference_le g))) :
    ∃ σ τ : ℝ, |σ| = 1 ∧ |τ| = 1 ∧ ∀ l,
      1 ≤ σ * quadAcross g (position (slots (g + 2)) (rowStage (g + 2) i l) - 1) +
        τ * quadUp g (position (slots (g + 2)) (rowStage (g + 2) i l) - 1) := by
  obtain ⟨y, rfl⟩ := (number (g + 2)).surjective i
  obtain ⟨b, side, h⟩ := exists_isBeside y hi
  refine ⟨bif side then 1 else -1, bif b then 1 else -1, by cases side <;> simp,
    by cases b <;> simp, fun l => ?_⟩
  rw [rowStage, Equiv.symm_apply_apply]
  rcases h l with e | e
  · have hH := quadHeight_pos g
    have hm : mid (g + 2) = regionMiddle g + 1 := by
      simp only [mid, regionMiddle]; push_cast; ring
    rw [e]
    cases b <;> simp [position, quadUp, quadAcross, hm, ← show quadHeight g = peak (g + 2) from rfl,
      hH.ne']
  · exact le_of_isBeside e (by cases b <;> simp)

/-- **The triangles of the region cover the quadrilateral.** -/
theorem exists_referencePoint_eq {z : ℂ} (hz : z ∈ referenceQuad g) :
    ∃ x q, referencePoint g x q = z := by
  set C : Set ℂ := ⋃ x, range (referencePoint g x)
  have hC : IsClosed C := isClosed_iUnion_of_finite fun x =>
    (isCompact_range (continuous_referencePoint x)).isClosed
  have hstrict : {y | |quadAcross g y| + |quadUp g y| < 1} ⊆ C := fun y hy => by
    have hy' : y ∈ referenceQuad g := (show |quadAcross g y| + |quadUp g y| ≤ 1 from hy.le)
    obtain ⟨i, q, e⟩ :=
      (Stages.triangulates_rowStage (g + 2)).isPositive.exists_point_eq (add_one_mem_hexagon hy')
    by_cases hi : i ∈ range (regionTri (reference_le g))
    · obtain ⟨x, rfl⟩ := hi
      set σ := turnover (rowTable (g + 2) (regionTri (reference_le g) x)).2
      refine mem_iUnion.2 ⟨x, stdSimplex.map σ q, ?_⟩
      have h := regionPoint_eq_stage (reference_le g) x (stdSimplex.map σ q)
      have e' : stdSimplex.map σ (stdSimplex.map σ q) = q := by
        rw [stdSimplex.map_comp_apply, show σ ∘ σ = id
          from funext fun l => Stages.turnover_turnover _ l, stdSimplex.map_id_apply]
      rw [e', e, regionPoint_reference] at h
      exact (add_right_cancel h).symm
    · exfalso
      obtain ⟨σ, τ, hσ, hτ, hl⟩ := le_of_not_regionTri i hi
      set c := fun l => position (slots (g + 2)) (rowStage (g + 2) i l) - 1
      have ey : y = ∑ l, (q l : ℝ) • c l := by
        rw [← add_sub_cancel_right y 1, ← e, point]
        simp [c, Fin.sum_univ_three, Complex.real_smul]
        have h : (q 0 : ℂ) + q 1 + q 2 = 1 := by
          exact_mod_cast congrArg Complex.ofReal (sum_simplex q)
        linear_combination h
      obtain ⟨e₁, e₂⟩ := quad_sum g c q
      rw [← ey, Fin.sum_univ_three] at e₁ e₂
      have h₁ : σ * quadAcross g y ≤ |quadAcross g y| := by
        rw [← one_mul |quadAcross g y|, ← hσ, ← abs_mul]; exact le_abs_self _
      have h₂ : τ * quadUp g y ≤ |quadUp g y| := by
        rw [← one_mul |quadUp g y|, ← hτ, ← abs_mul]; exact le_abs_self _
      rw [e₁] at h₁
      rw [e₂] at h₂
      rw [mem_ofPred_eq, e₁, e₂] at hy
      linarith [sum_simplex q, mul_le_mul_of_nonneg_left (hl 0) (stdSimplex.zero_le q 0),
        mul_le_mul_of_nonneg_left (hl 1) (stdSimplex.zero_le q 1),
        mul_le_mul_of_nonneg_left (hl 2) (stdSimplex.zero_le q 2)]
  have hzC : z ∈ C := by
    refine hC.closure_subset_iff.2 hstrict (mem_closure_of_tendsto
      (f := fun m : ℕ => (regionMiddle g : ℂ) + (1 - 1 / (m + 1 : ℝ)) • (z - regionMiddle g))
      (b := Filter.atTop) ?_ (Filter.Eventually.of_forall fun m => ?_))
    · simpa using (tendsto_const_nhds (x := (regionMiddle g : ℂ))).add
        (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1).smul_const
          (z - regionMiddle g))
    · set u : ℝ := 1 / (m + 1 : ℝ)
      have h₁ : 0 < u := by positivity
      have h₂ : u ≤ 1 := (div_le_one (by positivity)).2 (by
        linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
      show |quadAcross g _| + |quadUp g _| < 1
      have e₁ : quadAcross g (regionMiddle g + (1 - u) • (z - regionMiddle g)) =
          (1 - u) * quadAcross g z := by simp [quadAcross]; ring
      have e₂ : quadUp g (regionMiddle g + (1 - u) • (z - regionMiddle g)) =
          (1 - u) * quadUp g z := by rw [quadUp, e₁, quadUp]; simp; ring
      rw [e₁, e₂, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - u), ← mul_add]
      exact (mul_le_of_le_one_right (by linarith) hz).trans_lt (by linarith)
  obtain ⟨x, hx⟩ := mem_iUnion.1 hzC
  exact ⟨x, hx⟩

/-- The straight points of the region at the reference place are the quadrilateral, moved. -/
theorem regionSet_reference : regionSet (reference_le g) = {z | z - 1 ∈ referenceQuad g} := by
  ext z
  simp only [regionSet, mem_iUnion, mem_range, regionPoint_reference, mem_ofPred_eq]
  constructor
  · rintro ⟨x, q, rfl⟩
    rw [add_sub_cancel_right]
    exact referencePoint_mem x q
  · intro hz
    obtain ⟨x, q, e⟩ := exists_referencePoint_eq hz
    exact ⟨x, q, by rw [e, sub_add_cancel]⟩

/-- The interior of the quadrilateral. -/
theorem interior_regionSet_reference : interior (regionSet (reference_le g)) =
    {z | |quadAcross g (z - 1)| + |quadUp g (z - 1)| < 1} := by
  rw [regionSet_reference]
  refine (interior_maximal (fun z hz => (show |_| + |_| ≤ (1 : ℝ) from le_of_lt hz))
    (isOpen_lt ((continuous_quad g).comp (by fun_prop)) continuous_const)).antisymm' ?_
  intro z hz
  set v := z - 1 - regionMiddle g
  have hlim : Filter.Tendsto (fun u : ℝ => z + u • v) (𝓝 0) (𝓝 z) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hlim.eventually (mem_interior_iff_mem_nhds.1 hz))
  have h : |quadAcross g _| + |quadUp g _| ≤ 1 := hball (y := ε / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  have e₁ : quadAcross g (z + (ε / 2) • v - 1) = (1 + ε / 2) * quadAcross g (z - 1) := by
    simp [quadAcross, v]; ring
  have e₂ : quadUp g (z + (ε / 2) • v - 1) = (1 + ε / 2) * quadUp g (z - 1) := by
    rw [quadUp, e₁, quadUp]; simp [v]; ring
  rw [e₁, e₂, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 + ε / 2)] at h
  show |_| + |_| < (1 : ℝ)
  nlinarith [abs_nonneg (quadAcross g (z - 1)), abs_nonneg (quadUp g (z - 1))]

/-- The inside of the quadrilateral is inside the hexagon. -/
theorem hexSize_lt_one_of_interior {z : ℂ} (hz : z ∈ interior (regionSet (reference_le g))) :
    hexSize (g + 2) (z - mid (g + 2)) < 1 := by
  set v := z - mid (g + 2)
  have hlim : Filter.Tendsto (fun u : ℝ => z + u • v) (𝓝 0) (𝓝 z) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hlim.eventually (mem_interior_iff_mem_nhds.1 hz))
  have h : z + (ε / 2) • v ∈ regionSet (reference_le g) :=
    hball (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  rw [regionSet_reference, mem_ofPred_eq] at h
  have h' : hexSize (g + 2) (z + (ε / 2) • v - 1 + 1 - mid (g + 2)) ≤ 1 := add_one_mem_hexagon h
  rw [show z + (ε / 2) • v - 1 + 1 - (mid (g + 2) : ℂ) = (1 + ε / 2) • v by
    simp [v, Complex.real_smul]; ring, hexSize_smul _ (by linarith)] at h'
  nlinarith

/-- **The inside of the region at the reference place.** -/
theorem regionInside_reference :
    regionInside (reference_le g) = {z | z - 1 ∈ referenceDomain g} := by
  ext z
  simp only [regionInside, Cell.straightDomain, mem_inter_iff, mem_ofPred_eq, Cell.mem_slit_iff,
    referenceDomain, not_and, not_le]
  constructor
  · rintro ⟨hz, -, hk⟩
    rw [interior_regionSet_reference] at hz
    refine ⟨hz, fun k h₀ => ?_⟩
    have e := frame_reference k (z - 1)
    rw [sub_add_cancel] at e
    rw [← e] at h₀ ⊢
    exact hk _ h₀
  · rintro ⟨hz, hk⟩
    have hz' : z ∈ interior (regionSet (reference_le g)) := by
      rw [interior_regionSet_reference]; exact hz
    refine ⟨hz', hexSize_lt_one_of_interior hz', fun j h₀ => ?_⟩
    by_cases hj : 1 ≤ j.val ∧ j.val ≤ g
    · have e := frame_reference (⟨j.val - 1, by omega⟩ : Fin g) (z - 1)
      rw [sub_add_cancel, show (⟨1 + (j.val - 1), by omega⟩ : Fin (g + 2)) = j from
        Fin.ext (by simp; omega)] at e
      rw [e] at h₀ ⊢
      exact hk _ h₀
    · -- a slit beside the region
      by_contra hle
      push Not at hle
      obtain ⟨a, b, ha, hb, hab, e⟩ := (Cell.mem_slit_iff _ j z).2 ⟨h₀, hle⟩
      have hjv : j.val = 0 ∨ j.val = g + 1 := by omega
      have key : 1 ≤ |quadAcross g (z - 1)| := by
        rw [quadAcross, abs_div, abs_of_pos (quadSide_re_pos g), le_div_iff₀ (quadSide_re_pos g),
          one_mul, (quadSide_re_im g).1, ← e, le_abs, regionMiddle]
        rcases hjv with hjv | hjv <;> simp [position, slots, slitDir, hjv]
        · exact Or.inr (by nlinarith)
        · exact Or.inl (by nlinarith)
      linarith [hz, abs_nonneg (quadUp g (z - 1))]

/-- **An open point of a triangle is inside.** -/
theorem referencePoint_mem_domain (x : RegionIndex g) {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ l, 0 < q l) : referencePoint g x q ∈ referenceDomain g := by
  have h := Stages.triangulates_rowStage (g + 2)
  set i := regionTri (reference_le g) x
  set σ := turnover (rowTable (g + 2) i).2
  have hq' : ∀ l, 0 < (stdSimplex.map σ q : stdSimplex ℝ (Fin 3)) l := fun l => by
    obtain ⟨l, rfl⟩ := σ.surjective l
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    simpa [Finset.sum_filter, σ.injective.eq_iff] using hq l
  have hz := Cell.point_mem_straightDomain h (h.not_isBound_of_pos (i := i) hq')
  rw [regionPoint_eq_stage] at hz
  suffices regionPoint (reference_le g) x q ∈ regionInside (reference_le g) by
    rwa [regionInside_reference, regionPoint_reference, mem_ofPred_eq, add_sub_cancel_right]
      at this
  refine ⟨?_, hz⟩
  refine mem_interior.2
    ⟨{y | ∀ l, 0 < edgeCross (position (slots (g + 2))) (rowStage (g + 2)) i l y},
    fun y hy => ?_, ?_, fun l => ?_⟩
  · obtain ⟨r, rfl⟩ := exists_point_eq_of_nonneg _ _ (h.area_pos i) fun l => (hy l).le
    have e : stdSimplex.map σ (stdSimplex.map σ r) = r := by
      rw [stdSimplex.map_comp_apply, show σ ∘ σ = id
        from funext fun l => Stages.turnover_turnover _ l, stdSimplex.map_id_apply]
    refine mem_iUnion.2 ⟨x, stdSimplex.map σ r, ?_⟩
    rw [← regionPoint_eq_stage, e]
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (continuous_edgeCross _ _ _ _)
  · rw [← regionPoint_eq_stage, edgeCross_point]
    exact mul_pos (hq' l) (h.area_pos i)

end FieldTheoryResults.Orbifold

end
