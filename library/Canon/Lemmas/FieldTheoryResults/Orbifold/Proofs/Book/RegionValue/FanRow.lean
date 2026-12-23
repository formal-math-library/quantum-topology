/-
The row of the seam in the fan coordinate.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SeamRows
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Region
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.FanMove

/-!
# The row in the fan coordinate

In the fan coordinate the strands of the row stand segment by segment in the order of the sweep:
at every gap the triangle below and then the one above, at every slot the triangle above, the slot
and the triangle below.
The straight points of a region lie in the strip from just after the slot before it to just before
the slot after it, which holds no other strand.

## Main definitions

* `FieldTheoryResults.Orbifold.segPlace`: the places of the strands up to a small error.
* `FieldTheoryResults.Orbifold.segDepth`: above, on the line of the slots or below.

## Main results

* `FieldTheoryResults.Orbifold.abs_fanAcross_restPath_le`: the error.
* `FieldTheoryResults.Orbifold.segPlace_apart`: the places are apart.
* `FieldTheoryResults.Orbifold.fanAcross_mem_strip`: the straight points of a region.
* `FieldTheoryResults.Orbifold.segPlace_mem_strip_iff`: the strands in the strip of a region.
-/

open Set Real RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (openHexagon)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (Index number rowTable slots row rowStage turnover isUpperIndex gapLeft gapRight PageStrand
    restPath isCentres_slots)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

/-- The middle of the base of a triangle of the row. -/
def baseMiddle : Index n → ℝ
  | .inl (k, _) => (k : ℕ)
  | .inr (.inl (g, _)) =>
    ((position (slots n) (gapLeft g)).re + (position (slots n) (gapRight g)).re) / 2
  | .inr (.inr b) => bif b then mid n + halfWide n else mid n - halfWide n

/-- The place of a strand of the row in the fan coordinate, up to a small error. -/
def segPlace (n : ℕ) : PageStrand n → ℝ :=
  Sum.elim (fun i => baseMiddle ((number n).symm i) +
    (bif isUpperIndex ((number n).symm i) then 1 / 210 else -(1 / 210)) *
      sweepWeight n (baseMiddle ((number n).symm i))) fun k => (k : ℕ)

/-- Above the line of the slots is `0`, on it `1`, below it `2`. -/
def segDepth (n : ℕ) : PageStrand n → ℕ :=
  Sum.elim (fun i => bif isUpperIndex ((number n).symm i) then 0 else 2) fun _ => 1

/-- There are three depths. -/
theorem segDepth_le_two (x : PageStrand n) : segDepth n x ≤ 2 := by
  rcases x with i | k
  · simp only [segDepth, Sum.elim_inl]
    cases isUpperIndex ((number n).symm i) <;> simp
  · simp [segDepth]

/-- The ends of the slits. -/
theorem position_slit (k : Fin n) :
    position (slots n) (.leftEnd k) = ⟨(k : ℕ) - 9999 / 200020, -(10 / 10001)⟩ ∧
      position (slots n) (.rightEnd k) = ⟨(k : ℕ) + 9999 / 200020, 10 / 10001⟩ := by
  constructor <;> apply Complex.ext <;> simp [position, slots, slitDir, Complex.real_smul] <;> ring

/-- The two ends of a gap. -/
theorem re_gapEnds (g : Fin (n + 1)) :
    (position (slots n) (gapLeft g)).re =
        (if g = 0 then -2 else ((g : ℕ) : ℝ) - 1 + 9999 / 200020) ∧
      (position (slots n) (gapRight g)).re =
        (if g = Fin.last n then (n : ℝ) + 1 else ((g : ℕ) : ℝ) - 9999 / 200020) := by
  constructor
  · by_cases h : g = 0
    · rw [gapLeft, dif_pos h, if_pos h]
      show mid n - halfWide n = -2
      simp [mid, halfWide]; ring
    · rw [gapLeft, dif_neg h, if_neg h, (position_slit _).2]
      have hv : ((g.pred h : Fin n) : ℕ) + 1 = g := by
        have : (g : ℕ) ≠ 0 := fun e => h (Fin.ext e)
        simp only [Fin.val_pred]; omega
      rw [← hv]; push_cast; ring
  · by_cases h : g = Fin.last n
    · rw [gapRight, dif_pos h, if_pos h]
      show mid n + halfWide n = n + 1
      simp [mid, halfWide]; ring
    · rw [gapRight, dif_neg h, if_neg h, (position_slit _).1]
      simp

/-- Where the middle of a gap is. -/
theorem baseMiddle_gap (g : Fin (n + 1)) (b : Bool) :
    ((g : ℕ) : ℝ) - 103 / 100 ≤ baseMiddle (n := n) (.inr (.inl (g, b))) ∧
      baseMiddle (n := n) (.inr (.inl (g, b))) ≤ ((g : ℕ) : ℝ) + 3 / 100 ∧
      (0 < (g : ℕ) → ((g : ℕ) : ℝ) - 1 / 2 ≤ baseMiddle (n := n) (.inr (.inl (g, b)))) ∧
      ((g : ℕ) < n → baseMiddle (n := n) (.inr (.inl (g, b))) ≤ ((g : ℕ) : ℝ) - 1 / 2) := by
  have hg : ((g : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 g.isLt
  obtain ⟨h₁, h₂⟩ := re_gapEnds g
  simp only [baseMiddle, h₁, h₂]
  split_ifs with h0 hn hn
  · subst h0
    obtain rfl : n = 0 := by simpa [Fin.ext_iff] using hn.symm
    norm_num
  · subst h0
    norm_num
  · subst hn
    refine ⟨by simp; linarith, by simp; linarith, fun _ => by simp; linarith, fun h => ?_⟩
    simp at h
  · refine ⟨by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩

/-- The middle of a base lies between the sides of the page. -/
theorem baseMiddle_mem (y : Index n) : |baseMiddle y - mid n| ≤ halfWide n := by
  simp only [mid, halfWide, abs_le]
  rcases y with ⟨k, b⟩ | ⟨g, b⟩ | b
  · have : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    simp only [baseMiddle]
    constructor <;> linarith [((k : ℕ).cast_nonneg : (0 : ℝ) ≤ (k : ℕ))]
  · obtain ⟨h₁, h₂, -⟩ := baseMiddle_gap g b
    have hg : ((g : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 g.isLt
    constructor <;> linarith [((g : ℕ).cast_nonneg : (0 : ℝ) ≤ (g : ℕ))]
  · cases b <;> simp [baseMiddle, mid, halfWide] <;> positivity

/-- The sigmoid half a step from its middle. -/
theorem sigmoid_far {x : ℝ} :
    (4 ≤ x → 54 / 55 ≤ sigmoid x) ∧ (x ≤ -4 → sigmoid x ≤ 1 / 55) := by
  have h4 : 54 / 55 ≤ sigmoid 4 := by
    have he : (54 : ℝ) ≤ exp 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, exp_nat_mul]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 4)
    have hinv : exp (-4) ≤ 1 / 54 := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) he
    rw [sigmoid_def, ← one_div, le_one_div (by norm_num) (by positivity)]
    linarith
  refine ⟨fun h => h4.trans (sigmoid_le h), fun h => ?_⟩
  have := h4.trans (sigmoid_le (show 4 ≤ -x by linarith))
  rw [sigmoid_neg] at this
  linarith

/-- The weight at a slot. -/
theorem sweepWeight_slot (k : Fin n) : sweepWeight n (k : ℕ) ∈ Icc (-1 : ℝ) (-(9 / 10)) := by
  have hk : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hc : cos (2 * π * ((k : ℕ) : ℝ)) = 1 := by
    rw [mul_comm]; exact cos_nat_mul_two_pi k
  have h₁ := (sigmoid_far (x := 8 * (((k : ℕ) : ℝ) - n + 1 / 2))).2 (by linarith)
  have h₂ := (sigmoid_far (x := 8 * (-(1 / 2) - ((k : ℕ) : ℝ)))).2
    (by linarith [((k : ℕ).cast_nonneg : (0 : ℝ) ≤ (k : ℕ))])
  have := sigmoid_nonneg (8 * (((k : ℕ) : ℝ) - n + 1 / 2))
  have := sigmoid_nonneg (8 * (-(1 / 2) - ((k : ℕ) : ℝ)))
  rw [sweepWeight, hc]
  constructor <;> linarith

/-- The weight at a gap. -/
theorem sweepWeight_gap (g : Fin (n + 1)) (b : Bool) :
    9 / 10 ≤ sweepWeight n (baseMiddle (n := n) (.inr (.inl (g, b)))) := by
  obtain ⟨h₁, h₂⟩ := re_gapEnds g
  simp only [baseMiddle, h₁, h₂]
  split_ifs with h0 hn hn
  · subst h0
    obtain rfl : n = 0 := by simpa [Fin.ext_iff] using hn.symm
    norm_num [sweepWeight, sigmoid_zero]
    linarith [cos_le_one (2 * π * (1 / 2))]
  · subst h0
    have h := (sigmoid_far (x := 8 * (-(1 / 2) - (-2 + (((0 : Fin (n + 1)) : ℕ) -
      9999 / 200020)) / 2))).1 (by norm_num)
    rw [sweepWeight]
    linarith [cos_le_one (2 * π * ((-2 + ((((0 : Fin (n + 1)) : ℕ) : ℝ) - 9999 / 200020)) / 2)),
      sigmoid_nonneg (8 * ((-2 + ((((0 : Fin (n + 1)) : ℕ) : ℝ) - 9999 / 200020)) / 2 - n + 1 / 2))]
  · subst hn
    have h := (sigmoid_far (x := 8 * ((((Fin.last n : ℕ) : ℝ) - 1 + 9999 / 200020 + (n + 1)) / 2 -
      n + 1 / 2))).1 (by simp; linarith)
    rw [sweepWeight]
    linarith [cos_le_one (2 * π * ((((Fin.last n : ℕ) : ℝ) - 1 + 9999 / 200020 + (n + 1)) / 2)),
      sigmoid_nonneg (8 * (-(1 / 2) -
        (((Fin.last n : ℕ) : ℝ) - 1 + 9999 / 200020 + (n + 1)) / 2))]
  · have e : (((g : ℕ) : ℝ) - 1 + 9999 / 200020 + (((g : ℕ) : ℝ) - 9999 / 200020)) / 2 =
        ((g : ℕ) : ℝ) - 1 / 2 := by ring
    have hc : cos (2 * π * (((g : ℕ) : ℝ) - 1 / 2)) = -1 := by
      rw [show 2 * π * (((g : ℕ) : ℝ) - 1 / 2) = ((g : ℕ) : ℝ) * (2 * π) - π by ring,
        cos_nat_mul_two_pi_sub, cos_pi]
    rw [e, sweepWeight, hc]
    linarith [sigmoid_nonneg (8 * (((g : ℕ) : ℝ) - 1 / 2 - n + 1 / 2)),
      sigmoid_nonneg (8 * (-(1 / 2) - (((g : ℕ) : ℝ) - 1 / 2)))]

/-- Inside the slots the weight is small. -/
theorem abs_sweepWeight_le_inside {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ (n : ℝ) - 1) :
    |sweepWeight n u| ≤ 11 / 10 := by
  have a₁ := (sigmoid_far (x := 8 * (u - n + 1 / 2))).2 (by linarith)
  have a₂ := (sigmoid_far (x := 8 * (-(1 / 2) - u))).2 (by linarith)
  have := sigmoid_nonneg (8 * (u - n + 1 / 2))
  have := sigmoid_nonneg (8 * (-(1 / 2) - u))
  have := cos_le_one (2 * π * u)
  have := neg_one_le_cos (2 * π * u)
  rw [sweepWeight, abs_le]
  constructor <;> linarith

/-- A triangle of the row at rest. -/
theorem restPath_triangle (y : Index n) :
    3 * ((restPath n (.inl (number n y))).re - mid n) = 2 * (baseMiddle y - mid n) ∧
      |3 * (restPath n (.inl (number n y))).im - (bif isUpperIndex y then peak n else -peak n)|
        ≤ 2 := by
  have hc : ∀ z : ℂ, z = (1 / 3 : ℝ) • ∑ m, position (slots n) (row y m) →
      3 * z.re = ∑ m, (position (slots n) (row y m)).re ∧
        3 * z.im = ∑ m, (position (slots n) (row y m)).im := fun z hz => by
    subst hz
    simp [Complex.real_smul, Complex.re_sum, Complex.im_sum]
  obtain ⟨hre, him⟩ := hc (restPath n (.inl (number n y))) (by
    simp only [restPath, Sum.elim_inl, Cell.centroid, rowTable, rowStage, Equiv.symm_apply_apply,
      Function.comp_apply]
    congr 1
    exact Equiv.sum_comp (turnover _) fun m => position (slots n) (row y m))
  simp only [Fin.sum_univ_three] at hre him
  have hband : ∀ v : Vertex n, v ≠ .bottom → v ≠ .top → |(position (slots n) v).im| ≤ 1 :=
    fun v hb ht => (isCentres_slots.band hb ht).2
  have hgl : ∀ g : Fin (n + 1), |(position (slots n) (gapLeft g)).im| ≤ 1 := fun g => by
    unfold gapLeft
    split_ifs <;> exact hband _ (by simp) (by simp)
  have hgr : ∀ g : Fin (n + 1), |(position (slots n) (gapRight g)).im| ≤ 1 := fun g => by
    unfold gapRight
    split_ifs <;> exact hband _ (by simp) (by simp)
  rw [abs_le]
  rcases y with ⟨k, b⟩ | ⟨g, b⟩ | b
  · obtain ⟨hl, hr⟩ := position_slit k
    cases b <;> simp [row, hl, hr,
      show position (slots n) Vertex.bottom = ⟨mid n, -peak n⟩ from rfl,
      show position (slots n) Vertex.top = ⟨mid n, peak n⟩ from rfl, baseMiddle, isUpperIndex]
      at hre him ⊢ <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · obtain ⟨a₁, a₂⟩ := abs_le.1 (hgl g)
    obtain ⟨b₁, b₂⟩ := abs_le.1 (hgr g)
    have hb : position (slots n) Vertex.bottom = ⟨mid n, -peak n⟩ := rfl
    have ht : position (slots n) Vertex.top = ⟨mid n, peak n⟩ := rfl
    cases b <;> simp [row, hb, ht, baseMiddle, isUpperIndex] at hre him ⊢ <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · cases b <;> simp [row, position, baseMiddle, isUpperIndex] at hre him ⊢ <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **The strands of the row in the fan coordinate.** -/
theorem abs_fanAcross_restPath_le (x : PageStrand n) :
    |fanAcross n (restPath n x) - segPlace n x| ≤ 1 / 500 := by
  rcases x with i | k
  swap
  · simp [fanAcross, fanPoint, restPath, segPlace, slots, mid]
  obtain ⟨y, rfl⟩ := (number n).surjective i
  obtain ⟨hre, him⟩ := restPath_triangle y
  have hp : 1000 * ((n : ℝ) + 1) = peak n := rfl
  have hp0 : 0 < peak n := by linarith [one_lt_peak n]
  have hw := baseMiddle_mem y
  simp only [segPlace, Sum.elim_inl, Equiv.symm_apply_apply]
  set z := restPath n (.inl (number n y))
  set c := baseMiddle y
  set σ : ℝ := bif isUpperIndex y then 1 else -1 with hσ
  have hσ' : σ = 1 ∨ σ = -1 := by rw [hσ]; cases isUpperIndex y <;> simp
  rw [show (bif isUpperIndex y then (1 / 210 : ℝ) else -(1 / 210)) = σ / 210 by
    rw [hσ]; cases isUpperIndex y <;> norm_num]
  rw [show (bif isUpperIndex y then peak n else -peak n) = σ * peak n by
    rw [hσ]; cases isUpperIndex y <;> simp] at him
  obtain ⟨i₁, i₂⟩ := abs_le.1 him
  have hp1000 : 1000 ≤ peak n := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hgt : 1 / 100 ≤ |z.im| := by
    rcases hσ' with e | e <;> rw [e] at i₁ i₂
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  have hst : smoothTransition (2 * (100 * z.im) ^ 2 - 1) = 1 := by
    refine smoothTransition.one_of_one_le ?_
    have := pow_le_pow_left₀ zero_le_one (show (1 : ℝ) ≤ |100 * z.im| by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 100 by norm_num)]; linarith) 2
    rw [sq_abs] at this
    linarith
  have habs : |z.im| = σ * z.im := by
    rcases hσ' with e | e <;> rw [e] at i₁ i₂ ⊢
    · rw [one_mul, abs_of_pos (by linarith)]
    · rw [neg_one_mul, abs_of_neg (by linarith)]
  set θ := 3 * z.im - σ * peak n with hθ
  have hden : 2 * peak n - σ * θ = 3 * peak n * (1 - |z.im| / peak n) := by
    rw [habs, hθ]
    rcases hσ' with e | e <;> rw [e] <;> field_simp <;> ring
  have hd' : 0 < 2 * peak n - σ * θ := by
    rcases hσ' with e | e <;> rw [e] <;> linarith
  have hfrac : (z.re - mid n) / (1 - |z.im| / peak n) - (c - mid n) =
      (c - mid n) * (σ * θ) / (2 * peak n - σ * θ) := by
    rw [show z.re - mid n = 2 * (c - mid n) / 3 by linarith,
      show 1 - |z.im| / peak n = (2 * peak n - σ * θ) / (3 * peak n) by rw [hden]; field_simp]
    field_simp
    ring
  have hw' : halfWide n * 4 ≤ 6 * ((n : ℝ) + 1) := by
    simp only [halfWide]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hsmall : |(c - mid n) * (σ * θ) / (2 * peak n - σ * θ)| ≤ 8 / 5000 := by
    rw [abs_div, abs_of_pos hd', div_le_iff₀ hd', abs_mul]
    have h2 : |σ * θ| ≤ 2 := by
      rw [abs_mul]; rcases hσ' with e | e <;> simp [e, abs_le, i₁, i₂]
    have h3 : peak n * (999 / 500) ≤ 2 * peak n - σ * θ := by
      linarith [le_abs_self (σ * θ)]
    calc |c - mid n| * |σ * θ| ≤ halfWide n * 2 :=
          mul_le_mul hw h2 (abs_nonneg _) ((abs_nonneg _).trans hw)
      _ ≤ 8 / 5000 * (peak n * (999 / 500)) := by rw [← hp]; linarith
      _ ≤ 8 / 5000 * (2 * peak n - σ * θ) := by linarith
  have htilt : |z.im / (70 * peak n) - σ / 210| ≤ 1 / 100000 := by
    rw [show z.im / (70 * peak n) - σ / 210 = θ / (210 * peak n) by rw [hθ]; field_simp; ring,
      abs_div, abs_of_pos (show 0 < 210 * peak n by linarith), div_le_iff₀ (by linarith)]
    linarith [abs_le.2 ⟨i₁, i₂⟩]
  obtain ⟨s₁, s₂⟩ := abs_le.1 hsmall
  rw [fanAcross, fanPoint, hst, mul_one]
  set f := mid n + (z.re - mid n) / (1 - |z.im| / peak n) with hf
  have hfc : |f - c| ≤ 8 / 5000 := by rw [abs_le]; constructor <;> linarith
  have hω := abs_sweepWeight_sub_le n f c
  have hω' := abs_sweepWeight_le n f
  have h₁ : |(z.im / (70 * peak n) - σ / 210) * sweepWeight n f| ≤ 1 / 20000 := by
    rw [abs_mul]
    exact (mul_le_mul htilt hω' (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h₂ : |σ / 210 * (sweepWeight n f - sweepWeight n c)| ≤ 1 / 8000 := by
    rw [abs_mul, show |σ / 210| = 1 / 210 by rcases hσ' with e | e <;> norm_num [e]]
    linarith
  have e : f + z.im / (70 * peak n) * sweepWeight n f - (c + σ / 210 * sweepWeight n c) =
      (f - c) + (z.im / (70 * peak n) - σ / 210) * sweepWeight n f +
        σ / 210 * (sweepWeight n f - sweepWeight n c) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  linarith

/-- Between places half a step apart the weight makes no difference. -/
theorem shifted_apart {c c' u u' : ℝ} (hu : |u| ≤ 1 / 40) (hu' : |u'| ≤ 1 / 40)
    (h : 1 / 4 ≤ |c - c'|) : 17 / 4000 ≤ |c + u - (c' + u')| := by
  have := abs_add_three (c + u - (c' + u')) (-u) u'
  rw [abs_neg, show c + u - (c' + u') + -u + u' = c - c' by ring] at this
  linarith

/-- Middles of different bases are apart. -/
theorem baseMiddle_apart {y y' : Index n}
    (h : ∀ k b b', ¬(y = .inl (k, b) ∧ y' = .inl (k, b')))
    (h' : ∀ g b b', ¬(y = .inr (.inl (g, b)) ∧ y' = .inr (.inl (g, b')))) (hne : y ≠ y') :
    1 / 4 ≤ |baseMiddle y - baseMiddle y'| := by
  have nat : ∀ {j l : ℕ}, j ≠ l → (j : ℝ) + 1 ≤ l ∨ (l : ℝ) + 1 ≤ j := fun {j l} hjl => by
    rcases Nat.lt_or_gt_of_ne hjl with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  have slotGap : ∀ (k : Fin n) (g : Fin (n + 1)) (b : Bool),
      baseMiddle (n := n) (.inr (.inl (g, b))) ≤ (k : ℕ) - 1 / 2 ∨
        ((k : ℕ) : ℝ) + 1 / 2 ≤ baseMiddle (n := n) (.inr (.inl (g, b))) := fun k g b => by
    obtain ⟨-, -, h₁, h₂⟩ := baseMiddle_gap g b
    rcases le_or_gt (g : ℕ) (k : ℕ) with e | e
    · refine Or.inl ?_
      have := h₂ (lt_of_le_of_lt e k.isLt)
      have : ((g : ℕ) : ℝ) ≤ (k : ℕ) := by exact_mod_cast e
      linarith
    · refine Or.inr ?_
      have := h₁ (lt_of_le_of_lt (Nat.zero_le _) e)
      have : ((k : ℕ) : ℝ) + 1 ≤ (g : ℕ) := by exact_mod_cast e
      linarith
  have gapGap : ∀ (g g' : Fin (n + 1)) (b b' : Bool), (g : ℕ) < g' →
      baseMiddle (n := n) (.inr (.inl (g, b))) + 1 / 2 ≤
        baseMiddle (n := n) (.inr (.inl (g', b'))) := fun g g' b b' e => by
    obtain ⟨-, -, -, h₂⟩ := baseMiddle_gap g b
    obtain ⟨-, -, h₁, -⟩ := baseMiddle_gap g' b'
    have := h₂ (lt_of_lt_of_le e (Nat.lt_succ_iff.1 g'.isLt))
    have := h₁ (lt_of_le_of_lt (Nat.zero_le _) e)
    have : ((g : ℕ) : ℝ) + 1 ≤ (g' : ℕ) := by exact_mod_cast e
    linarith
  have outer : ∀ (y : Index n), (∀ b, y ≠ .inr (.inr b)) →
      -(3 / 2) ≤ baseMiddle y ∧ baseMiddle y ≤ (n : ℝ) + 1 / 2 := fun y hy => by
    rcases y with ⟨k, b⟩ | ⟨g, b⟩ | b
    · have : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
      simp only [baseMiddle]
      constructor <;> linarith [((k : ℕ).cast_nonneg : (0 : ℝ) ≤ (k : ℕ))]
    · obtain ⟨h₁, h₂, -⟩ := baseMiddle_gap g b
      have : ((g : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 g.isLt
      constructor <;> linarith [((g : ℕ).cast_nonneg : (0 : ℝ) ≤ (g : ℕ))]
    · exact absurd rfl (hy b)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [le_abs]
  rcases y with ⟨k, b⟩ | ⟨g, b⟩ | b <;> rcases y' with ⟨k', b'⟩ | ⟨g', b'⟩ | b'
  · rcases nat (fun e : (k : ℕ) = k' => h k b b' ⟨rfl, by rw [Fin.ext e]⟩) with e | e <;>
      [right; left] <;> simp only [baseMiddle] <;> linarith
  · rcases slotGap k g' b' with e | e <;> [left; right] <;> simp only [baseMiddle] at e ⊢ <;>
      linarith
  · obtain ⟨e₁, e₂⟩ := outer (.inl (k, b)) (by simp)
    cases b' <;> [left; right] <;> simp [baseMiddle, mid, halfWide] at e₁ e₂ ⊢ <;> linarith
  · rcases slotGap k' g b with e | e <;> [right; left] <;> simp only [baseMiddle] at e ⊢ <;>
      linarith
  · rcases lt_trichotomy (g : ℕ) (g' : ℕ) with e | e | e
    · right; linarith [gapGap g g' b b' e]
    · exact absurd ⟨rfl, by rw [Fin.ext e]⟩ (h' g b b')
    · left; linarith [gapGap g' g b' b e]
  · obtain ⟨e₁, e₂⟩ := outer (.inr (.inl (g, b))) (by simp)
    cases b' <;> [left; right] <;> simp [baseMiddle, mid, halfWide] at e₁ e₂ ⊢ <;> linarith
  · obtain ⟨e₁, e₂⟩ := outer (.inl (k', b')) (by simp)
    cases b <;> [right; left] <;> simp [baseMiddle, mid, halfWide] at e₁ e₂ ⊢ <;> linarith
  · obtain ⟨e₁, e₂⟩ := outer (.inr (.inl (g', b'))) (by simp)
    cases b <;> [right; left] <;> simp [baseMiddle, mid, halfWide] at e₁ e₂ ⊢ <;> linarith
  · cases b <;> cases b' <;> simp [baseMiddle, mid, halfWide] at hne ⊢ <;>
      [right; left] <;> linarith

/-- The shift of a strand is small. -/
theorem abs_shift_le (b : Bool) (u : ℝ) :
    |(bif b then 1 / 210 else -(1 / 210)) * sweepWeight n u| ≤ 1 / 40 := by
  rw [abs_mul]
  have := mul_le_mul (le_of_eq (show |(bif b then (1 / 210 : ℝ) else -(1 / 210))| = 1 / 210 by
    cases b <;> norm_num)) (abs_sweepWeight_le n u) (abs_nonneg _) (by norm_num)
  linarith

/-- **The places are apart.** -/
theorem segPlace_apart {x x' : PageStrand n} (h : x ≠ x') :
    17 / 4000 ≤ |segPlace n x - segPlace n x'| := by
  rcases x with i | k <;> rcases x' with i' | k'
  · obtain ⟨y, rfl⟩ := (number n).surjective i
    obtain ⟨y', rfl⟩ := (number n).surjective i'
    simp only [segPlace, Sum.elim_inl, Equiv.symm_apply_apply]
    have hy : y ≠ y' := fun e => h (by rw [e])
    rcases y with ⟨k, b⟩ | ⟨g, b⟩ | b <;> rcases y' with ⟨k', b'⟩ | ⟨g', b'⟩ | b'
    case inl.inl =>
      by_cases e : k = k'
      · subst e
        obtain ⟨w₁, w₂⟩ := sweepWeight_slot k
        rw [le_abs]
        cases b <;> cases b' <;> simp [baseMiddle, isUpperIndex] at hy ⊢ <;>
          [left; right] <;> linarith
      · exact shifted_apart (abs_shift_le _ _) (abs_shift_le _ _) (baseMiddle_apart
          (fun k₀ b₀ b₁ e₀ => e (by simp at e₀; rw [e₀.1.1, e₀.2.1])) (by simp) hy)
    case inr.inl.inr.inl =>
      by_cases e : g = g'
      · subst e
        have w := sweepWeight_gap g b
        have w' := sweepWeight_gap g b'
        rw [le_abs]
        cases b <;> cases b' <;> simp [baseMiddle, isUpperIndex] at hy w w' ⊢ <;>
          [right; left] <;> linarith
      · exact shifted_apart (abs_shift_le _ _) (abs_shift_le _ _) (baseMiddle_apart (by simp)
          (fun g₀ b₀ b₁ e₀ => e (by simp at e₀; rw [e₀.1.1, e₀.2.1])) hy)
    all_goals
      exact shifted_apart (abs_shift_le _ _) (abs_shift_le _ _)
        (baseMiddle_apart (by simp) (by simp) hy)
  · obtain ⟨y, rfl⟩ := (number n).surjective i
    simp only [segPlace, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
    by_cases hk : ∃ b, y = .inl (k', b)
    · obtain ⟨b, rfl⟩ := hk
      obtain ⟨w₁, w₂⟩ := sweepWeight_slot k'
      rw [le_abs]
      cases b <;> simp [baseMiddle, isUpperIndex] <;> [left; right] <;> linarith
    · push Not at hk
      have e := baseMiddle_apart (y := y) (y' := .inl (k', false))
        (fun k b b' e => hk b (by obtain ⟨e₁, e₂⟩ := e; simp at e₂; rw [e₁, e₂.1]))
        (by simp) (hk false)
      simpa [show ∀ j b, baseMiddle (n := n) (.inl (j, b)) = ((j : ℕ) : ℝ) from fun _ _ => rfl]
        using shifted_apart (u' := 0) (abs_shift_le _ _) (by norm_num) e
  · obtain ⟨y, rfl⟩ := (number n).surjective i'
    simp only [segPlace, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
    rw [abs_sub_comm]
    by_cases hk : ∃ b, y = .inl (k, b)
    · obtain ⟨b, rfl⟩ := hk
      obtain ⟨w₁, w₂⟩ := sweepWeight_slot k
      rw [le_abs]
      cases b <;> simp [baseMiddle, isUpperIndex] <;> [left; right] <;> linarith
    · push Not at hk
      have e := baseMiddle_apart (y := y) (y' := .inl (k, false))
        (fun k₀ b b' e => hk b (by obtain ⟨e₁, e₂⟩ := e; simp at e₂; rw [e₁, e₂.1]))
        (by simp) (hk false)
      simpa [show ∀ j b, baseMiddle (n := n) (.inl (j, b)) = ((j : ℕ) : ℝ) from fun _ _ => rfl]
        using shifted_apart (u' := 0) (abs_shift_le _ _) (by norm_num) e
  · simp only [segPlace, Sum.elim_inr, le_abs]
    rcases Nat.lt_or_gt_of_ne (fun e : (k : ℕ) = k' => h (congrArg Sum.inr (Fin.ext e))) with e | e
    · have : ((k : ℕ) : ℝ) + 1 ≤ (k' : ℕ) := by exact_mod_cast e
      right; linarith
    · have : ((k' : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast e
      left; linarith

/-- Of two strands on one side of the slots the one to the left in the fan coordinate is to the
left at rest. -/
theorem restPath_re_lt {x x' : PageStrand n} (hd : segDepth n x = segDepth n x')
    (h : segPlace n x < segPlace n x') : (restPath n x).re < (restPath n x').re := by
  rcases x with i | k <;> rcases x' with i' | k'
  · obtain ⟨y, rfl⟩ := (number n).surjective i
    obtain ⟨y', rfl⟩ := (number n).surjective i'
    have h₁ := (restPath_triangle y).1
    have h₂ := (restPath_triangle y').1
    simp only [segPlace, segDepth, Sum.elim_inl, Equiv.symm_apply_apply] at h hd
    have e : isUpperIndex y = isUpperIndex y' := by
      cases e₁ : isUpperIndex y <;> cases e₂ : isUpperIndex y' <;> simp [e₁, e₂] at hd ⊢
    rw [e] at h
    by_contra hle
    have hc : baseMiddle y' ≤ baseMiddle y := by linarith [not_lt.1 hle]
    have hl := (abs_le.1 (abs_sweepWeight_sub_le n (baseMiddle y) (baseMiddle y')))
    rw [abs_of_nonneg (sub_nonneg.2 hc)] at hl
    cases e' : isUpperIndex y' <;> simp [e'] at h <;> linarith [hl.1, hl.2]
  · simp only [segDepth, Sum.elim_inl, Sum.elim_inr] at hd
    cases e : isUpperIndex ((number n).symm i) <;> simp [e] at hd
  · simp only [segDepth, Sum.elim_inl, Sum.elim_inr] at hd
    cases e : isUpperIndex ((number n).symm i') <;> simp [e] at hd
  · simpa [segPlace, restPath, slots] using h

/-- The side of the depth of a strand at rest. -/
theorem restPath_im_lt {x x' : PageStrand n} (h : segDepth n x < segDepth n x') :
    (restPath n x').im < (restPath n x).im := by
  have key : ∀ x : PageStrand n, (segDepth n x = 0 → 1 ≤ (restPath n x).im) ∧
      (segDepth n x = 1 → (restPath n x).im = 0) ∧
      (segDepth n x = 2 → (restPath n x).im ≤ -1) ∧ segDepth n x ≤ 2 := fun x => by
    rcases x with i | k
    · obtain ⟨y, rfl⟩ := (number n).surjective i
      have h2 := abs_le.1 (restPath_triangle y).2
      have hp : 1000 ≤ peak n := by
        simp only [peak]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      cases e : isUpperIndex y <;> simp [segDepth, e] at h2 ⊢ <;> linarith [h2.1, h2.2]
    · simp [segDepth, restPath, slots]
  obtain ⟨a₀, a₁, a₂, a₃⟩ := key x
  obtain ⟨b₀, b₁, b₂, b₃⟩ := key x'
  interval_cases segDepth n x <;> interval_cases segDepth n x' <;>
    first
    | omega
    | linarith [a₀ rfl, b₁ rfl]
    | linarith [a₀ rfl, b₂ rfl]
    | linarith [a₁ rfl, b₂ rfl]

/-- **A point between two lines through a vertex** is between their places in the fan
coordinate. -/
theorem fanAcross_mem_Icc {z : ℂ} {s lo hi : ℝ} (hs : s = 1 ∨ s = -1) (hlo : |lo| ≤ n + 1)
    (hhi : |hi| ≤ n + 1) (e₁ : lo * (1 + s * z.im / peak n) ≤ z.re - mid n)
    (e₂ : z.re - mid n ≤ hi * (1 + s * z.im / peak n)) (e₃ : |z.re - mid n| ≤ n + 1)
    (e₄ : s * z.im ≤ 1 / 1000) (hv : |z.im| < peak n) (hlo₀ : 1 / 100 ≤ lo + mid n)
    (hhi₀ : hi + mid n ≤ (n : ℝ) - 1 - 1 / 100) :
    fanAcross n z - mid n ∈ Icc (lo - 11 / 500) (hi + 11 / 500) := by
  have hp : 0 < peak n := by linarith [one_lt_peak n]
  have hpn : 1000 * ((n : ℝ) + 1) = peak n := rfl
  set F := (z.re - mid n) /
    (1 - |z.im| / peak n * smoothTransition (2 * (100 * z.im) ^ 2 - 1)) with hF
  have hFb : lo - 1 / 500 ≤ F ∧ F ≤ hi + 1 / 500 := by
    rcases le_or_gt (1 / 100) |z.im| with hbig | hbig
    · have hst : smoothTransition (2 * (100 * z.im) ^ 2 - 1) = 1 := by
        refine smoothTransition.one_of_one_le ?_
        have := pow_le_pow_left₀ zero_le_one (show (1 : ℝ) ≤ |100 * z.im| by
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < 100 by norm_num)]; linarith) 2
        rw [sq_abs] at this
        linarith
      have habs : |z.im| = -(s * z.im) := by
        have hsa : |s * z.im| = |z.im| := by rcases hs with e | e <;> simp [e]
        rw [← hsa, abs_of_neg]
        by_contra hneg
        rw [abs_of_nonneg (not_lt.1 hneg)] at hsa
        linarith
      have hd : 0 < 1 + s * z.im / peak n := by
        have : |z.im| / peak n < 1 := (div_lt_one hp).2 hv
        rw [habs, neg_div] at this
        linarith
      rw [hF, hst, mul_one, habs, show 1 - -(s * z.im) / peak n = 1 + s * z.im / peak n by ring,
        le_div_iff₀ hd, div_le_iff₀ hd]
      constructor <;> nlinarith
    · set μ := |z.im| / peak n * smoothTransition (2 * (100 * z.im) ^ 2 - 1)
      have hμ₀ : 0 ≤ μ := mul_nonneg (by positivity) (smoothTransition.nonneg _)
      have hμ₁ : μ * (100 * peak n) ≤ 1 :=
        calc μ * (100 * peak n) ≤ |z.im| / peak n * (100 * peak n) :=
              mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)) (by linarith)
          _ = 100 * |z.im| := by field_simp
          _ ≤ 1 := by linarith
      have hμ₂ : μ ≤ 1 / 2 := by nlinarith [one_lt_peak n]
      have hne : (1 : ℝ) - μ ≠ 0 := by linarith
      have hdiff : |F - (z.re - mid n)| ≤ 1 / 2000 := by
        rw [show F - (z.re - mid n) = (z.re - mid n) * μ / (1 - μ) by
          rw [eq_div_iff hne, sub_mul, hF, div_mul_cancel₀ _ hne]; ring, abs_div,
          abs_of_pos (show 0 < 1 - μ by linarith), div_le_iff₀ (by linarith), abs_mul,
          abs_of_nonneg hμ₀]
        calc |z.re - mid n| * μ ≤ (n + 1) * μ := mul_le_mul_of_nonneg_right e₃ hμ₀
          _ ≤ 1 / 4000 := by rw [← hpn] at hμ₁; linarith
          _ ≤ 1 / 2000 * (1 - μ) := by linarith
      have hb : ∀ c : ℝ, |c| ≤ n + 1 → |c * (s * z.im / peak n)| ≤ 1 / 1000 := fun c hc => by
        rw [abs_mul, abs_div, abs_of_pos hp, mul_div_assoc', div_le_iff₀ hp, abs_mul]
        have h1 : |s| = 1 := by rcases hs with e | e <;> simp [e]
        rw [h1, one_mul]
        calc |c| * |z.im| ≤ (n + 1) * (1 / 100) :=
              mul_le_mul hc hbig.le (abs_nonneg _) (by positivity)
          _ ≤ 1 / 1000 * peak n := by rw [← hpn]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      obtain ⟨d₁, d₂⟩ := abs_le.1 hdiff
      obtain ⟨l₁, l₂⟩ := abs_le.1 (hb lo hlo)
      obtain ⟨u₁, u₂⟩ := abs_le.1 (hb hi hhi)
      rw [mul_add, mul_one] at e₁ e₂
      constructor <;> linarith
  have htilt : |z.im / (70 * peak n) * sweepWeight n (mid n + F)| ≤ 1 / 50 := by
    have h1 : |z.im / (70 * peak n)| ≤ 1 / 70 := by
      rw [abs_div, abs_of_pos (show 0 < 70 * peak n by linarith), div_le_iff₀ (by linarith)]
      linarith
    rw [abs_mul]
    exact (mul_le_mul h1 (abs_sweepWeight_le_inside (by linarith [hFb.1]) (by linarith [hFb.2]))
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨t₁, t₂⟩ := abs_le.1 htilt
  rw [fanAcross, show fanPoint n z = mid n + F from rfl]
  constructor <;> linarith [hFb.1, hFb.2]

/-- **The straight points of a region lie in its strip.** -/
theorem fanAcross_mem_strip {g a : ℕ} {h : a + g ≤ n} (ha : 1 ≤ a) (hn : a + g < n) {z : ℂ}
    (hz : z ∈ regionSet h) (hz' : z ∈ openHexagon n) :
    fanAcross n z ∈ Ioo ((a : ℝ) - 1 + 1 / 100) ((a : ℝ) + g - 1 / 100) := by
  obtain ⟨x, q, rfl⟩ := mem_iUnion.1 hz
  set z := regionPoint h x q
  have hp : 0 < peak n := by linarith [one_lt_peak n]
  have hq0 : ∀ l, 0 ≤ (q : stdSimplex ℝ (Fin 3)) l := q.2.1
  have hq1 : ∑ l, (q : stdSimplex ℝ (Fin 3)) l = 1 := q.2.2
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hn' : (a : ℝ) + g + 1 ≤ n := by exact_mod_cast hn
  have hg' : (0 : ℝ) ≤ g := g.cast_nonneg
  -- the corners
  set top : Bool := Sum.elim Prod.snd Prod.snd x
  set s : ℝ := bif top then -1 else 1 with hs
  let C : Vertex n → Prop := fun v => v = (bif top then .top else .bottom) ∨
    ∃ k : Fin n, (a : ℕ) ≤ k + 1 ∧ (k : ℕ) ≤ a + g ∧
      ((v = .leftEnd k ∧ a ≤ (k : ℕ)) ∨ (v = .rightEnd k ∧ (k : ℕ) < a + g))
  have hcor : ∀ l, C ((rowTable n (regionTri h x)).1 l) := fun l => by
    have gl : ∀ k : Fin (g + 1), gapLeft (⟨a + k, by omega⟩ : Fin (n + 1)) =
        Vertex.rightEnd ⟨a + k - 1, by omega⟩ := fun k => by
      rw [gapLeft, dif_neg (fun e => absurd (congrArg Fin.val e) (show a + (k : ℕ) ≠ 0 by omega))]
      congr 1
    have gr : ∀ k : Fin (g + 1), gapRight (⟨a + k, by omega⟩ : Fin (n + 1)) =
        Vertex.leftEnd ⟨a + k, by omega⟩ := fun k => by
      rw [gapRight, dif_neg (fun e => absurd (congrArg Fin.val e) (show a + (k : ℕ) ≠ n by omega))]
      congr 1
    have cL : ∀ (j : ℕ) (hj : a ≤ j) (hj' : j ≤ a + g), C (.leftEnd ⟨j, by omega⟩) :=
      fun j hj hj' => Or.inr ⟨⟨j, by omega⟩, show a ≤ j + 1 by omega, hj', Or.inl ⟨rfl, hj⟩⟩
    have cR : ∀ (j : ℕ) (hj : a ≤ j + 1) (hj' : j < a + g), C (.rightEnd ⟨j, by omega⟩) :=
      fun j hj hj' => Or.inr ⟨⟨j, by omega⟩, hj, show j ≤ a + g by omega, Or.inr ⟨rfl, hj'⟩⟩
    have : ∀ m, C (row ((number n).symm (regionTri h x)) m) := fun m => by
      rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> simp only [regionTri, Equiv.symm_apply_apply] <;>
        cases b <;> fin_cases m <;> simp only [row, gl, gr] <;>
        first
        | exact Or.inl rfl
        | exact cL _ (Nat.le_add_right _ _) (by omega)
        | exact cR _ (by omega) (by omega)
    exact this _
  -- the bound at every corner
  set lo : ℝ := a - 1 + 9 / 200 - mid n with hlo
  set hi : ℝ := a + g - 9 / 200 - mid n with hhi
  have hlo' : |lo| ≤ n + 1 ∧ |hi| ≤ n + 1 := by
    simp only [lo, hi, mid, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hv : ∀ v, C v → lo * (1 + s * (position (slots n) v).im / peak n) ≤
      (position (slots n) v).re - mid n ∧ (position (slots n) v).re - mid n ≤
        hi * (1 + s * (position (slots n) v).im / peak n) ∧
      |(position (slots n) v).re - mid n| ≤ n + 1 ∧
      s * (position (slots n) v).im ≤ 1 / 1000 := by
    intro v hv
    rcases hv with rfl | ⟨k, hk₁, hk₂, hk⟩
    · cases e : top <;> simp [s, e, position, hp.ne'] <;>
        exact ⟨by positivity, by linarith⟩
    have hk₁' : (a : ℝ) ≤ (k : ℕ) + 1 := by exact_mod_cast hk₁
    have hk₂' : ((k : ℕ) : ℝ) ≤ a + g := by exact_mod_cast hk₂
    have hb : ∀ r i : ℝ, |i| ≤ 1 / 1000 → (a : ℝ) - 1 + 49 / 1000 ≤ r →
        r ≤ (a : ℝ) + g - 49 / 1000 →
        lo * (1 + s * i / peak n) ≤ r - mid n ∧ r - mid n ≤ hi * (1 + s * i / peak n) ∧
          |r - mid n| ≤ n + 1 ∧ s * i ≤ 1 / 1000 := by
      intro r i hi₀ h₁ h₂
      have hsi : |s * i| ≤ 1 / 1000 := by
        rw [abs_mul]; cases e : top <;> simp [s, e] <;> linarith
      have hsm : ∀ c : ℝ, |c| ≤ n + 1 → |c * (s * i / peak n)| ≤ 1 / 1000 := fun c hc => by
        rw [abs_mul, abs_div, abs_of_pos hp, mul_div_assoc', div_le_iff₀ hp]
        calc |c| * |s * i| ≤ (n + 1) * (1 / 1000) :=
              mul_le_mul hc hsi (abs_nonneg _) (by positivity)
          _ ≤ 1 / 1000 * peak n := by
              simp only [peak]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      obtain ⟨l₁, l₂⟩ := abs_le.1 (hsm lo hlo'.1)
      obtain ⟨u₁, u₂⟩ := abs_le.1 (hsm hi hlo'.2)
      refine ⟨?_, ?_, ?_, (abs_le.1 hsi).2⟩
      · rw [mul_add, mul_one]; simp only [lo] at *; linarith
      · rw [mul_add, mul_one]; simp only [hi] at *; linarith
      · simp only [mid, abs_le]; constructor <;> linarith
    rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · have : (a : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk
      rw [(position_slit k).1]
      exact hb _ _ (by norm_num) (by linarith) (by linarith)
    · have : ((k : ℕ) : ℝ) + 1 ≤ a + g := by exact_mod_cast hk
      rw [(position_slit k).2]
      exact hb _ _ (by norm_num) (by linarith) (by linarith)
  -- the bound at the point
  let w := fun l => position (slots n) ((rowTable n (regionTri h x)).1 l)
  have hre : z.re = ∑ l, (q : stdSimplex ℝ (Fin 3)) l * (w l).re := by
    simp [z, w, regionPoint, point, Complex.re_sum, Complex.real_smul]
  have him : z.im = ∑ l, (q : stdSimplex ℝ (Fin 3)) l * (w l).im := by
    simp [z, w, regionPoint, point, Complex.im_sum, Complex.real_smul]
  simp only [Fin.sum_univ_three] at hre him hq1
  have k : ∀ l, lo * (1 + s * (w l).im / peak n) ≤ (w l).re - mid n ∧
      (w l).re - mid n ≤ hi * (1 + s * (w l).im / peak n) ∧
      |(w l).re - mid n| ≤ n + 1 ∧ s * (w l).im ≤ 1 / 1000 := fun l => hv _ (hcor l)
  have conv : ∀ α β γ : ℝ, (∀ l, α * (w l).re + β * (w l).im ≤ γ) →
      α * z.re + β * z.im ≤ γ := fun α β γ hl => by
    calc α * z.re + β * z.im = q 0 * (α * (w 0).re + β * (w 0).im) +
          q 1 * (α * (w 1).re + β * (w 1).im) + q 2 * (α * (w 2).re + β * (w 2).im) := by
          rw [hre, him]; ring
      _ ≤ q 0 * γ + q 1 * γ + q 2 * γ := add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (hl 0) (hq0 0)) (mul_le_mul_of_nonneg_left (hl 1) (hq0 1)))
          (mul_le_mul_of_nonneg_left (hl 2) (hq0 2))
      _ = γ := by rw [← add_mul, ← add_mul, hq1, one_mul]
  have hsplit : ∀ c v : ℝ, c * (1 + s * v / peak n) = c + c * s / peak n * v := fun c v => by ring
  have e₁ : lo * (1 + s * z.im / peak n) ≤ z.re - mid n := by
    have := conv (-1) (lo * s / peak n) (-mid n - lo) fun l => by
      have := (k l).1; rw [hsplit] at this; linarith
    rw [hsplit]; linarith
  have e₂ : z.re - mid n ≤ hi * (1 + s * z.im / peak n) := by
    have := conv 1 (-(hi * s / peak n)) (mid n + hi) fun l => by
      have := (k l).2.1; rw [hsplit] at this; linarith
    rw [hsplit]; linarith
  have e₃ : |z.re - mid n| ≤ n + 1 := abs_le.2 ⟨by
    linarith [conv (-1) 0 (n + 1 - mid n) fun l => by linarith [(abs_le.1 (k l).2.2.1).1]], by
    linarith [conv 1 0 (n + 1 + mid n) fun l => by linarith [(abs_le.1 (k l).2.2.1).2]]⟩
  have e₄ : s * z.im ≤ 1 / 1000 := by
    linarith [conv 0 s (1 / 1000) fun l => by linarith [(k l).2.2.2]]
  -- the fan coordinate
  have hvp : |z.im| < peak n := by
    have := (max_lt_iff.1 (show hexSize n (z - mid n) < 1 from hz')).2
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      at this
    have h0 : 0 ≤ |z.re - mid n| * ((1 - 1 / peak n) / halfWide n) :=
      mul_nonneg (abs_nonneg _) (div_nonneg (sub_nonneg.2 ((div_le_one hp).2
        (one_lt_peak n).le)) (halfWide_pos n).le)
    exact (div_lt_one hp).1 (by linarith)
  obtain ⟨h₁, h₂⟩ := fanAcross_mem_Icc (by cases e : top <;> simp [s, e]) hlo'.1 hlo'.2
    e₁ e₂ e₃ e₄ hvp (by linarith) (by linarith)
  constructor <;> linarith

/-- **The strands in the strip of a region** are its triangles and its slots. -/
theorem segPlace_mem_strip_iff {g a : ℕ} (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n)
    (x : PageStrand n) :
    segPlace n x ∈ Ioo ((a : ℝ) - 1 + 1 / 100) ((a : ℝ) + g - 1 / 100) ↔
      x ∈ Sum.inl '' range (regionTri h) ∨ ∃ k : Fin n, x = .inr k ∧ a ≤ (k : ℕ) ∧ (k : ℕ) < a + g
    := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hn' : (a : ℝ) + g + 1 ≤ n := by exact_mod_cast hn
  have hk : ∀ (k : ℕ) (c : ℝ), c ∈ Icc (-1 / 150 : ℝ) (1 / 150) →
      ((k : ℝ) + c ∈ Ioo ((a : ℝ) - 1 + 1 / 100) ((a : ℝ) + g - 1 / 100) ↔ a ≤ k ∧ k < a + g) := by
    intro k c hc
    constructor
    · rintro ⟨h₁, h₂⟩
      constructor
      · by_contra hlt
        have : (k : ℝ) + 1 ≤ a := by exact_mod_cast Nat.not_le.1 hlt
        linarith [hc.2]
      · by_contra hge
        have : (a : ℝ) + g ≤ k := by exact_mod_cast Nat.not_lt.1 hge
        linarith [hc.1]
    · rintro ⟨h₁, h₂⟩
      have : (a : ℝ) ≤ k := by exact_mod_cast h₁
      have : (k : ℝ) + 1 ≤ a + g := by exact_mod_cast h₂
      constructor <;> linarith [hc.1, hc.2]
  rcases x with i | k
  swap
  · have := hk k 0 ⟨by norm_num, by norm_num⟩
    simpa [segPlace] using this
  obtain ⟨y, rfl⟩ := (number n).surjective i
  simp only [segPlace, Sum.elim_inl, Equiv.symm_apply_apply, Sum.inl_injective.mem_set_image,
    reduceCtorEq, false_and, exists_false, or_false, mem_range]
  rcases y with ⟨k, b⟩ | ⟨k, b⟩ | b
  · have e := hk k ((bif b then 1 / 210 else -(1 / 210)) * sweepWeight n ((k : ℕ) : ℝ)) (by
      obtain ⟨w₁, w₂⟩ := sweepWeight_slot k
      cases b <;> simp <;> constructor <;> linarith)
    rw [show isUpperIndex (Sum.inl (k, b) : Index n) = b by cases b <;> rfl]
    refine e.trans ⟨fun hk' => ⟨.inl (⟨k - a, by omega⟩, b), ?_⟩, ?_⟩
    · simp [regionTri, Fin.ext_iff]; omega
    · rintro ⟨⟨j, b'⟩ | ⟨j, b'⟩, e'⟩ <;> simp [regionTri, Fin.ext_iff] at e'
      omega
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := baseMiddle_gap k b
    obtain ⟨s₁, s₂⟩ := abs_le.1 (abs_shift_le (n := n) b
      (baseMiddle (n := n) (.inr (.inl (k, b)))))
    rw [show isUpperIndex (Sum.inr (Sum.inl (k, b)) : Index n) = b by cases b <;> rfl]
    constructor
    · rintro ⟨e₁, e₂⟩
      refine ⟨.inr (⟨k - a, ?_⟩, b), ?_⟩
      · by_contra hc
        have hc' : a + g + 1 ≤ (k : ℕ) := by omega
        have : (a : ℝ) + g + 1 ≤ (k : ℕ) := by exact_mod_cast hc'
        have := h₃ (by omega)
        linarith
      · have hak : a ≤ (k : ℕ) := by
          by_contra hc
          have : ((k : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast Nat.not_le.1 hc
          have := h₄ (by omega)
          linarith
        simp [regionTri, Fin.ext_iff]
        omega
    · rintro ⟨⟨j, b'⟩ | ⟨j, b'⟩, e'⟩ <;> simp [regionTri, Fin.ext_iff] at e'
      obtain ⟨e', rfl⟩ := e'
      have hkn : (k : ℕ) < n := by omega
      have := h₃ (by omega)
      have := h₄ hkn
      have hk' : (a : ℝ) ≤ (k : ℕ) ∧ ((k : ℕ) : ℝ) ≤ a + g := by
        constructor <;> [exact_mod_cast (show a ≤ (k : ℕ) by omega);
          exact_mod_cast (show (k : ℕ) ≤ a + g by omega)]
      constructor <;> linarith [hk'.1, hk'.2]
  · constructor
    · intro hm
      exfalso
      obtain ⟨s₁, s₂⟩ := abs_le.1 (abs_shift_le (n := n) b
        (baseMiddle (n := n) (.inr (.inr b))))
      obtain ⟨hm₁, hm₂⟩ := hm
      rw [show isUpperIndex (Sum.inr (Sum.inr b) : Index n) = b by cases b <;> rfl] at hm₁ hm₂
      cases b <;> simp [baseMiddle, mid, halfWide] at hm₁ hm₂ s₁ s₂ <;> linarith
    · rintro ⟨⟨j, b'⟩ | ⟨j, b'⟩, e'⟩ <;> simp [regionTri] at e'

end FieldTheoryResults.Orbifold

end
