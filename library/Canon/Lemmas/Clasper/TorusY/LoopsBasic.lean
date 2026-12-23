/-
The crossing function of the two sheets of the Y-clasper of the 3-torus: the parallels of three
of the six solid tori, and a vertical loop.
-/
import Canon.Lemmas.Clasper.TorusY.Rules
import Canon.Lemmas.Clasper.TorusY.Sheets

/-!
# The crossing function on the first parallels

Let `Ψ` be a crossing function (`FundamentalGroup.IsSheetCocycle`) of the two sheet functions
`Clasper.TorusY.sheetA`, `Clasper.TorusY.sheetB` on the complement `Clasper.TorusY.LinkCompl` of
the link of the Y-clasper of the torus, with letters `x` and `y`.  This file collects the values
of the four functions of `Clasper.TorusY.IsSheetData` that are used along curves, and evaluates
`Ψ`:

* on the parallels of the solid tori of the node at the slots `0` and `1`, along which both
  sheet functions are `-1`, and on the parallel of the solid torus around the leaf at slot `2`,
  which lies in the second sheet: the value is `1`;
* on the vertical loop through the point `(-6, 82/5)`, which crosses the second sheet once: the
  value is `y⁻¹`.
-/

open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace Clasper.TorusY

/-- The complement of the link of the Y-clasper of the torus. -/
abbrev LinkCompl : Type := ↥(torusYCoresᶜ : Set (Manifold.FlatTorus 3))

/-! ### Values of the four functions -/

/-- The height of the sheet lies between `-1/4` and `8`. -/
theorem sheetHeight_mem {ζ : ℂ} (h : ζ ≠ 1) : sheetHeight ζ ∈ Set.Icc (-1 / 4 : ℝ) 8 := by
  have hn : 0 < ‖ζ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have hn3 : 0 < 4 * ‖ζ - 1‖ ^ 3 := by positivity
  have him : |((ζ - 1) ^ 3).im| ≤ ‖ζ - 1‖ ^ 3 := by
    rw [← norm_pow]
    exact Complex.abs_im_le_norm _
  have hW : |((ζ - 1) ^ 3).im / (4 * ‖ζ - 1‖ ^ 3)| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hn3, div_le_iff₀ hn3]
    linarith
  have hc0 : 0 ≤ max 0 (min 1 (5 * |‖ζ - 1‖ - 2| - 1)) := le_max_left _ _
  have hc1 : max 0 (min 1 (5 * |‖ζ - 1‖ - 2| - 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rw [abs_le] at hW
  unfold sheetHeight
  rw [neg_div (4 * ‖ζ - 1‖ ^ 3)]
  generalize ((ζ - 1) ^ 3).im / (4 * ‖ζ - 1‖ ^ 3) = W at hW ⊢
  generalize max 0 (min 1 (5 * |‖ζ - 1‖ - 2| - 1)) = c at hc0 hc1 ⊢
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hW.2) (sub_nonneg.2 hc1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hW.1) (sub_nonneg.2 hc1)]

/-- Within distance `1/5` of the circle `|ζ - 1| = 2` the height of the sheet is the height
`-Im ((ζ - 1)³) / (4 |ζ - 1|³)` of the core. -/
theorem sheetHeight_of_abs_le {ζ : ℂ} (h : |‖ζ - 1‖ - 2| ≤ 1 / 5) :
    sheetHeight ζ = -((ζ - 1) ^ 3).im / (4 * ‖ζ - 1‖ ^ 3) := by
  have hc : max 0 (min 1 (5 * |‖ζ - 1‖ - 2| - 1)) = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  rw [sheetHeight, hc, mul_zero, add_zero]

/-- The horizontal period `14π√3` of the lattice is greater than `70`. -/
theorem seventy_lt_period_re : (70 : ℝ) < 14 * Real.pi * Real.sqrt 3 := by
  have h3 : (17 / 10 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  nlinarith [Real.pi_gt_three]

/-- An integer multiple of the horizontal period `14π√3` of the lattice is zero, or greater than
`70`, or less than `-70`. -/
theorem period_re_mul_int_cases (b : ℤ) :
    b = 0 ∨ 70 < 14 * Real.pi * Real.sqrt 3 * b ∨ 14 * Real.pi * Real.sqrt 3 * b < -70 := by
  have hT := seventy_lt_period_re
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hb' : (b : ℝ) ≤ -1 := by exact_mod_cast (by lia : b ≤ -1)
    exact Or.inr (Or.inr (by nlinarith))
  · exact Or.inl rfl
  · have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (by lia : 1 ≤ b)
    exact Or.inr (Or.inl (by nlinarith))

/-- The real part of the planar component of a lattice vector rotated by `e^{-4πi/3}`. -/
theorem conj_slotDir_two_mul_period_snd_re (a b n : ℤ) :
    ((starRingEnd ℂ) (slotDir 2) * (period a b n).2).re = -(14 * Real.pi * Real.sqrt 3 * b) := by
  rw [conj_slotDir_mul_period_snd_re]
  simp

/-- A point of the strip of the leaf at slot `2`, translated by a lattice vector, is at distance
more than `2` from every point whose rotation by `e^{-4πi/3}` has real part `-1/2`. -/
theorem two_lt_norm_leafS_add_period_sub {ζ : ℂ} (h0 : ζ ≠ 0) (hζ : ‖ζ‖ ≤ 17 / 5) (a b n : ℤ)
    {v : ℂ} (hv : ((starRingEnd ℂ) (slotDir 2) * v).re = -1 / 2) :
    2 < ‖slotDir 2 * (26 / 5 - unroll ζ) + (period a b n).2 - v‖ := by
  have hpos : 0 < (unroll ζ).re :=
    (half_pos (norm_pos_iff.2 h0)).trans_le (half_norm_le_unroll_re ζ)
  have hle : (unroll ζ).re ≤ 17 / 5 := (unroll_re_le ζ).trans hζ
  have hrot : (starRingEnd ℂ) (slotDir 2) *
      (slotDir 2 * (26 / 5 - unroll ζ) + (period a b n).2 - v) =
      26 / 5 - unroll ζ + (starRingEnd ℂ) (slotDir 2) * (period a b n).2 -
        (starRingEnd ℂ) (slotDir 2) * v := by
    linear_combination (26 / 5 - unroll ζ) * conj_slotDir_mul_self_eq_one 2
  have hre := Complex.abs_re_le_norm ((starRingEnd ℂ) (slotDir 2) *
    (slotDir 2 * (26 / 5 - unroll ζ) + (period a b n).2 - v))
  have h265 : ((26 / 5 : ℂ)).re = 26 / 5 := by norm_num
  rw [norm_mul, RCLike.norm_conj, norm_slotDir_eq_one, one_mul, hrot, Complex.sub_re,
    Complex.add_re, Complex.sub_re, conj_slotDir_two_mul_period_snd_re, hv, h265] at hre
  refine lt_of_lt_of_le ?_ hre
  rw [lt_abs]
  rcases period_re_mul_int_cases b with rfl | hb | hb
  · left
    rw [Int.cast_zero, mul_zero]
    linarith
  · right
    linarith
  · left
    linarith

namespace IsSheetData

variable {wallT liftT conePT coneVT : Manifold.FlatTorus 3 → Circle}

/-- The phase of the sheet at any point of the torus is `exp (2πi (8 - σ) / 16)` for a height
`σ` between `-1/4` and `8`. -/
theorem exists_liftT_eq (hd : IsSheetData wallT liftT conePT coneVT) (q : Manifold.FlatTorus 3) :
    ∃ σ ∈ Set.Icc (-1 / 4 : ℝ) 8, liftT q = Circle.exp (2 * Real.pi * (8 - σ) / 16) := by
  by_cases hq : ∀ (h : ℝ) (ζ : ℂ), 8 / 5 ≤ ‖ζ - 1‖ → ‖ζ - 1‖ ≤ 12 / 5 →
      toTorus (leafS (h, ζ)) ≠ q
  · refine ⟨8, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [hd.liftT_eq_one q hq, sub_self, mul_zero, zero_div, Circle.exp_zero]
  · push Not at hq
    obtain ⟨h, ζ, h1, h2, rfl⟩ := hq
    have hζ : ζ ≠ 1 := fun h' => by
      rw [h', sub_self, norm_zero] at h1
      norm_num at h1
    exact ⟨sheetHeight ζ, sheetHeight_mem hζ, hd.liftT_leafS h ζ (by linarith) (by linarith)⟩

/-- The second sheet function at the image of a point of the model space, in terms of its
height. -/
theorem sheetB_toTorus (p : ℝ × ℂ) :
    sheetB liftT coneVT (toTorus p) =
      -wedgeCollapse ((Circle.exp (2 * Real.pi * p.1 / 16) : ℂ) * (liftT (toTorus p) : ℂ)) *
        coneVT (toTorus p) := by
  have he : 2 * Real.pi / 1 * (p.1 / 16) = 2 * Real.pi * p.1 / 16 := by ring
  rw [sheetB, toTorus_apply_zero, AddCircle.toCircle_apply_mk, he]

/-- The cone function at slot `0` is `1` at the image of a point none of whose translates by the
lattice lies in the cylinder of height `3` and radius `2` about the point `1`. -/
theorem conePT_eq_one_of_forall (hd : IsSheetData wallT liftT conePT coneVT) (p : ℝ × ℂ)
    (hp : ∀ a b n : ℤ, 3 < |p.1 + 16 * a| ∨ 2 < ‖p.2 + (period a b n).2 - 1‖) :
    conePT (toTorus p) = 1 := by
  refine hd.conePT_eq_one _ fun p' h1 h2 he => ?_
  obtain ⟨a, b, n, rfl⟩ := toTorus_eq_toTorus_iff.1 he.symm
  rcases hp a b n with h | h
  · rw [Prod.fst_add, period_fst] at h1
    exact absurd h1 (not_le.2 h)
  · rw [Prod.snd_add] at h2
    exact absurd h2 (not_le.2 h)

/-- The cone function at slot `1` is `1` at the image of a point none of whose translates by the
lattice lies in the cylinder of height `3` and radius `2` about the point `e^{2πi/3}`. -/
theorem coneVT_eq_one_of_forall (hd : IsSheetData wallT liftT conePT coneVT) (p : ℝ × ℂ)
    (hp : ∀ a b n : ℤ, 3 < |p.1 + 16 * a| ∨ 2 < ‖p.2 + (period a b n).2 - slotDir 1‖) :
    coneVT (toTorus p) = 1 := by
  refine hd.coneVT_eq_one _ fun p' h1 h2 he => ?_
  obtain ⟨a, b, n, rfl⟩ := toTorus_eq_toTorus_iff.1 he.symm
  rcases hp a b n with h | h
  · rw [Prod.fst_add, period_fst] at h1
    exact absurd h1 (not_le.2 h)
  · rw [Prod.snd_add] at h2
    exact absurd h2 (not_le.2 h)

/-- The cone functions are `1` on the strip of the leaf at slot `2`: at the images under its
chart of the points with `0 < |ζ| ≤ 17/5`. -/
theorem conePT_leafS (hd : IsSheetData wallT liftT conePT coneVT) (h : ℝ) {ζ : ℂ} (h0 : ζ ≠ 0)
    (hζ : ‖ζ‖ ≤ 17 / 5) : conePT (toTorus (leafS (h, ζ))) = 1 :=
  hd.conePT_eq_one_of_forall _ fun a b n =>
    Or.inr (two_lt_norm_leafS_add_period_sub h0 hζ a b n conj_slotDir_two_mul_one_re)

/-- The cone function `coneVT` is `1` on the strip of the leaf at slot `2`: at the images under its
chart of the points with `0 < |ζ| ≤ 17/5`. -/
theorem coneVT_leafS (hd : IsSheetData wallT liftT conePT coneVT) (h : ℝ) {ζ : ℂ} (h0 : ζ ≠ 0)
    (hζ : ‖ζ‖ ≤ 17 / 5) : coneVT (toTorus (leafS (h, ζ))) = 1 :=
  hd.coneVT_eq_one_of_forall _ fun a b n =>
    Or.inr (two_lt_norm_leafS_add_period_sub h0 hζ a b n conj_slotDir_two_mul_slotDir_one_re)

end IsSheetData

/-! ### The crossing function on parallels -/

namespace IsSheetData

variable {wallT liftT conePT coneVT : Manifold.FlatTorus 3 → Circle}

/-- The second sheet function is `-1` at the image of a point of height at most `4` in absolute
value at which the phase of the sheet and the cone function at slot `1` are `1`. -/
theorem sheetB_toTorus_eq_neg_one {p : ℝ × ℂ} (hp : |p.1| ≤ 4) (hl : liftT (toTorus p) = 1)
    (hv : coneVT (toTorus p) = 1) : sheetB liftT coneVT (toTorus p) = -1 := by
  rw [sheetB_toTorus, hl, hv, mul_one, Circle.coe_one, mul_one, wedgeCollapse_of_re_nonneg]
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rw [abs_le] at hp
  exact Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

/-- The second sheet function is `1` at the image of a point of height `h` at which the phase of
the sheet is that of the height `h` and the cone function at slot `1` is `1`. -/
theorem sheetB_toTorus_eq_one {p : ℝ × ℂ}
    (hl : liftT (toTorus p) = Circle.exp (2 * Real.pi * (8 - p.1) / 16))
    (hv : coneVT (toTorus p) = 1) : sheetB liftT coneVT (toTorus p) = 1 := by
  have he : 2 * Real.pi * p.1 / 16 + 2 * Real.pi * (8 - p.1) / 16 = Real.pi := by ring
  have hm : ((Circle.exp (2 * Real.pi * p.1 / 16) : ℂ)) *
      (Circle.exp (2 * Real.pi * (8 - p.1) / 16) : ℂ) = -1 := by
    rw [← Circle.coe_mul, ← Circle.exp_add, he, Circle.coe_exp, Complex.exp_pi_mul_I]
  rw [sheetB_toTorus, hl, hv, mul_one, hm, wedgeCollapse_of_im_eq_zero (by norm_num) (by norm_num),
    neg_neg]

end IsSheetData

section Crossing

variable {wallT liftT conePT coneVT : Manifold.FlatTorus 3 → Circle} {A B : C(LinkCompl, Circle)}
  {H : Type*} [Group H] {x y : H} {Ψ : ∀ p q : LinkCompl, Path p q → H}

/-- The crossing function is trivial on an arc of a curve along which the wall function is `-1`
and the phase of the sheet and the two cone functions are `1`, at heights at most `4` in absolute
value: both sheet functions are `-1` there. -/
theorem psi_arcPath_eq_one_of_forall (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl)) {p : ℝ → ℝ × ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ s ∈ Set.Icc a b, (c s : Manifold.FlatTorus 3) = toTorus (p s))
    (hp : ∀ s ∈ Set.Icc a b, |(p s).1| ≤ 4)
    (hw : ∀ s ∈ Set.Icc a b, wallT (toTorus (p s)) = -1)
    (hl : ∀ s ∈ Set.Icc a b, liftT (toTorus (p s)) = 1)
    (hcp : ∀ s ∈ Set.Icc a b, conePT (toTorus (p s)) = 1)
    (hcv : ∀ s ∈ Set.Icc a b, coneVT (toTorus (p s)) = 1) :
    Ψ _ _ (arcPath c a b) = 1 := by
  refine hΨ.arcPath_eq_one c hab (fun s hs => ?_) (fun s hs => ?_)
  · rw [hA, hc s hs, sheetA, hw s hs, hcp s hs, mul_one]
    exact circle_neg_one_ne_one
  · rw [hB, hc s hs, IsSheetData.sheetB_toTorus_eq_neg_one (hp s hs) (hl s hs) (hcv s hs)]
    exact circle_neg_one_ne_one

/-- The planar coordinate of a point of the parallel `w = 1` of the standard solid torus is at
distance `41/20` from the point `1`. -/
theorem norm_stdTube_one_snd_sub_one (s : ℝ) : ‖(stdTube (s, 1)).2 - 1‖ = 41 / 20 := by
  rw [stdTube_snd_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Complex.one_re, Real.norm_of_nonneg (by norm_num)]
  norm_num

/-- The height of a point of the parallel `w = 1` of the standard solid torus is at most `1/4`
in absolute value. -/
theorem abs_stdTube_one_fst_le (s : ℝ) : |(stdTube (s, 1)).1| ≤ 1 / 4 := by
  rw [(stdTube_coords s 1).1, Complex.one_im, abs_le]
  constructor <;> linarith [Real.sin_le_one (3 * s), Real.neg_one_le_sin (3 * s)]

/-- The planar coordinate of a point of the parallel `w = 1` of the standard solid torus has
modulus at most `61/20`. -/
theorem norm_stdTube_one_snd_le (s : ℝ) : ‖(stdTube (s, 1)).2‖ ≤ 61 / 20 := by
  have h := norm_le_norm_add_norm_sub' (stdTube (s, 1)).2 1
  rw [norm_stdTube_one_snd_sub_one, norm_one] at h
  linarith

/-- The planar coordinate of a point at distance at most `41/20` from the point `1`, rotated by a
unit complex number of real part `-1/2`, does not lie over the part `3/10 ≤ X ≤ 17/5` of the
strip of the leaf at slot `2`, modulo the lattice. -/
theorem sub_mul_re_add_notMem {u z : ℂ} (hu : ‖u‖ = 1) (hre : u.re = -1 / 2)
    (hz : ‖z - 1‖ ≤ 41 / 20) (b : ℤ) :
    26 / 5 - (u * z).re + 14 * Real.pi * Real.sqrt 3 * b ∉ Set.Icc (3 / 10 : ℝ) (17 / 5) := by
  have h1 : u * z = u + u * (z - 1) := by ring
  have h2 := Complex.abs_re_le_norm (u * (z - 1))
  rw [norm_mul, hu, one_mul, abs_le] at h2
  rw [h1, Complex.add_re, hre]
  rintro ⟨hlo, hhi⟩
  rcases period_re_mul_int_cases b with rfl | hb | hb
  · rw [Int.cast_zero, mul_zero] at hhi
    linarith
  · linarith
  · linarith

/-- **The parallel of the solid torus of the node at slot `0`**: both sheet functions are `-1`
along it, and the crossing function is trivial on it. -/
theorem psi_parallel_node_zero (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (stdTube (s, 1))) (a : ℝ) :
    Ψ _ _ (arcPath c a (a + 2 * Real.pi)) = 1 := by
  have hz : ∀ (s : ℝ) (b : ℤ), 26 / 5 - ((starRingEnd ℂ) (slotDir 2) * (stdTube (s, 1)).2).re +
      14 * Real.pi * Real.sqrt 3 * b ∉ Set.Icc (3 / 10 : ℝ) (17 / 5) := fun s b =>
    sub_mul_re_add_notMem (by rw [RCLike.norm_conj, norm_slotDir_eq_one])
      (by rw [Complex.conj_re, slotDir_two]) (norm_stdTube_one_snd_sub_one s).le b
  have hb : ∀ s : ℝ, |(stdTube (s, 1)).1| < 8 ∧ ‖(stdTube (s, 1)).2‖ < 40 := fun s =>
    ⟨(abs_stdTube_one_fst_le s).trans_lt (by norm_num),
      (norm_stdTube_one_snd_le s).trans_lt (by norm_num)⟩
  refine psi_arcPath_eq_one_of_forall hA hB hΨ c (p := fun s => stdTube (s, 1))
    (by linarith [Real.pi_pos]) (fun s _ => hc s)
    (fun s _ => (abs_stdTube_one_fst_le s).trans (by norm_num))
    (fun s _ => hd.wallT_eq_neg_one_of_re _ (hz s))
    (fun s _ => hd.liftT_eq_one_of_re _ (hz s)) (fun s _ => ?_) (fun s _ => ?_)
  · rw [hd.conePT_toTorus _ (hb s).1 (hb s).2]
    exact coneP_stdTube_of_re_pos s (by norm_num)
  · rw [hd.coneVT_toTorus _ (hb s).1 (hb s).2]
    exact coneV_stdTube s (by norm_num)

/-- **The parallel of the solid torus of the node at slot `1`**: both sheet functions are `-1`
along it, and the crossing function is trivial on it. -/
theorem psi_parallel_node_one (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot 1 (stdTube (s, 1)))) (a : ℝ) :
    Ψ _ _ (arcPath c a (a + 2 * Real.pi)) = 1 := by
  have hz : ∀ (s : ℝ) (b : ℤ),
      26 / 5 - ((starRingEnd ℂ) (slotDir 2) * (slotRot 1 (stdTube (s, 1))).2).re +
        14 * Real.pi * Real.sqrt 3 * b ∉ Set.Icc (3 / 10 : ℝ) (17 / 5) := fun s b => by
    have h := sub_mul_re_add_notMem (u := (starRingEnd ℂ) (slotDir 2) * slotDir 1)
      (by rw [norm_mul, RCLike.norm_conj, norm_slotDir_eq_one, norm_slotDir_eq_one, one_mul])
      conj_slotDir_two_mul_slotDir_one_re (norm_stdTube_one_snd_sub_one s).le b
    rwa [mul_assoc] at h
  have hb : ∀ s : ℝ, |(slotRot 1 (stdTube (s, 1))).1| < 8 ∧
      ‖(slotRot 1 (stdTube (s, 1))).2‖ < 40 := fun s => by
    refine ⟨(abs_stdTube_one_fst_le s).trans_lt (by norm_num), ?_⟩
    show ‖slotDir 1 * (stdTube (s, 1)).2‖ < 40
    rw [norm_mul, norm_slotDir_eq_one, one_mul]
    exact (norm_stdTube_one_snd_le s).trans_lt (by norm_num)
  refine psi_arcPath_eq_one_of_forall hA hB hΨ c (p := fun s => slotRot 1 (stdTube (s, 1)))
    (by linarith [Real.pi_pos]) (fun s _ => hc s)
    (fun s _ => (abs_stdTube_one_fst_le s).trans (by norm_num))
    (fun s _ => hd.wallT_eq_neg_one_of_re _ (hz s))
    (fun s _ => hd.liftT_eq_one_of_re _ (hz s)) (fun s _ => ?_) (fun s _ => ?_)
  · rw [hd.conePT_toTorus _ (hb s).1 (hb s).2]
    exact coneP_slotRot_one_stdTube s (by norm_num)
  · rw [hd.coneVT_toTorus _ (hb s).1 (hb s).2]
    exact coneV_slotRot_one_stdTube_of_re_pos s (by norm_num)

/-- The height of the sheet over a point of the parallel `w = 1` of the standard solid torus is
the height of the point. -/
theorem sheetHeight_stdTube_one (s : ℝ) :
    sheetHeight (stdTube (s, 1)).2 = (stdTube (s, 1)).1 := by
  have hn := norm_stdTube_one_snd_sub_one s
  rw [sheetHeight_of_abs_le (by rw [hn]; norm_num [abs_le]), hn,
    stdTube_snd_sub_one_pow_three_im, (stdTube_coords s 1).1, Complex.one_re, Complex.one_im]
  ring

/-- **The parallel of the solid torus around the leaf at slot `2`**: the first sheet function
avoids `1` along it and the second is constantly `1`, so the crossing function is trivial on
it. -/
theorem psi_parallel_leafS (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (leafS (stdTube (s, 1)))) (a : ℝ) :
    Ψ _ _ (arcPath c a (a + 2 * Real.pi)) = 1 := by
  have key : ∀ s, A (c s) ≠ 1 ∧ B (c s) = 1 := fun s => by
    have hn := norm_stdTube_one_snd_sub_one s
    have h0 : (stdTube (s, 1)).2 ≠ 0 := fun h => by
      rw [h, zero_sub, norm_neg, norm_one] at hn
      norm_num at hn
    have hle : ‖(stdTube (s, 1)).2‖ ≤ 17 / 5 := (norm_stdTube_one_snd_le s).trans (by norm_num)
    have h1 : (3 / 2 : ℝ) < ‖(stdTube (s, 1)).2 - 1‖ := by rw [hn]; norm_num
    have h2 : ‖(stdTube (s, 1)).2 - 1‖ < 5 / 2 := by rw [hn]; norm_num
    have hcp : conePT (toTorus (leafS (stdTube (s, 1)))) = 1 :=
      hd.conePT_leafS (stdTube (s, 1)).1 h0 hle
    have hcv : coneVT (toTorus (leafS (stdTube (s, 1)))) = 1 :=
      hd.coneVT_leafS (stdTube (s, 1)).1 h0 hle
    have hw : wallT (toTorus (leafS (stdTube (s, 1)))) = Circle.exp (Real.pi * (1 / 8)) := by
      have h := hd.wallT_leafS (stdTube (s, 1)).1 (stdTube (s, 1)).2 h1 h2
      rw [wallFn, hn] at h
      rw [h]
      norm_num
    have hl : liftT (toTorus (leafS (stdTube (s, 1)))) =
        Circle.exp (2 * Real.pi * (8 - (leafS (stdTube (s, 1))).1) / 16) := by
      have h := hd.liftT_leafS (stdTube (s, 1)).1 (stdTube (s, 1)).2 h1 h2
      rw [liftFn, sheetHeight_stdTube_one] at h
      exact h
    constructor
    · rw [hA, hc, sheetA, hw, hcp, mul_one, Ne, Circle.exp_eq_one]
      rintro ⟨n, hn'⟩
      have h16 : (1 : ℝ) = 16 * n := by
        have hpi := Real.pi_pos
        have : Real.pi * (1 - 16 * n) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hpi.ne'
        · linarith
      have h16' : (1 : ℤ) = 16 * n := by exact_mod_cast h16
      lia
    · rw [hB, hc, IsSheetData.sheetB_toTorus_eq_one hl hcv]
  exact hΨ.arcPath_right_const c (by linarith [Real.pi_pos]) (fun s _ => (key s).1)
    fun s _ => (key s).2.trans (key a).2.symm

/-- The planar coordinate of a point of the core of the standard solid torus has modulus at most
`3`. -/
theorem norm_stdTube_zero_snd_le (t : ℝ) : ‖(stdTube (t, 0)).2‖ ≤ 3 := by
  have h := norm_le_norm_add_norm_sub' (stdTube (t, 0)).2 1
  rw [stdTube_snd_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Complex.zero_re, Real.norm_of_nonneg (by norm_num), norm_one] at h
  linarith

/-- The rotation by `e^{-4πi/3}` of the point `82/5` has real part `-41/5`. -/
theorem conj_slotDir_two_mul_re : ((starRingEnd ℂ) (slotDir 2) * (82 / 5)).re = -41 / 5 := by
  rw [Complex.mul_re, Complex.conj_re, slotDir_two]
  norm_num

/-- The vertical line through the point `(-6, 82/5)` does not meet the link. -/
theorem toTorus_vertical_notMem (s : ℝ) : toTorus (-6 + 16 * s, 82 / 5) ∉ torusYCores := by
  intro hmem
  simp only [torusYCores, Set.mem_iUnion, Set.mem_range] at hmem
  obtain ⟨x, t, ht⟩ := hmem
  have hz3 := norm_stdTube_zero_snd_le t
  have h825 : ((82 / 5 : ℂ)).re = 82 / 5 := by norm_num
  have h265 : ((26 / 5 : ℂ)).re = 26 / 5 := by norm_num
  have hu0 : 0 ≤ (unroll (stdTube (t, 0)).2).re :=
    (div_nonneg (norm_nonneg _) zero_le_two).trans (half_norm_le_unroll_re _)
  have hu3 : (unroll (stdTube (t, 0)).2).re ≤ 3 := (unroll_re_le _).trans hz3
  rcases x with k | i | ⟨j, k⟩
  · change toTorus (torusYModel (Sum.inl k) (slotRot 0 (stdTube (t, 0)))) = _ at ht
    rw [slotRot_zero_apply] at ht
    obtain ⟨a, b, n, hp⟩ := toTorus_eq_toTorus_iff.1 ht
    have hp2 : (82 / 5 : ℂ) = (torusYModel (Sum.inl k) (stdTube (t, 0))).2 + (period a b n).2 :=
      congrArg Prod.snd hp
    fin_cases k
    · have hre := congrArg Complex.re hp2
      change (82 / 5 : ℂ).re = (26 / 5 - unroll (stdTube (t, 0)).2 + (period a b n).2).re at hre
      rw [Complex.add_re, Complex.sub_re, period_snd_re, h825, h265] at hre
      rcases period_re_mul_int_cases n with rfl | hn | hn
      · rw [Int.cast_zero, mul_zero] at hre
        linarith
      · linarith
      · linarith
    · have hre := congrArg Complex.re hp2
      change (82 / 5 : ℂ).re =
        (slotDir 1 * (26 / 5 - (stdTube (t, 0)).2) + (period a b n).2).re at hre
      have h1 := Complex.abs_re_le_norm (slotDir 1 * (26 / 5 - (stdTube (t, 0)).2))
      have h2 : ‖(26 / 5 : ℂ) - (stdTube (t, 0)).2‖ ≤ 26 / 5 + 3 :=
        (norm_sub_le _ _).trans (add_le_add (by norm_num) hz3)
      rw [norm_mul, norm_slotDir_eq_one, one_mul, abs_le] at h1
      rw [Complex.add_re, period_snd_re, h825] at hre
      rcases period_re_mul_int_cases n with rfl | hn | hn
      · rw [Int.cast_zero, mul_zero] at hre
        linarith
      · linarith
      · linarith
    · have hp2' : (82 / 5 : ℂ) =
          slotDir 2 * (26 / 5 - unroll (stdTube (t, 0)).2) + (period a b n).2 := hp2
      have hrot : (starRingEnd ℂ) (slotDir 2) * (82 / 5) =
          26 / 5 - unroll (stdTube (t, 0)).2 + (starRingEnd ℂ) (slotDir 2) * (period a b n).2 := by
        rw [hp2']
        linear_combination
          (26 / 5 - unroll (stdTube (t, 0)).2) * conj_slotDir_mul_self_eq_one 2
      have hre := congrArg Complex.re hrot
      rw [conj_slotDir_two_mul_re, Complex.add_re, Complex.sub_re,
        conj_slotDir_two_mul_period_snd_re, h265] at hre
      rcases period_re_mul_int_cases b with rfl | hb | hb
      · rw [Int.cast_zero, mul_zero] at hre
        linarith
      · linarith
      · linarith
  · exact i.elim0
  · change toTorus (slotRot k (stdTube (t, 0))) = _ at ht
    obtain ⟨a, b, n, hp⟩ := toTorus_eq_toTorus_iff.1 ht
    have hp2 : (82 / 5 : ℂ) = slotDir k * (stdTube (t, 0)).2 + (period a b n).2 :=
      congrArg Prod.snd hp
    have hre := congrArg Complex.re hp2
    have h1 := Complex.abs_re_le_norm (slotDir k * (stdTube (t, 0)).2)
    rw [norm_mul, norm_slotDir_eq_one, one_mul, abs_le] at h1
    rw [Complex.add_re, period_snd_re, h825] at hre
    rcases period_re_mul_int_cases n with rfl | hn | hn
    · rw [Int.cast_zero, mul_zero] at hre
      linarith
    · linarith
    · linarith

/-- **The vertical loop** through the point `(-6, 82/5)` crosses the second sheet once and does
not meet the first: the crossing function takes the value `y⁻¹` on it. -/
theorem psi_vertical (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (-6 + 16 * s, 82 / 5)) :
    Ψ _ _ (arcPath c 0 1) = y⁻¹ := by
  have h825 : ((82 / 5 : ℂ)).re = 82 / 5 := by norm_num
  have hzv : ∀ b : ℤ, 26 / 5 - ((starRingEnd ℂ) (slotDir 2) * (82 / 5)).re +
      14 * Real.pi * Real.sqrt 3 * b ∉ Set.Icc (3 / 10 : ℝ) (17 / 5) := fun b => by
    rw [conj_slotDir_two_mul_re]
    rintro ⟨hlo, hhi⟩
    rcases period_re_mul_int_cases b with rfl | hb | hb
    · rw [Int.cast_zero, mul_zero] at hhi
      linarith
    · linarith
    · linarith
  have hw : ∀ h : ℝ, wallT (toTorus (h, 82 / 5)) = -1 := fun h =>
    hd.wallT_eq_neg_one_of_re h hzv
  have hl : ∀ h : ℝ, liftT (toTorus (h, 82 / 5)) = 1 := fun h => hd.liftT_eq_one_of_re h hzv
  have hcp : ∀ h : ℝ, conePT (toTorus (h, 82 / 5)) = 1 := fun h =>
    hd.conePT_eq_one_of_forall _ fun a b n => Or.inr (by
      have h1 := Complex.abs_re_le_norm ((82 / 5 : ℂ) + (period a b n).2 - 1)
      rw [Complex.sub_re, Complex.add_re, period_snd_re, h825, Complex.one_re] at h1
      refine lt_of_lt_of_le ?_ h1
      rw [lt_abs]
      rcases period_re_mul_int_cases n with rfl | hn | hn
      · left
        rw [Int.cast_zero, mul_zero]
        norm_num
      · left
        linarith
      · right
        linarith)
  have hcv : ∀ h : ℝ, coneVT (toTorus (h, 82 / 5)) = 1 := fun h =>
    hd.coneVT_eq_one_of_forall _ fun a b n => Or.inr (by
      have h1 := Complex.abs_re_le_norm ((82 / 5 : ℂ) + (period a b n).2 - slotDir 1)
      have h2 : (slotDir 1).re = -1 / 2 := by rw [slotDir_one]
      rw [Complex.sub_re, Complex.add_re, period_snd_re, h825, h2] at h1
      refine lt_of_lt_of_le ?_ h1
      rw [lt_abs]
      rcases period_re_mul_int_cases n with rfl | hn | hn
      · left
        rw [Int.cast_zero, mul_zero]
        norm_num
      · left
        linarith
      · right
        linarith)
  have hAs : ∀ s, A (c s) ≠ 1 := fun s => by
    rw [hA, hc, sheetA, hw, hcp, mul_one]
    exact circle_neg_one_ne_one
  set u : ℝ → ℂ := fun s =>
    Complex.exp (((2 * Real.pi * s - 3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I) with hu_def
  have hu : Continuous u := by
    rw [hu_def]
    fun_prop
  have hBs : ∀ s, B (c s) = -wedgeCollapse (u s) := fun s => by
    have he : 2 * Real.pi * (-6 + 16 * s) / 16 = 2 * Real.pi * s - 3 * Real.pi / 4 := by ring
    rw [hB, hc, IsSheetData.sheetB_toTorus, hl, hcv, mul_one, Circle.coe_one, mul_one, he,
      Circle.coe_exp]
  have him : ∀ s : ℝ, (u s).im = Real.sin (2 * Real.pi * s - 3 * Real.pi / 4) := fun s =>
    Complex.exp_ofReal_mul_I_im _
  have hre : ∀ s : ℝ, (u s).re = Real.cos (2 * Real.pi * s - 3 * Real.pi / 4) := fun s =>
    Complex.exp_ofReal_mul_I_re _
  have hpi := Real.pi_pos
  have hneg : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 4), (u s).im < 0 := fun s hs => by
    rw [him]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [hs.1, hs.2]) (by nlinarith [hs.1, hs.2])
  have e1 : Ψ _ _ (arcPath c 0 (1 / 4)) = 1 := by
    rw [hΨ.arcPath_right_wedge c (by norm_num) hu.continuousOn
      (fun s hs => Or.inr (hneg s hs).ne) (fun s _ => hAs s) (fun s _ => hBs s),
      if_neg (not_le.2 (hneg _ ⟨by norm_num, le_rfl⟩)),
      if_neg (not_le.2 (hneg _ ⟨le_rfl, by norm_num⟩)), sub_self, zpow_zero]
  have e2 : Ψ _ _ (arcPath c (1 / 4) (1 / 2)) = 1 :=
    psi_arcPath_eq_one_of_forall hA hB hΨ c (p := fun s => (-6 + 16 * s, 82 / 5))
      (by norm_num) (fun s _ => hc s)
      (fun s hs => abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) (fun s _ => hw _)
      (fun s _ => hl _) (fun s _ => hcp _) (fun s _ => hcv _)
  have e3 : Ψ _ _ (arcPath c (1 / 2) 1) = y⁻¹ := by
    have h1 : (u 1).im < 0 := by
      rw [him]
      have h := Real.sin_neg_of_neg_of_neg_pi_lt
        (x := 2 * Real.pi * 1 - 3 * Real.pi / 4 - 2 * Real.pi) (by linarith) (by linarith)
      rwa [Real.sin_sub_two_pi] at h
    have h2 : 0 ≤ (u (1 / 2)).im := by
      rw [him]
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
    rw [hΨ.arcPath_right_wedge c (by norm_num) hu.continuousOn (fun s hs => ?_)
      (fun s _ => hAs s) (fun s _ => hBs s), if_neg (not_le.2 h1), if_pos h2, zero_sub,
      zpow_neg_one]
    rcases lt_or_ge (2 * Real.pi * s - 3 * Real.pi / 4) Real.pi with hlt | hge
    · right
      rw [him]
      exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hs.1, hs.2]) hlt).ne'
    · left
      rw [hre]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by nlinarith [hs.1, hs.2])
  rw [hΨ.arcPath_mul c 0 (1 / 4) 1, hΨ.arcPath_mul c (1 / 4) (1 / 2) 1, e1, e2, e3, one_mul,
    one_mul]

end Crossing

end Clasper.TorusY
