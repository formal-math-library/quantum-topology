/-
Two circle-valued functions on the complement of the link of the Y-clasper of the 3-torus which
are never both equal to `1`.
-/
import Canon.Lemmas.Clasper.CoreWinding
import Canon.Lemmas.Clasper.ExtendOneLocal
import Canon.Lemmas.Clasper.TorusY.Footprint

/-!
# The two sheets in the complement of the link of the Y-clasper of the torus

The framed link of the Y-clasper of the flat 3-torus (`Clasper.TorusY.torusYChart`) has six
components: three at the node, forming Borromean rings, and one around each leaf.  This file
builds two functions `sheetA`, `sheetB` from the torus to the circle, continuous off the link,
which do not take the value `1` at the same point of the complement of the link.  Their level
sets at `1` are two "sheets" which cross along the component around the leaf at slot `2`:

* `sheetA` is `1` on a vertical torus, the *wall* over the planar circle under that component,
  and on a cone over the component of the node at slot `0`;
* `sheetB` is `1` on a horizontal torus, the *sheet*, which runs at height `8` except near the
  wall, where it dips to the height of the component, and on a cone under the component of the
  node at slot `1`.

The functions on the torus are obtained from functions on the model space, in the coordinates of
the leaf at slot `2` for the wall and the sheet and in those of the node for the two cones, by
extension by `1` (`Clasper.exists_extend_one`, `Clasper.exists_extend_one_of_locally_injOn`).
The crossing function of the two sheets (`FundamentalGroup.IsSheetCocycle`) gives homomorphisms of
the fundamental group of the link complement.

## Main definitions and results

* `Clasper.TorusY.torusYCores`: the union of the six components of the link.
* `Clasper.TorusY.coneP`, `coneV`, `wallFn`, `sheetHeight`, `liftFn`: the functions on the model
  space.
* `Clasper.TorusY.IsSheetData`: the four functions on the torus extend them;
  `Clasper.TorusY.exists_isSheetData`: they exist.
* `Clasper.TorusY.sheetA`, `Clasper.TorusY.sheetB`: the two functions;
  `Clasper.TorusY.IsSheetData.sheetA_ne_one_or`: they are not both `1` off the link.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper.TorusY

/-- The union of the cores of the six solid tori of the Y-clasper of the torus: the components
of its framed link. -/
def torusYCores : Set (Manifold.FlatTorus 3) :=
  ⋃ x : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3, Set.range fun t : ℝ =>
    torusYChart (endConstituent x) (slotRot (endSlot x) (stdTube (t, 0)))

/-! ### The functions on the model space -/

/-- The winding function of the cone over the core of the standard solid torus: the collapse of
the level sheared upwards, `u + i (v + u)` for the level `u + i v`.  It is `-1` on the cone
`h = (2 - |ζ - 1|) - Im ((ζ - 1)³) / 32` over the disc `|ζ - 1| < 2`. -/
def coneP (p : ℝ × ℂ) : Circle :=
  wedgeCollapse ⟨(coreLevel p).re, (coreLevel p).im + (coreLevel p).re⟩

/-- The winding function of the cone under the core of the solid torus at slot `1`: the collapse
of the level of the point rotated back to slot `0`, sheared downwards. -/
def coneV (p : ℝ × ℂ) : Circle :=
  wedgeCollapse ⟨(coreLevel (p.1, (starRingEnd ℂ) (slotDir 1) * p.2)).re,
    (coreLevel (p.1, (starRingEnd ℂ) (slotDir 1) * p.2)).im -
      (coreLevel (p.1, (starRingEnd ℂ) (slotDir 1) * p.2)).re⟩

/-- The wall function in the planar coordinate of a leaf: `exp (iπ s)`, where `s` is
`(5/2) (|ζ - 1| - 2)` cut off to `[-1, 1]`.  It is `1` on the circle `|ζ - 1| = 2` and `-1` at
distance at least `2/5` from it. -/
def wallFn (ζ : ℂ) : Circle :=
  Circle.exp (Real.pi * max (-1) (min 1 (5 / 2 * (‖ζ - 1‖ - 2))))

/-- The height of the sheet in the planar coordinate of a leaf: the height
`-Im ((ζ - 1)³) / (4 |ζ - 1|³)` of the core of the standard solid torus within distance `1/5` of
the circle `|ζ - 1| = 2`, the height `8` at distance at least `2/5`, and an interpolation in
between. -/
def sheetHeight (ζ : ℂ) : ℝ :=
  -((ζ - 1) ^ 3).im / (4 * ‖ζ - 1‖ ^ 3) +
    (8 + ((ζ - 1) ^ 3).im / (4 * ‖ζ - 1‖ ^ 3)) * max 0 (min 1 (5 * |‖ζ - 1‖ - 2| - 1))

/-- The phase `exp (2πi (8 - σ) / 16)` of the height `σ` of the sheet. -/
def liftFn (ζ : ℂ) : Circle := Circle.exp (2 * Real.pi * (8 - sheetHeight ζ) / 16)

/-! ### The functions on the torus -/

/-- The functions `wallT`, `liftT`, `conePT`, `coneVT` on the torus extend the wall function and
the phase of the sheet, read in the chart of the leaf at slot `2` near the circle `|ζ - 1| = 2`,
and the two cone functions, read in the chart of the node, by the constants `-1`, `1`, `1`, `1`.
The first two are continuous, the cone functions are continuous off the cores of the solid tori
of the node at the slots `0` and `1`. -/
structure IsSheetData (wallT liftT conePT coneVT : Manifold.FlatTorus 3 → Circle) : Prop where
  continuous_wallT : Continuous wallT
  continuous_liftT : Continuous liftT
  wallT_leafS : ∀ (h : ℝ) (ζ : ℂ), 3 / 2 < ‖ζ - 1‖ → ‖ζ - 1‖ < 5 / 2 →
    wallT (toTorus (leafS (h, ζ))) = wallFn ζ
  wallT_eq_neg_one : ∀ q, (∀ (h : ℝ) (ζ : ℂ), 8 / 5 ≤ ‖ζ - 1‖ → ‖ζ - 1‖ ≤ 12 / 5 →
    toTorus (leafS (h, ζ)) ≠ q) → wallT q = -1
  liftT_leafS : ∀ (h : ℝ) (ζ : ℂ), 3 / 2 < ‖ζ - 1‖ → ‖ζ - 1‖ < 5 / 2 →
    liftT (toTorus (leafS (h, ζ))) = liftFn ζ
  liftT_eq_one : ∀ q, (∀ (h : ℝ) (ζ : ℂ), 8 / 5 ≤ ‖ζ - 1‖ → ‖ζ - 1‖ ≤ 12 / 5 →
    toTorus (leafS (h, ζ)) ≠ q) → liftT q = 1
  continuousOn_conePT :
    ContinuousOn conePT (toTorus '' Set.range fun t : ℝ => stdTube (t, 0))ᶜ
  conePT_toTorus : ∀ p : ℝ × ℂ, |p.1| < 8 → ‖p.2‖ < 40 → conePT (toTorus p) = coneP p
  conePT_eq_one : ∀ q, (∀ p : ℝ × ℂ, |p.1| ≤ 3 → ‖p.2 - 1‖ ≤ 2 → toTorus p ≠ q) → conePT q = 1
  continuousOn_coneVT :
    ContinuousOn coneVT (toTorus '' Set.range fun t : ℝ => slotRot 1 (stdTube (t, 0)))ᶜ
  coneVT_toTorus : ∀ p : ℝ × ℂ, |p.1| < 8 → ‖p.2‖ < 40 → coneVT (toTorus p) = coneV p
  coneVT_eq_one : ∀ q, (∀ p : ℝ × ℂ, |p.1| ≤ 3 → ‖p.2 - slotDir 1‖ ≤ 2 → toTorus p ≠ q) →
    coneVT q = 1

/-- The function `sheetA`: the wall function times the cone function at slot `0`. -/
def sheetA (wallT conePT : Manifold.FlatTorus 3 → Circle) (q : Manifold.FlatTorus 3) : Circle :=
  wallT q * conePT q

/-- The function `sheetB`: minus the collapse of the phase of the height above the sheet, times
the cone function at slot `1`.  The phase of a point of height `h` over a point where the sheet
has height `σ` is `exp (2πi (h - σ + 8) / 16)`; the first coordinate of a point of the torus is
its height divided by `16`. -/
def sheetB (liftT coneVT : Manifold.FlatTorus 3 → Circle) (q : Manifold.FlatTorus 3) : Circle :=
  -wedgeCollapse (((q 0).toCircle : ℂ) * (liftT q : ℂ)) * coneVT q

/-! ### The collapse and the cones -/
/-- A point `exp (2πi s)` of the circle with `0 ≤ s ≤ 1` is `-1` only for `s = 1/2`. -/
theorem eq_half_of_circleExp_eq_neg_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : Circle.exp (2 * Real.pi * s) = -1) : s = 1 / 2 := by
  have hc : Real.cos (2 * Real.pi * s) = -1 := by
    have h2 := congrArg (fun c : Circle => (c : ℂ).re) h
    simp only [Circle.coe_exp, Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re] at h2
    rwa [Complex.exp_ofReal_mul_I_re] at h2
  have hc' : Real.cos (2 * Real.pi * s - Real.pi) = 1 := by
    rw [Real.cos_sub_pi, hc, neg_neg]
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc'
  have hpi := Real.pi_pos
  have hs2 : s = n + 1 / 2 := by
    have h3 : 2 * Real.pi * s = 2 * Real.pi * (n + 1 / 2) := by linarith
    exact mul_left_cancel₀ (by positivity) h3
  have hn0 : n = 0 := by
    have h1 : (-1 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [hs2, hn0]
  simp

/-- The collapse takes the value `-1` only on the negative real axis. -/
theorem wedgeCollapse_eq_neg_one_iff {u : ℂ} : wedgeCollapse u = -1 ↔ u.re < 0 ∧ u.im = 0 := by
  constructor
  · intro h
    rcases lt_or_ge u.re 0 with hre | hre
    · refine ⟨hre, ?_⟩
      have hm : 0 < min 1 (-u.re) / 8 := by
        have : 0 < min 1 (-u.re) := lt_min one_pos (by linarith)
        positivity
      rw [wedgeCollapse, if_pos hre] at h
      have h3 := eq_half_of_circleExp_eq_neg_one (le_max_left _ _)
        (max_le zero_le_one (min_le_left _ _)) h
      have h4 : min 1 ((u.im / (min 1 (-u.re) / 8) + 1) / 2) = 1 / 2 := by
        rcases max_choice 0 (min 1 ((u.im / (min 1 (-u.re) / 8) + 1) / 2)) with h5 | h5
        · rw [h5] at h3
          norm_num at h3
        · rwa [h5] at h3
      have h6 : (u.im / (min 1 (-u.re) / 8) + 1) / 2 = 1 / 2 := by
        rcases min_choice 1 ((u.im / (min 1 (-u.re) / 8) + 1) / 2) with h5 | h5
        · rw [h5] at h4
          norm_num at h4
        · rwa [h5] at h4
      have hq : u.im / (min 1 (-u.re) / 8) = 0 := by linarith
      rcases div_eq_zero_iff.1 hq with h7 | h7
      · exact h7
      · exact absurd h7 hm.ne'
    · rw [wedgeCollapse_of_re_nonneg hre] at h
      exfalso
      have h2 := congrArg (fun c : Circle => (c : ℂ).re) h
      simp at h2
      norm_num at h2
  · rintro ⟨hre, him⟩
    exact wedgeCollapse_of_im_eq_zero hre him

/-- The norm of `conj (slotDir k) * z - 1` is the distance from `z` to the direction of the
slot. -/
theorem norm_conj_slotDir_mul_sub_one (k : Fin 3) (z : ℂ) :
    ‖(starRingEnd ℂ) (slotDir k) * z - 1‖ = ‖z - slotDir k‖ := by
  have e : (starRingEnd ℂ) (slotDir k) * z - 1 = (starRingEnd ℂ) (slotDir k) * (z - slotDir k) := by
    rw [mul_sub, conj_slotDir_mul_self_eq_one]
  rw [e, norm_mul, RCLike.norm_conj, norm_slotDir_eq_one, one_mul]

/-- The cone function at slot `0` is `1` outside a wedge around the cone. -/
theorem coneP_ne_one {p : ℝ × ℂ} (h : coneP p ≠ 1) :
    ‖p.2 - 1‖ < 2 ∧ |p.1 + ((p.2 - 1) ^ 3).im / 32 - (2 - ‖p.2 - 1‖)| < 1 / 8 := by
  by_contra hcon
  apply h
  refine wedgeCollapse_eq_one ?_
  rintro ⟨hre, him⟩
  apply hcon
  have hre' : ‖p.2 - 1‖ - 2 < 0 := hre
  have him' : 8 * |p.1 + ((p.2 - 1) ^ 3).im / 32 + (‖p.2 - 1‖ - 2)| <
      min 1 (-(‖p.2 - 1‖ - 2)) := him
  refine ⟨by linarith, ?_⟩
  have h1 := min_le_left 1 (-(‖p.2 - 1‖ - 2))
  have e : p.1 + ((p.2 - 1) ^ 3).im / 32 - (2 - ‖p.2 - 1‖) =
      p.1 + ((p.2 - 1) ^ 3).im / 32 + (‖p.2 - 1‖ - 2) := by ring
  rw [e]
  linarith

/-- The cone function at slot `1` is `1` outside a wedge around the cone. -/
theorem coneV_ne_one {p : ℝ × ℂ} (h : coneV p ≠ 1) :
    ‖p.2 - slotDir 1‖ < 2 ∧
      |p.1 + (((starRingEnd ℂ) (slotDir 1) * p.2 - 1) ^ 3).im / 32 + (2 - ‖p.2 - slotDir 1‖)|
        < 1 / 8 := by
  by_contra hcon
  apply h
  refine wedgeCollapse_eq_one ?_
  rintro ⟨hre, him⟩
  apply hcon
  have hn := norm_conj_slotDir_mul_sub_one 1 p.2
  have hre' : ‖(starRingEnd ℂ) (slotDir 1) * p.2 - 1‖ - 2 < 0 := hre
  have him' : 8 * |p.1 + (((starRingEnd ℂ) (slotDir 1) * p.2 - 1) ^ 3).im / 32 -
      (‖(starRingEnd ℂ) (slotDir 1) * p.2 - 1‖ - 2)| <
      min 1 (-(‖(starRingEnd ℂ) (slotDir 1) * p.2 - 1‖ - 2)) := him
  rw [hn] at hre' him'
  refine ⟨by linarith, ?_⟩
  have h1 := min_le_left 1 (-(‖p.2 - slotDir 1‖ - 2))
  have e : p.1 + (((starRingEnd ℂ) (slotDir 1) * p.2 - 1) ^ 3).im / 32 +
      (2 - ‖p.2 - slotDir 1‖) =
      p.1 + (((starRingEnd ℂ) (slotDir 1) * p.2 - 1) ^ 3).im / 32 -
        (‖p.2 - slotDir 1‖ - 2) := by ring
  rw [e]
  linarith

/-- A complex number depends continuously on its real and imaginary parts. -/
theorem continuous_complexMk {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => (⟨f x, g x⟩ : ℂ) := by
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

/-- The cone function at slot `0` is continuous off the core of the standard solid torus. -/
theorem continuousOn_coneP : ContinuousOn coneP {p : ℝ × ℂ | ∀ t : ℝ, p ≠ stdTube (t, 0)} := by
  have hre : Continuous fun p : ℝ × ℂ => (coreLevel p).re :=
    Complex.continuous_re.comp continuous_coreLevel
  have him : Continuous fun p : ℝ × ℂ => (coreLevel p).im :=
    Complex.continuous_im.comp continuous_coreLevel
  refine continuousOn_wedgeCollapse.comp (continuous_complexMk hre (him.add hre)).continuousOn ?_
  intro p hp h0
  have h1 : (coreLevel p).re = 0 := congrArg Complex.re h0
  have h2 : (coreLevel p).im + (coreLevel p).re = 0 := congrArg Complex.im h0
  obtain ⟨t, ht⟩ := exists_eq_stdTube_of_coreLevel_eq_zero
    (Complex.ext h1 (by rw [h1, add_zero] at h2; exact h2))
  exact hp t ht

/-- A point rotated to the slot `k` and rotated back. -/
theorem conj_slotDir_mul_slotRot (k : Fin 3) (p : ℝ × ℂ) :
    ((slotRot k p).1, (starRingEnd ℂ) (slotDir k) * (slotRot k p).2) = p := by
  refine Prod.ext rfl ?_
  show (starRingEnd ℂ) (slotDir k) * (slotDir k * p.2) = p.2
  rw [← mul_assoc, conj_slotDir_mul_self_eq_one, one_mul]

/-- The cone function at slot `1` is continuous off the core of the solid torus at slot `1`. -/
theorem continuousOn_coneV :
    ContinuousOn coneV {p : ℝ × ℂ | ∀ t : ℝ, p ≠ slotRot 1 (stdTube (t, 0))} := by
  have hL : Continuous fun p : ℝ × ℂ => coreLevel (p.1, (starRingEnd ℂ) (slotDir 1) * p.2) :=
    continuous_coreLevel.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  have hre : Continuous fun p : ℝ × ℂ =>
      (coreLevel (p.1, (starRingEnd ℂ) (slotDir 1) * p.2)).re := Complex.continuous_re.comp hL
  have him : Continuous fun p : ℝ × ℂ =>
      (coreLevel (p.1, (starRingEnd ℂ) (slotDir 1) * p.2)).im := Complex.continuous_im.comp hL
  refine continuousOn_wedgeCollapse.comp (continuous_complexMk hre (him.sub hre)).continuousOn ?_
  intro p hp h0
  have h1 : (coreLevel (p.1, (starRingEnd ℂ) (slotDir 1) * p.2)).re = 0 := congrArg Complex.re h0
  have h2 : (coreLevel (p.1, (starRingEnd ℂ) (slotDir 1) * p.2)).im -
      (coreLevel (p.1, (starRingEnd ℂ) (slotDir 1) * p.2)).re = 0 := congrArg Complex.im h0
  obtain ⟨t, ht⟩ := exists_eq_stdTube_of_coreLevel_eq_zero
    (Complex.ext h1 (by rw [h1, sub_zero] at h2; exact h2))
  refine hp t ?_
  rw [← ht]
  refine Prod.ext rfl ?_
  show p.2 = slotDir 1 * ((starRingEnd ℂ) (slotDir 1) * p.2)
  rw [← mul_assoc, mul_comm (slotDir 1), conj_slotDir_mul_self_eq_one, one_mul]

/-- The imaginary part of the cube of a complex number. -/
theorem im_pow_three (w : ℂ) : (w ^ 3).im = 3 * w.re ^ 2 * w.im - w.im ^ 3 := by
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_im, Complex.mul_re]
  ring

/-- The inequality behind `cone_gap`, for the two distances `r₀`, `r₁` and the constant
`c = 3√3 / 32`: the function decreases in each distance on `[0, 21/10]`. -/
theorem cone_gap_aux {r0 r1 c : ℝ} (h0 : 0 ≤ r0) (h0' : r0 ≤ 21 / 10) (h1 : 0 ≤ r1)
    (h1' : r1 ≤ 21 / 10) (hc : 55 / 341 ≤ c) (hc' : c ≤ 1 / 6) :
    7 / 20 ≤ 4 - r0 - r1 - c * (1 + (r0 ^ 2 - r1 ^ 2) ^ 2 / 6 - (r0 ^ 2 + r1 ^ 2) / 2) := by
  have hc0 : 0 ≤ c := by linarith
  have hr0sq : 0 ≤ r0 ^ 2 := sq_nonneg r0
  have hr1sq : 0 ≤ r1 ^ 2 := sq_nonneg r1
  have hr1sq' : r1 ^ 2 ≤ (21 / 10) ^ 2 := pow_le_pow_left₀ h1 h1' 2
  -- from `(r0, r1)` to `(21/10, r1)`
  have hA : 4 - r0 - r1 - c * (1 + (r0 ^ 2 - r1 ^ 2) ^ 2 / 6 - (r0 ^ 2 + r1 ^ 2) / 2) -
      (4 - 21 / 10 - r1 -
        c * (1 + ((21 / 10) ^ 2 - r1 ^ 2) ^ 2 / 6 - ((21 / 10) ^ 2 + r1 ^ 2) / 2)) =
      (21 / 10 - r0) * (1 - c * (21 / 10 + r0) *
        (1 / 2 - (r0 ^ 2 + (21 / 10) ^ 2 - 2 * r1 ^ 2) / 6)) := by
    ring
  have hvA : 1 / 2 - (r0 ^ 2 + (21 / 10) ^ 2 - 2 * r1 ^ 2) / 6 ≤ 247 / 200 := by linarith
  have hcu0 : 0 ≤ c * (21 / 10 + r0) := mul_nonneg hc0 (by linarith)
  have hcu : c * (21 / 10 + r0) ≤ 7 / 10 := by nlinarith
  have hpA : c * (21 / 10 + r0) * (1 / 2 - (r0 ^ 2 + (21 / 10) ^ 2 - 2 * r1 ^ 2) / 6) ≤ 1 :=
    calc c * (21 / 10 + r0) * (1 / 2 - (r0 ^ 2 + (21 / 10) ^ 2 - 2 * r1 ^ 2) / 6)
        ≤ c * (21 / 10 + r0) * (247 / 200) := mul_le_mul_of_nonneg_left hvA hcu0
      _ ≤ 7 / 10 * (247 / 200) := mul_le_mul_of_nonneg_right hcu (by norm_num)
      _ ≤ 1 := by norm_num
  have hA' : 0 ≤ (21 / 10 - r0) * (1 - c * (21 / 10 + r0) *
      (1 / 2 - (r0 ^ 2 + (21 / 10) ^ 2 - 2 * r1 ^ 2) / 6)) :=
    mul_nonneg (by linarith) (by linarith)
  -- from `(21/10, r1)` to `(21/10, 21/10)`
  have hB : 4 - 21 / 10 - r1 -
      c * (1 + ((21 / 10) ^ 2 - r1 ^ 2) ^ 2 / 6 - ((21 / 10) ^ 2 + r1 ^ 2) / 2) -
      (4 - 21 / 10 - 21 / 10 - c * (1 - (21 / 10) ^ 2)) =
      (21 / 10 - r1) * (1 - c * (21 / 10 + r1) * (1 / 2 + ((21 / 10) ^ 2 - r1 ^ 2) / 6)) := by
    ring
  have hvB : 1 / 2 + ((21 / 10) ^ 2 - r1 ^ 2) / 6 ≤ 247 / 200 := by linarith
  have hcv0 : 0 ≤ c * (21 / 10 + r1) := mul_nonneg hc0 (by linarith)
  have hcv : c * (21 / 10 + r1) ≤ 7 / 10 := by nlinarith
  have hpB : c * (21 / 10 + r1) * (1 / 2 + ((21 / 10) ^ 2 - r1 ^ 2) / 6) ≤ 1 :=
    calc c * (21 / 10 + r1) * (1 / 2 + ((21 / 10) ^ 2 - r1 ^ 2) / 6)
        ≤ c * (21 / 10 + r1) * (247 / 200) := mul_le_mul_of_nonneg_left hvB hcv0
      _ ≤ 7 / 10 * (247 / 200) := mul_le_mul_of_nonneg_right hcv (by norm_num)
      _ ≤ 1 := by norm_num
  have hB' : 0 ≤ (21 / 10 - r1) *
      (1 - c * (21 / 10 + r1) * (1 / 2 + ((21 / 10) ^ 2 - r1 ^ 2) / 6)) :=
    mul_nonneg (by linarith) (by linarith)
  -- the value at `(21/10, 21/10)`
  have hC : 4 - 21 / 10 - 21 / 10 - c * (1 - (21 / 10) ^ 2) = -1 / 5 + c * (341 / 100) := by ring
  linarith

/-- **The two cones are apart**: over the points at distance at most `21/10` from both centres,
the cone over the circle at slot `0` runs higher than the cone under the circle at slot `1`, by
at least `7/20`. -/
theorem cone_gap {z : ℂ} (h0 : ‖z - 1‖ ≤ 21 / 10) (h1 : ‖z - slotDir 1‖ ≤ 21 / 10) :
    7 / 20 ≤ (2 - ‖z - 1‖) - ((z - 1) ^ 3).im / 32 +
      ((2 - ‖z - slotDir 1‖) + (((starRingEnd ℂ) (slotDir 1) * z - 1) ^ 3).im / 32) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hω : slotDir 1 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by simpa using slotDir_eq_cases 1
  have ha : ‖z - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have hb : ‖z - slotDir 1‖ ^ 2 = (z.re + 1 / 2) ^ 2 + (z.im - Real.sqrt 3 / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hω]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  have hI0 : ((z - 1) ^ 3).im = 3 * (z.re - 1) ^ 2 * z.im - z.im ^ 3 := by
    rw [im_pow_three]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
  have hI1 : (((starRingEnd ℂ) (slotDir 1) * z - 1) ^ 3).im =
      3 * (-z.re / 2 + Real.sqrt 3 / 2 * z.im - 1) ^ 2 * (-z.im / 2 - Real.sqrt 3 / 2 * z.re) -
        (-z.im / 2 - Real.sqrt 3 / 2 * z.re) ^ 3 := by
    rw [im_pow_three, hω]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hid : ((z - 1) ^ 3).im - (((starRingEnd ℂ) (slotDir 1) * z - 1) ^ 3).im =
      3 * Real.sqrt 3 * (1 + (‖z - 1‖ ^ 2 - ‖z - slotDir 1‖ ^ 2) ^ 2 / 6 -
        (‖z - 1‖ ^ 2 + ‖z - slotDir 1‖ ^ 2) / 2) := by
    rw [hI0, hI1, ha, hb]
    linear_combination (15 / 32 * Real.sqrt 3 - 1 / 32 * Real.sqrt 3 ^ 3 - 3 / 2 * z.im +
      1 / 4 * z.im * Real.sqrt 3 ^ 2 - 1 / 2 * z.im ^ 2 * Real.sqrt 3 + 3 / 8 * z.im ^ 3 -
      3 / 4 * z.re * Real.sqrt 3 + 3 / 2 * z.re * z.im +
      3 / 8 * z.re * z.im ^ 2 * Real.sqrt 3 - 9 / 8 * z.re ^ 2 * z.im -
      1 / 8 * z.re ^ 3 * Real.sqrt 3) * hs
  have hlo : 1760 / 1023 ≤ Real.sqrt 3 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hhi : Real.sqrt 3 ≤ 16 / 9 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hF := cone_gap_aux (norm_nonneg (z - 1)) h0 (norm_nonneg (z - slotDir 1)) h1
    (c := 3 * Real.sqrt 3 / 32) (by linarith) (by linarith)
  have e : (2 - ‖z - 1‖) - ((z - 1) ^ 3).im / 32 +
      ((2 - ‖z - slotDir 1‖) + (((starRingEnd ℂ) (slotDir 1) * z - 1) ^ 3).im / 32) =
      4 - ‖z - 1‖ - ‖z - slotDir 1‖ -
        (((z - 1) ^ 3).im - (((starRingEnd ℂ) (slotDir 1) * z - 1) ^ 3).im) / 32 := by ring
  rw [e, hid]
  linarith

/-- The two cone functions are not different from `1` at the same point. -/
theorem coneV_eq_one_of_coneP_ne_one {p : ℝ × ℂ} (h : coneP p ≠ 1) : coneV p = 1 := by
  by_contra hV
  obtain ⟨h0, hP⟩ := coneP_ne_one h
  obtain ⟨h1, hVv⟩ := coneV_ne_one hV
  have hg := cone_gap (z := p.2) (by linarith) (by linarith)
  rw [abs_lt] at hP hVv
  linarith [hP.1, hP.2, hVv.1, hVv.2]

/-- The imaginary part of the cube of the horizontal coordinate of a point of the standard
solid torus, measured from the point `1`. -/
theorem stdTube_snd_sub_one_pow_three_im (t : ℝ) (w : ℂ) :
    (((stdTube (t, w)).2 - 1) ^ 3).im = (2 + w.re / 20) ^ 3 * Real.sin (3 * t) := by
  have e : ((stdTube (t, w)).2 - 1) ^ 3 =
      (((2 + w.re / 20) ^ 3 : ℝ) : ℂ) * Complex.exp (((3 * t : ℝ) : ℂ) * Complex.I) := by
    rw [stdTube_snd_sub_one, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [e, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- The imaginary part of the level of a point of the standard solid torus is small. -/
theorem abs_coreLevel_stdTube_im_lt (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    |(stdTube (t, w)).1 + (((stdTube (t, w)).2 - 1) ^ 3).im / 32| < 7 / 100 := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hsin := abs_le.1 (Real.abs_sin_le_one (3 * t))
  rw [stdTube_snd_sub_one_pow_three_im, (stdTube_coords t w).1]
  have e : -(Real.sin (3 * t) / 4) - w.im / 20 + (2 + w.re / 20) ^ 3 * Real.sin (3 * t) / 32 =
      -(w.im / 20) + ((2 + w.re / 20) ^ 3 - 8) / 32 * Real.sin (3 * t) := by ring
  have hd1 : (2 + w.re / 20) ^ 3 - 8 ≤ 62 / 100 := by
    have h3 := pow_le_pow_left₀ (by linarith [hre.1] : (0 : ℝ) ≤ 2 + w.re / 20)
      (by linarith [hre.2] : 2 + w.re / 20 ≤ 41 / 20) 3
    norm_num at h3 ⊢
    linarith
  have hd2 : -(62 / 100) ≤ (2 + w.re / 20) ^ 3 - 8 := by
    have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 39 / 20)
      (by linarith [hre.1] : (39 / 20 : ℝ) ≤ 2 + w.re / 20) 3
    norm_num at h3 ⊢
    linarith
  have hprod : |((2 + w.re / 20) ^ 3 - 8) / 32 * Real.sin (3 * t)| ≤ 62 / 3200 := by
    rw [abs_mul]
    calc |((2 + w.re / 20) ^ 3 - 8) / 32| * |Real.sin (3 * t)|
        ≤ 62 / 3200 * 1 := mul_le_mul (by rw [abs_le]; constructor <;> linarith)
          (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
      _ = 62 / 3200 := by ring
  rw [e, abs_lt]
  have hp := abs_le.1 hprod
  constructor <;> linarith [hp.1, hp.2, him.1, him.2]

/-- The cone function at slot `1` is `1` on the solid torus at slot `0`. -/
theorem coneV_stdTube (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) : coneV (stdTube (t, w)) = 1 := by
  by_contra hV
  obtain ⟨h1, hVv⟩ := coneV_ne_one hV
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have hρ : ‖(stdTube (t, w)).2 - 1‖ - 2 = w.re / 20 :=
    coreLevel_stdTube_re t (by linarith [hre.1])
  have hv := abs_lt.1 (abs_coreLevel_stdTube_im_lt t hw)
  have hg := cone_gap (z := (stdTube (t, w)).2) (by linarith [hre.2]) (by linarith)
  rw [abs_lt] at hVv
  linarith [hre.1, hre.2, hv.1, hv.2, hVv.1, hVv.2]

/-- The cone function at slot `0` is `1` on the solid torus at slot `1`. -/
theorem coneP_slotRot_one_stdTube (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    coneP (slotRot 1 (stdTube (t, w))) = 1 := by
  by_contra hP
  obtain ⟨h0, hPv⟩ := coneP_ne_one hP
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have hρ : ‖(stdTube (t, w)).2 - 1‖ - 2 = w.re / 20 :=
    coreLevel_stdTube_re t (by linarith [hre.1])
  have hv := abs_lt.1 (abs_coreLevel_stdTube_im_lt t hw)
  have h2 : (slotRot 1 (stdTube (t, w))).2 = slotDir 1 * (stdTube (t, w)).2 := rfl
  have h1 : (slotRot 1 (stdTube (t, w))).1 = (stdTube (t, w)).1 := rfl
  have hn : ‖(slotRot 1 (stdTube (t, w))).2 - slotDir 1‖ = ‖(stdTube (t, w)).2 - 1‖ := by
    rw [h2, show slotDir 1 * (stdTube (t, w)).2 - slotDir 1 =
      slotDir 1 * ((stdTube (t, w)).2 - 1) by ring, norm_mul, norm_slotDir_eq_one, one_mul]
  have hc : (starRingEnd ℂ) (slotDir 1) * (slotRot 1 (stdTube (t, w))).2 = (stdTube (t, w)).2 := by
    rw [h2, ← mul_assoc, conj_slotDir_mul_self_eq_one, one_mul]
  have hg := cone_gap (z := (slotRot 1 (stdTube (t, w))).2) (by linarith)
    (by rw [hn]; linarith [hre.2])
  rw [hn, hc] at hg
  rw [abs_lt, h1] at hPv
  linarith [hre.1, hre.2, hv.1, hv.2, hPv.1, hPv.2]

/-- The cone function at slot `0` is `1` on the outer half of the solid torus at slot `0`. -/
theorem coneP_stdTube_of_re_pos (t : ℝ) {w : ℂ} (hw : 0 < w.re) : coneP (stdTube (t, w)) = 1 := by
  refine wedgeCollapse_of_re_nonneg ?_
  show 0 ≤ (coreLevel (stdTube (t, w))).re
  rw [coreLevel_stdTube_re t (by linarith)]
  positivity

/-- The cone function at slot `1` is `1` on the outer half of the solid torus at slot `1`. -/
theorem coneV_slotRot_one_stdTube_of_re_pos (t : ℝ) {w : ℂ} (hw : 0 < w.re) :
    coneV (slotRot 1 (stdTube (t, w))) = 1 := by
  refine wedgeCollapse_of_re_nonneg ?_
  show 0 ≤ (coreLevel ((slotRot 1 (stdTube (t, w))).1,
    (starRingEnd ℂ) (slotDir 1) * (slotRot 1 (stdTube (t, w))).2)).re
  rw [conj_slotDir_mul_slotRot, coreLevel_stdTube_re t (by linarith)]
  positivity

/-! ### Existence and values -/

/-- The covering of the torus is injective on the box `|h| < 8`, `|ζ| < 40` of the model space. -/
theorem injOn_toTorus_box : Set.InjOn toTorus {p : ℝ × ℂ | |p.1| < 8 ∧ ‖p.2‖ < 40} := by
  intro p hp p' hp' h
  refine eq_of_toTorus_eq h ?_ ?_
  · have := abs_sub p'.1 p.1
    linarith [hp.1, hp'.1]
  · have := norm_sub_le p'.2 p.2
    linarith [hp.2, hp'.2, Real.pi_gt_three]

/-- **Extension of a cone function to the torus.**  A circle-valued function on the model space
which is `1` outside the box `|h| ≤ 3`, `|ζ - c| ≤ 2` around a point `c` of the unit circle and
continuous off a set `Z` is carried by the covering to a function on the torus. -/
theorem exists_extend_cone {c : ℂ} (hc : ‖c‖ = 1) {Z : Set (ℝ × ℂ)} {f : ℝ × ℂ → Circle}
    (hf : ContinuousOn f Zᶜ) (hf1 : ∀ p : ℝ × ℂ, f p ≠ 1 → |p.1| ≤ 3 ∧ ‖p.2 - c‖ ≤ 2) :
    ∃ Φ : Manifold.FlatTorus 3 → Circle, ContinuousOn Φ (toTorus '' Z)ᶜ ∧
      (∀ p : ℝ × ℂ, |p.1| < 8 → ‖p.2‖ < 40 → Φ (toTorus p) = f p) ∧
      ∀ q, (∀ p : ℝ × ℂ, |p.1| ≤ 3 → ‖p.2 - c‖ ≤ 2 → toTorus p ≠ q) → Φ q = 1 := by
  have hD : IsOpen {p : ℝ × ℂ | |p.1| < 8 ∧ ‖p.2‖ < 40} :=
    (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by fun_prop) continuous_const)
  have hC : IsCompact {p : ℝ × ℂ | |p.1| ≤ 3 ∧ ‖p.2 - c‖ ≤ 2} := by
    have h : {p : ℝ × ℂ | |p.1| ≤ 3 ∧ ‖p.2 - c‖ ≤ 2} =
        Set.Icc (-3) 3 ×ˢ Metric.closedBall c 2 := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, Metric.mem_closedBall,
        dist_eq_norm, abs_le]
    rw [h]
    exact isCompact_Icc.prod (isCompact_closedBall c 2)
  have hCD : {p : ℝ × ℂ | |p.1| ≤ 3 ∧ ‖p.2 - c‖ ≤ 2} ⊆ {p : ℝ × ℂ | |p.1| < 8 ∧ ‖p.2‖ < 40} := by
    intro p hp
    refine ⟨lt_of_le_of_lt hp.1 (by norm_num), ?_⟩
    have := norm_sub_norm_le p.2 c
    linarith [hp.2]
  obtain ⟨Φ, hΦc, hΦ, hΦ1⟩ := Clasper.exists_extend_one (M := Manifold.FlatTorus 3) (Z := Z) hD hC
    hCD continuous_toTorus.continuousOn injOn_toTorus_box
    (hf.mono fun p hp => hp.2) fun p hp => by
      by_contra h
      exact hp (hf1 p h)
  refine ⟨Φ, hΦc.mono (Set.compl_subset_compl.2 (Set.image_mono Set.inter_subset_right)),
    fun p h1 h2 => hΦ p ⟨h1, h2⟩, fun q hq => hΦ1 q ?_⟩
  rintro ⟨p, hp, rfl⟩
  exact hq p hp.1 hp.2 rfl

/-- The leaf map at slot `2` is injective modulo the lattice against the punctured disc of radius
`7/2`: if the image of a point `p'` over the punctured closed disc of radius `7` differs by a
lattice vector from the image of a point `p` over the punctured disc of radius `7/2`, the two
points have the same planar component, and their heights differ by a multiple of `16`. -/
theorem eq_of_leafS_eq_add_period_of_le {p p' : ℝ × ℂ} (hp0 : p.2 ≠ 0) (hp : ‖p.2‖ < 7 / 2)
    (hp0' : p'.2 ≠ 0) (hp' : ‖p'.2‖ ≤ 7) {a b n : ℤ}
    (h : leafS p' = leafS p + period a b n) : p'.2 = p.2 ∧ p'.1 = p.1 + 16 * a := by
  have h1 : p'.1 = p.1 + 16 * a := by
    have := congrArg Prod.fst h
    simpa [leafS, period_fst] using this
  have h2 : slotDir 2 * (26 / 5 - unroll p'.2) =
      slotDir 2 * (26 / 5 - unroll p.2) + (period a b n).2 := congrArg Prod.snd h
  have hs := conj_slotDir_mul_self_eq_one 2
  have hu : unroll p'.2 = unroll p.2 - (starRingEnd ℂ) (slotDir 2) * (period a b n).2 := by
    have h3 := congrArg (fun z => (starRingEnd ℂ) (slotDir 2) * z) h2
    simp only [mul_add, ← mul_assoc, hs, one_mul] at h3
    linear_combination -h3
  have hre := conj_slotDir_mul_period_snd_re 2 a b n
  have hval : (![(n : ℝ), (b : ℝ) - n, -(b : ℝ)] : Fin 3 → ℝ) 2 = -(b : ℝ) := rfl
  rw [hval] at hre
  have hX := unroll_re_le p.2
  have hX' := unroll_re_le p'.2
  have hY := half_norm_le_unroll_re p.2
  have hY' := half_norm_le_unroll_re p'.2
  have hn0 := norm_pos_iff.2 hp0
  have hn0' := norm_pos_iff.2 hp0'
  have hre' : (unroll p'.2).re = (unroll p.2).re + 14 * Real.pi * Real.sqrt 3 * b := by
    rw [hu, Complex.sub_re, hre]
    ring
  have hb : b = 0 := by
    refine eq_zero_of_abs_mul_lt (c := 14 * Real.pi * Real.sqrt 3) ?_
    have hlt := lt_period_re
    rw [abs_lt]
    constructor <;> linarith
  subst hb
  refine ⟨eq_of_unroll_eq_add_of_re hp0 (by linarith) (m := -n) ?_ ?_
    (hu.trans (sub_eq_add_neg _ _)), h1⟩
  · rw [Complex.neg_re, hre]
    simp
  · have e : (starRingEnd ℂ) (slotDir 2) * (period a 0 n).2 =
        ((n * (28 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      have e1 : (period a 0 n).2 = slotDir 2 * (((n * (28 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
        simp only [period]
        push_cast
        ring
      rw [e1, ← mul_assoc, hs, one_mul]
    rw [Complex.neg_im, e]
    simp

/-- The covering composed with the leaf map at slot `2` is continuous off the axis. -/
theorem continuousAt_toTorus_leafS {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    ContinuousAt (fun q => toTorus (leafS q)) p := by
  by_cases hs : p.2 ∈ Complex.slitPlane
  · exact continuous_toTorus.continuousAt.comp (contDiffAt_leafS hs).continuousAt
  · have hre : p.2.re < 0 := by
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      refine lt_of_le_of_ne hs.1 fun h0 => hp (Complex.ext h0 hs.2)
    have hev : (fun q => toTorus (leafSLeft q)) =ᶠ[nhds p] fun q => toTorus (leafS q) := by
      have hopen : IsOpen {q : ℝ × ℂ | q.2.re < 0} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds hre] with q hq
      rw [leafS_eq_leafSLeft hq]
      split_ifs
      · have e : ((0 : ℝ), slotDir 2 * (((28 * Real.pi : ℝ) : ℂ) * Complex.I)) = period 0 0 1 := by
          simp [period]
        rw [e, toTorus_add_period]
      · rw [show ((0 : ℝ), (0 : ℂ)) = 0 from rfl, add_zero]
    exact (continuous_toTorus.continuousAt.comp (contDiffAt_leafSLeft hre).continuousAt).congr hev

/-- **Extension of a function of the planar coordinate of the leaf at slot `2` to the torus.**
A circle-valued function of `ζ` which is continuous off the point `1` and equal to `1` outside
the closed collar `8/5 ≤ |ζ - 1| ≤ 12/5` is carried by the leaf map and the covering to a
continuous function on the torus. -/
theorem exists_extend_leafS {g : ℂ → Circle} (hg : ContinuousOn g {ζ : ℂ | ζ ≠ 1})
    (hg1 : ∀ ζ : ℂ, g ζ ≠ 1 → 8 / 5 ≤ ‖ζ - 1‖ ∧ ‖ζ - 1‖ ≤ 12 / 5) :
    ∃ Φ : Manifold.FlatTorus 3 → Circle, Continuous Φ ∧
      (∀ (h : ℝ) (ζ : ℂ), 3 / 2 < ‖ζ - 1‖ → ‖ζ - 1‖ < 5 / 2 →
        Φ (toTorus (leafS (h, ζ))) = g ζ) ∧
      ∀ q, (∀ (h : ℝ) (ζ : ℂ), 8 / 5 ≤ ‖ζ - 1‖ → ‖ζ - 1‖ ≤ 12 / 5 →
        toTorus (leafS (h, ζ)) ≠ q) → Φ q = 1 := by
  -- the open collar and its bounds
  have hD : IsOpen {p : ℝ × ℂ | 3 / 2 < ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ < 5 / 2} :=
    (isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt (by fun_prop) continuous_const)
  have hne : ∀ p ∈ {p : ℝ × ℂ | 3 / 2 < ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ < 5 / 2}, p.2 ≠ 0 := by
    intro p hp h0
    have h1 := hp.1
    rw [h0, zero_sub, norm_neg, norm_one] at h1
    norm_num at h1
  have hlt : ∀ p ∈ {p : ℝ × ℂ | 3 / 2 < ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ < 5 / 2}, ‖p.2‖ < 7 / 2 := by
    intro p hp
    have h1 := norm_sub_norm_le p.2 1
    rw [norm_one] at h1
    linarith [hp.2]
  have hK : IsCompact {p : ℝ × ℂ | p.1 ∈ Set.Icc (0 : ℝ) 16 ∧ 8 / 5 ≤ ‖p.2 - 1‖ ∧
      ‖p.2 - 1‖ ≤ 12 / 5} := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 16)).prod
      (isCompact_closedBall (1 : ℂ) (12 / 5))).of_isClosed_subset ?_ ?_
    · exact (isClosed_Icc.preimage continuous_fst).and
        ((isClosed_le continuous_const (by fun_prop)).and
          (isClosed_le (by fun_prop) continuous_const))
    · intro p hp
      exact ⟨hp.1, by simpa [dist_eq_norm] using hp.2.2⟩
  have hKD : {p : ℝ × ℂ | p.1 ∈ Set.Icc (0 : ℝ) 16 ∧ 8 / 5 ≤ ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ ≤ 12 / 5} ⊆
      {p : ℝ × ℂ | 3 / 2 < ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ < 5 / 2} := by
    intro p hp
    exact ⟨lt_of_lt_of_le (by norm_num) hp.2.1, lt_of_le_of_lt hp.2.2 (by norm_num)⟩
  -- congruent points of the collar have the same planar component
  have hcong : ∀ p ∈ {p : ℝ × ℂ | 3 / 2 < ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ < 5 / 2},
      ∀ p' ∈ {p : ℝ × ℂ | 3 / 2 < ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ < 5 / 2},
      toTorus (leafS p) = toTorus (leafS p') → ∃ a : ℤ, p'.2 = p.2 ∧ p'.1 = p.1 + 16 * a := by
    intro p hp p' hp' h
    obtain ⟨a, b, n, hab⟩ := toTorus_eq_toTorus_iff.1 h
    exact ⟨a, eq_of_leafS_eq_add_period_of_le (hne p hp) (hlt p hp) (hne p' hp')
      ((hlt p' hp').le.trans (by norm_num)) hab⟩
  -- local injectivity
  have hloc : ∀ p ∈ {p : ℝ × ℂ | 3 / 2 < ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ < 5 / 2},
      ∃ U ∈ nhds p, Set.InjOn (fun q => toTorus (leafS q)) U := by
    intro p hp
    refine ⟨{q : ℝ × ℂ | |q.1 - p.1| < 1} ∩ {p : ℝ × ℂ | 3 / 2 < ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ < 5 / 2},
      Filter.inter_mem ?_ (hD.mem_nhds hp), ?_⟩
    · have hopen : IsOpen {q : ℝ × ℂ | |q.1 - p.1| < 1} :=
        isOpen_lt (by fun_prop) continuous_const
      exact hopen.mem_nhds (by simp)
    · intro q hq q' hq' h
      obtain ⟨a, h2, h1⟩ := hcong q hq.2 q' hq'.2 h
      have ha : a = 0 := by
        refine eq_zero_of_abs_mul_lt (c := 16) ?_
        have e : (16 : ℝ) * a = q'.1 - q.1 := by linarith
        have hq1 := abs_lt.1 (show |q.1 - p.1| < 1 from hq.1)
        have hq1' := abs_lt.1 (show |q'.1 - p.1| < 1 from hq'.1)
        rw [e, abs_lt]
        constructor <;> linarith
      rw [ha, Int.cast_zero, mul_zero, add_zero] at h1
      exact (Prod.ext h1 h2).symm
  -- continuity of the function
  have hf : ContinuousOn (fun p : ℝ × ℂ => g p.2)
      ({p : ℝ × ℂ | 3 / 2 < ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ < 5 / 2} \ ∅) := by
    rw [Set.sdiff_empty]
    refine hg.comp continuous_snd.continuousOn fun p hp h1 => ?_
    have h2 := hp.1
    rw [h1, sub_self, norm_zero] at h2
    norm_num at h2
  -- the function is `1` off the image of the compact collar
  have hf1 : ∀ p ∈ {p : ℝ × ℂ | 3 / 2 < ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ < 5 / 2},
      toTorus (leafS p) ∉ (fun q => toTorus (leafS q)) '' {p : ℝ × ℂ | p.1 ∈ Set.Icc (0 : ℝ) 16 ∧
        8 / 5 ≤ ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ ≤ 12 / 5} → g p.2 = 1 := by
    intro p hp hpK
    by_contra h
    obtain ⟨h1, h2⟩ := hg1 p.2 h
    refine hpK ⟨(p.1 - 16 * ⌊p.1 / 16⌋, p.2), ⟨⟨?_, ?_⟩, h1, h2⟩, ?_⟩
    · have := Int.floor_le (p.1 / 16)
      show 0 ≤ p.1 - 16 * ⌊p.1 / 16⌋
      linarith
    · have := Int.lt_floor_add_one (p.1 / 16)
      show p.1 - 16 * ⌊p.1 / 16⌋ ≤ 16
      linarith
    · have e : leafS (p.1 - 16 * ⌊p.1 / 16⌋, p.2) = leafS p + period (-⌊p.1 / 16⌋) 0 0 := by
        refine Prod.ext ?_ ?_
        · simp [leafS, period_fst]
          ring
        · simp [leafS, period]
      show toTorus (leafS (p.1 - 16 * ⌊p.1 / 16⌋, p.2)) = toTorus (leafS p)
      rw [e, toTorus_add_period]
  obtain ⟨Φ, hΦc, hΦ, hΦ1⟩ := Clasper.exists_extend_one_of_locally_injOn
    (M := Manifold.FlatTorus 3) (Z := ∅) (χ := fun q => toTorus (leafS q))
    (f := fun p => g p.2) hD hK hKD
    (fun p hp => (continuousAt_toTorus_leafS (hne p hp)).continuousWithinAt) hloc hf
    (fun p hp p' hp' h => by
      obtain ⟨a, h2, -⟩ := hcong p hp p' hp' h
      rw [h2]) hf1
  refine ⟨Φ, ?_, fun h ζ h1 h2 => hΦ (h, ζ) ⟨h1, h2⟩, fun q hq => hΦ1 q ?_⟩
  · rw [← continuousOn_univ]
    simpa using hΦc
  · rintro ⟨p, hp, rfl⟩
    exact hq p.1 p.2 hp.2.1 hp.2.2 rfl

/-- The wall function is continuous. -/
theorem continuous_wallFn : Continuous wallFn := by
  unfold wallFn
  fun_prop

/-- The wall function is `-1` at distance at least `2/5` from the circle `|ζ - 1| = 2`. -/
theorem wallFn_eq_neg_one {ζ : ℂ} (h : ¬ (8 / 5 ≤ ‖ζ - 1‖ ∧ ‖ζ - 1‖ ≤ 12 / 5)) :
    wallFn ζ = -1 := by
  have hpi : Circle.exp Real.pi = -1 := by
    apply Circle.ext
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    rfl
  rw [not_and_or, not_le, not_le] at h
  rcases h with h | h
  · have h1 : max (-1) (min 1 (5 / 2 * (‖ζ - 1‖ - 2))) = -1 := by
      rw [max_eq_left]
      exact (min_le_right _ _).trans (by linarith)
    rw [wallFn, h1, mul_neg, mul_one, Circle.exp_neg, hpi]
    simp
  · have h1 : max (-1) (min 1 (5 / 2 * (‖ζ - 1‖ - 2))) = 1 := by
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    rw [wallFn, h1, mul_one, hpi]

/-- The phase of the sheet is continuous off the point `1`. -/
theorem continuousOn_liftFn : ContinuousOn liftFn {ζ : ℂ | ζ ≠ 1} := by
  have hd : ∀ ζ ∈ {ζ : ℂ | ζ ≠ 1}, 4 * ‖ζ - 1‖ ^ 3 ≠ 0 := fun ζ hζ =>
    mul_ne_zero (by norm_num) (pow_ne_zero 3 (norm_ne_zero_iff.2 (sub_ne_zero.2 hζ)))
  have h1 : ContinuousOn (fun ζ : ℂ => ((ζ - 1) ^ 3).im / (4 * ‖ζ - 1‖ ^ 3)) {ζ : ℂ | ζ ≠ 1} :=
    ContinuousOn.div (by fun_prop) (by fun_prop) hd
  have h2 : ContinuousOn sheetHeight {ζ : ℂ | ζ ≠ 1} := by
    have e : sheetHeight = fun ζ : ℂ => -(((ζ - 1) ^ 3).im / (4 * ‖ζ - 1‖ ^ 3)) +
        (8 + ((ζ - 1) ^ 3).im / (4 * ‖ζ - 1‖ ^ 3)) * max 0 (min 1 (5 * |‖ζ - 1‖ - 2| - 1)) := by
      funext ζ
      rw [sheetHeight, neg_div]
    rw [e]
    exact h1.neg.add ((continuousOn_const.add h1).mul (by fun_prop))
  unfold liftFn
  exact Circle.exp.continuous.comp_continuousOn
    (((continuousOn_const.mul (continuousOn_const.sub h2)).div_const _))

/-- The phase of the sheet is `1` at distance at least `2/5` from the circle `|ζ - 1| = 2`. -/
theorem liftFn_eq_one {ζ : ℂ} (h : ¬ (8 / 5 ≤ ‖ζ - 1‖ ∧ ‖ζ - 1‖ ≤ 12 / 5)) : liftFn ζ = 1 := by
  have h1 : max 0 (min 1 (5 * |‖ζ - 1‖ - 2| - 1)) = 1 := by
    have h2 : 2 / 5 ≤ |‖ζ - 1‖ - 2| := by
      rw [not_and_or, not_le, not_le] at h
      rcases h with h | h
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  have h8 : sheetHeight ζ = 8 := by
    rw [sheetHeight, h1]
    ring
  rw [liftFn, h8, sub_self, mul_zero, zero_div, Circle.exp_zero]

/-- The four functions on the torus exist. -/
theorem exists_isSheetData :
    ∃ wallT liftT conePT coneVT : Manifold.FlatTorus 3 → Circle,
      IsSheetData wallT liftT conePT coneVT := by
  -- the wall: minus the extension of minus the wall function
  obtain ⟨W, hWc, hW, hW1⟩ := exists_extend_leafS (g := fun ζ => -wallFn ζ)
    continuous_wallFn.neg.continuousOn fun ζ hζ => by
      by_contra h
      exact hζ (by rw [wallFn_eq_neg_one h, neg_neg])
  -- the phase of the sheet
  obtain ⟨L, hLc, hL, hL1⟩ := exists_extend_leafS continuousOn_liftFn fun ζ hζ => by
    by_contra h
    exact hζ (liftFn_eq_one h)
  -- the cone at slot `0`
  obtain ⟨P, hPc, hP, hP1⟩ := exists_extend_cone (c := 1) norm_one
    (Z := Set.range fun t : ℝ => stdTube (t, 0)) (f := coneP)
    (continuousOn_coneP.mono fun p hp t ht => hp ⟨t, ht.symm⟩) fun p hp => by
      obtain ⟨h1, h2⟩ := coneP_ne_one hp
      have h3 : |((p.2 - 1) ^ 3).im| ≤ 8 := by
        refine (Complex.abs_im_le_norm _).trans ?_
        rw [norm_pow]
        calc ‖p.2 - 1‖ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h1.le 3
          _ = 8 := by norm_num
      have h4 := norm_nonneg (p.2 - 1)
      rw [abs_lt] at h2
      rw [abs_le] at h3 ⊢
      refine ⟨⟨?_, ?_⟩, h1.le⟩ <;> linarith
  -- the cone at slot `1`
  obtain ⟨V, hVc, hV, hV1⟩ := exists_extend_cone (c := slotDir 1) (norm_slotDir_eq_one 1)
    (Z := Set.range fun t : ℝ => slotRot 1 (stdTube (t, 0))) (f := coneV)
    (continuousOn_coneV.mono fun p hp t ht => hp ⟨t, ht.symm⟩) fun p hp => by
      obtain ⟨h1, h2⟩ := coneV_ne_one hp
      have e : (starRingEnd ℂ) (slotDir 1) * p.2 - 1 =
          (starRingEnd ℂ) (slotDir 1) * (p.2 - slotDir 1) := by
        rw [mul_sub, conj_slotDir_mul_self_eq_one]
      have hn : ‖(starRingEnd ℂ) (slotDir 1) * p.2 - 1‖ = ‖p.2 - slotDir 1‖ := by
        rw [e, norm_mul, RCLike.norm_conj, norm_slotDir_eq_one, one_mul]
      have h3 : |(((starRingEnd ℂ) (slotDir 1) * p.2 - 1) ^ 3).im| ≤ 8 := by
        refine (Complex.abs_im_le_norm _).trans ?_
        rw [norm_pow, hn]
        calc ‖p.2 - slotDir 1‖ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h1.le 3
          _ = 8 := by norm_num
      have h4 := norm_nonneg (p.2 - slotDir 1)
      rw [abs_lt] at h2
      rw [abs_le] at h3 ⊢
      refine ⟨⟨?_, ?_⟩, h1.le⟩ <;> linarith
  refine ⟨fun q => -W q, L, P, V, ?_⟩
  exact
    { continuous_wallT := hWc.neg
      continuous_liftT := hLc
      wallT_leafS := fun h ζ h1 h2 => by rw [hW h ζ h1 h2, neg_neg]
      wallT_eq_neg_one := fun q hq => by rw [hW1 q hq]
      liftT_leafS := hL
      liftT_eq_one := hL1
      continuousOn_conePT := hPc
      conePT_toTorus := hP
      conePT_eq_one := hP1
      continuousOn_coneVT := hVc
      coneVT_toTorus := hV
      coneVT_eq_one := hV1 }

/-- Over the punctured closed disc of radius `7`, a point of the leaf at slot `2` whose planar
coordinate is not in the closed collar `8/5 ≤ |ζ - 1| ≤ 12/5` is not congruent modulo the
lattice to a point over the closed collar. -/
theorem toTorus_leafS_ne_of_not_collar {h : ℝ} {ζ : ℂ} (hζ : ζ ≠ 0) (hn : ‖ζ‖ ≤ 7)
    (hc : ¬ (8 / 5 ≤ ‖ζ - 1‖ ∧ ‖ζ - 1‖ ≤ 12 / 5)) (h' : ℝ) (ζ' : ℂ) (h1 : 8 / 5 ≤ ‖ζ' - 1‖)
    (h2 : ‖ζ' - 1‖ ≤ 12 / 5) : toTorus (leafS (h', ζ')) ≠ toTorus (leafS (h, ζ)) := by
  intro he
  obtain ⟨a, b, n, hab⟩ := toTorus_eq_toTorus_iff.1 he
  have hζ' : ζ' ≠ 0 := by
    rintro rfl
    rw [zero_sub, norm_neg, norm_one] at h1
    norm_num at h1
  have hlt : ‖ζ'‖ < 7 / 2 := by
    have h3 := norm_sub_norm_le ζ' 1
    rw [norm_one] at h3
    linarith
  have e : ζ = ζ' :=
    (eq_of_leafS_eq_add_period_of_le (p := (h', ζ')) (p' := (h, ζ)) hζ' hlt hζ hn hab).1
  exact hc (e ▸ ⟨h1, h2⟩)

/-- In the frame of the leaf at slot `2`, the point `r + 14 i θ` of the strip, with `|θ| ≤ π` and
`cos θ ≤ 1/2`, is the image of `r e^{iθ}` under the leaf map, modulo the lattice: the two edges
`θ = π` and `θ = -π` of the strip differ by a lattice vector. -/
theorem toTorus_strip_eq_toTorus_leafS (h : ℝ) {r θ : ℝ} (hr : 0 < r) (hθ : |θ| ≤ Real.pi)
    (hc : Real.cos θ ≤ 1 / 2) :
    toTorus (h, slotDir 2 * (26 / 5 - ((r : ℂ) + 14 * θ * Complex.I))) =
      toTorus (leafS (h, r * Complex.exp (θ * Complex.I))) := by
  have hnorm : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have hre : ((r : ℂ) * Complex.exp (θ * Complex.I)).re = r * Real.cos θ := by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hfree : ((r : ℂ) * Complex.exp (θ * Complex.I)).re ≤
      ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ / 2 := by
    rw [hre, hnorm]
    nlinarith
  have hu := unroll_of_free hfree
  rw [hnorm] at hu
  rcases (abs_le.1 hθ).1.lt_or_eq with hlt | heq
  · -- the argument is `θ`
    have harg : ((r : ℂ) * Complex.exp (θ * Complex.I)).arg = θ := by
      rw [Complex.exp_mul_I]
      exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hlt, (abs_le.1 hθ).2⟩
    rw [harg] at hu
    rw [leafS, hu]
    push_cast
    rfl
  · -- the edge `θ = -π`: the argument is `π`
    subst heq
    have hexp : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    have harg : ((r : ℂ) * Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I)).arg = Real.pi := by
      rw [hexp, mul_neg_one, ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (by linarith)]
    rw [harg] at hu
    have e : ((h, slotDir 2 * (26 / 5 - ((r : ℂ) + 14 * ((-Real.pi : ℝ) : ℂ) * Complex.I))) :
        ℝ × ℂ) = leafS (h, (r : ℂ) * Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I)) +
          period 0 0 1 := by
      rw [leafS, hu]
      refine Prod.ext ?_ ?_
      · simp [period_fst]
      · simp only [period, Prod.snd_add]
        push_cast
        ring
    rw [e, toTorus_add_period]

/-- The wall function on the torus is the wall function of the planar coordinate at every point
of the leaf at slot `2` over the punctured closed disc of radius `7`. -/
theorem IsSheetData.wallT_leafS_of_norm_le
    {wallT liftT conePT coneVT : Manifold.FlatTorus 3 → Circle}
    (hd : IsSheetData wallT liftT conePT coneVT) (h : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) (hn : ‖ζ‖ ≤ 7) :
    wallT (toTorus (leafS (h, ζ))) = wallFn ζ := by
  by_cases hc : 8 / 5 ≤ ‖ζ - 1‖ ∧ ‖ζ - 1‖ ≤ 12 / 5
  · exact hd.wallT_leafS h ζ (by linarith [hc.1]) (by linarith [hc.2])
  · rw [wallFn_eq_neg_one hc]
    exact hd.wallT_eq_neg_one _ (toTorus_leafS_ne_of_not_collar hζ hn hc)

/-- The phase of the sheet on the torus is the phase of the planar coordinate at every point of
the leaf at slot `2` over the punctured closed disc of radius `7`. -/
theorem IsSheetData.liftT_leafS_of_norm_le
    {wallT liftT conePT coneVT : Manifold.FlatTorus 3 → Circle}
    (hd : IsSheetData wallT liftT conePT coneVT) (h : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) (hn : ‖ζ‖ ≤ 7) :
    liftT (toTorus (leafS (h, ζ))) = liftFn ζ := by
  by_cases hc : 8 / 5 ≤ ‖ζ - 1‖ ∧ ‖ζ - 1‖ ≤ 12 / 5
  · exact hd.liftT_leafS h ζ (by linarith [hc.1]) (by linarith [hc.2])
  · rw [liftFn_eq_one hc]
    exact hd.liftT_eq_one _ (toTorus_leafS_ne_of_not_collar hζ hn hc)

/-! ### The points over the collar and the crossing of the two sheets -/

/-- The point `-1` of the circle is not the point `1`. -/
theorem circle_neg_one_ne_one : (-1 : Circle) ≠ 1 := fun h => by
  have h2 := congrArg (fun c : Circle => (c : ℂ).re) h
  simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re] at h2
  norm_num at h2

/-- A point of the model space with the same image in the torus as a point of the closed collar
`8/5 ≤ |ζ - 1| ≤ 12/5` of the leaf at slot `2` lies, in the frame of that leaf, over the part
`3/10 ≤ X ≤ 17/5` of the strip, modulo the lattice. -/
theorem exists_mem_Icc_of_toTorus_leafS_eq {h : ℝ} {ζ : ℂ} (h1 : 8 / 5 ≤ ‖ζ - 1‖)
    (h2 : ‖ζ - 1‖ ≤ 12 / 5) {p : ℝ × ℂ} (he : toTorus (leafS (h, ζ)) = toTorus p) :
    ∃ b : ℤ, 26 / 5 - ((starRingEnd ℂ) (slotDir 2) * p.2).re +
      14 * Real.pi * Real.sqrt 3 * b ∈ Set.Icc (3 / 10 : ℝ) (17 / 5) := by
  obtain ⟨a, b, c, hp⟩ := toTorus_eq_toTorus_iff.1 he
  have hp2 : p.2 = slotDir 2 * (26 / 5 - unroll ζ) + (period a b c).2 := congrArg Prod.snd hp
  have hs := conj_slotDir_mul_self_eq_one 2
  have hre := conj_slotDir_mul_period_snd_re 2 a b c
  have hval : (![(c : ℝ), (b : ℝ) - c, -(b : ℝ)] : Fin 3 → ℝ) 2 = -(b : ℝ) := rfl
  rw [hval] at hre
  have e : (starRingEnd ℂ) (slotDir 2) * p.2 =
      26 / 5 - unroll ζ + (starRingEnd ℂ) (slotDir 2) * (period a b c).2 := by
    rw [hp2, mul_add, ← mul_assoc, hs, one_mul]
  have e26 : ((26 / 5 : ℂ) - unroll ζ).re = 26 / 5 - (unroll ζ).re := by
    rw [Complex.sub_re]
    norm_num
  have hX := unroll_re_le ζ
  have hY := half_norm_le_unroll_re ζ
  have hn1 : ‖ζ‖ ≤ ‖ζ - 1‖ + 1 := by
    have h3 := norm_add_le (ζ - 1) 1
    rwa [sub_add_cancel, norm_one] at h3
  have hn2 : ‖ζ - 1‖ ≤ ‖ζ‖ + 1 := by
    have h3 := norm_sub_le ζ 1
    rwa [norm_one] at h3
  refine ⟨-b, ?_⟩
  rw [e, Complex.add_re, e26, hre]
  push_cast
  constructor <;> linarith

/-- The real part of a point in the frame of the leaf at slot `2`, measured from the image of a
centre `c` of real part `-1/2` in that frame, is at most the distance from the centre. -/
theorem abs_conj_slotDir_two_mul_re_add_half_le (z : ℂ) {c : ℂ}
    (hc : ((starRingEnd ℂ) (slotDir 2) * c).re = -1 / 2) :
    |((starRingEnd ℂ) (slotDir 2) * z).re + 1 / 2| ≤ ‖z - c‖ := by
  have e : (starRingEnd ℂ) (slotDir 2) * z =
      (starRingEnd ℂ) (slotDir 2) * (z - c) + (starRingEnd ℂ) (slotDir 2) * c := by ring
  have hn : ‖(starRingEnd ℂ) (slotDir 2) * (z - c)‖ = ‖z - c‖ := by
    rw [norm_mul, Complex.norm_conj, norm_slotDir_eq_one, one_mul]
  rw [e, Complex.add_re, hc, ← hn]
  have h3 := Complex.abs_re_le_norm ((starRingEnd ℂ) (slotDir 2) * (z - c))
  have e2 : ((starRingEnd ℂ) (slotDir 2) * (z - c)).re + -1 / 2 + 1 / 2 =
      ((starRingEnd ℂ) (slotDir 2) * (z - c)).re := by ring
  rw [e2]
  exact h3

/-- A point of the model space within distance `2` of a centre `c` of real part `-1/2` in the
frame of the leaf at slot `2` does not have the same image in the torus as a point of the closed
collar of that leaf. -/
theorem toTorus_ne_toTorus_leafS {h : ℝ} {ζ : ℂ} (h1 : 8 / 5 ≤ ‖ζ - 1‖) (h2 : ‖ζ - 1‖ ≤ 12 / 5)
    {p : ℝ × ℂ} {c : ℂ} (hc : ((starRingEnd ℂ) (slotDir 2) * c).re = -1 / 2)
    (hp : ‖p.2 - c‖ ≤ 2) : toTorus p ≠ toTorus (leafS (h, ζ)) := by
  intro he
  obtain ⟨b, hb1, hb2⟩ := exists_mem_Icc_of_toTorus_leafS_eq h1 h2 he.symm
  have habs := abs_le.1 ((abs_conj_slotDir_two_mul_re_add_half_le p.2 hc).trans hp)
  have hper := lt_period_re
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hb' : (b : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hb
    nlinarith [habs.1, habs.2]
  · simp only [Int.cast_zero, mul_zero, add_zero] at hb2
    linarith [habs.1, habs.2]
  · have hb' : (1 : ℝ) ≤ b := by exact_mod_cast Int.add_one_le_of_lt hb
    nlinarith [habs.1, habs.2]

/-- The centre `1` of the disc under the cone at slot `0`, in the frame of the leaf at slot
`2`. -/
theorem conj_slotDir_two_mul_one_re : ((starRingEnd ℂ) (slotDir 2) * 1).re = -1 / 2 := by
  rw [mul_one, slotDir_two]
  rfl

/-- The centre `e^{2πi/3}` of the disc over the cone at slot `1`, in the frame of the leaf at
slot `2`. -/
theorem conj_slotDir_two_mul_slotDir_one_re :
    ((starRingEnd ℂ) (slotDir 2) * slotDir 1).re = -1 / 2 := by
  rw [slotDir_two, slotDir_one, Complex.mul_re]
  simp only [Complex.conj_re, Complex.conj_im]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- The wall function is `1` only on the circle `|ζ - 1| = 2`. -/
theorem norm_sub_one_eq_two_of_wallFn_eq_one {ζ : ℂ} (h : wallFn ζ = 1) : ‖ζ - 1‖ = 2 := by
  rw [wallFn, Circle.exp_eq_one] at h
  obtain ⟨n, hn⟩ := h
  have hpi := Real.pi_pos
  have hs1 : (-1 : ℝ) ≤ max (-1) (min 1 (5 / 2 * (‖ζ - 1‖ - 2))) := le_max_left _ _
  have hs2 : max (-1 : ℝ) (min 1 (5 / 2 * (‖ζ - 1‖ - 2))) ≤ 1 :=
    max_le (by norm_num) (min_le_left _ _)
  have hsn : max (-1 : ℝ) (min 1 (5 / 2 * (‖ζ - 1‖ - 2))) = 2 * n :=
    mul_left_cancel₀ hpi.ne' (hn.trans (by ring))
  have hn0 : n = 0 := by
    have h3 : (-1 : ℝ) ≤ 2 * n := hsn ▸ hs1
    have h4 : (2 * n : ℝ) ≤ 1 := hsn ▸ hs2
    have h3' : (-1 : ℤ) ≤ 2 * n := by exact_mod_cast h3
    have h4' : 2 * n ≤ (1 : ℤ) := by exact_mod_cast h4
    omega
  rw [hn0, Int.cast_zero, mul_zero] at hsn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hx : 5 / 2 * (‖ζ - 1‖ - 2) < 0 := by linarith
    have h3 : max (-1 : ℝ) (min 1 (5 / 2 * (‖ζ - 1‖ - 2))) < 0 :=
      max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) hx)
    linarith
  · have hx : 0 < 5 / 2 * (‖ζ - 1‖ - 2) := by linarith
    have h3 : 0 < max (-1 : ℝ) (min 1 (5 / 2 * (‖ζ - 1‖ - 2))) :=
      lt_max_of_lt_right (lt_min one_pos hx)
    linarith

/-- On the circle `|ζ - 1| = 2` the sheet runs at the height of the core of the standard solid
torus. -/
theorem sheetHeight_of_norm_eq_two {ζ : ℂ} (h : ‖ζ - 1‖ = 2) :
    sheetHeight ζ = -((ζ - 1) ^ 3).im / 32 := by
  rw [sheetHeight, h, sub_self, abs_zero, mul_zero, zero_sub, min_eq_right (by norm_num),
    max_eq_left (by norm_num)]
  ring

/-- If the collapse of the phase `exp (2πi (h + 8 - σ) / 16)` of the height `h` over a point
where the sheet has height `σ` is `-1`, then `h - σ` is a multiple of `16`. -/
theorem exists_eq_add_of_wedgeCollapse_eq_neg_one {h σ : ℝ}
    (hw : wedgeCollapse ((AddCircle.toCircle ((h / 16 : ℝ) : AddCircle (1 : ℝ)) : ℂ) *
      (Circle.exp (2 * Real.pi * (8 - σ) / 16) : ℂ)) = -1) : ∃ m : ℤ, h = σ + 16 * m := by
  obtain ⟨hre, him⟩ := wedgeCollapse_eq_neg_one_iff.1 hw
  rw [AddCircle.toCircle_apply_mk, ← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp] at hre him
  rw [Complex.exp_ofReal_mul_I_re] at hre
  rw [Complex.exp_ofReal_mul_I_im] at him
  have hc : Real.cos (2 * Real.pi / 1 * (h / 16) + 2 * Real.pi * (8 - σ) / 16) = -1 := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi / 1 * (h / 16) + 2 * Real.pi * (8 - σ) / 16)]
  have hc' : Real.cos (2 * Real.pi / 1 * (h / 16) + 2 * Real.pi * (8 - σ) / 16 - Real.pi) = 1 := by
    rw [Real.cos_sub_pi, hc, neg_neg]
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc'
  refine ⟨n, ?_⟩
  have h3 : Real.pi * (h - σ - 16 * n) = 0 := by linear_combination (-8) * hn
  have h4 := (mul_eq_zero.1 h3).resolve_left Real.pi_pos.ne'
  linarith

/-- The core of the solid torus at slot `0` of the node is a component of the link. -/
theorem toTorus_stdTube_mem_torusYCores (t : ℝ) : toTorus (stdTube (t, 0)) ∈ torusYCores := by
  refine Set.mem_iUnion.2 ⟨Sum.inr (Sum.inr (0, 0)), t, ?_⟩
  show toTorus (slotRot 0 (stdTube (t, 0))) = toTorus (stdTube (t, 0))
  rw [slotRot_zero_apply]

/-- The core of the solid torus at slot `1` of the node is a component of the link. -/
theorem toTorus_slotRot_one_stdTube_mem_torusYCores (t : ℝ) :
    toTorus (slotRot 1 (stdTube (t, 0))) ∈ torusYCores :=
  Set.mem_iUnion.2 ⟨Sum.inr (Sum.inr (0, 1)), t, rfl⟩

/-- The core of the solid torus of the leaf at slot `2` is a component of the link. -/
theorem toTorus_leafS_stdTube_mem_torusYCores (t : ℝ) :
    toTorus (leafS (stdTube (t, 0))) ∈ torusYCores := by
  refine Set.mem_iUnion.2 ⟨Sum.inl 2, t, ?_⟩
  show toTorus (leafS (slotRot 0 (stdTube (t, 0)))) = toTorus (leafS (stdTube (t, 0)))
  rw [slotRot_zero_apply]

namespace IsSheetData

variable {wallT liftT conePT coneVT : Manifold.FlatTorus 3 → Circle}

/-- The wall function at a point which, in the frame of the leaf at slot `2`, lies in the sector
`Re w ≥ (11/20) |w|`. -/
theorem wallT_of_rigid (hd : IsSheetData wallT liftT conePT coneVT) (h : ℝ) {w : ℂ}
    (hw0 : w ≠ 0) (hw : 11 / 20 * ‖w‖ ≤ w.re) (hn : ‖w‖ ≤ 7) :
    wallT (toTorus (h, slotDir 2 * (26 / 5 - w))) = wallFn w := by
  have e : leafS (h, w) = (h, slotDir 2 * (26 / 5 - w)) := by
    rw [leafS, unroll_of_rigid hw]
  rw [← e]
  exact hd.wallT_leafS_of_norm_le h hw0 hn

/-- The phase of the sheet at a point which, in the frame of the leaf at slot `2`, lies in the
sector `Re w ≥ (11/20) |w|`. -/
theorem liftT_of_rigid (hd : IsSheetData wallT liftT conePT coneVT) (h : ℝ) {w : ℂ}
    (hw0 : w ≠ 0) (hw : 11 / 20 * ‖w‖ ≤ w.re) (hn : ‖w‖ ≤ 7) :
    liftT (toTorus (h, slotDir 2 * (26 / 5 - w))) = liftFn w := by
  have e : leafS (h, w) = (h, slotDir 2 * (26 / 5 - w)) := by
    rw [leafS, unroll_of_rigid hw]
  rw [← e]
  exact hd.liftT_leafS_of_norm_le h hw0 hn

/-- The wall function at a point of the unrolled part of the strip of the leaf at slot `2`: at
the point `r + 14 i θ` of the strip, with `cos θ ≤ 1/2`, it is the wall function of
`r e^{iθ}`. -/
theorem wallT_of_free (hd : IsSheetData wallT liftT conePT coneVT) (h : ℝ) {r θ : ℝ}
    (hr : 0 < r) (hr' : r ≤ 7) (hθ : |θ| ≤ Real.pi) (hc : Real.cos θ ≤ 1 / 2) :
    wallT (toTorus (h, slotDir 2 * (26 / 5 - ((r : ℂ) + 14 * θ * Complex.I)))) =
      wallFn (r * Complex.exp (θ * Complex.I)) := by
  rw [toTorus_strip_eq_toTorus_leafS h hr hθ hc]
  refine hd.wallT_leafS_of_norm_le h ?_ ?_
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact hr'

/-- The phase of the sheet at a point of the unrolled part of the strip of the leaf at slot `2`:
at the point `r + 14 i θ` of the strip, with `cos θ ≤ 1/2`, it is the phase of `r e^{iθ}`. -/
theorem liftT_of_free (hd : IsSheetData wallT liftT conePT coneVT) (h : ℝ) {r θ : ℝ}
    (hr : 0 < r) (hr' : r ≤ 7) (hθ : |θ| ≤ Real.pi) (hc : Real.cos θ ≤ 1 / 2) :
    liftT (toTorus (h, slotDir 2 * (26 / 5 - ((r : ℂ) + 14 * θ * Complex.I)))) =
      liftFn (r * Complex.exp (θ * Complex.I)) := by
  rw [toTorus_strip_eq_toTorus_leafS h hr hθ hc]
  refine hd.liftT_leafS_of_norm_le h ?_ ?_
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact hr'

/-- The wall function is `-1` at the points which, in the frame of the leaf at slot `2`, do not
lie over the part `3/10 ≤ X ≤ 17/5` of the strip, modulo the lattice. -/
theorem wallT_eq_neg_one_of_re (hd : IsSheetData wallT liftT conePT coneVT) (h : ℝ) {z : ℂ}
    (hz : ∀ b : ℤ, 26 / 5 - ((starRingEnd ℂ) (slotDir 2) * z).re +
      14 * Real.pi * Real.sqrt 3 * b ∉ Set.Icc (3 / 10 : ℝ) (17 / 5)) :
    wallT (toTorus (h, z)) = -1 :=
  hd.wallT_eq_neg_one _ fun _ _ h1 h2 he =>
    (exists_mem_Icc_of_toTorus_leafS_eq h1 h2 he).elim fun b hb => hz b hb

/-- The phase of the sheet is `1` at the points which, in the frame of the leaf at slot `2`, do
not lie over the part `3/10 ≤ X ≤ 17/5` of the strip, modulo the lattice. -/
theorem liftT_eq_one_of_re (hd : IsSheetData wallT liftT conePT coneVT) (h : ℝ) {z : ℂ}
    (hz : ∀ b : ℤ, 26 / 5 - ((starRingEnd ℂ) (slotDir 2) * z).re +
      14 * Real.pi * Real.sqrt 3 * b ∉ Set.Icc (3 / 10 : ℝ) (17 / 5)) :
    liftT (toTorus (h, z)) = 1 :=
  hd.liftT_eq_one _ fun _ _ h1 h2 he =>
    (exists_mem_Icc_of_toTorus_leafS_eq h1 h2 he).elim fun b hb => hz b hb

/-- The function `sheetA` is continuous off the link. -/
theorem continuousOn_sheetA (hd : IsSheetData wallT liftT conePT coneVT) :
    ContinuousOn (sheetA wallT conePT) torusYCoresᶜ := by
  refine hd.continuous_wallT.continuousOn.mul (hd.continuousOn_conePT.mono ?_)
  rintro q hq ⟨_, ⟨t, rfl⟩, rfl⟩
  exact hq (toTorus_stdTube_mem_torusYCores t)

/-- The function `sheetB` is continuous off the link. -/
theorem continuousOn_sheetB (hd : IsSheetData wallT liftT conePT coneVT) :
    ContinuousOn (sheetB liftT coneVT) torusYCoresᶜ := by
  have ha : Continuous fun q : Manifold.FlatTorus 3 => ((q 0).toCircle : ℂ) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply 0))
  have hb : Continuous fun q : Manifold.FlatTorus 3 => (liftT q : ℂ) :=
    continuous_subtype_val.comp hd.continuous_liftT
  have h1 : Continuous fun q : Manifold.FlatTorus 3 => ((q 0).toCircle : ℂ) * (liftT q : ℂ) :=
    ha.mul hb
  have h2 : Continuous fun q : Manifold.FlatTorus 3 =>
      wedgeCollapse (((q 0).toCircle : ℂ) * (liftT q : ℂ)) :=
    continuousOn_wedgeCollapse.comp_continuous h1 fun q =>
      mul_ne_zero (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)
  refine h2.neg.continuousOn.mul (hd.continuousOn_coneVT.mono ?_)
  rintro q hq ⟨_, ⟨t, rfl⟩, rfl⟩
  exact hq (toTorus_slotRot_one_stdTube_mem_torusYCores t)

/-- **The two sheets meet only in the link**: off the link, the functions `sheetA` and `sheetB`
are not both equal to `1`. -/
theorem sheetA_ne_one_or (hd : IsSheetData wallT liftT conePT coneVT)
    {q : Manifold.FlatTorus 3} (hq : q ∉ torusYCores) :
    sheetA wallT conePT q ≠ 1 ∨ sheetB liftT coneVT q ≠ 1 := by
  by_cases hcol : ∃ (h : ℝ) (ζ : ℂ), 8 / 5 ≤ ‖ζ - 1‖ ∧ ‖ζ - 1‖ ≤ 12 / 5 ∧
      toTorus (leafS (h, ζ)) = q
  · -- the point lies over the collar of the leaf at slot `2`: both cone functions are `1`
    obtain ⟨h, ζ, h1, h2, rfl⟩ := hcol
    have hP : conePT (toTorus (leafS (h, ζ))) = 1 :=
      hd.conePT_eq_one _ fun p _ hp2 =>
        toTorus_ne_toTorus_leafS h1 h2 conj_slotDir_two_mul_one_re hp2
    have hV : coneVT (toTorus (leafS (h, ζ))) = 1 :=
      hd.coneVT_eq_one _ fun p _ hp2 =>
        toTorus_ne_toTorus_leafS h1 h2 conj_slotDir_two_mul_slotDir_one_re hp2
    have hW := hd.wallT_leafS h ζ (by linarith) (by linarith)
    have hL := hd.liftT_leafS h ζ (by linarith) (by linarith)
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨hA, hB⟩ := hcon
    rw [sheetA, hP, mul_one, hW] at hA
    have hn2 := norm_sub_one_eq_two_of_wallFn_eq_one hA
    rw [sheetB, hV, mul_one, hL, neg_eq_iff_eq_neg] at hB
    obtain ⟨m, hm⟩ := exists_eq_add_of_wedgeCollapse_eq_neg_one (h := h) (σ := sheetHeight ζ) hB
    have hlev : coreLevel (h - 16 * m, ζ) = 0 := by
      apply Complex.ext
      · show ‖ζ - 1‖ - 2 = 0
        rw [hn2, sub_self]
      · show h - 16 * m + ((ζ - 1) ^ 3).im / 32 = 0
        rw [hm, sheetHeight_of_norm_eq_two hn2]
        ring
    obtain ⟨t, ht⟩ := exists_eq_stdTube_of_coreLevel_eq_zero hlev
    refine hq ?_
    have e : leafS (h, ζ) = leafS (stdTube (t, 0)) + period m 0 0 := by
      rw [← ht]
      ext <;> simp [leafS, period]
    rw [e, toTorus_add_period]
    exact toTorus_leafS_stdTube_mem_torusYCores t
  · -- the point does not lie over the collar: the wall function is `-1`, the phase is `1`
    have hne : ∀ (h : ℝ) (ζ : ℂ), 8 / 5 ≤ ‖ζ - 1‖ → ‖ζ - 1‖ ≤ 12 / 5 →
        toTorus (leafS (h, ζ)) ≠ q := fun h ζ h1 h2 he => hcol ⟨h, ζ, h1, h2, he⟩
    have hW := hd.wallT_eq_neg_one q hne
    have hL := hd.liftT_eq_one q hne
    by_cases hP : conePT q = 1
    · left
      rw [sheetA, hW, hP, mul_one]
      exact circle_neg_one_ne_one
    · right
      obtain ⟨p, hp1, hp2, rfl⟩ : ∃ p : ℝ × ℂ, |p.1| ≤ 3 ∧ ‖p.2 - 1‖ ≤ 2 ∧ toTorus p = q := by
        by_contra hno
        exact hP (hd.conePT_eq_one q fun p hp1 hp2 he => hno ⟨p, hp1, hp2, he⟩)
      have hn40 : ‖p.2‖ < 40 := by
        have h3 := norm_sub_norm_le p.2 1
        rw [norm_one] at h3
        linarith
      have h8 : |p.1| < 8 := by linarith
      rw [hd.conePT_toTorus p h8 hn40] at hP
      have hV : coneVT (toTorus p) = 1 := by
        rw [hd.coneVT_toTorus p h8 hn40]
        exact coneV_eq_one_of_coneP_ne_one hP
      rw [sheetB, hV, mul_one, hL, wedgeCollapse_of_re_nonneg]
      · exact circle_neg_one_ne_one
      · rw [Circle.coe_one, mul_one]
        show 0 ≤ (AddCircle.toCircle ((p.1 / 16 : ℝ) : AddCircle (1 : ℝ)) : ℂ).re
        rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
        have hpi := Real.pi_pos
        have habs := abs_le.1 hp1
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> nlinarith [habs.1, habs.2]

end IsSheetData

end Clasper.TorusY
