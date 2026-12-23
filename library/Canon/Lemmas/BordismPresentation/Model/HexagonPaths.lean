/-
The paths of the three circles on the two sides of the hexagon equation.
-/
import Canon.Lemmas.BordismPresentation.Model.Motion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The paths of the hexagon

The three holes of a pair of pants glued into a pair of pants move along explicit paths on the
two sides of the hexagon equation: regrouping moves them along the real axis, and each braiding
turns two of them, or one against a pair, clockwise by half a turn.  The point which starts on
the left passes above the other two in both composites.

## Main definitions

* `BordismPresentation.Model.regroupPath`: the path of regrouping.
* `BordismPresentation.Model.hexagonLeftPath`, `hexagonRightPath`: the two composite paths.
* `BordismPresentation.Model.IsGoodTriple`: the first point is on top and the others are apart.

## Main results

* `BordismPresentation.Model.isGoodTriple_hexagonLeftPath`, `isGoodTriple_hexagonRightPath`.
* `BordismPresentation.Motion.IsMotion.refine`: a motion moves the discs inside its discs.
-/

open Set
open scoped ContDiff

noncomputable section

namespace BordismPresentation

namespace Motion

variable {ι κ : Type*}

/-- A motion translates every disc inside one of its discs. -/
theorem IsMotion.refine {a a' R : ℝ} {c : ι → ℝ → ℂ} {F : ℂ → ℂ} (h : IsMotion a R c F)
    (e : κ → ι) (w : κ → ℂ) (hw : ∀ k, ‖w k‖ + a' ≤ a) :
    IsMotion a' R (fun k s => c (e k) s + w k) F := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, hfix, hd⟩ := h
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, hfix, fun k s v hv => ?_⟩
  simp only [add_assoc]
  exact hd (e k) s _ ((norm_add_le _ _).trans (by linarith [hw k]))

/-- A concatenation is, at each time, one of the two paths at one time of the unit interval. -/
theorem exists_concat_eq {c c' : ι → ℝ → ℂ} (hcc : ∀ i, c' i 0 = c i 1) (s : ℝ) :
    ∃ u ∈ Icc (0 : ℝ) 1, (∀ i, concat c c' i s = c i u) ∨ ∀ i, concat c c' i s = c' i u := by
  rcases le_or_gt (2 * s) 1 with hs | hs
  · refine ⟨_, ⟨Real.smoothTransition.nonneg (2 * s), Real.smoothTransition.le_one _⟩,
      Or.inl fun i => ?_⟩
    simp [concat, Real.smoothTransition.zero_of_nonpos (show 2 * s - 1 ≤ 0 by linarith)]
  · refine ⟨_, ⟨Real.smoothTransition.nonneg (2 * s - 1), Real.smoothTransition.le_one _⟩,
      Or.inr fun i => ?_⟩
    simp only [concat, Real.smoothTransition.one_of_one_le hs.le, hcc]
    ring

/-- A concatenation starts where its first path starts. -/
theorem concat_zero (c c' : ι → ℝ → ℂ) (i : ι) : concat c c' i 0 = c i 0 := by
  simp [concat, Real.smoothTransition.zero_of_nonpos]

/-- A concatenation ends where its second path ends. -/
theorem concat_one {c c' : ι → ℝ → ℂ} (hcc : ∀ i, c' i 0 = c i 1) (i : ι) :
    concat c c' i 1 = c' i 1 := by
  simp only [concat, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
    Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * 1 by norm_num),
    Real.smoothTransition.one, hcc]
  ring

/-- A concatenation of smooth paths is smooth. -/
theorem contDiff_concat {c c' : ι → ℝ → ℂ} {i : ι} (h : ContDiff ℝ ∞ (c i))
    (h' : ContDiff ℝ ∞ (c' i)) : ContDiff ℝ ∞ (concat c c' i) :=
  (h.comp (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))).add
    ((h'.comp (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const)

end Motion

namespace Model

open Motion

/-- The unit complex number which turns clockwise by half a turn during the unit interval. -/
def halfTurn (s : ℝ) : ℂ := Complex.exp (((-1 : ℝ) : ℂ) * Real.pi * s * Complex.I)

/-- The turn starts at `1`. -/
theorem halfTurn_zero : halfTurn 0 = 1 := by simp [halfTurn]

/-- The turn ends at `-1`. -/
theorem halfTurn_one : halfTurn 1 = -1 := by simp [halfTurn, Complex.exp_neg]

/-- The real and imaginary parts and the norm of the turn. -/
theorem halfTurn_parts (s : ℝ) : (halfTurn s).re = Real.cos (Real.pi * s) ∧
    (halfTurn s).im = -Real.sin (Real.pi * s) ∧ ‖halfTurn s‖ = 1 := by
  rw [halfTurn, show ((-1 : ℝ) : ℂ) * Real.pi * s * Complex.I =
      ((-(Real.pi * s) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.norm_exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  exact ⟨rfl, rfl, rfl⟩

/-- The turn depends smoothly on the time. -/
theorem contDiff_halfTurn : ContDiff ℝ ∞ halfTurn :=
  Complex.contDiff_exp.comp
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)

/-- The centres of the holes of the left tree. -/
def leftCentres : Fin 3 → ℝ := ![-13 / 48, -11 / 48, 1 / 4]

/-- The centres of the holes of the right tree. -/
def rightCentres : Fin 3 → ℝ := ![-1 / 4, 11 / 48, 13 / 48]

/-- The real numbers between the centres of the left tree and those of the right one. -/
def regroupLine (i : Fin 3) (u : ℝ) : ℝ :=
  leftCentres i + u * (rightCentres i - leftCentres i)

/-- The path of regrouping, from the left tree to the right one along the real axis; the second
transition makes it the path of a motion obtained from one along `regroupLine`. -/
def regroupPath (i : Fin 3) (s : ℝ) : ℂ :=
  (regroupLine i (Real.smoothTransition (Real.smoothTransition s)) : ℂ)

/-- The path of the outer braiding, from the right tree to the left one. -/
def middlePath : Fin 3 → ℝ → ℂ :=
  ![fun s => -(halfTurn s / 4) + 0, fun s => halfTurn s / 4 + (-(1 / 48)),
    fun s => halfTurn s / 4 + 1 / 48]

/-- The path of the braiding of the left inner pair of pants. -/
def leftLegPath : Fin 3 → ℝ → ℂ :=
  ![fun s => -(1 / 4) + (1 / 12) * -(halfTurn s / 4),
    fun s => -(1 / 4) + (1 / 12) * (halfTurn s / 4), fun _ => 1 / 4]

/-- The path of the braiding of the right inner pair of pants. -/
def rightLegPath : Fin 3 → ℝ → ℂ :=
  ![fun _ => -(1 / 4), fun s => 1 / 4 + (1 / 12) * -(halfTurn s / 4),
    fun s => 1 / 4 + (1 / 12) * (halfTurn s / 4)]

/-- Where each point stands after regrouping and braiding outside. -/
def cycleIndex : Fin 3 → Fin 3 := ![2, 0, 1]

/-- Where each point stands after braiding the left inner pair of pants. -/
def swapIndex : Fin 3 → Fin 3 := ![1, 0, 2]

/-- The path of the side of the hexagon which regroups, braids and regroups. -/
def hexagonLeftPath : Fin 3 → ℝ → ℂ :=
  concat (concat regroupPath middlePath) fun i => regroupPath (cycleIndex i)

/-- The path of the side of the hexagon which braids, regroups and braids. -/
def hexagonRightPath : Fin 3 → ℝ → ℂ :=
  concat (concat leftLegPath fun i => regroupPath (swapIndex i))
    fun i => rightLegPath (swapIndex i)

/-- A regrouping starts at the left tree. -/
theorem regroupPath_zero (i : Fin 3) : regroupPath i 0 = (leftCentres i : ℂ) := by
  simp [regroupPath, regroupLine]

/-- A regrouping ends at the right tree. -/
theorem regroupPath_one (i : Fin 3) : regroupPath i 1 = (rightCentres i : ℂ) := by
  simp [regroupPath, regroupLine]

/-- The pieces of the first composite fit together. -/
theorem middlePath_zero (i : Fin 3) : middlePath i 0 = regroupPath i 1 := by
  fin_cases i <;> simp [middlePath, regroupPath_one, rightCentres, halfTurn_zero] <;> norm_num

/-- The pieces of the first composite fit together at the second joint. -/
theorem regroupPath_cycleIndex_zero (i : Fin 3) :
    regroupPath (cycleIndex i) 0 = concat regroupPath middlePath i 1 := by
  rw [concat_one middlePath_zero]
  fin_cases i <;>
    simp [middlePath, cycleIndex, regroupPath_zero, leftCentres, halfTurn_one] <;> norm_num

/-- The pieces of the second composite fit together. -/
theorem regroupPath_swapIndex_zero (i : Fin 3) :
    regroupPath (swapIndex i) 0 = leftLegPath i 1 := by
  fin_cases i <;>
    simp [leftLegPath, swapIndex, regroupPath_zero, leftCentres, halfTurn_one] <;> norm_num

/-- The pieces of the second composite fit together at the second joint. -/
theorem rightLegPath_swapIndex_zero (i : Fin 3) :
    rightLegPath (swapIndex i) 0 =
      concat leftLegPath (fun i => regroupPath (swapIndex i)) i 1 := by
  rw [concat_one regroupPath_swapIndex_zero]
  fin_cases i <;>
    simp [rightLegPath, swapIndex, regroupPath_one, rightCentres, halfTurn_zero] <;> norm_num

/-- Both composites start at the left tree. -/
theorem hexagonPath_zero (i : Fin 3) :
    hexagonLeftPath i 0 = (leftCentres i : ℂ) ∧ hexagonRightPath i 0 = (leftCentres i : ℂ) := by
  rw [hexagonLeftPath, hexagonRightPath, concat_zero, concat_zero, concat_zero, concat_zero,
    regroupPath_zero]
  exact ⟨rfl, by fin_cases i <;> simp [leftLegPath, leftCentres, halfTurn_zero] <;> norm_num⟩

/-- Both composites end at the right tree, the points moved round cyclically. -/
theorem hexagonPath_one (i : Fin 3) :
    hexagonLeftPath i 1 = (rightCentres (cycleIndex i) : ℂ) ∧
      hexagonRightPath i 1 = (rightCentres (cycleIndex i) : ℂ) := by
  rw [hexagonLeftPath, hexagonRightPath, concat_one regroupPath_cycleIndex_zero,
    concat_one rightLegPath_swapIndex_zero, regroupPath_one]
  exact ⟨rfl, by
    fin_cases i <;> simp [rightLegPath, swapIndex, cycleIndex, rightCentres, halfTurn_one] <;>
      norm_num⟩

/-- A regrouping path is smooth. -/
theorem contDiff_regroupPath (i : Fin 3) : ContDiff ℝ ∞ (regroupPath i) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.add
    ((Real.smoothTransition.contDiff.comp Real.smoothTransition.contDiff).mul contDiff_const))

/-- The two composite paths are smooth. -/
theorem contDiff_hexagonPath (i : Fin 3) :
    ContDiff ℝ ∞ (hexagonLeftPath i) ∧ ContDiff ℝ ∞ (hexagonRightPath i) := by
  have q := contDiff_halfTurn.div_const (4 : ℂ)
  have hm : ContDiff ℝ ∞ (middlePath i) := by
    fin_cases i
    · exact q.neg.add contDiff_const
    · exact q.add contDiff_const
    · exact q.add contDiff_const
  have hl : ∀ j, ContDiff ℝ ∞ (leftLegPath j) ∧ ContDiff ℝ ∞ (rightLegPath j) := fun j => by
    fin_cases j
    · exact ⟨contDiff_const.add (contDiff_const.mul q.neg), contDiff_const⟩
    · exact ⟨contDiff_const.add (contDiff_const.mul q),
        contDiff_const.add (contDiff_const.mul q.neg)⟩
    · exact ⟨contDiff_const, contDiff_const.add (contDiff_const.mul q)⟩
  exact ⟨contDiff_concat (contDiff_concat (contDiff_regroupPath i) hm) (contDiff_regroupPath _),
    contDiff_concat (contDiff_concat (hl i).1 (contDiff_regroupPath _)) (hl _).2⟩

/-- Three points well inside the disc of radius `1 / 2`, the first at least as high as the other
two, the third well to the right of the second, and the first apart from both. -/
def IsGoodTriple (p : Fin 3 → ℂ) : Prop :=
  (∀ i, ‖p i‖ ≤ 2 / 5) ∧ (p 1).im ≤ (p 0).im ∧ (p 2).im ≤ (p 0).im ∧
    1 / 32 ≤ (p 2 - p 1).re ∧ 1 / 32 ≤ ‖p 0 - p 1‖ ∧ 1 / 32 ≤ ‖p 0 - p 2‖

/-- The points of a good triple are apart. -/
theorem IsGoodTriple.le_norm_sub {p : Fin 3 → ℂ} (h : IsGoodTriple p) {i j : Fin 3}
    (hij : i ≠ j) : 1 / 32 ≤ ‖p i - p j‖ := by
  obtain ⟨-, -, -, h21, h01, h02⟩ := h
  have h12 : 1 / 32 ≤ ‖p 2 - p 1‖ := h21.trans (Complex.re_le_norm _)
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | assumption
    | (rw [norm_sub_rev]; assumption)

/-- Real triples in a good order are good. -/
theorem isGoodTriple_ofReal {x : Fin 3 → ℝ} (h : ∀ i, |x i| ≤ 2 / 5) (h₂₁ : 1 / 32 ≤ x 2 - x 1)
    (h₀₁ : 1 / 32 ≤ |x 0 - x 1|) (h₀₂ : 1 / 32 ≤ |x 0 - x 2|) :
    IsGoodTriple fun i => (x i : ℂ) := by
  refine ⟨fun i => by simpa using h i, by simp, by simp, by simpa using h₂₁, ?_, ?_⟩ <;>
    rw [← Complex.ofReal_sub, Complex.norm_real] <;> assumption

/-- The places between the two trees are apart and well inside. -/
theorem regroupLine_bounds {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (∀ i, |regroupLine i u| ≤ 2 / 5) ∧ 1 / 32 ≤ regroupLine 1 u - regroupLine 0 u ∧
      1 / 32 ≤ regroupLine 2 u - regroupLine 1 u := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [abs_le]
    fin_cases i <;> simp [regroupLine, leftCentres, rightCentres] <;> constructor <;> nlinarith
  all_goals
    simp [regroupLine, leftCentres, rightCentres]
    nlinarith

/-- The places of the three points while regrouping. -/
theorem regroupPath_bounds (s : ℝ) :
    ∃ x : Fin 3 → ℝ, (∀ i, regroupPath i s = (x i : ℂ)) ∧ (∀ i, |x i| ≤ 2 / 5) ∧
      1 / 32 ≤ x 1 - x 0 ∧ 1 / 32 ≤ x 2 - x 1 :=
  ⟨_, fun _ => rfl,
    regroupLine_bounds (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

/-- A regrouping keeps a good triple, whatever the places of the points. -/
theorem isGoodTriple_regroupPath {e : Fin 3 → Fin 3} (he : e = id ∨ e = cycleIndex ∨ e = swapIndex)
    (s : ℝ) : IsGoodTriple fun i => regroupPath (e i) s := by
  obtain ⟨x, hx, hb, h10, h21⟩ := regroupPath_bounds s
  simp only [hx]
  refine isGoodTriple_ofReal (x := fun i => x (e i)) (fun i => hb _) ?_ ?_ ?_ <;>
    rcases he with rfl | rfl | rfl <;> simp [cycleIndex, swapIndex, le_abs] <;>
    first | linarith | (left; linarith) | (right; linarith)

/-- The turns keep good triples. -/
theorem isGoodTriple_turns {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsGoodTriple (fun i => middlePath i u) ∧ IsGoodTriple (fun i => leftLegPath i u) ∧
      IsGoodTriple fun i => rightLegPath (swapIndex i) u := by
  have hs : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu.1)
      (mul_le_of_le_one_right Real.pi_pos.le hu.2)
  obtain ⟨hre, him, hn⟩ := halfTurn_parts u
  have hc := Real.abs_cos_le_one (Real.pi * u)
  rw [abs_le] at hc
  set E := halfTurn u with hE
  have n4 : ‖E / 4‖ = 1 / 4 := by rw [norm_div, hn]; norm_num
  have n48 : ‖(1 / 12 : ℂ) * (E / 4)‖ = 1 / 48 := by rw [norm_mul, n4]; norm_num
  have n48' : ‖(1 / 12 : ℂ) * -(E / 4)‖ = 1 / 48 := by rw [norm_mul, norm_neg, n4]; norm_num
  have hq : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have key : ∀ z w : ℂ, ∀ b : ℝ, ‖w‖ ≤ b → ‖z + w‖ ≤ ‖z‖ + b := fun z w b hw =>
    (norm_add_le z w).trans (by linarith)
  have hre' : ∀ z : ℂ, |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  -- the outer braiding
  · intro i
    fin_cases i
    · change ‖-(E / 4) + 0‖ ≤ _
      rw [add_zero, norm_neg, n4]; norm_num
    · exact (key _ _ (1 / 48) (by norm_num)).trans (by linarith [n4])
    · exact (key _ _ (1 / 48) (by norm_num)).trans (by linarith [n4])
  · simp [middlePath, ← hE, him]; linarith
  · simp [middlePath, ← hE, him]; linarith
  · simp [middlePath, ← hE]; norm_num
  · have h := norm_sub_norm_le (-(E / 4) - E / 4) (-(1 / 48 : ℂ))
    simp [middlePath, ← hE] at h ⊢
    rw [show -(E / 4) - E / 4 = -(E / 4) * 2 by ring, norm_mul, norm_neg, n4] at h
    rw [show -(E / 4) - (E / 4 + -((48 : ℂ))⁻¹) = -(E / 4) * 2 - -((48 : ℂ))⁻¹ by ring]
    norm_num at h ⊢
    linarith
  · have h := norm_sub_norm_le (-(E / 4) - E / 4) (1 / 48 : ℂ)
    simp [middlePath, ← hE] at h ⊢
    rw [show -(E / 4) - E / 4 = -(E / 4) * 2 by ring, norm_mul, norm_neg, n4] at h
    rw [show -(E / 4) - (E / 4 + ((48 : ℂ))⁻¹) = -(E / 4) * 2 - ((48 : ℂ))⁻¹ by ring]
    norm_num at h ⊢
    linarith
  -- the left inner braiding
  · intro i
    fin_cases i
    · exact (key _ _ _ n48'.le).trans (by rw [norm_neg, hq]; norm_num)
    · exact (key _ _ _ n48.le).trans (by rw [norm_neg, hq]; norm_num)
    · change ‖(1 / 4 : ℂ)‖ ≤ _
      rw [hq]; norm_num
  · simp [leftLegPath, ← hE, him]; linarith
  · simp [leftLegPath, ← hE, him]; linarith
  · simp [leftLegPath, ← hE, hre]; linarith
  · change _ ≤ ‖(-(1 / 4) + 1 / 12 * -(E / 4)) - (-(1 / 4) + 1 / 12 * (E / 4))‖
    rw [show (-(1 / 4) + 1 / 12 * -(E / 4) : ℂ) - (-(1 / 4) + 1 / 12 * (E / 4)) =
      1 / 12 * (E / 4) * (-2) by ring, norm_mul, n48]
    norm_num
  · refine le_trans ?_ (hre' _)
    simp [leftLegPath, ← hE, hre, le_abs]
    right; linarith
  -- the right inner braiding
  · intro i
    fin_cases i
    · exact (key _ _ _ n48'.le).trans (by rw [hq]; norm_num)
    · change ‖(-(1 / 4) : ℂ)‖ ≤ _
      rw [norm_neg, hq]; norm_num
    · exact (key _ _ _ n48.le).trans (by rw [hq]; norm_num)
  · simp [rightLegPath, swapIndex, ← hE, him]; linarith
  · simp [rightLegPath, swapIndex, ← hE, him]; linarith
  · simp [rightLegPath, swapIndex, ← hE, hre]; linarith
  · refine le_trans ?_ (hre' _)
    simp [rightLegPath, swapIndex, ← hE, hre, le_abs]
    left; linarith
  · change _ ≤ ‖(1 / 4 + 1 / 12 * -(E / 4)) - (1 / 4 + 1 / 12 * (E / 4))‖
    rw [show (1 / 4 + 1 / 12 * -(E / 4) : ℂ) - (1 / 4 + 1 / 12 * (E / 4)) =
      1 / 12 * (E / 4) * (-2) by ring, norm_mul, n48]
    norm_num

/-- A concatenation of paths through good triples goes through good triples. -/
theorem isGoodTriple_concat {c c' : Fin 3 → ℝ → ℂ} (hcc : ∀ i, c' i 0 = c i 1)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsGoodTriple fun i => c i u)
    (h' : ∀ u ∈ Icc (0 : ℝ) 1, IsGoodTriple fun i => c' i u) (s : ℝ) :
    IsGoodTriple fun i => concat c c' i s := by
  obtain ⟨u, hu, he | he⟩ := exists_concat_eq hcc s
  · simpa [he] using h u hu
  · simpa [he] using h' u hu

/-- The first composite goes through good triples. -/
theorem isGoodTriple_hexagonLeftPath (s : ℝ) : IsGoodTriple fun i => hexagonLeftPath i s :=
  isGoodTriple_concat regroupPath_cycleIndex_zero
    (fun v _ => isGoodTriple_concat middlePath_zero
      (fun u _ => isGoodTriple_regroupPath (e := id) (Or.inl rfl) u)
      (fun _ hu => (isGoodTriple_turns hu).1) v)
    (fun u _ => isGoodTriple_regroupPath (Or.inr (Or.inl rfl)) u) s

/-- The second composite goes through good triples. -/
theorem isGoodTriple_hexagonRightPath (s : ℝ) : IsGoodTriple fun i => hexagonRightPath i s :=
  isGoodTriple_concat rightLegPath_swapIndex_zero
    (fun v _ => isGoodTriple_concat regroupPath_swapIndex_zero
      (fun _ hu => (isGoodTriple_turns hu).2.1)
      (fun u _ => isGoodTriple_regroupPath (Or.inr (Or.inr rfl)) u) v)
    (fun _ hu => (isGoodTriple_turns hu).2.2) s

end Model

end BordismPresentation
