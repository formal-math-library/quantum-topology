import Canon.Lemmas.Bordism.Higher.LevelSurface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Folded strips, caps and saddles as cut surfaces

The intervals of a strip and of a square, the conditions of `HigherBord.CutsOutSurface` for the
quadrics of the strips, the cap and the saddle, and the linear maps that frame them.

## Main definitions

* `HigherBord.stripIntervals`, `HigherBord.squareIntervals`: the intervals `[0, 1/4] ≤ [3/4, 1]`
  in the first, respectively in both, directions.
* `HigherBord.stripTurn h`: the share of the turning done at the height `h`.
* `HigherBord.stripSpeed h`: the factor of `dh` in the coordinate along a strip.
* `HigherBord.stripForm θ w`: the coordinates `(w dh, dy)` turned by the angle `θ`.
* `HigherBord.flatForm`: the coordinates `(dx, dh)`.
-/

open Simplicial

open scoped Real

namespace HigherBord

/-- The intervals of a strip: `[0, 1/4] ≤ [3/4, 1]` in the first direction and `[0, 1]` in the
second. -/
noncomputable def stripIntervals : ∀ i : Fin 2,
    IntSimplex ((![⦋1⦌, ⦋0⦌] : Fin 2 → SimplexCategory) i).len 0
  | 0 => IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | 1 => IntSimplex.unitFamily 0 0

/-- The intervals of a square: `[0, 1/4] ≤ [3/4, 1]` in both directions. -/
noncomputable def squareIntervals : ∀ i : Fin 2,
    IntSimplex ((![⦋1⦌, ⦋1⦌] : Fin 2 → SimplexCategory) i).len 0
  | 0 => IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | 1 => IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

/-- The box of a strip is the open unit square. -/
theorem mem_boxFamily_stripIntervals (q : (Fin 2 → ℝ) × ExtSimplex 0) :
    q ∈ boxFamily stripIntervals ↔ (0 < q.1 0 ∧ q.1 0 < 1) ∧ 0 < q.1 1 ∧ q.1 1 < 1 :=
  ⟨fun h => ⟨h 0, h 1⟩, fun h => Fin.forall_fin_two.2 h⟩

/-- The box of a square is the open unit square. -/
theorem mem_boxFamily_squareIntervals (q : (Fin 2 → ℝ) × ExtSimplex 0) :
    q ∈ boxFamily squareIntervals ↔ (0 < q.1 0 ∧ q.1 0 < 1) ∧ 0 < q.1 1 ∧ q.1 1 < 1 :=
  ⟨fun h => ⟨h 0, h 1⟩, fun h => Fin.forall_fin_two.2 h⟩

/-- A point of one of the intervals `[0, 1/4]`, `[3/4, 1]` lies outside the middle half. -/
theorem le_or_le_of_mem_pair {t : ℝ} (j : Fin 2) (h1 : ![0, (3 / 4 : ℝ)] j ≤ t)
    (h2 : t ≤ ![(1 / 4 : ℝ), 1] j) : t ≤ 1 / 4 ∨ 3 / 4 ≤ t := by
  fin_cases j
  · exact Or.inl h2
  · exact Or.inr h1

/-- The coordinates `(u.1 0, u.2 0, u.2 1)` determine a vector of `ℝ × ℝ^2`. -/
theorem eq_zero_of_coords {u : (Fin 1 → ℝ) × (Fin 2 → ℝ)} (h : u.1 0 = 0) (hx : u.2 0 = 0)
    (hy : u.2 1 = 0) : u = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext (Fin.forall_fin_two.2 ⟨hx, hy⟩))
  rw [Fin.fin_one_eq_zero i]
  exact h

/-- The quadric `a H^2 = X` with `a = 2` or `a = -2` is a strip. -/
theorem isCutSurface_strip {a : ℝ} (ha : a = 2 ∨ a = -2) :
    CutsOutSurface stripIntervals (foldQuadric a 0 1 0) := by
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  refine ⟨contDiff_foldQuadric _ _ _ _, ⟨2, fun x hx => ?_⟩, fun x _ => ?_,
    fun i j x hx h1 h2 w => ?_⟩
  · obtain ⟨h0, hb⟩ := hx
    obtain ⟨⟨hx0, hx1⟩, -⟩ := (mem_boxFamily_stripIntervals x.2).1 hb
    simp only [foldQuadric] at h0
    rw [abs_le]
    rcases ha with rfl | rfl <;> constructor <;> nlinarith
  · refine ⟨((0 : Fin 1 → ℝ), ![1, 0]), ?_⟩
    rw [fderiv_foldQuadric]
    simp
  · obtain rfl | rfl := Fin.exists_fin_two.1 ⟨i, rfl⟩
    · obtain ⟨u, hu, hu2⟩ := exists_fderiv_foldQuadric_eq_zero (b := 0) (e := 1) (f := 0)
        (p := (x.1, x.2.1)) ha0 (fun hH : x.1 0 = 1 / 2 => by
          have h0 := hx.1
          simp only [foldQuadric, hH] at h0
          have hX : x.2.1 0 = 1 / 2 := by linarith
          rcases le_or_le_of_mem_pair j h1 h2 with h | h <;> linarith) w
      exact ⟨u, hu, fun m _ => congrFun hu2 m⟩
    · refine ⟨((0 : Fin 1 → ℝ), ![0, w 1]), ?_, fun m hm => ?_⟩
      · rw [fderiv_foldQuadric]
        simp
      · obtain rfl : m = 1 := le_antisymm (Fin.le_last m) hm
        rfl

/-- A quadric `a H^2 + b X^2 = Y` is cut transversally in the second direction over the
intervals of a square. -/
theorem exists_cut_snd {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {p : (Fin 1 → ℝ) × (Fin 2 → ℝ)}
    (hp : foldQuadric a b 0 1 p = 0) (hy : p.2 1 ≠ 1 / 2) (w : Fin 2 → ℝ) :
    ∃ u : (Fin 1 → ℝ) × (Fin 2 → ℝ),
      fderiv ℝ (foldQuadric a b 0 1) p u = 0 ∧ u.2 1 = w 1 := by
  by_cases hH : p.1 0 = 1 / 2
  · have hX : 2 * b * (p.2 0 - 1 / 2) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero hb) fun hX => hy ?_
      simp only [foldQuadric, hH, hX] at hp
      linarith
    refine ⟨((0 : Fin 1 → ℝ), ![w 1 / (2 * b * (p.2 0 - 1 / 2)), w 1]), ?_, rfl⟩
    rw [fderiv_foldQuadric]
    show 2 * a * (p.1 0 - 1 / 2) * 0 + (2 * b * (p.2 0 - 1 / 2) - 0) *
      (w 1 / (2 * b * (p.2 0 - 1 / 2))) - 1 * w 1 = 0
    rw [sub_zero, mul_div_cancel₀ _ hX]
    ring
  · obtain ⟨u, hu, hu2⟩ := exists_fderiv_foldQuadric_eq_zero (b := b) (e := 0) (f := 1) ha hH w
    exact ⟨u, hu, congrFun hu2 1⟩

/-- A quadric `a H^2 + b X^2 = Y` that is bounded and has `H ≠ 0` over the intervals of the first
direction is a surface over a square. -/
theorem isCutSurface_square {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hbd : ∀ x ∈ levelSurface squareIntervals (foldQuadric a b 0 1), |x.1 0| ≤ 2)
    (hX : ∀ x ∈ levelSurface squareIntervals (foldQuadric a b 0 1),
      x.2.1 0 ≤ 1 / 4 ∨ 3 / 4 ≤ x.2.1 0 → x.1 0 ≠ 1 / 2) :
    CutsOutSurface squareIntervals (foldQuadric a b 0 1) := by
  refine ⟨contDiff_foldQuadric _ _ _ _, ⟨2, hbd⟩, fun x _ => ?_, fun i j x hx h1 h2 w => ?_⟩
  · refine ⟨((0 : Fin 1 → ℝ), ![0, 1]), ?_⟩
    rw [fderiv_foldQuadric]
    simp
  · obtain rfl | rfl := Fin.exists_fin_two.1 ⟨i, rfl⟩
    · obtain ⟨u, hu, hu2⟩ := exists_fderiv_foldQuadric_eq_zero (b := b) (e := 0) (f := 1)
        (p := (x.1, x.2.1)) ha (hX x hx (le_or_le_of_mem_pair j h1 h2)) w
      exact ⟨u, hu, fun m _ => congrFun hu2 m⟩
    · obtain ⟨u, hu, hu2⟩ := exists_cut_snd ha hb hx.1 (fun hY : x.2.1 1 = 1 / 2 => by
        rcases le_or_le_of_mem_pair j h1 h2 with h | h <;> linarith) w
      refine ⟨u, hu, fun m hm => ?_⟩
      obtain rfl : m = 1 := le_antisymm (Fin.le_last m) hm
      exact hu2

/-- The quadric `-2 H^2 - 18 X^2 = Y` is a cap. -/
theorem isCutSurface_cap : CutsOutSurface squareIntervals (foldQuadric (-2) (-18) 0 1) := by
  refine isCutSurface_square (by norm_num) (by norm_num) (fun x hx => ?_) fun x hx hx0 hH => ?_
  · obtain ⟨h0, hb⟩ := hx
    obtain ⟨-, hy0, hy1⟩ := (mem_boxFamily_squareIntervals x.2).1 hb
    simp only [foldQuadric] at h0
    rw [abs_le]
    constructor <;> nlinarith
  · obtain ⟨h0, hb⟩ := hx
    obtain ⟨-, hy0, hy1⟩ := (mem_boxFamily_squareIntervals x.2).1 hb
    simp only [foldQuadric, hH] at h0
    rcases hx0 with h | h <;> nlinarith

/-- The quadric `-16 H^2 + 16 X^2 = Y` is a saddle. -/
theorem isCutSurface_saddle : CutsOutSurface squareIntervals (foldQuadric (-16) 16 0 1) := by
  refine isCutSurface_square (by norm_num) (by norm_num) (fun x hx => ?_) fun x hx hx0 hH => ?_
  · obtain ⟨h0, hb⟩ := hx
    obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := (mem_boxFamily_squareIntervals x.2).1 hb
    simp only [foldQuadric] at h0
    rw [abs_le]
    constructor <;> nlinarith
  · obtain ⟨h0, hb⟩ := hx
    obtain ⟨-, hy0, hy1⟩ := (mem_boxFamily_squareIntervals x.2).1 hb
    simp only [foldQuadric, hH] at h0
    rcases hx0 with h | h <;> nlinarith

/-! ### The linear maps -/

/-- The share of the turning of a strip done at the height `h`: `0` for `h ≤ 1/4`, `1` for
`h ≥ 3/4`, increasing linearly in between. -/
noncomputable def stripTurn (h : ℝ) : ℝ := max 0 (min 1 (2 * h - 1 / 2))

/-- The factor of `dh` in the coordinate along a strip: `|2 - 4 h|`, bounded below by `1`. Where
`|2 - 4 h| ≥ 1` the coordinate is the box coordinate up to sign. -/
noncomputable def stripSpeed (h : ℝ) : ℝ := max |2 - 4 * h| 1

/-- The share of turning is continuous. -/
theorem continuous_stripTurn : Continuous stripTurn := by
  unfold stripTurn
  fun_prop

/-- The speed is continuous. -/
theorem continuous_stripSpeed : Continuous stripSpeed := by
  unfold stripSpeed
  fun_prop

/-- The speed is positive. -/
theorem stripSpeed_pos (h : ℝ) : 0 < stripSpeed h :=
  zero_lt_one.trans_le (le_max_right _ _)

/-- The pair of the coordinate `w dh` along a strip and the coordinate `dy` across it, turned
counterclockwise by the angle `θ`. -/
noncomputable def stripForm (θ w : ℝ) :
    ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := WithLp.toLp 2 ![Real.cos θ * (w * u.1 0) - Real.sin θ * u.2 1,
    Real.sin θ * (w * u.1 0) + Real.cos θ * u.2 1]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c u := by
    ext i
    fin_cases i <;> simp <;> ring

/-- The coordinates `(dx, dh)`. -/
def flatForm : ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := WithLp.toLp 2 ![u.2 0, u.1 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c u := by
    ext i
    fin_cases i <;> simp

/-- The turned coordinates are injective on the tangent planes of a strip. -/
theorem stripForm_eq_zero {a θ w : ℝ} (hw : w ≠ 0) {p u : (Fin 1 → ℝ) × (Fin 2 → ℝ)}
    (hu : fderiv ℝ (foldQuadric a 0 1 0) p u = 0) (h : stripForm θ w u = 0) : u = 0 := by
  have h0 : Real.cos θ * (w * u.1 0) - Real.sin θ * u.2 1 = 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 : Real.sin θ * (w * u.1 0) + Real.cos θ * u.2 1 = 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  have hc := Real.sin_sq_add_cos_sq θ
  have hh : w * u.1 0 = 0 := by
    linear_combination Real.cos θ * h0 + Real.sin θ * h1 - (w * u.1 0) * hc
  have hy : u.2 1 = 0 := by
    linear_combination Real.cos θ * h1 - Real.sin θ * h0 - u.2 1 * hc
  have hh0 : u.1 0 = 0 := (mul_eq_zero.1 hh).resolve_left hw
  rw [fderiv_foldQuadric, hh0, hy] at hu
  exact eq_zero_of_coords hh0 (by linarith) hy

/-- The coordinates `(dx, dh)` are injective on the tangent planes of a quadric with `f = 1`. -/
theorem flatForm_eq_zero {a b : ℝ} {p u : (Fin 1 → ℝ) × (Fin 2 → ℝ)}
    (hu : fderiv ℝ (foldQuadric a b 0 1) p u = 0) (h : flatForm u = 0) : u = 0 := by
  have h0 : u.2 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 : u.1 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  rw [fderiv_foldQuadric, h0, h1] at hu
  exact eq_zero_of_coords h1 h0 (by linarith)

/-- The turned coordinates depend continuously on the point and the vector. -/
theorem continuous_stripForm {M : Set (Total 1 2 0)} {θ w : ℝ → ℝ} (hθ : Continuous θ)
    (hw : Continuous w) :
    Continuous fun p : M × ((Fin 1 → ℝ) × (Fin 2 → ℝ)) =>
      stripForm (θ (p.1.1.1 0)) (w (p.1.1.1 0)) p.2 := by
  have hh : Continuous fun p : M × ((Fin 1 → ℝ) × (Fin 2 → ℝ)) => p.1.1.1 0 :=
    (continuous_apply 0).comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
  have hc := Real.continuous_cos.comp (hθ.comp hh)
  have hs := Real.continuous_sin.comp (hθ.comp hh)
  have hwh := hw.comp hh
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (hc.mul (hwh.mul (by fun_prop))).sub (hs.mul (by fun_prop))
  · exact (hs.mul (hwh.mul (by fun_prop))).add (hc.mul (by fun_prop))

/-- The coordinates `(dx, dh)` depend continuously on the vector. -/
theorem continuous_flatForm {M : Set (Total 1 2 0)} :
    Continuous fun p : M × ((Fin 1 → ℝ) × (Fin 2 → ℝ)) => flatForm p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The open unit square. -/
abbrev openSquare : Type :=
  {t : Fin 2 → ℝ // (0 < t 0 ∧ t 0 < 1) ∧ 0 < t 1 ∧ t 1 < 1}

/-- The box coordinates of a point of a surface over a square. -/
def squareCoord {G : (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ} (x : levelSurface squareIntervals G) :
    openSquare :=
  ⟨x.1.2.1, (mem_boxFamily_squareIntervals x.1.2).1 x.2.2⟩

/-- A framing of the square, applied after the coordinates `(dx, dh)`. -/
noncomputable def framedFlatForm (F : C(openSquare, Matrix.GeneralLinearGroup (Fin 2) ℝ))
    (t : openSquare) : ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin (F t : Matrix (Fin 2) (Fin 2) ℝ)).comp flatForm

/-- A framing of the square keeps the coordinates injective on the tangent planes. -/
theorem framedFlatForm_eq_zero (F : C(openSquare, Matrix.GeneralLinearGroup (Fin 2) ℝ))
    {t : openSquare} {a b : ℝ} {p u : (Fin 1 → ℝ) × (Fin 2 → ℝ)}
    (hu : fderiv ℝ (foldQuadric a b 0 1) p u = 0) (h : framedFlatForm F t u = 0) : u = 0 := by
  refine flatForm_eq_zero hu ?_
  have h' : (F t : Matrix (Fin 2) (Fin 2) ℝ).mulVec (WithLp.ofLp (flatForm u)) = 0 :=
    congrArg WithLp.ofLp h
  have h2 := congrArg ((↑(F t)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ).mulVec) h'
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
  exact congrArg (WithLp.toLp 2) h2

/-- The coordinates of a framing of the square depend continuously on the point and the vector. -/
theorem continuous_framedFlatForm (F : C(openSquare, Matrix.GeneralLinearGroup (Fin 2) ℝ))
    {G : (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ} :
    Continuous fun p : levelSurface squareIntervals G × ((Fin 1 → ℝ) × (Fin 2 → ℝ)) =>
      framedFlatForm F (squareCoord p.1) p.2 := by
  have ht : Continuous fun p : levelSurface squareIntervals G × ((Fin 1 → ℝ) × (Fin 2 → ℝ)) =>
      squareCoord p.1 :=
    (continuous_fst.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  exact (PiLp.continuous_toLp 2 _).comp
    ((Units.continuous_val.comp (F.continuous.comp ht)).matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp continuous_flatForm))

end HigherBord
