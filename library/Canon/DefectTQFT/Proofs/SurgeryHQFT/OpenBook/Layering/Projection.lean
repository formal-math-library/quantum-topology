/-
The projection of a tetrahedron along two opposite edges.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Paste

/-!
# The projection of a tetrahedron to a square

With its vertices placed in turn at the corners of a square a tetrahedron has two lower faces,
whose common edge is one diagonal, and two upper faces, whose common edge is the other.  The
weights say in which ratio the diagonals of the quadrilateral under the tetrahedron cut each other,
so that affine maps of tetrahedra onto convex quadrilaterals factor through the projection.  A
point is known from its projection and its level between the faces; the level is the share of
the harmonic weights of the two diagonals, which is smooth wherever the projection is inside.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Ratios`: the weights.
* `DefectTQFT.SurgeryHQFT.OpenBook.proj`, `DefectTQFT.SurgeryHQFT.OpenBook.level`.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.eq_of_proj_eq`, `exists_proj_eq`, `exists_level_eq`: these are
  coordinates.
-/

open Set Function Filter Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

/-- The square with the corners on the axes at the distance `1`. -/
abbrev Square : Type := {x : ℝ × ℝ // |x.1| + |x.2| ≤ 1}

/-- The points inside the square. -/
def innerSquare : Set Square :=
  {x | |x.1.1| + |x.1.2| < 1}

/-- The ratios in which the diagonals `0 2` and `1 3` of a quadrilateral cut each other. -/
structure Ratios where
  /-- The coefficient of a corner in the point where the diagonals cut. -/
  coeff : Fin 4 → ℝ
  pos : ∀ i, 0 < coeff i
  sum₀ : coeff 0 + coeff 2 = 1
  sum₁ : coeff 1 + coeff 3 = 1

variable (ρ : Equiv.Perm (Fin 4)) (c : Ratios) (y : stdSimplex ℝ (Fin 4))

/-- The coordinate at the corner `i` in the units of the cutting point. -/
def scaled (i : Fin 4) : ℝ :=
  y (ρ i) / c.coeff i

theorem scaled_nonneg (i : Fin 4) : 0 ≤ scaled ρ c y i :=
  div_nonneg (y.2.1 _) (c.pos i).le

theorem continuous_scaled (i : Fin 4) : Continuous fun y => scaled ρ c y i :=
  ((continuous_apply (ρ i)).comp continuous_subtype_val).div_const _

theorem scaled_eq_zero_iff {i : Fin 4} : scaled ρ c y i = 0 ↔ y (ρ i) = 0 := by
  simp [scaled, (c.pos i).ne']

theorem coeff_mul_scaled (i : Fin 4) : c.coeff i * scaled ρ c y i = y (ρ i) :=
  mul_div_cancel₀ _ (c.pos i).ne'

/-- The weight of the lower diagonal: zero on the two lower faces. -/
def lowWeight : ℝ :=
  min (scaled ρ c y 0) (scaled ρ c y 2)

/-- The weight of the upper diagonal: zero on the two upper faces. -/
def highWeight : ℝ :=
  min (scaled ρ c y 1) (scaled ρ c y 3)

theorem lowWeight_nonneg : 0 ≤ lowWeight ρ c y :=
  le_min (scaled_nonneg ρ c y _) (scaled_nonneg ρ c y _)

theorem highWeight_nonneg : 0 ≤ highWeight ρ c y :=
  le_min (scaled_nonneg ρ c y _) (scaled_nonneg ρ c y _)

theorem sum_perm : y (ρ 0) + y (ρ 1) + y (ρ 2) + y (ρ 3) = 1 := by
  have h := y.2.2
  rw [← Equiv.sum_comp ρ, Fin.sum_univ_four] at h
  exact h

/-- A difference measured by the coefficient of the side on which it lies. -/
def sided (a b s : ℝ) : ℝ :=
  a * max s 0 + b * min s 0

theorem continuous_sided (a b : ℝ) : Continuous (sided a b) := by
  unfold sided
  fun_prop

theorem abs_sided {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |sided a b s| = a * max s 0 - b * min s 0 := by
  rcases le_total s 0 with h | h
  · rw [sided, max_eq_right h, min_eq_left h, mul_zero, zero_add, zero_sub, abs_of_nonpos]
    exact mul_nonpos_of_nonneg_of_nonpos hb.le h
  · rw [sided, max_eq_left h, min_eq_right h, mul_zero, add_zero, sub_zero,
      abs_of_nonneg (mul_nonneg ha.le h)]

theorem sided_injective {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Injective (sided a b) := by
  have : StrictMono (sided a b) := fun s t hst => by
    rcases le_total t 0 with ht | ht
    · rw [sided, sided, max_eq_right ht, min_eq_left ht, max_eq_right (hst.le.trans ht),
        min_eq_left (hst.le.trans ht)]
      gcongr
    rcases le_total s 0 with hs | hs
    · rw [sided, sided, max_eq_right hs, min_eq_left hs, max_eq_left ht, min_eq_right ht]
      rcases lt_or_eq_of_le hs with hs' | rfl
      · nlinarith [mul_neg_of_pos_of_neg hb hs']
      · nlinarith [mul_pos ha hst]
    · rw [sided, sided, max_eq_left hs, min_eq_right hs, max_eq_left ht, min_eq_right ht]
      gcongr
  exact this.injective

theorem abs_add_abs_proj :
    |sided (c.coeff 1) (c.coeff 3) (scaled ρ c y 1 - scaled ρ c y 3)| +
        |sided (c.coeff 2) (c.coeff 0) (scaled ρ c y 2 - scaled ρ c y 0)| =
      1 - (lowWeight ρ c y + highWeight ρ c y) := by
  have h := sum_perm ρ y
  rw [← coeff_mul_scaled ρ c y 0, ← coeff_mul_scaled ρ c y 1, ← coeff_mul_scaled ρ c y 2,
    ← coeff_mul_scaled ρ c y 3] at h
  rw [abs_sided (c.pos _) (c.pos _), abs_sided (c.pos _) (c.pos _), lowWeight, highWeight]
  set u := scaled ρ c y
  rw [show c.coeff 2 = 1 - c.coeff 0 by linarith [c.sum₀],
    show c.coeff 3 = 1 - c.coeff 1 by linarith [c.sum₁]] at h ⊢
  rcases le_total (u 1) (u 3) with a | a <;> rcases le_total (u 2) (u 0) with b | b <;>
    simp [a, b] <;> linarith

/-- The projection along the edges of the two diagonals. -/
def proj : Square :=
  ⟨(sided (c.coeff 1) (c.coeff 3) (scaled ρ c y 1 - scaled ρ c y 3),
      sided (c.coeff 2) (c.coeff 0) (scaled ρ c y 2 - scaled ρ c y 0)), by
    linarith [abs_add_abs_proj ρ c y, lowWeight_nonneg ρ c y, highWeight_nonneg ρ c y]⟩

theorem continuous_proj : Continuous (proj ρ c) :=
  (((continuous_sided _ _).comp ((continuous_scaled ρ c 1).sub (continuous_scaled ρ c 3))).prodMk
    ((continuous_sided _ _).comp
      ((continuous_scaled ρ c 2).sub (continuous_scaled ρ c 0)))).subtype_mk _

theorem proj_mem_innerSquare :
    proj ρ c y ∈ innerSquare ↔ 0 < lowWeight ρ c y + highWeight ρ c y := by
  simp only [innerSquare, Set.mem_ofPred_eq, proj, abs_add_abs_proj]
  constructor <;> intro h <;> linarith

/-- The harmonic weight of two numbers: their product over their sum. -/
def harmonic (a b : ℝ) : ℝ :=
  a * b / (a + b)

theorem harmonic_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ harmonic a b :=
  div_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)

theorem harmonic_le_left {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : harmonic a b ≤ a :=
  div_le_of_le_mul₀ (add_nonneg ha hb) ha (by nlinarith)

theorem harmonic_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < harmonic a b :=
  div_pos (mul_pos ha hb) (add_pos ha hb)

theorem harmonic_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    harmonic a b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    exact (harmonic_pos (ha.lt_of_ne' hne.1) (hb.lt_of_ne' hne.2)).ne' h
  · rintro (rfl | rfl) <;> simp [harmonic]

/-- Moving both numbers up by the same amount moves their harmonic weight up. -/
theorem harmonic_lt {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a < a') (hb' : b < b') :
    harmonic a b < harmonic a' b' := by
  rcases ha.eq_or_lt' with rfl | ha₀
  · simpa [harmonic] using harmonic_pos ha' (hb.trans_lt hb')
  rcases hb.eq_or_lt' with rfl | hb₀
  · simpa [harmonic] using harmonic_pos (ha.trans_lt ha') hb'
  rw [harmonic, harmonic, div_lt_div_iff₀ (add_pos ha₀ hb₀) (by linarith)]
  nlinarith [mul_pos (mul_pos ha₀ (ha₀.trans ha')) (sub_pos.2 hb'),
    mul_pos (mul_pos hb₀ (hb₀.trans hb')) (sub_pos.2 ha')]

theorem continuous_harmonic : Continuous fun x : {x : ℝ × ℝ // 0 ≤ x.1 ∧ 0 ≤ x.2} =>
    harmonic x.1.1 x.1.2 := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases h : x.1.1 + x.1.2 = 0
  · have h₁ : x.1.1 = 0 := by linarith [x.2.1, x.2.2]
    have hf : Continuous fun x : {x : ℝ × ℝ // 0 ≤ x.1 ∧ 0 ≤ x.2} => x.1.1 := by fun_prop
    show Tendsto _ (𝓝 x) (𝓝 (harmonic x.1.1 x.1.2))
    rw [h₁, harmonic, zero_mul, zero_div]
    refine squeeze_zero (fun z => harmonic_nonneg z.2.1 z.2.2)
      (fun z => harmonic_le_left z.2.1 z.2.2) ?_
    simpa [h₁] using hf.tendsto x
  · unfold harmonic
    exact ContinuousAt.div (by fun_prop) (by fun_prop) h

/-- The harmonic weight of the lower diagonal. -/
def lowLevel : ℝ :=
  harmonic (y (ρ 0)) (y (ρ 2))

/-- The harmonic weight of the upper diagonal. -/
def highLevel : ℝ :=
  harmonic (y (ρ 1)) (y (ρ 3))

theorem continuous_lowLevel : Continuous (lowLevel ρ) :=
  continuous_harmonic.comp (f := fun y : stdSimplex ℝ (Fin 4) =>
    (⟨(y (ρ 0), y (ρ 2)), y.2.1 _, y.2.1 _⟩ : {x : ℝ × ℝ // 0 ≤ x.1 ∧ 0 ≤ x.2}))
    (Continuous.subtype_mk (((continuous_apply (ρ 0)).comp continuous_subtype_val).prodMk
      ((continuous_apply (ρ 2)).comp continuous_subtype_val)) _)

theorem continuous_highLevel : Continuous (highLevel ρ) :=
  continuous_harmonic.comp (f := fun y : stdSimplex ℝ (Fin 4) =>
    (⟨(y (ρ 1), y (ρ 3)), y.2.1 _, y.2.1 _⟩ : {x : ℝ × ℝ // 0 ≤ x.1 ∧ 0 ≤ x.2}))
    (Continuous.subtype_mk (((continuous_apply (ρ 1)).comp continuous_subtype_val).prodMk
      ((continuous_apply (ρ 3)).comp continuous_subtype_val)) _)

theorem lowLevel_eq_zero_iff : lowLevel ρ y = 0 ↔ lowWeight ρ c y = 0 := by
  refine (harmonic_eq_zero_iff (a := y (ρ 0)) (b := y (ρ 2)) (y.2.1 _) (y.2.1 _)).trans ?_
  rw [lowWeight, ← coeff_mul_scaled ρ c y 0, ← coeff_mul_scaled ρ c y 2]
  simp only [mul_eq_zero, (c.pos _).ne', false_or]
  constructor
  · rintro (h | h) <;> simp [h, scaled_nonneg]
  · intro h
    exact (min_choice _ _).imp (fun e => e.symm.trans h) fun e => e.symm.trans h

theorem highLevel_eq_zero_iff : highLevel ρ y = 0 ↔ highWeight ρ c y = 0 := by
  refine (harmonic_eq_zero_iff (a := y (ρ 1)) (b := y (ρ 3)) (y.2.1 _) (y.2.1 _)).trans ?_
  rw [highWeight, ← coeff_mul_scaled ρ c y 1, ← coeff_mul_scaled ρ c y 3]
  simp only [mul_eq_zero, (c.pos _).ne', false_or]
  constructor
  · rintro (h | h) <;> simp [h, scaled_nonneg]
  · intro h
    exact (min_choice _ _).imp (fun e => e.symm.trans h) fun e => e.symm.trans h

/-- The height in the fibre of the projection: zero below and one above. -/
def level : ℝ :=
  lowLevel ρ y / (lowLevel ρ y + highLevel ρ y)

theorem lowLevel_nonneg : 0 ≤ lowLevel ρ y :=
  harmonic_nonneg (y.2.1 _) (y.2.1 _)

theorem highLevel_nonneg : 0 ≤ highLevel ρ y :=
  harmonic_nonneg (y.2.1 _) (y.2.1 _)

theorem level_mem : level ρ y ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (lowLevel_nonneg ρ y) (add_nonneg (lowLevel_nonneg ρ y) (highLevel_nonneg ρ y)),
    div_le_one_of_le₀ (le_add_of_nonneg_right (highLevel_nonneg ρ y))
      (add_nonneg (lowLevel_nonneg ρ y) (highLevel_nonneg ρ y))⟩

theorem levels_pos (h : proj ρ c y ∈ innerSquare) : 0 < lowLevel ρ y + highLevel ρ y := by
  refine lt_of_le_of_ne (add_nonneg (lowLevel_nonneg ρ y) (highLevel_nonneg ρ y)) fun e => ?_
  have e₀ := (lowLevel_eq_zero_iff ρ c y).1
    (by linarith [lowLevel_nonneg ρ y, highLevel_nonneg ρ y])
  have e₁ := (highLevel_eq_zero_iff ρ c y).1
    (by linarith [lowLevel_nonneg ρ y, highLevel_nonneg ρ y])
  have := (proj_mem_innerSquare ρ c y).1 h
  linarith

theorem level_eq_zero_iff (h : proj ρ c y ∈ innerSquare) :
    level ρ y = 0 ↔ lowWeight ρ c y = 0 := by
  rw [level, div_eq_zero_iff, lowLevel_eq_zero_iff ρ c, or_iff_left (levels_pos ρ c y h).ne']

theorem level_eq_one_iff (h : proj ρ c y ∈ innerSquare) :
    level ρ y = 1 ↔ highWeight ρ c y = 0 := by
  rw [level, div_eq_one_iff_eq (levels_pos ρ c y h).ne', left_eq_add, highLevel_eq_zero_iff ρ c]

theorem continuousAt_level (h : proj ρ c y ∈ innerSquare) : ContinuousAt (level ρ) y :=
  (continuous_lowLevel ρ).continuousAt.div
    ((continuous_lowLevel ρ).add (continuous_highLevel ρ)).continuousAt (levels_pos ρ c y h).ne'

/-- **A point of the tetrahedron is known from its projection and its level.** -/
theorem eq_of_proj_eq {y' : stdSimplex ℝ (Fin 4)} (h : proj ρ c y = proj ρ c y')
    (hpos : proj ρ c y ∈ innerSquare) (hl : level ρ y = level ρ y') : y = y' := by
  have e := congrArg Subtype.val h
  simp only [proj, Prod.mk.injEq] at e
  have e₁ := sided_injective (c.pos _) (c.pos _) e.1
  have e₂ := sided_injective (c.pos _) (c.pos _) e.2
  have hM : lowWeight ρ c y + highWeight ρ c y = lowWeight ρ c y' + highWeight ρ c y' := by
    have := abs_add_abs_proj ρ c y
    rw [e₁, e₂, abs_add_abs_proj] at this
    linarith
  set s := lowWeight ρ c y' - lowWeight ρ c y with hs
  have shift : scaled ρ c y' 0 = scaled ρ c y 0 + s ∧ scaled ρ c y' 2 = scaled ρ c y 2 + s ∧
      scaled ρ c y' 1 = scaled ρ c y 1 - s ∧ scaled ρ c y' 3 = scaled ρ c y 3 - s := by
    simp only [lowWeight, highWeight] at hs hM
    rcases le_total (scaled ρ c y 0) (scaled ρ c y 2) with a | a <;>
    rcases le_total (scaled ρ c y 1) (scaled ρ c y 3) with b | b <;>
    rcases le_total (scaled ρ c y' 0) (scaled ρ c y' 2) with a' | a' <;>
    rcases le_total (scaled ρ c y' 1) (scaled ρ c y' 3) with b' | b' <;>
    simp [a, b, a', b'] at hs hM <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨h₀, h₂, h₁, h₃⟩ := shift
  have hco : ∀ i, y (ρ i) = c.coeff i * scaled ρ c y i ∧
      y' (ρ i) = c.coeff i * scaled ρ c y' i := fun i =>
    ⟨(coeff_mul_scaled ρ c y i).symm, (coeff_mul_scaled ρ c y' i).symm⟩
  have hpos' : proj ρ c y' ∈ innerSquare := h ▸ hpos
  rcases lt_trichotomy s 0 with hneg | h0 | hs0
  · have hL : lowLevel ρ y' < lowLevel ρ y := by
      refine harmonic_lt (y'.2.1 _) (y'.2.1 _) ?_ ?_ <;>
        rw [(hco _).1, (hco _).2] <;> gcongr <;> first | exact c.pos _ | linarith
    have hH : highLevel ρ y < highLevel ρ y' := by
      refine harmonic_lt (y.2.1 _) (y.2.1 _) ?_ ?_ <;>
        rw [(hco _).1, (hco _).2] <;> gcongr <;> first | exact c.pos _ | linarith
    simp only [level] at hl
    rw [div_eq_div_iff (levels_pos ρ c y hpos).ne' (levels_pos ρ c y' hpos').ne'] at hl
    nlinarith [lowLevel_nonneg ρ y', highLevel_nonneg ρ y]
  · refine stdSimplex.ext (funext fun i => ?_)
    obtain ⟨i, rfl⟩ := ρ.surjective i
    rw [(hco i).1, (hco i).2]
    congr 1
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  · have hL : lowLevel ρ y < lowLevel ρ y' := by
      refine harmonic_lt (y.2.1 _) (y.2.1 _) ?_ ?_ <;>
        rw [(hco _).1, (hco _).2] <;> gcongr <;> first | exact c.pos _ | linarith
    have hH : highLevel ρ y' < highLevel ρ y := by
      refine harmonic_lt (y'.2.1 _) (y'.2.1 _) ?_ ?_ <;>
        rw [(hco _).1, (hco _).2] <;> gcongr <;> first | exact c.pos _ | linarith
    simp only [level] at hl
    rw [div_eq_div_iff (levels_pos ρ c y hpos).ne' (levels_pos ρ c y' hpos').ne'] at hl
    nlinarith [lowLevel_nonneg ρ y, highLevel_nonneg ρ y']

/-- The point over `x` whose weight of the lower diagonal is the share `s` of the largest one. -/
def lift (x : Square) (s : Icc (0 : ℝ) 1) : stdSimplex ℝ (Fin 4) :=
  let μ := 1 - |x.1.1| - |x.1.2|
  let v : Fin 4 → ℝ := ![c.coeff 0 * (s * μ) + max (-x.1.2) 0,
    c.coeff 1 * ((1 - s) * μ) + max x.1.1 0, c.coeff 2 * (s * μ) + max x.1.2 0,
    c.coeff 3 * ((1 - s) * μ) + max (-x.1.1) 0]
  ⟨fun i => v (ρ.symm i), fun i => by
      have hμ : 0 ≤ μ := by linarith [x.2]
      have hs := s.2
      have key : ∀ j, 0 ≤ v j := fun j => by
        have hA := mul_nonneg (c.pos j).le (mul_nonneg hs.1 hμ)
        have hB := mul_nonneg (c.pos j).le (mul_nonneg (sub_nonneg.2 hs.2) hμ)
        fin_cases j
        exacts [add_nonneg hA (le_max_right _ _), add_nonneg hB (le_max_right _ _),
          add_nonneg hA (le_max_right _ _), add_nonneg hB (le_max_right _ _)]
      exact key _, by
      rw [ρ.symm.sum_comp v]
      have h₀ := c.sum₀
      have h₁ := c.sum₁
      simp only [v, μ, Fin.sum_univ_four]
      have ha : max x.1.1 0 + max (-x.1.1) 0 = |x.1.1| := by
        rcases le_total x.1.1 0 with a | a <;> simp [a, abs_of_nonpos, abs_of_nonneg]
      have hb : max (-x.1.2) 0 + max x.1.2 0 = |x.1.2| := by
        rcases le_total x.1.2 0 with a | a <;> simp [a, abs_of_nonpos, abs_of_nonneg]
      simp only [Matrix.cons_val]
      linear_combination ha + hb + (s : ℝ) * (1 - |x.1.1| - |x.1.2|) * h₀ +
        (1 - (s : ℝ)) * (1 - |x.1.1| - |x.1.2|) * h₁⟩

theorem continuous_lift (x : Square) : Continuous (lift ρ c x) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  generalize ρ.symm i = j
  fin_cases j <;> simp <;> fun_prop

/-- **Every share is taken over every point of the square.** -/
theorem exists_proj_eq (x : Square) (s : Icc (0 : ℝ) 1) :
    proj ρ c (lift ρ c x s) = x ∧
      lowWeight ρ c (lift ρ c x s) = s * (1 - |x.1.1| - |x.1.2|) ∧
      highWeight ρ c (lift ρ c x s) = (1 - s) * (1 - |x.1.1| - |x.1.2|) := by
  set μ := 1 - |x.1.1| - |x.1.2| with hμ
  have hy : ∀ j, scaled ρ c (lift ρ c x s) j =
      (![s * μ + max (-x.1.2) 0 / c.coeff 0, (1 - s) * μ + max x.1.1 0 / c.coeff 1,
        s * μ + max x.1.2 0 / c.coeff 2, (1 - s) * μ + max (-x.1.1) 0 / c.coeff 3] :
          Fin 4 → ℝ) j := fun j => by
    have := (c.pos j).ne'
    show (lift ρ c x s).1 (ρ j) / _ = _
    simp only [lift, ρ.symm_apply_apply]
    fin_cases j <;> simp [hμ] at this ⊢ <;> field_simp
  refine ⟨Subtype.ext (Prod.ext ?_ ?_), ?_, ?_⟩
  · simp only [proj, hy, sided]
    rcases le_total x.1.1 0 with a | a
    · have : x.1.1 / c.coeff 3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg a (c.pos 3).le
      simp [a, this, neg_div, mul_div_cancel₀ _ (c.pos 3).ne']
    · have : 0 ≤ x.1.1 / c.coeff 1 := div_nonneg a (c.pos 1).le
      simp [a, this, mul_div_cancel₀ _ (c.pos 1).ne']
  · simp only [proj, hy, sided]
    rcases le_total x.1.2 0 with a | a
    · have : x.1.2 / c.coeff 0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg a (c.pos 0).le
      simp [a, this, neg_div, mul_div_cancel₀ _ (c.pos 0).ne']
    · have : 0 ≤ x.1.2 / c.coeff 2 := div_nonneg a (c.pos 2).le
      simp [a, this, mul_div_cancel₀ _ (c.pos 2).ne']
  · simp only [lowWeight, hy]
    rcases le_total x.1.2 0 with a | a <;> simp [a, div_nonneg, (c.pos _).le]
  · simp only [highWeight, hy]
    rcases le_total x.1.1 0 with a | a <;> simp [a, div_nonneg, (c.pos _).le]

/-- **Every level is taken over every point inside the square.** -/
theorem exists_level_eq {x : Square} (hx : x ∈ innerSquare) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ y, proj ρ c y = x ∧ level ρ y = s := by
  set F : ℝ → ℝ := fun r => level ρ (lift ρ c x (projIcc 0 1 zero_le_one r)) with hF
  have hcont : ContinuousOn F (Icc 0 1) := fun r _ =>
    ((continuousAt_level ρ c _ (by rwa [Function.comp_apply, (exists_proj_eq ρ c x _).1])).comp
      ((continuous_lift ρ c x).comp continuous_projIcc).continuousAt).continuousWithinAt
  have hmem := fun r => show proj ρ c (lift ρ c x (projIcc 0 1 zero_le_one r)) ∈ innerSquare by
    rwa [(exists_proj_eq ρ c x _).1]
  have h₀ : F 0 = 0 := by
    rw [hF, (level_eq_zero_iff ρ c _ (hmem 0)), (exists_proj_eq ρ c x _).2.1]
    simp
  have h₁ : F 1 = 1 := by
    rw [hF, (level_eq_one_iff ρ c _ (hmem 1)), (exists_proj_eq ρ c x _).2.2]
    simp
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc zero_le_one hcont (show s ∈ Icc (F 0) (F 1) by
    rwa [h₀, h₁])
  exact ⟨_, (exists_proj_eq ρ c x _).1, hr⟩

/-- The lower face of a flip, `true` for the second one. -/
def lowerFace (b : Bool) : Fin 4 :=
  ρ (bif b then 2 else 0)

/-- The upper face of a flip, `true` for the second one. -/
def upperFace (b : Bool) : Fin 4 :=
  ρ (bif b then 3 else 1)

theorem exists_lowerFace (h : lowWeight ρ c y = 0) :
    ∃ b q, stdSimplex.map (lowerFace ρ b).succAbove q = y := by
  rcases min_choice (scaled ρ c y 0) (scaled ρ c y 2) with e | e
  · exact ⟨false, stdSimplex.exists_map_succAbove_eq _ y ((scaled_eq_zero_iff ρ c y).1
      (e.symm.trans h))⟩
  · exact ⟨true, stdSimplex.exists_map_succAbove_eq _ y ((scaled_eq_zero_iff ρ c y).1
      (e.symm.trans h))⟩

theorem exists_upperFace (h : highWeight ρ c y = 0) :
    ∃ b q, stdSimplex.map (upperFace ρ b).succAbove q = y := by
  rcases min_choice (scaled ρ c y 1) (scaled ρ c y 3) with e | e
  · exact ⟨false, stdSimplex.exists_map_succAbove_eq _ y ((scaled_eq_zero_iff ρ c y).1
      (e.symm.trans h))⟩
  · exact ⟨true, stdSimplex.exists_map_succAbove_eq _ y ((scaled_eq_zero_iff ρ c y).1
      (e.symm.trans h))⟩

theorem eq_lowerFace_or_eq_upperFace (j : Fin 4) :
    (∃ b, j = lowerFace ρ b) ∨ ∃ b, j = upperFace ρ b := by
  obtain ⟨i, rfl⟩ := ρ.surjective j
  fin_cases i
  exacts [Or.inl ⟨false, rfl⟩, Or.inr ⟨false, rfl⟩, Or.inl ⟨true, rfl⟩, Or.inr ⟨true, rfl⟩]

theorem lowerFace_ne_upperFace (b b' : Bool) : lowerFace ρ b ≠ upperFace ρ b' := fun h => by
  have := ρ.injective h
  cases b <;> cases b' <;> simp at this

theorem lowerFace_injective : Injective (lowerFace ρ) := fun b b' h => by
  have := ρ.injective h
  cases b <;> cases b' <;> simp_all

theorem upperFace_injective : Injective (upperFace ρ) := fun b b' h => by
  have := ρ.injective h
  cases b <;> cases b' <;> simp_all

/-- The weights at an open point of a lower and of an upper face. -/
theorem weights_face {q : stdSimplex ℝ (Fin 3)} (hq : ∀ i, 0 < q i) (b : Bool) :
    (lowWeight ρ c (stdSimplex.map (lowerFace ρ b).succAbove q) = 0 ∧
      0 < highWeight ρ c (stdSimplex.map (lowerFace ρ b).succAbove q)) ∧
    (highWeight ρ c (stdSimplex.map (upperFace ρ b).succAbove q) = 0 ∧
      0 < lowWeight ρ c (stdSimplex.map (upperFace ρ b).succAbove q)) := by
  have h0 : ∀ j, scaled ρ c (stdSimplex.map (ρ j).succAbove q) j = 0 := fun j =>
    (scaled_eq_zero_iff ρ c _).2 (stdSimplex.map_succAbove_apply_self _ q)
  have h1 : ∀ j i : Fin 4, i ≠ j → 0 < stdSimplex.map j.succAbove q i := fun j i h => by
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq h
    exact (hq m).trans_eq (stdSimplex.map_succAbove_apply j q m).symm
  have hne : ∀ i j : Fin 4, i ≠ j → ρ i ≠ ρ j := fun _ _ h => ρ.injective.ne h
  have key : ∀ j i i' : Fin 4, i ≠ j → i' ≠ j →
      0 < min (scaled ρ c (stdSimplex.map (ρ j).succAbove q) i)
        (scaled ρ c (stdSimplex.map (ρ j).succAbove q) i') := fun j i i' hi hi' =>
    lt_min (div_pos (h1 _ _ (hne _ _ hi)) (c.pos i)) (div_pos (h1 _ _ (hne _ _ hi')) (c.pos i'))
  cases b
  · exact ⟨⟨le_antisymm ((min_le_left _ _).trans_eq (h0 _)) (lowWeight_nonneg ρ c _),
        key 0 1 3 (by decide) (by decide)⟩,
      le_antisymm ((min_le_left _ _).trans_eq (h0 _)) (highWeight_nonneg ρ c _),
        key 1 0 2 (by decide) (by decide)⟩
  · exact ⟨⟨le_antisymm ((min_le_right _ _).trans_eq (h0 _)) (lowWeight_nonneg ρ c _),
        key 2 1 3 (by decide) (by decide)⟩,
      le_antisymm ((min_le_right _ _).trans_eq (h0 _)) (highWeight_nonneg ρ c _),
        key 3 0 2 (by decide) (by decide)⟩

end DefectTQFT.SurgeryHQFT.OpenBook

end
