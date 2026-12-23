import Canon.Geometry.Hyperbolic.Trigonometry

noncomputable section

namespace Hyperboloid

/-- Helper lemma: the Lorentz form in coordinates, `X·X = -X₀² + X₁² + ⋯ + Xₙ²`. -/
theorem metricForm_neg_one_apply {n : ℕ} (X : Fin (n + 1) → ℝ) :
    SpaceForm.metricForm (-1) n X = -(X 0 * X 0) + ∑ i : Fin n, X i.succ * X i.succ := by
  simp [SpaceForm.metricForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ]

/-- Helper lemma: the Lorentz inner product in coordinates, `X·Y = -X₀Y₀ + X₁Y₁ + ⋯ + XₙYₙ`. -/
theorem associated_metricForm_neg_one_apply {n : ℕ} (X Y : Fin (n + 1) → ℝ) :
    QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Y =
      -(X 0 * Y 0) + ∑ i : Fin n, X i.succ * Y i.succ := by
  have h : (2 • QuadraticMap.associated (SpaceForm.metricForm (-1) n)) X Y =
      (SpaceForm.metricForm (-1) n).polarBilin X Y := by
    rw [QuadraticMap.two_nsmul_associated]
  rw [LinearMap.smul_apply, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar, metricForm_neg_one_apply, metricForm_neg_one_apply,
    metricForm_neg_one_apply, nsmul_eq_mul] at h
  simp only [Pi.add_apply] at h
  have hs : ∑ i : Fin n, (X i.succ + Y i.succ) * (X i.succ + Y i.succ) =
      ∑ i : Fin n, X i.succ * X i.succ + ∑ i : Fin n, Y i.succ * Y i.succ +
        2 * ∑ i : Fin n, X i.succ * Y i.succ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs] at h
  push_cast at h
  linear_combination h / 2

/-- Helper lemma: `X ∈ Hⁿ` exactly when `X·X = -1` and `X₀ > 0`. -/
theorem mem_quadricSheet_neg_one_iff {n : ℕ} (X : Fin (n + 1) → ℝ) :
    X ∈ SpaceForm.quadricSheet (-1) n ↔ SpaceForm.metricForm (-1) n X = -1 ∧ 0 < X 0 := by
  have h1 : (-1 : SignType) ≠ 1 := by decide
  simp only [SpaceForm.quadricSheet, Set.mem_ofPred_eq, metricForm_neg_one_apply,
    SignType.coe_neg_one, ne_eq, h1, not_false_eq_true, forall_const, sq]
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by linarith, h'⟩

/-- Helper lemma: the Lorentz inner product is symmetric, `X·Y = Y·X`. -/
theorem associated_metricForm_neg_one_comm {n : ℕ} (X Y : Fin (n + 1) → ℝ) :
    QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Y =
      QuadraticMap.associated (SpaceForm.metricForm (-1) n) Y X := by
  rw [associated_metricForm_neg_one_apply, associated_metricForm_neg_one_apply]
  simp only [mul_comm]

/-- The normal orientation of `Y^⊥` in the source is the one determined by `Y`; here it is
rendered as the half-space `positiveSide Y = {X ∈ Hⁿ | X·Y > 0}`. This compares the two: from
any point `X₀` of `Y^⊥`, the unit-speed geodesic `t ↦ cosh t · X₀ + (sinh t / √(Y·Y)) · Y` of
`Hⁿ`, whose initial velocity is the unit normal `Y / ‖Y‖`, lies in `positiveSide Y` for every
`t > 0`. So `positiveSide Y` is the side of `Y^⊥` into which `Y` points.
See more: thurston-gt3m-notes, §2.6, unnumbered, p. 18. -/
theorem geodesic_mem_positiveSide {n : ℕ}
    (Y : {Y : Fin (n + 1) → ℝ // 0 < SpaceForm.metricForm (-1) n Y})
    {X₀ : Fin (n + 1) → ℝ} (hX₀ : X₀ ∈ perpHyperplane Y) {t : ℝ} (ht : 0 < t) :
    Real.cosh t • X₀ + (Real.sinh t /
        √(QuadraticMap.associated (SpaceForm.metricForm (-1) n) Y Y)) • (Y : Fin (n + 1) → ℝ) ∈
      positiveSide Y := by
  obtain ⟨Y, hY⟩ := Y
  obtain ⟨hH, hXY⟩ := hX₀
  simp only at hXY ⊢
  set B := QuadraticMap.associated (SpaceForm.metricForm (-1) n) with hBdef
  have hBY : B Y Y = SpaceForm.metricForm (-1) n Y :=
    QuadraticMap.associated_eq_self_apply ℝ _ Y
  rw [hBY]
  set q := SpaceForm.metricForm (-1) n Y with hq
  set s := √q with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hY
  have hss : s * s = q := Real.mul_self_sqrt hY.le
  have hYX : B Y X₀ = 0 := by rw [associated_metricForm_neg_one_comm]; exact hXY
  obtain ⟨hQX, hX0⟩ := (mem_quadricSheet_neg_one_iff X₀).1 hH
  have hBX : B X₀ X₀ = -1 := by
    rw [hBdef, QuadraticMap.associated_eq_self_apply]; exact hQX
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht
  have hch := Real.cosh_sq t
  set Z := Real.cosh t • X₀ + (Real.sinh t / s) • Y with hZ
  have hZY : B Z Y = Real.sinh t * s := by
    rw [hZ, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hXY, hBY, smul_eq_mul, smul_eq_mul, ← hss, mul_zero, zero_add,
      div_mul_eq_mul_div, mul_div_assoc, mul_self_div_self]
  refine ⟨(mem_quadricSheet_neg_one_iff Z).2 ⟨?_, ?_⟩, ?_⟩
  · rw [← QuadraticMap.associated_eq_self_apply ℝ, ← hBdef, hZ]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hBX, hXY, hYX, hBY, ← hss]
    field_simp
    nlinarith [hch]
  ·
    rw [associated_metricForm_neg_one_apply] at hXY
    rw [metricForm_neg_one_apply] at hQX hq
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => X₀ i.succ)
      (fun i : Fin n => Y i.succ)
    simp only [sq] at hCS
    set Sxx := ∑ i : Fin n, X₀ i.succ * X₀ i.succ
    set Syy := ∑ i : Fin n, Y i.succ * Y i.succ
    set Sxy := ∑ i : Fin n, X₀ i.succ * Y i.succ
    have hSxy : Sxy = X₀ 0 * Y 0 := by linarith
    have hSxx : Sxx = X₀ 0 * X₀ 0 - 1 := by linarith
    rw [hSxy, hSxx] at hCS
    have hsq : Y 0 * Y 0 ≤ (X₀ 0 * s) * (X₀ 0 * s) := by
      have : (X₀ 0 * s) * (X₀ 0 * s) = X₀ 0 * X₀ 0 * q := by rw [← hss]; ring
      rw [this, hq]
      nlinarith [mul_self_nonneg (Y 0)]
    have hxs : 0 < X₀ 0 * s := mul_pos hX0 hs0
    have hlow : -(X₀ 0 * s) ≤ Y 0 := by nlinarith
    have hcs := Real.sinh_lt_cosh t
    show 0 < Real.cosh t * X₀ 0 + Real.sinh t / s * Y 0
    have key : 0 < Real.cosh t * (X₀ 0 * s) + Real.sinh t * Y 0 := by nlinarith
    have : Real.cosh t * X₀ 0 + Real.sinh t / s * Y 0 =
        (Real.cosh t * (X₀ 0 * s) + Real.sinh t * Y 0) / s := by
      field_simp
    rw [this]
    exact div_pos key hs0
  · rw [hZY]; exact mul_pos hsh hs0

/-- The normal orientation determined by `Y` in the source singles out one side of `Y^⊥`; the
side determined by `-Y` is the other one. This compares the two half-spaces:
`positiveSide (-Y)` is the complement in `Hⁿ` of `positiveSide Y ∪ Y^⊥`.
See more: thurston-gt3m-notes, §2.6, unnumbered, p. 18. -/
theorem positiveSide_neg_eq {n : ℕ}
    (Y : {Y : Fin (n + 1) → ℝ // 0 < SpaceForm.metricForm (-1) n Y}) :
    positiveSide ⟨-(Y : Fin (n + 1) → ℝ), by rw [QuadraticMap.map_neg]; exact Y.2⟩ =
      SpaceForm.quadricSheet (-1) n \ (positiveSide Y ∪ perpHyperplane Y) := by
  ext X
  simp only [positiveSide, perpHyperplane, map_neg, Set.mem_sdiff, Set.mem_union,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hX, h⟩
    refine ⟨hX, ?_⟩
    rintro (⟨-, h'⟩ | ⟨-, h'⟩) <;> linarith
  · rintro ⟨hX, h⟩
    refine ⟨hX, ?_⟩
    rcases lt_trichotomy (QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Y) 0 with
      h' | h' | h'
    · linarith
    · exact absurd (Or.inr ⟨hX, h'⟩) h
    · exact absurd (Or.inl ⟨hX, h'⟩) h

/-- Helper lemma: the point `(cosh t, sinh t)` lies on `H¹`. -/
theorem cosh_sinh_mem_quadricSheet (t : ℝ) :
    ![Real.cosh t, Real.sinh t] ∈ SpaceForm.quadricSheet (-1) 1 := by
  rw [mem_quadricSheet_neg_one_iff, metricForm_neg_one_apply]
  refine ⟨?_, Real.cosh_pos t⟩
  simp; nlinarith [Real.cosh_sq t]

/-- The sign of the normal orientation checked against the oriented distance of Theorem 2.6.6,
at one example. In `H¹`, with `Y = e₁` (so `Y^⊥ = {e₀}`), the point `X = (cosh t, sinh t)`,
`t > 0`, lies in `positiveSide Y`, and its oriented distance `orientedDist X Y` from `Y^⊥` is
`t > 0`. So the side into which `Y` points is the side of positive oriented distance, at this
example; `orientedDist` takes its sign from `X·Y` by definition, and `c(X, Y)` is not in this
statement.
See more: thurston-gt3m-notes, Theorem 2.6.6, p. 21. -/
theorem positiveSide_orientedDist_example {t : ℝ} (ht : 0 < t) :
    ![Real.cosh t, Real.sinh t] ∈
        positiveSide (n := 1) ⟨![0, 1], by rw [metricForm_neg_one_apply]; norm_num⟩ ∧
      orientedDist (n := 1) ⟨![Real.cosh t, Real.sinh t], cosh_sinh_mem_quadricSheet t⟩
        ⟨![0, 1], by rw [metricForm_neg_one_apply]; norm_num⟩ = t := by
  have hS : QuadraticMap.associated (SpaceForm.metricForm (-1) 1) ![Real.cosh t, Real.sinh t]
      ![0, 1] = Real.sinh t := by
    rw [associated_metricForm_neg_one_apply]; simp
  refine ⟨⟨cosh_sinh_mem_quadricSheet t, by rw [hS]; exact Real.sinh_pos_iff.2 ht⟩, ?_⟩
  have hperp : perpHyperplane (n := 1) ⟨![0, 1], by rw [metricForm_neg_one_apply]; norm_num⟩ =
      {![1, 0]} := by
    ext X
    constructor
    · rintro ⟨hX, hB⟩
      rw [mem_quadricSheet_neg_one_iff, metricForm_neg_one_apply] at hX
      rw [associated_metricForm_neg_one_apply] at hB
      simp at hX hB
      obtain ⟨h1, h2⟩ := hX
      rw [hB] at h1
      have hx0 : X 0 = 1 := by nlinarith
      rw [Set.mem_singleton_iff]
      funext i
      fin_cases i <;> simp [hx0, hB]
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [mem_quadricSheet_neg_one_iff, metricForm_neg_one_apply]; norm_num
      · rw [associated_metricForm_neg_one_apply]; norm_num
  have hB : QuadraticMap.associated (SpaceForm.metricForm (-1) 1) ![Real.cosh t, Real.sinh t]
      ![1, 0] = -Real.cosh t := by
    rw [associated_metricForm_neg_one_apply]; simp
  simp only [orientedDist, hperp, Set.image_singleton, csInf_singleton]
  rw [hB, hS, neg_neg, Real.arcosh_cosh ht.le, sign_pos (Real.sinh_pos_iff.2 ht),
    SignType.coe_one, one_mul]

/-- The length `‖X‖ = √(X·X)` of a vector of nonzero length, as defined in the source, is the
square root of `X·X` that is positive real or positive imaginary. This compares it with
`lorentzNorm`: for `X·X ≠ 0`, a complex number `z` is `lorentzNorm X` exactly when `z² = X·X`
and `z` is positive real or positive imaginary.
See more: thurston-gt3m-notes, §2.6, unnumbered, p. 18. -/
theorem eq_lorentzNorm_iff {n : ℕ} (X : Fin (n + 1) → ℝ)
    (hX : SpaceForm.metricForm (-1) n X ≠ 0) (z : ℂ) :
    z = lorentzNorm X ↔
      z ^ 2 = ((QuadraticMap.associated (SpaceForm.metricForm (-1) n) X X : ℝ) : ℂ) ∧
        ((z.im = 0 ∧ 0 < z.re) ∨ (z.re = 0 ∧ 0 < z.im)) := by
  rw [QuadraticMap.associated_eq_self_apply, lorentzNorm]
  set q := SpaceForm.metricForm (-1) n X
  rcases hX.lt_or_gt with h | h
  · rw [if_neg (not_le.2 h)]
    have hs : 0 < √(-q) := Real.sqrt_pos.2 (by linarith)
    have hss : √(-q) * √(-q) = -q := Real.mul_self_sqrt (by linarith)
    constructor
    · rintro rfl
      refine ⟨?_, Or.inr ⟨by simp, by simpa using hs⟩⟩
      apply Complex.ext <;> simp [sq, hss]
    · rintro ⟨hz, hpos | hpos⟩
      · have hre : z.re * z.re - z.im * z.im = q := by
          simpa [sq, Complex.mul_re] using congrArg Complex.re hz
        rw [hpos.1] at hre
        nlinarith [mul_self_nonneg z.re]
      · have hre : z.re * z.re - z.im * z.im = q := by
          simpa [sq, Complex.mul_re] using congrArg Complex.re hz
        rw [hpos.1] at hre
        have hb : z.im = √(-q) := by
          rw [← Real.sqrt_mul_self hpos.2.le]
          congr 1
          linarith
        apply Complex.ext <;> simp [hpos.1, hb]
  · rw [if_pos h.le]
    have hs : 0 < √q := Real.sqrt_pos.2 h
    have hss : √q * √q = q := Real.mul_self_sqrt h.le
    constructor
    · rintro rfl
      refine ⟨?_, Or.inl ⟨by simp, by simpa using hs⟩⟩
      apply Complex.ext <;> simp [sq, hss]
    · rintro ⟨hz, hpos | hpos⟩
      · have hre : z.re * z.re - z.im * z.im = q := by
          simpa [sq, Complex.mul_re] using congrArg Complex.re hz
        rw [hpos.1] at hre
        have ha : z.re = √q := by
          rw [← Real.sqrt_mul_self hpos.2.le]
          congr 1
          linarith
        apply Complex.ext <;> simp [hpos.1, ha]
      · have hre : z.re * z.re - z.im * z.im = q := by
          simpa [sq, Complex.mul_re] using congrArg Complex.re hz
        rw [hpos.1] at hre
        nlinarith [mul_self_nonneg z.im]

/-- Off the printed domain, on lightlike vectors, the Lorentz length takes the value `0`; on the
printed domain (`X·X ≠ 0`) it is never `0`. This compares the fallback with the print, which
defines `‖X‖` only for vectors of nonzero length: `lorentzNorm X = 0` exactly when `X·X = 0`.
See more: thurston-gt3m-notes, §2.6, unnumbered, p. 18. -/
theorem lorentzNorm_eq_zero_iff {n : ℕ} (X : Fin (n + 1) → ℝ) :
    lorentzNorm X = 0 ↔ SpaceForm.metricForm (-1) n X = 0 := by
  rw [lorentzNorm]
  split_ifs with h
  · rw [Complex.ofReal_eq_zero, Real.sqrt_eq_zero h]
  · have hs : 0 < √(-SpaceForm.metricForm (-1) n X) := Real.sqrt_pos.2 (by linarith)
    constructor
    · intro h0
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact absurd h1 Complex.I_ne_zero
      · exact absurd (Complex.ofReal_eq_zero.1 h1) hs.ne'
    · intro h0
      exact absurd h0 (by linarith)

/-- The printed pseudo-cosine is the quotient `X·Y / (‖X‖ · ‖Y‖)` of vectors of nonzero length,
with `‖X‖` the root of `X·X` that is positive real or positive imaginary. This compares it with
`pseudoCosine`: for `X·X ≠ 0` and `Y·Y ≠ 0`, and for any such printed roots `a` of `X·X` and `b`
of `Y·Y`, the product `a b` is nonzero and `pseudoCosine X Y = X·Y / (a b)`. The source defines
the pseudo-cosine of two vectors of nonzero length by this quotient.
See more: thurston-gt3m-notes, §2.6, unnumbered, p. 18. -/
theorem pseudoCosine_eq_div_of_sq_eq {n : ℕ} (X Y : Fin (n + 1) → ℝ)
    (hX : SpaceForm.metricForm (-1) n X ≠ 0) (hY : SpaceForm.metricForm (-1) n Y ≠ 0)
    (a b : ℂ)
    (ha : a ^ 2 = ((QuadraticMap.associated (SpaceForm.metricForm (-1) n) X X : ℝ) : ℂ) ∧
      ((a.im = 0 ∧ 0 < a.re) ∨ (a.re = 0 ∧ 0 < a.im)))
    (hb : b ^ 2 = ((QuadraticMap.associated (SpaceForm.metricForm (-1) n) Y Y : ℝ) : ℂ) ∧
      ((b.im = 0 ∧ 0 < b.re) ∨ (b.re = 0 ∧ 0 < b.im))) :
    a * b ≠ 0 ∧
      pseudoCosine X Y =
        ((QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Y : ℝ) : ℂ) / (a * b) := by
  rw [← eq_lorentzNorm_iff X hX] at ha
  rw [← eq_lorentzNorm_iff Y hY] at hb
  subst ha hb
  refine ⟨mul_ne_zero (fun h => hX ((lorentzNorm_eq_zero_iff X).1 h))
    (fun h => hY ((lorentzNorm_eq_zero_iff Y).1 h)), rfl⟩

/-- The print's identity `c(X, X) = 1` for a vector of nonzero length, compared with
`pseudoCosine`: `pseudoCosine X X = 1` whenever `X·X ≠ 0`, of real or of imaginary length.
The source states that the pseudo-cosine of such a vector with itself is `1`.
See more: thurston-gt3m-notes, §2.6, unnumbered, p. 18. -/
theorem pseudoCosine_self {n : ℕ} (X : Fin (n + 1) → ℝ)
    (hX : SpaceForm.metricForm (-1) n X ≠ 0) : pseudoCosine X X = 1 := by
  have hN := (eq_lorentzNorm_iff X hX (lorentzNorm X)).1 rfl
  rw [pseudoCosine, ← sq, hN.1, QuadraticMap.associated_eq_self_apply]
  exact div_self (Complex.ofReal_ne_zero.2 hX)

/-- Where the pseudo-cosine vanishes. The print defines `c(X, Y)` only when `X` and `Y` have
nonzero length, and there `c(X, Y) = 0` exactly when `X·Y = 0`; off that domain `pseudoCosine`
takes the value `0`. So `pseudoCosine X Y = 0` exactly when `X·Y = 0`, `X·X = 0` or `Y·Y = 0`.
See more: thurston-gt3m-notes, §2.6, unnumbered, p. 18. -/
theorem pseudoCosine_eq_zero_iff {n : ℕ} (X Y : Fin (n + 1) → ℝ) :
    pseudoCosine X Y = 0 ↔
      QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Y = 0 ∨
        SpaceForm.metricForm (-1) n X = 0 ∨ SpaceForm.metricForm (-1) n Y = 0 := by
  rw [pseudoCosine, div_eq_zero_iff, mul_eq_zero, Complex.ofReal_eq_zero,
    lorentzNorm_eq_zero_iff, lorentzNorm_eq_zero_iff]

/-- Helper lemma: two points `X`, `Z` of `Hⁿ` have `X·Z < 0`. -/
theorem associated_neg_of_mem_quadricSheet {n : ℕ} {X Z : Fin (n + 1) → ℝ}
    (hX : X ∈ SpaceForm.quadricSheet (-1) n) (hZ : Z ∈ SpaceForm.quadricSheet (-1) n) :
    QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Z < 0 := by
  obtain ⟨hQX, hX0⟩ := (mem_quadricSheet_neg_one_iff X).1 hX
  obtain ⟨hQZ, hZ0⟩ := (mem_quadricSheet_neg_one_iff Z).1 hZ
  rw [metricForm_neg_one_apply] at hQX hQZ
  rw [associated_metricForm_neg_one_apply]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => X i.succ)
    (fun i : Fin n => Z i.succ)
  simp only [sq] at hCS
  set Sxx := ∑ i : Fin n, X i.succ * X i.succ
  set Szz := ∑ i : Fin n, Z i.succ * Z i.succ
  set Sxz := ∑ i : Fin n, X i.succ * Z i.succ
  have hSxx : 0 ≤ Sxx := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hSzz : 0 ≤ Szz := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hxz : 0 < X 0 * Z 0 := mul_pos hX0 hZ0
  by_contra h
  have h' : X 0 * Z 0 ≤ Sxz := by linarith
  have hsq : (X 0 * Z 0) * (X 0 * Z 0) ≤ Sxz * Sxz := mul_self_le_mul_self hxz.le h'
  nlinarith [mul_nonneg hSxx hSzz]

/-- Helper lemma: a vector `V` orthogonal to a point `Z` of `Hⁿ` (a tangent vector of `Hⁿ` at
`Z`) has `V·V ≥ 0`. -/
theorem metricForm_nonneg_of_associated_eq_zero {n : ℕ} {Z V : Fin (n + 1) → ℝ}
    (hZ : Z ∈ SpaceForm.quadricSheet (-1) n)
    (hVZ : QuadraticMap.associated (SpaceForm.metricForm (-1) n) V Z = 0) :
    0 ≤ SpaceForm.metricForm (-1) n V := by
  obtain ⟨hQZ, hZ0⟩ := (mem_quadricSheet_neg_one_iff Z).1 hZ
  rw [metricForm_neg_one_apply] at hQZ ⊢
  rw [associated_metricForm_neg_one_apply] at hVZ
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => V i.succ)
    (fun i : Fin n => Z i.succ)
  simp only [sq] at hCS
  set Svv := ∑ i : Fin n, V i.succ * V i.succ
  set Szz := ∑ i : Fin n, Z i.succ * Z i.succ
  set Svz := ∑ i : Fin n, V i.succ * Z i.succ
  have hSvv : 0 ≤ Svv := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hvz : Svz = V 0 * Z 0 := by linarith
  rw [hvz] at hCS
  have hz2 : Z 0 * Z 0 = 1 + Szz := by linarith
  have key : Z 0 * Z 0 * (V 0 * V 0) ≤ Z 0 * Z 0 * Svv := by nlinarith
  have := le_of_mul_le_mul_left key (mul_pos hZ0 hZ0)
  linarith

/-- Helper lemma: a vector `W` with `W·W < 0` and `X·W < 0` for a point `X` of `Hⁿ` has positive
time coordinate. -/
theorem zero_lt_apply_zero_of_associated_neg {n : ℕ} {X W : Fin (n + 1) → ℝ}
    (hX : X ∈ SpaceForm.quadricSheet (-1) n) (hW : SpaceForm.metricForm (-1) n W < 0)
    (hXW : QuadraticMap.associated (SpaceForm.metricForm (-1) n) X W < 0) : 0 < W 0 := by
  obtain ⟨hQX, hX0⟩ := (mem_quadricSheet_neg_one_iff X).1 hX
  rw [metricForm_neg_one_apply] at hQX hW
  rw [associated_metricForm_neg_one_apply] at hXW
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => X i.succ)
    (fun i : Fin n => W i.succ)
  simp only [sq] at hCS
  set Sxx := ∑ i : Fin n, X i.succ * X i.succ
  set Sww := ∑ i : Fin n, W i.succ * W i.succ
  set Sxw := ∑ i : Fin n, X i.succ * W i.succ
  have hSxx : 0 ≤ Sxx := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  by_contra h
  replace h : W 0 ≤ 0 := not_lt.1 h
  have h1 : X 0 * W 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hX0.le h
  have h2 : (X 0 * W 0) * (X 0 * W 0) < Sxw * Sxw := by nlinarith
  have h3 : (X 0 * W 0) * (X 0 * W 0) = (1 + Sxx) * (W 0 * W 0) := by
    have : X 0 * X 0 = 1 + Sxx := by linarith
    rw [show (X 0 * W 0) * (X 0 * W 0) = (X 0 * X 0) * (W 0 * W 0) by ring, this]
  have h4 : (1 + Sxx) * Sww < (1 + Sxx) * (W 0 * W 0) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have h5 : 0 ≤ Sww := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  nlinarith

/-- Helper lemma: for `X ∈ Hⁿ` and `Z ∈ Y^⊥`, `(X·Z)² ≥ 1 + (X·Y)² / (Y·Y)`. -/
theorem one_add_sq_div_le_sq_associated {n : ℕ}
    (Y : {Y : Fin (n + 1) → ℝ // 0 < SpaceForm.metricForm (-1) n Y})
    {X Z : Fin (n + 1) → ℝ} (hX : X ∈ SpaceForm.quadricSheet (-1) n) (hZ : Z ∈ perpHyperplane Y) :
    1 + QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Y ^ 2 /
        SpaceForm.metricForm (-1) n Y ≤
      QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Z ^ 2 := by
  obtain ⟨Y, hY⟩ := Y
  obtain ⟨hZH, hZY⟩ := hZ
  simp only at hZY ⊢
  set B := QuadraticMap.associated (SpaceForm.metricForm (-1) n) with hBdef
  have hXX : B X X = -1 := by
    rw [hBdef, QuadraticMap.associated_eq_self_apply]
    exact ((mem_quadricSheet_neg_one_iff X).1 hX).1
  have hZZ : B Z Z = -1 := by
    rw [hBdef, QuadraticMap.associated_eq_self_apply]
    exact ((mem_quadricSheet_neg_one_iff Z).1 hZH).1
  have hYY : B Y Y = SpaceForm.metricForm (-1) n Y :=
    QuadraticMap.associated_eq_self_apply ℝ _ Y
  set q := SpaceForm.metricForm (-1) n Y
  set a := B X Y with ha
  set α := B X Z with hα
  have hZX : B Z X = α := associated_metricForm_neg_one_comm Z X
  have hYX : B Y X = a := associated_metricForm_neg_one_comm Y X
  have hYZ : B Y Z = 0 := by rw [associated_metricForm_neg_one_comm]; exact hZY
  set W := X + α • Z - (a / q) • Y with hW
  have hWZ : B W Z = 0 := by
    rw [hW]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [hZZ, hYZ, ← hα]
    ring
  have hWW : B W W = α ^ 2 - 1 - a ^ 2 / q := by
    rw [hW]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [hXX, hZZ, hYY, hZX, hYX, hYZ, hZY, ← hα, ← ha]
    field_simp
    ring
  have h0 := metricForm_nonneg_of_associated_eq_zero hZH hWZ
  rw [← QuadraticMap.associated_eq_self_apply ℝ, ← hBdef, hWW] at h0
  linarith

/-- Helper lemma: for `X ∈ Hⁿ` the point `Z ∈ Y^⊥` nearest to `X` (the foot of the
perpendicular) has `X·Z = -√(1 + (X·Y)² / (Y·Y))`. -/
theorem exists_mem_perpHyperplane_associated_eq {n : ℕ}
    (Y : {Y : Fin (n + 1) → ℝ // 0 < SpaceForm.metricForm (-1) n Y})
    {X : Fin (n + 1) → ℝ} (hX : X ∈ SpaceForm.quadricSheet (-1) n) :
    ∃ Z ∈ perpHyperplane Y, QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Z =
      -√(1 + QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Y ^ 2 /
        SpaceForm.metricForm (-1) n Y) := by
  obtain ⟨Y, hY⟩ := Y
  simp only
  set B := QuadraticMap.associated (SpaceForm.metricForm (-1) n) with hBdef
  have hXX : B X X = -1 := by
    rw [hBdef, QuadraticMap.associated_eq_self_apply]
    exact ((mem_quadricSheet_neg_one_iff X).1 hX).1
  have hYY : B Y Y = SpaceForm.metricForm (-1) n Y :=
    QuadraticMap.associated_eq_self_apply ℝ _ Y
  set q := SpaceForm.metricForm (-1) n Y
  set a := B X Y with ha
  have hYX : B Y X = a := associated_metricForm_neg_one_comm Y X
  have hr : 0 ≤ 1 + a ^ 2 / q := by positivity
  set m := √(1 + a ^ 2 / q) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hmm : m * m = 1 + a ^ 2 / q := Real.mul_self_sqrt hr
  have hmq : m ^ 2 * q = q + a ^ 2 := by rw [sq, hmm]; field_simp
  set Z := m⁻¹ • (X - (a / q) • Y) with hZ
  have hZY : B Z Y = 0 := by
    rw [hZ]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hYY, ← ha]
    field_simp
    ring
  have hXZ : B X Z = -m := by
    rw [hZ]
    simp only [map_sub, map_smul, smul_eq_mul]
    rw [hXX, ← ha]
    field_simp
    linear_combination hmq
  have hZZ : B Z Z = -1 := by
    rw [hZ]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hXX, hYY, hYX, ← ha]
    field_simp
    linear_combination hmq
  have hQZ : SpaceForm.metricForm (-1) n Z = -1 := by
    rw [← QuadraticMap.associated_eq_self_apply ℝ, ← hBdef, hZZ]
  refine ⟨Z, ⟨(mem_quadricSheet_neg_one_iff Z).2 ⟨hQZ, ?_⟩, hZY⟩, hXZ⟩
  exact zero_lt_apply_zero_of_associated_neg hX (by rw [hQZ]; norm_num) (by rw [hXZ]; linarith)

/-- Helper lemma: the infimum in `orientedDist` is `arcosh √(1 + (X·Y)² / (Y·Y))`, attained at
the foot of the perpendicular. -/
theorem sInf_arcosh_perpHyperplane {n : ℕ} (X : SpaceForm.quadricSheet (-1) n)
    (Y : {Y : Fin (n + 1) → ℝ // 0 < SpaceForm.metricForm (-1) n Y}) :
    sInf ((fun Z => Real.arcosh (-QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Z)) ''
        perpHyperplane Y) =
      Real.arcosh √(1 + QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Y ^ 2 /
        SpaceForm.metricForm (-1) n Y) := by
  have hm0 : 0 < √(1 + QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Y ^ 2 /
      SpaceForm.metricForm (-1) n Y) := Real.sqrt_pos.2 (by have := Y.2; positivity)
  obtain ⟨Z₀, hZ₀, hXZ₀⟩ := exists_mem_perpHyperplane_associated_eq Y X.2
  apply IsLeast.csInf_eq
  refine ⟨⟨Z₀, hZ₀, by simp only [hXZ₀, neg_neg]⟩, ?_⟩
  rintro _ ⟨Z, hZ, rfl⟩
  have hneg := associated_neg_of_mem_quadricSheet X.2 hZ.1
  simp only
  rw [Real.arcosh_le_arcosh hm0 (by linarith), Real.sqrt_le_left (by linarith), neg_sq]
  exact one_add_sq_div_le_sq_associated Y X.2 hZ

/-- The printed oriented distance compared with `orientedDist`: for `X ∈ Hⁿ` and `Y` of real
length, `sinh d(X, Y^⊥) = X·Y / √(Y·Y)`, the form that Theorem 2.6.6 gives it. The theorem
expresses the oriented distance from a point of `Hⁿ` to the hyperplane `Y^⊥` in this way.
See more: thurston-gt3m-notes, Theorem 2.6.6, p. 21. -/
theorem sinh_orientedDist_eq_div_sqrt {n : ℕ} (X : SpaceForm.quadricSheet (-1) n)
    (Y : {Y : Fin (n + 1) → ℝ // 0 < SpaceForm.metricForm (-1) n Y}) :
    Real.sinh (orientedDist X Y) =
      QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Y /
        √(SpaceForm.metricForm (-1) n Y) := by
  have hq := Y.2
  rw [orientedDist, sInf_arcosh_perpHyperplane]
  set a := QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Y
  set q := SpaceForm.metricForm (-1) n Y
  have h1 : 1 ≤ √(1 + a ^ 2 / q) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    have : 0 ≤ a ^ 2 / q := by positivity
    linarith
  have hs : Real.sinh (Real.arcosh √(1 + a ^ 2 / q)) = |a| / √q := by
    rw [Real.sinh_arcosh h1, Real.sq_sqrt (by positivity), add_sub_cancel_left,
      Real.sqrt_div (sq_nonneg a), Real.sqrt_sq_eq_abs]
  rcases lt_trichotomy a 0 with h | h | h
  · rw [sign_neg h, SignType.coe_neg_one, neg_one_mul, Real.sinh_neg, hs, abs_of_neg h,
      neg_div, neg_neg]
  · rw [h, sign_zero, SignType.coe_zero, zero_mul, Real.sinh_zero, zero_div]
  · rw [sign_pos h, SignType.coe_one, one_mul, hs, abs_of_pos h]

/-- The pseudo-cosine of a point and a hyperplane compared with the printed Theorem 2.6.6: for
`X ∈ Hⁿ` and `Y` of real length, `pseudoCosine X Y = sinh (orientedDist X Y) / i`. The theorem
gives the pseudo-cosine of a point of `Hⁿ` and a vector of real length in this form.
See more: thurston-gt3m-notes, Theorem 2.6.6, p. 21. -/
theorem pseudoCosine_point_hyperplane_eq_sinh_div_I {n : ℕ} (X : SpaceForm.quadricSheet (-1) n)
    (Y : {Y : Fin (n + 1) → ℝ // 0 < SpaceForm.metricForm (-1) n Y}) :
    pseudoCosine (X : Fin (n + 1) → ℝ) (Y : Fin (n + 1) → ℝ) =
      Complex.sinh ((orientedDist X Y : ℝ) : ℂ) / Complex.I := by
  have hq := Y.2
  have hQX := ((mem_quadricSheet_neg_one_iff X.1).1 X.2).1
  have hNX : lorentzNorm (X : Fin (n + 1) → ℝ) = Complex.I := by
    rw [lorentzNorm, if_neg (by rw [hQX]; norm_num), hQX, neg_neg, Real.sqrt_one,
      Complex.ofReal_one, mul_one]
  have hNY : lorentzNorm (Y : Fin (n + 1) → ℝ) = ((√(SpaceForm.metricForm (-1) n Y) : ℝ) : ℂ) := by
    rw [lorentzNorm, if_pos hq.le]
  have hs0 : (√(SpaceForm.metricForm (-1) n Y) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  rw [pseudoCosine, hNX, hNY, ← Complex.ofReal_sinh, sinh_orientedDist_eq_div_sqrt,
    Complex.ofReal_div]
  field_simp

/-- The sign of the normal orientation checked against the oriented distance of Theorem 2.6.6:
for `X ∈ Hⁿ` and `Y` of real length, `X` lies in `positiveSide Y` exactly when its oriented
distance `d(X, Y^⊥)` from `Y^⊥` is positive. The source fixes the orientation of `Y^⊥` by the
normal `Y` in §2.6, and Theorem 2.6.6 gives the sign of the oriented distance.
See more: thurston-gt3m-notes, §2.6, unnumbered, p. 18; Theorem 2.6.6, p. 21. -/
theorem mem_positiveSide_iff_orientedDist_pos {n : ℕ} (X : SpaceForm.quadricSheet (-1) n)
    (Y : {Y : Fin (n + 1) → ℝ // 0 < SpaceForm.metricForm (-1) n Y}) :
    (X : Fin (n + 1) → ℝ) ∈ positiveSide Y ↔ 0 < orientedDist X Y := by
  rw [← Real.sinh_pos_iff, sinh_orientedDist_eq_div_sqrt,
    div_pos_iff_of_pos_right (Real.sqrt_pos.2 Y.2)]
  exact ⟨fun h => h.2, fun h => ⟨X.2, h⟩⟩

/-- The sign of the normal orientation read off the printed value `c(X, Y) = sinh d(X, Y^⊥) / i`:
for `X ∈ Hⁿ` and `Y` of real length, `i · pseudoCosine X Y` is the real number
`sinh (orientedDist X Y)`, and `X` lies in `positiveSide Y` exactly when it is positive.
See more: thurston-gt3m-notes, Theorem 2.6.6, p. 21. -/
theorem mem_positiveSide_iff_I_mul_pseudoCosine_pos {n : ℕ} (X : SpaceForm.quadricSheet (-1) n)
    (Y : {Y : Fin (n + 1) → ℝ // 0 < SpaceForm.metricForm (-1) n Y}) :
    Complex.I * pseudoCosine (X : Fin (n + 1) → ℝ) (Y : Fin (n + 1) → ℝ) =
        ((Real.sinh (orientedDist X Y) : ℝ) : ℂ) ∧
      ((X : Fin (n + 1) → ℝ) ∈ positiveSide Y ↔
        0 < (Complex.I * pseudoCosine (X : Fin (n + 1) → ℝ) (Y : Fin (n + 1) → ℝ)).re) := by
  have h : Complex.I * pseudoCosine (X : Fin (n + 1) → ℝ) (Y : Fin (n + 1) → ℝ) =
      ((Real.sinh (orientedDist X Y) : ℝ) : ℂ) := by
    rw [pseudoCosine_point_hyperplane_eq_sinh_div_I, Complex.ofReal_sinh,
      mul_div_cancel₀ _ Complex.I_ne_zero]
  refine ⟨h, ?_⟩
  rw [h, Complex.ofReal_re, Real.sinh_pos_iff]
  exact mem_positiveSide_iff_orientedDist_pos X Y

end Hyperboloid
