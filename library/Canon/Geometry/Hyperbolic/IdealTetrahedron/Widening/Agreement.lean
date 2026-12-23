import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

namespace UpperHalfSpace.IdealTetrahedron

open scoped OnePoint MatrixGroups
open Complex

/-- The null matrices of four points `v k` of `ℂ ∪ {∞}` are linearly independent over `ℝ` iff the
determinant with rows `(|vₖ|², Re vₖ, Im vₖ, 1)`, the row of `∞` being `(1, 0, 0, 0)`, is nonzero.
Compare the printed form of this criterion in the sources below.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered.
See more: thurston-gt3m-notes, §7.2, unnumbered. -/
theorem linearIndependent_idealPointMatrix_iff_det_ne_zero (v : Fin 4 → OnePoint ℂ) :
    LinearIndependent ℝ (fun i => idealPointMatrix (v i)) ↔
      (Matrix.of fun k => (v k).elim ![1, 0, 0, 0] fun z => ![normSq z, z.re, z.im, 1]).det
        ≠ 0 := by
  set r : OnePoint ℂ → Fin 4 → ℝ :=
    fun w => w.elim ![1, 0, 0, 0] fun z => ![normSq z, z.re, z.im, 1] with hr
  let K : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun x => !![(x 0 : ℂ), ⟨x 1, x 2⟩; ⟨x 1, -x 2⟩, (x 3 : ℂ)]
      map_add' := fun x y => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]; ring
      map_smul' := fun s x => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] }
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Fin 4 → ℝ :=
    { toFun := fun M => ![(M 0 0).re, (M 0 1).re, (M 0 1).im, (M 1 1).re]
      map_add' := fun M N => by
        ext i; fin_cases i <;> simp
      map_smul' := fun s M => by
        ext i; fin_cases i <;> simp }
  have hK : ∀ w, K (r w) = idealPointMatrix w := by
    intro w
    induction w using OnePoint.rec with
    | infty =>
      ext i j; fin_cases i <;> fin_cases j <;> simp [K, r, idealPointMatrix, Complex.ext_iff]
    | coe z =>
      ext i j; fin_cases i <;> fin_cases j <;> simp [K, r, idealPointMatrix, Complex.ext_iff]
  have hL : ∀ w, L (idealPointMatrix w) = r w := by
    intro w
    induction w using OnePoint.rec with
    | infty => ext i; fin_cases i <;> simp [L, r, idealPointMatrix]
    | coe z => ext i; fin_cases i <;> simp [L, r, idealPointMatrix]
  have h1 : LinearIndependent ℝ (fun i => idealPointMatrix (v i)) ↔
      LinearIndependent ℝ (fun i => r (v i)) := by
    constructor
    · intro h
      refine LinearIndependent.of_comp K ?_
      have : (K ∘ fun i => r (v i)) = fun i => idealPointMatrix (v i) := funext fun i => hK (v i)
      rw [this]; exact h
    · intro h
      refine LinearIndependent.of_comp L ?_
      have : (L ∘ fun i => idealPointMatrix (v i)) = fun i => r (v i) :=
        funext fun i => hL (v i)
      rw [this]; exact h
  rw [h1, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  rfl

/-- The determinant with rows `(|vₖ|², Re vₖ, Im vₖ, 1)` (the row of `∞` being `(1, 0, 0, 0)`) is
nonzero iff the four points `v k` of `ℂ ∪ {∞}` lie on no common circle of `ℂ` (of positive
radius; a circle does not pass through `∞`) and on no common line (a line passes through `∞`).
This expresses, as the nonvanishing of a determinant, the source's nondegeneracy condition on
the four vertices of an ideal tetrahedron.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered. -/
theorem det_ne_zero_iff_not_on_circle_or_line (v : Fin 4 → OnePoint ℂ) :
    (Matrix.of fun k => (v k).elim ![1, 0, 0, 0] fun z => ![normSq z, z.re, z.im, 1]).det ≠ 0 ↔
      ¬ (∃ o : ℂ, ∃ r : ℝ, 0 < r ∧ ∀ i, ∃ z : ℂ, v i = (z : OnePoint ℂ) ∧ dist z o = r) ∧
      ¬ (∃ a d : ℂ, d ≠ 0 ∧
        ∀ i, v i = ∞ ∨ ∃ t : ℝ, v i = ((a + (t : ℂ) * d : ℂ) : OnePoint ℂ)) := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff, ← not_or, not_iff_not]
  have hdot : ∀ (x : Fin 4 → ℝ) k,
      (Matrix.of fun k => (v k).elim ![1, 0, 0, 0] fun z => ![normSq z, z.re, z.im, 1]).mulVec x k
        = (v k).elim (x 0) (fun z => normSq z * x 0 + z.re * x 1 + z.im * x 2 + x 3) := by
    intro x k
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four]
    generalize v k = w
    induction w using OnePoint.rec with
    | infty => show (1 : ℝ) * x 0 + 0 * x 1 + 0 * x 2 + 0 * x 3 = x 0; ring
    | coe z =>
      show normSq z * x 0 + z.re * x 1 + z.im * x 2 + 1 * x 3 =
        normSq z * x 0 + z.re * x 1 + z.im * x 2 + x 3
      ring
  have hdist : ∀ z o : ℂ, dist z o ^ 2 = normSq (z - o) := fun z o => by
    rw [Complex.dist_eq, Complex.sq_norm]
  constructor
  · rintro ⟨x, hx0, hx⟩
    have hk : ∀ k, (v k).elim (x 0)
        (fun z => normSq z * x 0 + z.re * x 1 + z.im * x 2 + x 3) = 0 := fun k => by
      rw [← hdot]; exact congrFun hx k
    by_cases hA : x 0 = 0
    · right
      by_cases hBC : x 1 = 0 ∧ x 2 = 0
      · have h3 : x 3 ≠ 0 := fun h3 => hx0 (funext fun i => by
          fin_cases i <;> simp [hA, hBC.1, hBC.2, h3])
        refine ⟨0, 1, one_ne_zero, fun i => Or.inl ?_⟩
        have := hk i
        generalize v i = w at this ⊢
        induction w using OnePoint.rec with
        | infty => rfl
        | coe z => simp [OnePoint.elim, hA, hBC.1, hBC.2] at this; exact absurd this h3
      · have hn : 0 < x 1 ^ 2 + x 2 ^ 2 := by
          rcases not_and_or.1 hBC with h | h
          · have : 0 < x 1 ^ 2 := by positivity
            nlinarith [sq_nonneg (x 2)]
          · have : 0 < x 2 ^ 2 := by positivity
            nlinarith [sq_nonneg (x 1)]
        refine ⟨⟨-x 3 * x 1 / (x 1 ^ 2 + x 2 ^ 2), -x 3 * x 2 / (x 1 ^ 2 + x 2 ^ 2)⟩,
          ⟨-x 2, x 1⟩, ?_, fun i => ?_⟩
        · intro h
          apply hBC
          have h1 := congrArg Complex.re h
          have h2 := congrArg Complex.im h
          simp only [Complex.zero_re, Complex.zero_im, neg_eq_zero] at h1 h2
          exact ⟨h2, h1⟩
        · have := hk i
          generalize v i = w at this ⊢
          induction w using OnePoint.rec with
          | infty => exact Or.inl rfl
          | coe z =>
            right
            refine ⟨(-x 2 * z.re + x 1 * z.im) / (x 1 ^ 2 + x 2 ^ 2), ?_⟩
            simp only [OnePoint.elim, Option.elim, hA, mul_zero, zero_add] at this
            rw [OnePoint.coe_eq_coe]
            apply Complex.ext
            · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
              field_simp
              linear_combination x 1 * this
            · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
              field_simp
              linear_combination x 2 * this
    · set o : ℂ := ⟨-x 1 / (2 * x 0), -x 2 / (2 * x 0)⟩ with ho
      set ρ : ℝ := normSq o - x 3 / x 0 with hρ
      have hfin : ∀ i, ∃ z : ℂ, v i = (z : OnePoint ℂ) ∧ normSq (z - o) = ρ := by
        intro i
        have := hk i
        generalize v i = w at this ⊢
        induction w using OnePoint.rec with
        | infty => exact absurd this hA
        | coe z =>
          refine ⟨z, rfl, ?_⟩
          simp only [OnePoint.elim, Option.elim] at this
          rw [hρ, ho]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at this ⊢
          field_simp
          linear_combination (4 * x 0) * this
      by_cases hρ0 : 0 < ρ
      · left
        refine ⟨o, Real.sqrt ρ, Real.sqrt_pos.2 hρ0, fun i => ?_⟩
        obtain ⟨z, hz, hzo⟩ := hfin i
        refine ⟨z, hz, ?_⟩
        rw [← hzo, ← hdist, Real.sqrt_sq dist_nonneg]
      · right
        refine ⟨o, 1, one_ne_zero, fun i => Or.inr ⟨0, ?_⟩⟩
        obtain ⟨z, hz, hzo⟩ := hfin i
        have h0 : normSq (z - o) = 0 := le_antisymm (hzo ▸ not_lt.1 hρ0) (normSq_nonneg _)
        rw [hz, Complex.ofReal_zero, zero_mul, add_zero, OnePoint.coe_eq_coe,
          ← sub_eq_zero, ← Complex.normSq_eq_zero, h0]
  · rintro (⟨o, r, hr, h⟩ | ⟨a, d, hd, h⟩)
    · refine ⟨![1, -2 * o.re, -2 * o.im, normSq o - r ^ 2], ?_, ?_⟩
      · intro h0
        have := congrFun h0 0
        simp at this
      · funext k
        rw [hdot]
        obtain ⟨z, hz, hzo⟩ := h k
        rw [hz]
        have e := hdist z o
        rw [hzo] at e
        simp only [OnePoint.elim, Option.elim, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
          Pi.zero_apply]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at e ⊢
        linear_combination (-1) * e
    · refine ⟨![0, -d.im, d.re, d.im * a.re - d.re * a.im], ?_, ?_⟩
      · intro h0
        apply hd
        have h1 := congrFun h0 1
        have h2 := congrFun h0 2
        simp at h1 h2
        exact Complex.ext h2 h1
      · funext k
        rw [hdot]
        rcases h k with hk | ⟨t, hk⟩
        · rw [hk]; rfl
        · rw [hk]
          simp only [OnePoint.elim, Option.elim, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
            Pi.zero_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im]
          ring

/-- The null matrices of four points `v k` of `ℂ ∪ {∞}` are linearly independent over `ℝ` iff the
points lie on no common circle of `ℂ` and on no common line (through `∞`). So the linear
independence required of the vertices of an ideal tetrahedron is the geometric nondegeneracy
condition of the source.
Distinctness need not be asked apart: at most three distinct points always lie on a common circle
or line.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered.
See more: thurston-gt3m-notes, §7.2, unnumbered. -/
theorem linearIndependent_idealPointMatrix_iff_not_on_circle_or_line (v : Fin 4 → OnePoint ℂ) :
    LinearIndependent ℝ (fun i => idealPointMatrix (v i)) ↔
      ¬ (∃ o : ℂ, ∃ r : ℝ, 0 < r ∧ ∀ i, ∃ z : ℂ, v i = (z : OnePoint ℂ) ∧ dist z o = r) ∧
      ¬ (∃ a d : ℂ, d ≠ 0 ∧
        ∀ i, v i = ∞ ∨ ∃ t : ℝ, v i = ((a + (t : ℂ) * d : ℂ) : OnePoint ℂ)) :=
  (linearIndependent_idealPointMatrix_iff_det_ne_zero v).trans
    (det_ne_zero_iff_not_on_circle_or_line v)

/-- The null matrices of four points `v k` of `ℂ ∪ {∞}` are linearly independent over `ℝ` iff the
points are distinct and lie on no common circle of `ℂ` and on no common line (through `∞`). This
is the source's condition on the vertices of an ideal tetrahedron, with distinctness of the
vertices stated explicitly.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered.
See more: thurston-gt3m-notes, §7.2, unnumbered. -/
theorem linearIndependent_idealPointMatrix_iff_injective_not_on_circle_or_line
    (v : Fin 4 → OnePoint ℂ) :
    LinearIndependent ℝ (fun i => idealPointMatrix (v i)) ↔
      Function.Injective v ∧
      ¬ (∃ o : ℂ, ∃ r : ℝ, 0 < r ∧ ∀ i, ∃ z : ℂ, v i = (z : OnePoint ℂ) ∧ dist z o = r) ∧
      ¬ (∃ a d : ℂ, d ≠ 0 ∧
        ∀ i, v i = ∞ ∨ ∃ t : ℝ, v i = ((a + (t : ℂ) * d : ℂ) : OnePoint ℂ)) := by
  rw [← linearIndependent_idealPointMatrix_iff_not_on_circle_or_line]
  exact ⟨fun h => ⟨Function.Injective.of_comp (f := idealPointMatrix) h.injective, h⟩,
    fun h => h.2⟩

/-- Helper lemma: the Hermitian matrix of `p = (x, y, z)` is the combination with coefficients
`k` of the null matrices of `∞, a, b, c` iff four real equations hold, one for each real
coordinate of a Hermitian matrix. It is used below for the half-space description of an ideal
tetrahedron with a vertex at `∞`.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered. -/
theorem hermitianMatrix_eq_sum_iff (p : UpperHalfSpace) (a b c : ℂ) (k : Fin 4 → ℝ) :
    hermitianMatrix p = ∑ i, k i • idealPointMatrix (![∞, (a : OnePoint ℂ), b, c] i) ↔
      (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) / p.1 2 =
          k 0 + k 1 * normSq a + k 2 * normSq b + k 3 * normSq c ∧
        p.1 0 / p.1 2 = k 1 * a.re + k 2 * b.re + k 3 * c.re ∧
        p.1 1 / p.1 2 = k 1 * a.im + k 2 * b.im + k 3 * c.im ∧
        1 / p.1 2 = k 1 + k 2 + k 3 := by
  rw [Fin.sum_univ_four]
  have e : ∀ r : ℝ, ((r : ℂ) ^ 2).re = r ^ 2 := fun r => by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have e' : ∀ r : ℝ, ((r : ℂ) ^ 2).im = 0 := fun r => by
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  constructor
  · intro h
    have h00 := congrArg Complex.re (congrFun (congrFun h 0) 0)
    have h01 := congrFun (congrFun h 0) 1
    have h11 := congrArg Complex.re (congrFun (congrFun h 1) 1)
    simp [hermitianMatrix, idealPointMatrix, e] at h00 h01 h11
    refine ⟨h00, ?_, ?_, by rw [one_div]; exact h11⟩
    · have := congrArg Complex.re h01
      simpa using this
    · have := congrArg Complex.im h01
      simpa using this
  · rintro ⟨h00, h01, h01', h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hermitianMatrix, idealPointMatrix, Complex.ext_iff, e, e'] <;>
      first
        | exact h00
        | exact ⟨h01, h01'⟩
        | exact ⟨h01, by rw [h01']; ring⟩
        | (rw [← one_div]; exact h11)

/-- An ideal tetrahedron with vertices `∞, a, b, c`, where `a, b, c ∈ ℂ` lie on the circle of
centre `o` and radius `R`, is, as a set, the points `(w, t)` of `H³` with `w` in the closed
triangle `abc` and `(w, t)` on or above the hemisphere over that circle: the faces are included,
the ideal vertices are not points of `H³`. This makes precise the source's description of such
a tetrahedron as the region over the triangle `abc` above the hemisphere.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered. -/
theorem toSet_eq_of_vertex_eq (T : IdealTetrahedron) (a b c o : ℂ) (R : ℝ)
    (hT : T.vertex = ![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)])
    (ha : dist a o = R) (hb : dist b o = R) (hc : dist c o = R) :
    T.toSet = {p : UpperHalfSpace | (⟨p.1 0, p.1 1⟩ : ℂ) ∈ convexHull ℝ {a, b, c} ∧
      R ^ 2 ≤ ‖(⟨p.1 0, p.1 1⟩ : ℂ) - o‖ ^ 2 + p.1 2 ^ 2} := by
  have hd : ∀ u : ℂ, dist u o = R → (u.re - o.re) ^ 2 + (u.im - o.im) ^ 2 = R ^ 2 := by
    intro u hu
    rw [← hu, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im]
    ring
  have ha' := hd a ha
  have hb' := hd b hb
  have hc' := hd c hc
  have hw : ∀ x y : ℝ, ‖(⟨x, y⟩ : ℂ) - o‖ ^ 2 = (x - o.re) ^ 2 + (y - o.im) ^ 2 := by
    intro x y
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [toSet, hT]
  ext p
  have hz : 0 < p.1 2 := p.height_pos
  simp only [idealSimplex, Set.mem_ofPred_eq, hermitianMatrix_eq_sum_iff, hw]
  constructor
  · rintro ⟨k, hk, h00, h01, h01', h11⟩
    rw [div_eq_iff hz.ne'] at h00 h01 h01'
    rw [div_eq_iff hz.ne'] at h11
    refine ⟨?_, ?_⟩
    · refine mem_convexHull_of_exists_fintype ![k 1 * p.1 2, k 2 * p.1 2, k 3 * p.1 2]
        ![a, b, c] (fun i => ?_) ?_ (fun i => ?_) ?_
      · fin_cases i <;> simp <;> exact mul_nonneg (hk _) hz.le
      · simp only [Fin.sum_univ_three]
        simp
        linear_combination -h11
      · fin_cases i <;> simp
      · simp only [Fin.sum_univ_three]
        apply Complex.ext <;> simp
        · linear_combination -h01
        · linear_combination -h01'
    · have h0 := mul_nonneg (hk 0) hz.le
      simp only [Complex.normSq_apply] at h00
      have E : (p.1 0 - o.re) ^ 2 + (p.1 1 - o.im) ^ 2 + p.1 2 ^ 2 - R ^ 2 = k 0 * p.1 2 := by
        linear_combination h00 - 2 * o.re * h01 - 2 * o.im * h01'
          + (o.re ^ 2 + o.im ^ 2 - R ^ 2) * h11 + p.1 2 * k 1 * ha' + p.1 2 * k 2 * hb'
          + p.1 2 * k 3 * hc'
      linarith
  · rintro ⟨hmem, hR⟩
    have hinj : Function.Injective T.vertex :=
      Function.Injective.of_comp (f := idealPointMatrix) T.linearIndependent.injective
    have hne : ∀ i j : Fin 4, T.vertex i = T.vertex j → i = j := fun i j h => hinj h
    have hab : a ≠ b := fun h => absurd (hne 1 2 (by rw [hT]; simp [h])) (by decide)
    have hac : a ≠ c := fun h => absurd (hne 1 3 (by rw [hT]; simp [h])) (by decide)
    have hbc : b ≠ c := fun h => absurd (hne 2 3 (by rw [hT]; simp [h])) (by decide)
    have hset : ({a, b, c} : Set ℂ) = ↑({a, b, c} : Finset ℂ) := by simp
    rw [hset, Finset.mem_convexHull'] at hmem
    obtain ⟨w, hw0, hw1, hwx⟩ := hmem
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton] at hw1 hwx
    have hwa := hw0 a (by simp)
    have hwb := hw0 b (by simp)
    have hwc := hw0 c (by simp)
    have hre := congrArg Complex.re hwx
    have him := congrArg Complex.im hwx
    simp at hre him
    refine ⟨![((p.1 0 - o.re) ^ 2 + (p.1 1 - o.im) ^ 2 + p.1 2 ^ 2 - R ^ 2) / p.1 2,
      w a / p.1 2, w b / p.1 2, w c / p.1 2], fun i => ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> apply div_nonneg _ hz.le
      · linarith
      · exact hwa
      · exact hwb
      · exact hwc
    · simp only [Complex.normSq_apply]
      simp
      field_simp
      linear_combination -2 * o.re * hre - 2 * o.im * him - (R ^ 2 - o.re ^ 2 - o.im ^ 2) * hw1
        - w a * ha' - w b * hb' - w c * hc'
    · simp
      field_simp
      linear_combination -hre
    · simp
      field_simp
      linear_combination -him
    · simp
      field_simp
      linear_combination -hw1

/-- If an ideal tetrahedron has vertices `∞, a, b, c`, then `a, b, c ∈ ℂ` lie on a circle of
positive radius, so the hemisphere over which the source's tetrahedron stands exists.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered. -/
theorem exists_circle_of_vertex_eq (T : IdealTetrahedron) (a b c : ℂ)
    (hT : T.vertex = ![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)]) :
    ∃ o : ℂ, ∃ R : ℝ, 0 < R ∧ dist a o = R ∧ dist b o = R ∧ dist c o = R := by
  have hT' := (linearIndependent_idealPointMatrix_iff_not_on_circle_or_line T.vertex).1
    T.linearIndependent
  rw [hT] at hT'
  have hrep : ¬ LinearIndependent ℝ (fun i => idealPointMatrix
      (![(c : OnePoint ℂ), (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)] i)) := by
    intro h
    have := (linearIndependent_idealPointMatrix_iff_injective_not_on_circle_or_line _).1 h
    exact absurd (this.1 (a₁ := 0) (a₂ := 3) rfl) (by decide)
  rw [linearIndependent_idealPointMatrix_iff_not_on_circle_or_line, not_and_or, not_not,
    not_not] at hrep
  rcases hrep with ⟨o, R, hR, h⟩ | ⟨a', d, hd, h⟩
  · refine ⟨o, R, hR, ?_, ?_, ?_⟩
    · obtain ⟨z, hz, hzo⟩ := h 1
      rw [← OnePoint.coe_eq_coe.1 hz] at hzo
      exact hzo
    · obtain ⟨z, hz, hzo⟩ := h 2
      rw [← OnePoint.coe_eq_coe.1 hz] at hzo
      exact hzo
    · obtain ⟨z, hz, hzo⟩ := h 3
      rw [← OnePoint.coe_eq_coe.1 hz] at hzo
      exact hzo
  · refine absurd ⟨a', d, hd, fun i => ?_⟩ hT'.2
    fin_cases i
    · exact Or.inl rfl
    · exact h 1
    · exact h 2
    · exact h 3

/-- An ideal tetrahedron whose vertex `0` is `∞` has its other three vertices `a, b, c` in `ℂ`, and
is, as a set, the points `(w, t)` of `H³` with `w` in the closed triangle `abc` and `(w, t)` on
or above the hemisphere through `a, b, c`: the faces are included, the ideal vertices are not
points of `H³`. This makes precise the source's description of an ideal tetrahedron with a
vertex at `∞`.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered. -/
theorem toSet_eq_of_vertex_zero_eq_infty (T : IdealTetrahedron) (h0 : T.vertex 0 = ∞) :
    ∃ a b c o : ℂ, ∃ R : ℝ,
      T.vertex = ![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)] ∧ 0 < R ∧
      dist a o = R ∧ dist b o = R ∧ dist c o = R ∧
      T.toSet = {p : UpperHalfSpace | (⟨p.1 0, p.1 1⟩ : ℂ) ∈ convexHull ℝ {a, b, c} ∧
        R ^ 2 ≤ ‖(⟨p.1 0, p.1 1⟩ : ℂ) - o‖ ^ 2 + p.1 2 ^ 2} := by
  have hinj : Function.Injective T.vertex :=
    Function.Injective.of_comp (f := idealPointMatrix) T.linearIndependent.injective
  have hfin : ∀ i : Fin 4, i ≠ 0 → ∃ z : ℂ, (z : OnePoint ℂ) = T.vertex i := fun i hi =>
    OnePoint.ne_infty_iff_exists.1 fun h => hi (hinj (h.trans h0.symm))
  obtain ⟨a, ha⟩ := hfin 1 (by decide)
  obtain ⟨b, hb⟩ := hfin 2 (by decide)
  obtain ⟨c, hc⟩ := hfin 3 (by decide)
  have hT : T.vertex = ![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)] := by
    funext i
    fin_cases i
    · exact h0
    · exact ha.symm
    · exact hb.symm
    · exact hc.symm
  obtain ⟨o, R, hR, hao, hbo, hco⟩ := exists_circle_of_vertex_eq T a b c hT
  exact ⟨a, b, c, o, R, hT, hR, hao, hbo, hco, toSet_eq_of_vertex_eq T a b c o R hT hao hbo hco⟩

/-- Helper lemma: the Hermitian matrix of `g • p`, for the quaternionic Möbius action
`q ↦ (a q + b)(c q + d)⁻¹` of `g ∈ SL(2, ℂ)` on `H³`, is `g H gᴴ` for the Hermitian matrix `H` of
`p`: the action of the module is the linear action of `SL(2, ℂ)` on the hyperboloid model. It is
used to compare `toSet` with the source's description of an ideal tetrahedron.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered. -/
theorem hermitianMatrix_smul (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    hermitianMatrix (g • p) = (g : Matrix (Fin 2) (Fin 2) ℂ) * hermitianMatrix p *
      (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by
  set X : Quaternion ℝ := (g 0 0 : Quaternion ℝ) * p.toQuaternion + (g 0 1 : Quaternion ℝ)
    with hX
  set Y : Quaternion ℝ := (g 1 0 : Quaternion ℝ) * p.toQuaternion + (g 1 1 : Quaternion ℝ)
    with hY
  set Z := X * star Y with hZ
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hre := congrArg Complex.re hdet
  have him := congrArg Complex.im hdet
  simp only [Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.sub_im, Complex.mul_im,
    Complex.one_im] at hre him
  have hq : g.moebiusQuaternion p.toQuaternion = (Quaternion.normSq Y)⁻¹ • Z := by
    rw [Matrix.SpecialLinearGroup.moebiusQuaternion, Quaternion.inv_def, mul_smul_comm]
  have hx : (g • p).1 0 = (Quaternion.normSq Y)⁻¹ * Z.re := by
    change (g.moebiusQuaternion p.toQuaternion).re = _
    rw [hq, Quaternion.re_smul, smul_eq_mul]
  have hy : (g • p).1 1 = (Quaternion.normSq Y)⁻¹ * Z.imI := by
    change (g.moebiusQuaternion p.toQuaternion).imI = _
    rw [hq, Quaternion.imI_smul, smul_eq_mul]
  have ht : (g • p).1 2 = (Quaternion.normSq Y)⁻¹ * Z.imJ := by
    change (g.moebiusQuaternion p.toQuaternion).imJ = _
    rw [hq, Quaternion.imJ_smul, smul_eq_mul]
  have hJ : Z.imJ = p.1 2 := by
    simp only [hZ, hX, hY, toQuaternion_re,
      toQuaternion_imI, toQuaternion_imJ, toQuaternion_imK,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
      Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    linear_combination (p.1 2) * hre
  have hK : Z.imK = 0 := by
    simp only [hZ, hX, hY, toQuaternion_re,
      toQuaternion_imI, toQuaternion_imJ, toQuaternion_imK,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
      Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    linear_combination (p.1 2) * him
  have hN : Quaternion.normSq Z = Quaternion.normSq X * Quaternion.normSq Y := by
    rw [hZ, map_mul, Quaternion.normSq_star]
  have htp := p.height_pos
  have hn : 0 < Quaternion.normSq Y := by
    have h := (g • p).height_pos
    rw [ht, hJ] at h
    rcases (Quaternion.normSq_nonneg (a := Y)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', inv_zero, zero_mul] at h
      exact absurd h (lt_irrefl 0)
  have h00 : Z.re ^ 2 + Z.imI ^ 2 + p.1 2 ^ 2 = Quaternion.normSq X * Quaternion.normSq Y := by
    rw [← hN, Quaternion.normSq_def', hJ, hK]
    ring
  have hn0 : (Quaternion.normSq Y)⁻¹ ≠ 0 := inv_ne_zero hn.ne'
  have e00 : ((g • p).1 0 ^ 2 + (g • p).1 1 ^ 2 + (g • p).1 2 ^ 2) / (g • p).1 2 =
      Quaternion.normSq X / p.1 2 := by
    rw [hx, hy, ht, hJ, show ((Quaternion.normSq Y)⁻¹ * Z.re) ^ 2 +
      ((Quaternion.normSq Y)⁻¹ * Z.imI) ^ 2 + ((Quaternion.normSq Y)⁻¹ * p.1 2) ^ 2 =
      (Quaternion.normSq Y)⁻¹ * ((Quaternion.normSq Y)⁻¹ *
        (Z.re ^ 2 + Z.imI ^ 2 + p.1 2 ^ 2)) by ring, h00]
    field_simp
  have e01r : (g • p).1 0 / (g • p).1 2 = Z.re / p.1 2 := by
    rw [hx, ht, hJ, mul_div_mul_left _ _ hn0]
  have e01i : (g • p).1 1 / (g • p).1 2 = Z.imI / p.1 2 := by
    rw [hy, ht, hJ, mul_div_mul_left _ _ hn0]
  have e11 : 1 / (g • p).1 2 = Quaternion.normSq Y / p.1 2 := by
    rw [ht, hJ]
    field_simp
  have hL : hermitianMatrix (g • p) = !![((Quaternion.normSq X / p.1 2 : ℝ) : ℂ),
      ⟨Z.re / p.1 2, Z.imI / p.1 2⟩; ⟨Z.re / p.1 2, -(Z.imI / p.1 2)⟩,
      ((Quaternion.normSq Y / p.1 2 : ℝ) : ℂ)] := by
    rw [hermitianMatrix, e00, e01r, e01i, e11]
  rw [hL]
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [hermitianMatrix, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, hX, hY, hZ,
      Quaternion.normSq_def', toQuaternion_re,
      toQuaternion_imI, toQuaternion_imJ, toQuaternion_imK,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
      Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, sq]
    field_simp
    constructor <;> ring

/-- Helper lemma: the rank-one Hermitian matrix `u uᴴ` of a vector `u = (N, D)` of `ℂ²` is a
nonnegative multiple (positive when `u ≠ 0`) of the null matrix of the point `N / D` of `ℂ ∪ {∞}`
(of `∞` when `D = 0`). It is used to compare `toSet` with the description of the solid
tetrahedron in the source.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered. -/
theorem rankOne_eq_smul_idealPointMatrix (N D : ℂ) :
    !![N * starRingEnd ℂ N, N * starRingEnd ℂ D; D * starRingEnd ℂ N, D * starRingEnd ℂ D] =
      if D = 0 then normSq N • idealPointMatrix ∞
      else normSq D • idealPointMatrix ((N / D : ℂ) : OnePoint ℂ) := by
  split_ifs with hD
  · subst hD
    ext i j
    fin_cases i <;> fin_cases j <;> simp [idealPointMatrix, Complex.normSq_eq_conj_mul_self]
    ring
  · generalize hw : N / D = w
    have hN : N = w * D := by rw [← hw, div_mul_cancel₀ N hD]
    subst hN
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [idealPointMatrix, Complex.normSq_eq_conj_mul_self] <;> ring

/-- Helper lemma: for `g ∈ SL(2, ℂ)` and `v ∈ ℂ ∪ {∞}`, the matrix `g N gᴴ`, for the null matrix
`N` of `v`, is a positive multiple of the null matrix of the Möbius image `g • v` (Mathlib's action
of `GL(2, ℂ)` on `OnePoint ℂ`, `v ↦ (a v + b) / (c v + d)`). It is used to compare `toSet` with
the description of the solid tetrahedron in the source.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered. -/
theorem exists_pos_mul_idealPointMatrix_mul_conjTranspose (g : SL(2, ℂ)) (v : OnePoint ℂ) :
    ∃ r : ℝ, 0 < r ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) * idealPointMatrix v *
      (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
        r • idealPointMatrix ((g : GL (Fin 2) ℂ) • v) := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  induction v using OnePoint.rec with
  | infty =>
    have e : (g : Matrix (Fin 2) (Fin 2) ℂ) * idealPointMatrix ∞ *
        (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
        !![g 0 0 * starRingEnd ℂ (g 0 0), g 0 0 * starRingEnd ℂ (g 1 0);
          g 1 0 * starRingEnd ℂ (g 0 0), g 1 0 * starRingEnd ℂ (g 1 0)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [idealPointMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    rw [e, rankOne_eq_smul_idealPointMatrix, OnePoint.smul_infty_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    by_cases hc : g 1 0 = 0
    · have ha : g 0 0 ≠ 0 := by
        intro ha
        rw [ha, hc, zero_mul, mul_zero, sub_zero] at hdet
        exact zero_ne_one hdet
      exact ⟨normSq (g 0 0), normSq_pos.2 ha, by simp only [hc, if_true]⟩
    · exact ⟨normSq (g 1 0), normSq_pos.2 hc, by simp only [hc, if_false]⟩
  | coe z =>
    have e : (g : Matrix (Fin 2) (Fin 2) ℂ) * idealPointMatrix (z : OnePoint ℂ) *
        (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
        !![(g 0 0 * z + g 0 1) * starRingEnd ℂ (g 0 0 * z + g 0 1),
          (g 0 0 * z + g 0 1) * starRingEnd ℂ (g 1 0 * z + g 1 1);
          (g 1 0 * z + g 1 1) * starRingEnd ℂ (g 0 0 * z + g 0 1),
          (g 1 0 * z + g 1 1) * starRingEnd ℂ (g 1 0 * z + g 1 1)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [idealPointMatrix, Matrix.mul_apply, Fin.sum_univ_two,
          Complex.normSq_eq_conj_mul_self] <;> ring
    rw [e, rankOne_eq_smul_idealPointMatrix, OnePoint.smul_some_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    by_cases hD : g 1 0 * z + g 1 1 = 0
    · have hN : g 0 0 * z + g 0 1 ≠ 0 := by
        intro hN
        have e1 : g 0 1 = -(g 0 0 * z) := by linear_combination hN
        have e2 : g 1 1 = -(g 1 0 * z) := by linear_combination hD
        rw [e1, e2] at hdet
        exact zero_ne_one (by linear_combination hdet)
      exact ⟨normSq (g 0 0 * z + g 0 1), normSq_pos.2 hN, by simp only [hD, if_true]⟩
    · exact ⟨normSq (g 1 0 * z + g 1 1), normSq_pos.2 hD, by simp only [hD, if_false]⟩

open scoped Pointwise in
/-- For `g ∈ SL(2, ℂ)` and an ideal tetrahedron `T` there is an ideal tetrahedron `T'` whose
vertices are the Möbius images `g • T.vertex i` of the vertices of `T` (Mathlib's action of
`GL(2, ℂ)` on `OnePoint ℂ`, `v ↦ (a v + b) / (c v + d)`), and the image `g • T.toSet` of the solid
of `T` under the module's Möbius action of `SL(2, ℂ)` on `H³` (that it preserves `riemannianMetric`
is not proved here) is the solid `T'.toSet`: the solid is equivariant,
`g • T.toSet = (g · T).toSet`. This is the equivariance the source uses when it moves an ideal
tetrahedron by a Möbius transformation.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered. -/
theorem exists_vertex_eq_smul_and_smul_toSet_eq (g : SL(2, ℂ)) (T : IdealTetrahedron) :
    ∃ T' : IdealTetrahedron, (∀ i, T'.vertex i = (g : GL (Fin 2) ℂ) • T.vertex i) ∧
      g • T.toSet = T'.toSet := by
  have hmem : ∀ (h : SL(2, ℂ)) (v : Fin 4 → OnePoint ℂ) (p : UpperHalfSpace),
      p ∈ idealSimplex v → h • p ∈ idealSimplex (fun i => (h : GL (Fin 2) ℂ) • v i) := by
    rintro h v p ⟨c, hc, hH⟩
    choose r hr hrr using fun i => exists_pos_mul_idealPointMatrix_mul_conjTranspose h (v i)
    refine ⟨fun i => c i * r i, fun i => mul_nonneg (hc i) (hr i).le, ?_⟩
    rw [hermitianMatrix_smul, hH, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hrr i, smul_smul]
  have hback : ∀ v : OnePoint ℂ, ((g⁻¹ : SL(2, ℂ)) : GL (Fin 2) ℂ) • (g : GL (Fin 2) ℂ) • v = v :=
    fun v => by rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hli : LinearIndependent ℝ fun i => idealPointMatrix ((g : GL (Fin 2) ℂ) • T.vertex i) := by
    choose r hr hrr using fun i => exists_pos_mul_idealPointMatrix_mul_conjTranspose g⁻¹
      ((g : GL (Fin 2) ℂ) • T.vertex i)
    let φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
      { toFun := fun M => ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * M *
          ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose
        map_add' := fun M N => by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun s M => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    refine LinearIndependent.of_comp φ ?_
    have e : (φ ∘ fun i => idealPointMatrix ((g : GL (Fin 2) ℂ) • T.vertex i)) =
        (fun i => Units.mk0 (r i) (hr i).ne') • fun i => idealPointMatrix (T.vertex i) := by
      funext i
      change ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
          idealPointMatrix ((g : GL (Fin 2) ℂ) • T.vertex i) *
          ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
        r i • idealPointMatrix (T.vertex i)
      rw [hrr i, hback]
    rw [e]
    exact T.linearIndependent.units_smul _
  refine ⟨⟨fun i => (g : GL (Fin 2) ℂ) • T.vertex i, hli⟩, fun i => rfl, ?_⟩
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hmem g T.vertex p hp
  · intro hq
    refine ⟨g⁻¹ • q, ?_, smul_inv_smul g q⟩
    have := hmem g⁻¹ _ q hq
    simp only [hback] at this
    exact this

open scoped Pointwise in
/-- Every ideal tetrahedron `T` is moved by some `g ∈ SL(2, ℂ)` onto an ideal tetrahedron `T'`
whose vertex `0` is `∞`: the vertices of `T'` are the Möbius images `g • T.vertex i`, and
`g • T.toSet = T'.toSet`. Together with `toSet_eq_of_vertex_zero_eq_infty` this gives the
source's reduction to the case where one vertex of the tetrahedron is at `∞`.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered. -/
theorem exists_smul_toSet_eq_of_vertex_zero_eq_infty (T : IdealTetrahedron) :
    ∃ g : SL(2, ℂ), ∃ T' : IdealTetrahedron, T'.vertex 0 = ∞ ∧
      (∀ i, T'.vertex i = (g : GL (Fin 2) ℂ) • T.vertex i) ∧ g • T.toSet = T'.toSet := by
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℂ), (g : GL (Fin 2) ℂ) • T.vertex 0 = ∞ := by
    generalize T.vertex 0 = w
    induction w using OnePoint.rec with
    | infty => exact ⟨1, by rw [map_one, one_smul]⟩
    | coe z =>
      refine ⟨⟨!![0, -1; 1, -z], by simp [Matrix.det_fin_two]⟩, ?_⟩
      rw [OnePoint.smul_some_eq_ite, if_pos]
      change (1 : ℂ) * z + -z = 0
      ring
  obtain ⟨T', hv, hS⟩ := exists_vertex_eq_smul_and_smul_toSet_eq g T
  exact ⟨g, T', (hv 0).trans hg, hv, hS⟩

end UpperHalfSpace.IdealTetrahedron

