import Canon.KnotResurgence.NeumannZagier
import Canon.KnotResurgence.GluingRows.Sanity
import Canon.KnotResurgence.TriangulationDatum.Sanity
import Canon.Lemmas.KnotResurgence.FigureEightQuads
import Canon.Lemmas.KnotResurgence.ConjugateSeries
import Canon.Lemmas.FurtherTheory.KnotResurgence.MeridianPeripheral
import Canon.Lemmas.KnotResurgence.SymplecticProperty
import Canon.Lemmas.KnotResurgence.VolumeData
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Tests: Neumann–Zagier data and their perturbative series

* `negPolylog`: the rational functions of orders `0`, `-1`, `-2`, and the geometric series.
* `gaussianAverage`: the second and fourth moments of a centred Gaussian variable.
* `figureEight`: a datum of the figure-eight knot, with one-loop invariant `√-3 / 2` and first
  coefficient `11 i / (72 √3)` after adding `1/8`.
* `figureEightDG`: Dimofte–Garoufalidis's datum of the figure-eight knot, with the same invariant
  for every flattening and the first coefficient `11 i / (72 √3)`.
* the datum of the two-tetrahedra triangulation of the figure-eight knot complement is one, with
  invariant `± √-3 / 2`, and the eliminated flattening condition is the source's.
* the exponent of the formal Gaussian integral at `figureEightDG`.
* a datum comes from a triangulation, so `A Bᵀ` is symmetric and the rows of `(A B)` are
  independent; `det A` and `det B` may vanish.
* `unequal`: the golden matrices at two different shapes, with invariant `-2 √5`.
* every series begins with `1`, and the odd powers of `ħ^(1/2)` average to zero; for `det B ≠ 0`
  the covariance is symmetric.
* a datum is exactly what a triangulation, a peripheral curve, a solution of its gluing equations
  and a combinatorial flattening give; for a knot exterior and a meridian the matrices of the
  source give one; the flattenings of the figure-eight knot are the family of the source, and
  filling along the curve of its datum kills the group of the dual complex, as a meridian does.
-/

noncomputable section

open Finset
open scoped Nat

namespace NeumannZagierDatum.Sanity

open ConjugateSeries (mono mono_eq moment_6_0 moment_0_6 moment_4_0 moment_0_4 moment_2_0 moment_0_2
  moment_1_1 moment_0_0 moment_3_1 moment_1_3 moment_3_3)

open MvPolynomial in
/-- The Laplacian of the formal Gaussian average. -/
def laplacian {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (q : MvPolynomial ι ℂ) :
    MvPolynomial ι ℂ :=
  ∑ a, ∑ b, C (P a b) * pderiv a (pderiv b q)

lemma laplacian_zero {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) : laplacian P 0 = 0 := by
  simp [laplacian]

lemma iterate_laplacian_eq_zero_of_le {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ)
    (p : MvPolynomial ι ℂ) {m j : ℕ} (h : (laplacian P)^[m] p = 0) (hj : m ≤ j) :
    (laplacian P)^[j] p = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm, Function.iterate_add_apply, h]
  exact Function.iterate_fixed (laplacian_zero P) d

lemma totalDegree_pderiv_lt {ι : Type*} {f : MvPolynomial ι ℂ} {i : ι}
    (h : MvPolynomial.pderiv i f ≠ 0) :
    (MvPolynomial.pderiv i f).totalDegree < f.totalDegree := by
  classical
  obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup (MvPolynomial.pderiv i f).support
    (MvPolynomial.support_nonempty.mpr h) fun s => s.sum fun _ e => e
  have hm' : m + Finsupp.single i 1 ∈ f.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    have h1 := MvPolynomial.coeff_pderiv f m (i := i)
    rw [h0, zero_mul] at h1
    exact MvPolynomial.mem_support_iff.mp hm h1
  have h2 := MvPolynomial.le_totalDegree hm'
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h2
  have h3 : (MvPolynomial.pderiv i f).totalDegree = m.sum fun _ e => e := hdeg
  omega

lemma laplacian_lt {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (q : MvPolynomial ι ℂ)
    (h : laplacian P q ≠ 0) : (laplacian P q).totalDegree < q.totalDegree := by
  have hterm : ∀ a b, MvPolynomial.pderiv a (MvPolynomial.pderiv b q) ≠ 0 →
      (MvPolynomial.C (P a b) * MvPolynomial.pderiv a (MvPolynomial.pderiv b q)).totalDegree <
        q.totalDegree := by
    intro a b hab
    have hb : MvPolynomial.pderiv b q ≠ 0 := fun e => hab (by rw [e, map_zero])
    refine lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (totalDegree_pderiv_lt hab).trans (totalDegree_pderiv_lt hb)
  have hpos : 0 < q.totalDegree := by
    by_contra h0
    apply h
    have hz : ∀ b, MvPolynomial.pderiv b q = 0 := fun b => by
      by_contra hb
      exact h0 (lt_of_le_of_lt (Nat.zero_le _) (totalDegree_pderiv_lt hb))
    simp [laplacian, hz]
  unfold laplacian
  refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (by simpa using hpos.ne'))).mpr fun a _ => ?_
  refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (by simpa using hpos.ne'))).mpr fun b _ => ?_
  by_cases hab : MvPolynomial.pderiv a (MvPolynomial.pderiv b q) = 0
  · simpa [hab] using hpos
  · exact hterm a b hab

lemma iterate_laplacian_eq_zero {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ)
    (p : MvPolynomial ι ℂ) : (laplacian P)^[p.totalDegree + 1] p = 0 := by
  induction hd : p.totalDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    by_cases h : laplacian P p = 0
    · rw [Function.iterate_succ_apply, h]
      exact Function.iterate_fixed (laplacian_zero P) d
    · have hlt := laplacian_lt P p h
      rw [hd] at hlt
      rw [Function.iterate_succ_apply]
      exact iterate_laplacian_eq_zero_of_le P _ (ih _ hlt _ rfl) (by omega)

/-- The average can be summed up to any order at which the iterated Laplacian vanishes. -/
lemma gaussianAverage_eq {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (p : MvPolynomial ι ℂ)
    (m : ℕ) (h : (laplacian P)^[m] p = 0) :
    MvPolynomial.gaussianAverage P p = ∑ j ∈ range m,
      MvPolynomial.constantCoeff ((laplacian P)^[j] p) / ((2 : ℂ) ^ j * (j ! : ℂ)) := by
  have key : ∀ n, (laplacian P)^[n] p = 0 → ∀ n' ≥ n,
      (∑ j ∈ range n',
        MvPolynomial.constantCoeff ((laplacian P)^[j] p) / ((2 : ℂ) ^ j * (j ! : ℂ))) =
      ∑ j ∈ range n,
        MvPolynomial.constantCoeff ((laplacian P)^[j] p) / ((2 : ℂ) ^ j * (j ! : ℂ)) := by
    intro n hn n' hn'
    refine (Finset.sum_subset (range_subset_range.2 hn') fun j _ hj => ?_).symm
    rw [iterate_laplacian_eq_zero_of_le P p hn (by simpa using hj)]
    simp
  have h1 := key _ (iterate_laplacian_eq_zero P p) (max (p.totalDegree + 1) m) (le_max_left _ _)
  have h2 := key _ h (max (p.totalDegree + 1) m) (le_max_right _ _)
  exact h1.symm.trans h2

lemma laplacian_add {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (p q : MvPolynomial ι ℂ) :
    laplacian P (p + q) = laplacian P p + laplacian P q := by
  simp [laplacian, mul_add, sum_add_distrib]

lemma laplacian_C_mul {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (c : ℂ) (p : MvPolynomial ι ℂ) :
    laplacian P (MvPolynomial.C c * p) = MvPolynomial.C c * laplacian P p := by
  simp only [laplacian, MvPolynomial.pderiv_C_mul, Finset.mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_left_comm _ _ _

lemma iterate_laplacian_add {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (j : ℕ)
    (p q : MvPolynomial ι ℂ) :
    (laplacian P)^[j] (p + q) = (laplacian P)^[j] p + (laplacian P)^[j] q := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply', ih, laplacian_add]

lemma iterate_laplacian_C_mul {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (j : ℕ) (c : ℂ)
    (p : MvPolynomial ι ℂ) :
    (laplacian P)^[j] (MvPolynomial.C c * p) = MvPolynomial.C c * (laplacian P)^[j] p := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply', ih, laplacian_C_mul]

/-- The formal Gaussian average is additive. -/
theorem gaussianAverage_add {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ)
    (p q : MvPolynomial ι ℂ) :
    MvPolynomial.gaussianAverage P (p + q) =
      MvPolynomial.gaussianAverage P p + MvPolynomial.gaussianAverage P q := by
  have hp : (laplacian P)^[max (p.totalDegree + 1) (q.totalDegree + 1)] p = 0 :=
    iterate_laplacian_eq_zero_of_le P p (iterate_laplacian_eq_zero P p) (le_max_left _ _)
  have hq : (laplacian P)^[max (p.totalDegree + 1) (q.totalDegree + 1)] q = 0 :=
    iterate_laplacian_eq_zero_of_le P q (iterate_laplacian_eq_zero P q) (le_max_right _ _)
  rw [gaussianAverage_eq P (p + q) _ (by rw [iterate_laplacian_add, hp, hq, add_zero]),
    gaussianAverage_eq P p _ hp, gaussianAverage_eq P q _ hq, ← sum_add_distrib]
  simp only [iterate_laplacian_add, map_add, add_div]

/-- The formal Gaussian average is homogeneous. -/
theorem gaussianAverage_C_mul {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (c : ℂ)
    (p : MvPolynomial ι ℂ) :
    MvPolynomial.gaussianAverage P (MvPolynomial.C c * p) =
      c * MvPolynomial.gaussianAverage P p := by
  have h := iterate_laplacian_eq_zero P p
  rw [gaussianAverage_eq P _ _ (by rw [iterate_laplacian_C_mul, h, mul_zero]),
    gaussianAverage_eq P p _ h, Finset.mul_sum]
  simp only [iterate_laplacian_C_mul, map_mul, MvPolynomial.constantCoeff_C, mul_div_assoc]

/-- The coefficient of `exp E` at `n` for a series without constant term. -/
lemma coeff_exp_subst {S : Type*} [CommRing S] [Algebra ℚ S] (E : PowerSeries S)
    (hE : PowerSeries.constantCoeff E = 0) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp ℚ).subst E) =
      ∑ j ∈ range (n + 1), (1 / (j ! : ℚ)) • PowerSeries.coeff n (E ^ j) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hE)]
  rw [finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · simp
  · intro d hd
    simp only [Function.mem_support] at hd
    by_contra hdn
    apply hd
    have : PowerSeries.coeff n (E ^ d) = 0 := by
      apply PowerSeries.coeff_of_lt_order
      refine lt_of_lt_of_le ?_ (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hE)
      simp only [coe_range, Set.mem_Iio, not_lt] at hdn
      exact_mod_cast hdn
    simp [this]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma constantCoeff_exponentSeries (D : NeumannZagierDatum ι) :
    PowerSeries.constantCoeff D.exponentSeries = 0 := by
  simp [exponentSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Every perturbative series begins with `1`. -/
theorem coeff_zero_perturbativeSeries (D : NeumannZagierDatum ι) :
    PowerSeries.coeff 0 D.perturbativeSeries = 1 := by
  rw [perturbativeSeries, PowerSeries.coeff_mk, mul_zero,
    coeff_exp_subst _ (constantCoeff_exponentSeries D)]
  rw [gaussianAverage_eq _ _ 1 (by simp [laplacian])]
  simp

/-- No datum has a shape equal to `1`. -/
theorem z_ne_one (D : NeumannZagierDatum ι) (i : ι) : D.z i ≠ 1 := (D.z_ne i).2

/-- No datum has `A = B = 0`: the rows of `(A B)` are independent. -/
theorem not_datum_of_dependent (D : NeumannZagierDatum (Fin 1)) :
    ¬(D.A = !![0] ∧ D.B = !![0]) := fun h => by
  have := congrFun (D.full_rank 1 (by simp [h.1]) (by simp [h.2])) 0
  simp at this

/-- The equation `(z z'')² = -1` has a solution but no integral flattening, so it is no datum. -/
theorem not_datum_of_odd (D : NeumannZagierDatum (Fin 1)) :
    ¬(D.A = !![2] ∧ D.B = !![2] ∧ D.ν 0 = 1) := fun ⟨hA, hB, hν⟩ => by
  have h := congrFun D.flattening 0
  rw [hA, hB] at h
  simp [dotProduct, hν] at h
  omega

theorem negPolylog_zero (x : ℂ) : Complex.negPolylog 0 x = x / (1 - x) := by
  simp [Complex.negPolylog, Nat.stirlingSecond]

theorem negPolylog_zero_hasSum (x : ℂ) (hx : ‖x‖ < 1) :
    HasSum (fun m : ℕ => x ^ (m + 1)) (Complex.negPolylog 0 x) := by
  rw [negPolylog_zero, div_eq_mul_inv]
  simpa [pow_succ, mul_comm] using (hasSum_geometric_of_norm_lt_one hx).mul_left x

theorem negPolylog_one_two : Complex.negPolylog 1 (1 / 2) = 2 ∧
    Complex.negPolylog 2 (1 / 2) = 6 := by
  constructor <;> simp [Complex.negPolylog, sum_range_succ, Nat.stirlingSecond] <;> norm_num

/-- The shape `exp (π i / 3)` of the regular ideal tetrahedron. -/
def w : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

lemma w_sq : w ^ 2 = w - 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [pow_two]
  apply Complex.ext <;> simp [w] <;> nlinarith

lemma w_ne_zero : w ≠ 0 := fun h => by simpa [w] using congrArg Complex.re h

lemma one_div_w : 1 / w = 1 - w := by
  rw [div_eq_iff w_ne_zero]; linear_combination w_sq

lemma one_sub_one_div_w : 1 - 1 / w = w := by rw [one_div_w]; ring

/-- The datum of the figure-eight knot at the complete structure: an edge and a meridian. -/
def figureEight : NeumannZagierDatum (Fin 2) where
  A := !![2, 2; -1, -1]
  B := !![1, 1; -1, 0]
  ν := ![2, -1]
  z _ := w
  f := ![0, 0]
  f'' := ![1, 1]
  attached := TuraevViro.GluedTetrahedra.FigureEightQuads.attached_dg_back
  z_ne _ := ⟨w_ne_zero, fun h => by simpa [w] using congrArg Complex.re h⟩
  equation i := by
    have h3 : w ^ 3 = -1 := by linear_combination (w + 1) * w_sq
    fin_cases i <;> simp only [Fin.prod_univ_two, one_sub_one_div_w] <;>
      simp [zpow_ofNat] <;> field_simp [w_ne_zero]
    · linear_combination (w ^ 3 - 1) * h3
    · linear_combination h3
  flattening := by decide

/-- The one-loop invariant of the figure-eight knot is `√-3 / 2`. -/
theorem oneLoop_figureEight : figureEight.oneLoop = Complex.I * Real.sqrt 3 / 2 := by
  have hI : Complex.I * (Real.sqrt 3 : ℂ) = 2 * w - 1 := by
    apply Complex.ext
    · simp [w]
    · simp [w]; ring
  rw [hI]
  simp only [oneLoop, figureEight, Fin.prod_univ_two, one_sub_one_div_w]
  rw [show w⁻¹ = 1 - w by rw [← one_div_w, one_div]]
  simp [Matrix.det_fin_two, Matrix.add_apply, Matrix.map_apply]
  linear_combination (-w ^ 2 - w + 1) * w_sq

theorem oneLoop_figureEight_sq : figureEight.oneLoop ^ 2 = -3 / 4 := by
  rw [oneLoop_figureEight, div_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Dimofte–Garoufalidis's datum of the figure-eight knot: `A = (2 2; 1 1)`, `B = (1 1; 1 0)`,
`η = (2, 1)`, flattening `(0, 1, 0; 1, 0, 0)`. -/
def figureEightDG : NeumannZagierDatum (Fin 2) where
  A := !![2, 2; 1, 1]
  B := !![1, 1; 1, 0]
  ν := ![2, 1]
  z _ := w
  f := ![0, 1]
  f'' := ![0, 0]
  attached := TuraevViro.GluedTetrahedra.FigureEightQuads.attached_dg
  z_ne _ := ⟨w_ne_zero, fun h => by simpa [w] using congrArg Complex.re h⟩
  equation i := by
    have h3 : w ^ 3 = -1 := by linear_combination (w + 1) * w_sq
    fin_cases i <;> simp only [Fin.prod_univ_two, one_sub_one_div_w] <;>
      simp [zpow_ofNat]
    · linear_combination (w ^ 3 - 1) * h3
    · linear_combination h3
  flattening := by decide

/-- Its invariant is the value `± √-3 / 2` of the source. -/
theorem oneLoop_figureEightDG : figureEightDG.oneLoop = Complex.I * Real.sqrt 3 / 2 := by
  have hI : Complex.I * (Real.sqrt 3 : ℂ) = 2 * w - 1 := by
    apply Complex.ext
    · simp [w]
    · simp [w]; ring
  rw [hI]
  simp only [oneLoop, figureEightDG, Fin.prod_univ_two, one_sub_one_div_w]
  have hw : w⁻¹ = 1 - w := by rw [← one_div_w, one_div]
  simp [Matrix.det_fin_two, Matrix.add_apply, Matrix.map_apply, hw]
  linear_combination (-w) * w_sq

/-- The source's matrices give a datum; `det A` vanishes. -/
theorem exists_datum : ∃ D : NeumannZagierDatum (Fin 2),
    D.A = !![2, 2; 1, 1] ∧ D.B = !![1, 1; 1, 0] ∧ D.A.det = 0 :=
  ⟨figureEightDG, rfl, rfl, by simp [figureEightDG, Matrix.det_fin_two]⟩

/-- Up to its sign the invariant is `√-3 / 2` whatever the flattening of that triangulation. -/
theorem oneLoop_sq_figureEightDG (D : NeumannZagierDatum (Fin 2)) (hA : D.A = !![2, 2; 1, 1])
    (hB : D.B = !![1, 1; 1, 0]) (hν : D.ν = ![2, 1]) (hz : ∀ i, D.z i = w) :
    D.oneLoop ^ 2 = -3 / 4 := by
  have h0 := congrFun D.flattening 0
  have h1 := congrFun D.flattening 1
  rw [hA, hB, hν] at h0 h1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have e : D.f'' 0 + D.f'' 1 + (-D.f 0 + -D.f 1) = 2 - 3 * (D.f 0 + D.f 1) := by omega
  have h3 : w ^ 3 = -1 := by linear_combination (w + 1) * w_sq
  have hm : (w ^ (2 - 3 * (D.f 0 + D.f 1))) ^ 2 = w ^ 4 := by
    rw [← zpow_natCast _ 2, ← zpow_mul, show (2 - 3 * (D.f 0 + D.f 1)) * ((2 : ℕ) : ℤ) =
      ((4 : ℕ) : ℤ) + ((6 : ℕ) : ℤ) * (-(D.f 0 + D.f 1)) by push_cast; ring, zpow_add₀ w_ne_zero,
      zpow_mul, zpow_natCast, zpow_natCast, show w ^ 6 = 1 by
        linear_combination (w ^ 3 - 1) * h3, one_zpow, mul_one]
  have hmon : (∏ j, D.z j ^ D.f'' j * (1 - 1 / D.z j) ^ (-D.f j)) =
      w ^ (2 - 3 * (D.f 0 + D.f 1)) := by
    simp only [Fin.prod_univ_two, hz, one_sub_one_div_w, ← zpow_add₀ w_ne_zero, ← e]
    congr 1
    ring
  have hdet : (D.A.map (Int.cast : ℤ → ℂ) * Matrix.diagonal (fun j => 1 - 1 / D.z j) +
      D.B.map (Int.cast : ℤ → ℂ) * Matrix.diagonal (fun j => (D.z j)⁻¹)).det = w - 2 := by
    simp only [hA, hB, hz, one_sub_one_div_w, show w⁻¹ = 1 - w by rw [← one_div_w, one_div]]
    simp [Matrix.det_fin_two, Matrix.add_apply, Matrix.map_apply]
    linear_combination w_sq
  rw [oneLoop, hmon, hdet, div_pow, mul_pow, hm]
  linear_combination ((w ^ 4 - 3 * w ^ 3 + 3 * w + 3) / 4) * w_sq

/-- A quad type with `det B = 0` still gives a datum, with the same invariant up to sign. -/
theorem exists_datum_det_zero :
    ∃ D : NeumannZagierDatum (Fin 2), D.B.det = 0 ∧ D.oneLoop ^ 2 = -3 / 4 := by
  refine ⟨⟨!![1, -2; -1, 1], !![-1, -1; 0, 0], ![-1, 0], fun _ => w, ![0, 0], ![1, 0],
    TuraevViro.GluedTetrahedra.FigureEightQuads.attached_singular,
    fun _ => ⟨w_ne_zero, fun h => by simpa [w] using congrArg Complex.re h⟩, fun i => ?_,
    by decide⟩, by simp [Matrix.det_fin_two], ?_⟩
  · have h3 : w ^ 3 = -1 := by linear_combination (w + 1) * w_sq
    fin_cases i <;> simp only [Fin.prod_univ_two, one_sub_one_div_w] <;>
      simp [zpow_ofNat, w_ne_zero] <;> field_simp [w_ne_zero] <;> linear_combination h3
  · simp only [oneLoop, Fin.prod_univ_two, one_sub_one_div_w,
      show w⁻¹ = 1 - w by rw [← one_div_w, one_div]]
    simp [Matrix.det_fin_two, Matrix.add_apply, Matrix.map_apply]
    grind [w_sq]

open TuraevViro in
/-- A row of an edge has entries of absolute value at most `2`, as each pair of opposite edges
has two edges. -/
theorem abs_le_two_of_attached (D : NeumannZagierDatum (Fin 2)) :
    ∃ i, ∀ j, |D.A i j| ≤ 2 ∧ |D.B i j| ≤ 2 := by
  obtain ⟨M, _, T, tet, L, -, -, e, i₀, h⟩ := D.attached
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, i ≠ i₀ := exists_ne i₀
  have hc : ∀ (x : T.Edge) (t : T.Tet) (k : Fin 3), (T.edgeCount x t k : ℤ) ≤ 2 := fun x t k => by
    have : ∀ k : Fin 3, #{s : TetEdge | s.parameterIndex = k} = 2 := by decide
    refine Int.ofNat_le.2 (le_trans (card_le_card fun s hs => ?_) (this k).le)
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact hs.2
  refine ⟨i, fun j => ?_⟩
  rw [((h i).1 hi).1 j |>.1, ((h i).1 hi).1 j |>.2, abs_sub_le_iff, abs_sub_le_iff]
  have := hc (e i) (tet j) 0
  have := hc (e i) (tet j) 1
  have := hc (e i) (tet j) 2
  omega

/-- Three times the matrices of the figure-eight knot, though symplectic up to a factor and with a
solution and a flattening, are no datum: they come from no triangulation. -/
theorem not_datum_tripled (D : NeumannZagierDatum (Fin 2)) :
    ¬(D.A = !![6, 6; 3, 3] ∧ D.B = !![3, 3; 3, 0]) := fun ⟨hA, hB⟩ => by
  obtain ⟨i, hi⟩ := abs_le_two_of_attached D
  have := (hi 0).1
  rw [hA] at this
  fin_cases i <;> simp at this

open TuraevViro TuraevViro.GluedTetrahedra in
/-- The notion of the source: the ideal triangulation of the figure-eight knot complement by two
tetrahedra gives a datum with a meridional loop, of invariant `± √-3 / 2`. -/
theorem exists_datum_of_triangulation :
    ∃ (L : IdealExamples.figureEight.CuspLoop) (D : NeumannZagierDatum Bool),
      IdealExamples.figureEight.IsNeumannZagierDatum L D ∧ D.oneLoop ^ 2 = -3 / 4 := by
  refine ⟨FigureEightCusp.shortLoop, DatumSanity.figureEightDatum,
    DatumSanity.isNeumannZagierDatum_shortLoop, ?_⟩
  have h := FigureEightCusp.ω_sq
  have hinv : (FigureEightCusp.ω)⁻¹ = 1 - FigureEightCusp.ω :=
    inv_eq_of_mul_eq_one_right (by linear_combination -h)
  have h1 : 1 - 1 / FigureEightCusp.ω = FigureEightCusp.ω := by rw [one_div, hinv]; ring
  have hval : DatumSanity.figureEightDatum.oneLoop = (1 - 2 * FigureEightCusp.ω) / 2 := by
    simp only [oneLoop, Fintype.prod_bool, h1]
    rw [← Matrix.det_submatrix_equiv_self finTwoEquiv]
    simp [Matrix.det_fin_two, Matrix.add_apply, Matrix.mul_diagonal, hinv, finTwoEquiv]
    linear_combination FigureEightCusp.ω * h
  rw [hval]
  linear_combination h

/-- Eliminating `f' = 1 - f - f''` turns the source's conditions `G f + G' f' + G'' f'' = c` into
`A f + B f'' = η` for `A = G - G'`, `B = G'' - G'`, `η = c - G' 1`. -/
theorem flattening_three (D : NeumannZagierDatum ι) (G G' G'' : Matrix ι ι ℤ) (c : ι → ℤ)
    (hA : D.A = G - G') (hB : D.B = G'' - G') (hν : D.ν = c - G'.mulVec fun _ => 1) (i : ι) :
    ∑ j, (G i j * D.f j + G' i j * (1 - D.f j - D.f'' j) + G'' i j * D.f'' j) = c i := by
  have h := congrFun D.flattening i
  rw [hA, hB, hν] at h
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply] at h
  rw [← sum_add_distrib, eq_sub_iff_add_eq, ← sum_add_distrib] at h
  rw [← h]
  exact sum_congr rfl fun j _ => by ring

lemma laplacian_monomial (P : Matrix (Fin 1) (Fin 1) ℂ) (c : ℂ) (k : ℕ) :
    laplacian P (MvPolynomial.C c * MvPolynomial.X 0 ^ (k + 2)) =
      MvPolynomial.C (c * P 0 0 * (k + 2) * (k + 1)) * MvPolynomial.X 0 ^ k := by
  simp only [laplacian, Fin.sum_univ_one, MvPolynomial.C_mul_X_pow_eq_monomial,
    MvPolynomial.pderiv_monomial_single, MvPolynomial.C_mul_monomial, Nat.add_sub_cancel,
    show k + 2 - 1 = k + 1 from rfl]
  congr 1
  push_cast
  ring

lemma laplacian_const (P : Matrix (Fin 1) (Fin 1) ℂ) (c : ℂ) :
    laplacian P (MvPolynomial.C c) = 0 := by
  simp [laplacian]

/-- The average of an even sextic is read off from the moments `σ`, `3 σ²`, `15 σ³`. -/
theorem gaussianAverage_sextic (P : Matrix (Fin 1) (Fin 1) ℂ) (a b c d : ℂ) :
    MvPolynomial.gaussianAverage P (MvPolynomial.C a * MvPolynomial.X 0 ^ 6 +
        MvPolynomial.C b * MvPolynomial.X 0 ^ 4 + MvPolynomial.C c * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C d) =
      15 * a * P 0 0 ^ 3 + 3 * b * P 0 0 ^ 2 + c * P 0 0 + d := by
  set X := (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)
  set C := (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 1) ℂ)
  have h1 : laplacian P (C a * X ^ 6 + C b * X ^ 4 + C c * X ^ 2 + C d) =
      C (30 * a * P 0 0) * X ^ 4 + C (12 * b * P 0 0) * X ^ 2 + C (2 * c * P 0 0) := by
    simp only [laplacian_add, C, X]
    rw [laplacian_monomial P a 4, laplacian_monomial P b 2, laplacian_monomial P c 0,
      laplacian_const]
    norm_num [map_ofNat]
    ring
  have h2 : laplacian P (C (30 * a * P 0 0) * X ^ 4 + C (12 * b * P 0 0) * X ^ 2 +
      C (2 * c * P 0 0)) = C (360 * a * P 0 0 ^ 2) * X ^ 2 + C (24 * b * P 0 0 ^ 2) := by
    simp only [laplacian_add, C, X]
    rw [laplacian_monomial P _ 2, laplacian_monomial P _ 0, laplacian_const]
    norm_num [map_ofNat]
    ring
  have h3 : laplacian P (C (360 * a * P 0 0 ^ 2) * X ^ 2 + C (24 * b * P 0 0 ^ 2)) =
      C (720 * a * P 0 0 ^ 3) := by
    simp only [laplacian_add, C, X]
    rw [laplacian_monomial P _ 0, laplacian_const]
    norm_num [map_ofNat]
    ring
  have h4 : laplacian P (C (720 * a * P 0 0 ^ 3)) = 0 := laplacian_const P _
  rw [gaussianAverage_eq P _ 4 (by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4])]
  simp only [sum_range_succ, sum_range_zero, Function.iterate_succ_apply',
    Function.iterate_zero_apply, h1, h2, h3]
  simp [C, X, Nat.factorial]
  ring

/-- The quadratic form of the figure-eight datum has every entry `1`. -/
lemma quadraticMatrix_figureEight : figureEight.quadraticMatrix = !![1, 1; 1, 1] := by
  have hB : (figureEight.B.map (Int.cast : ℤ → ℂ))⁻¹ = !![0, -1; 1, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [figureEight, Matrix.mul_apply, Fin.sum_univ_two]
  rw [quadraticMatrix, hB]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [figureEight, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]

lemma propagator_figureEight : figureEight.propagator =
    !![(1 - 2 * w) / 3, (w - 2) / 3; (w - 2) / 3, (1 - 2 * w) / 3] := by
  have h1 : 1 / (1 - w) = w := by
    rw [div_eq_iff]
    · linear_combination w_sq
    · intro h
      have := congrArg Complex.re h
      simp [w] at this
      linarith
  refine Matrix.inv_eq_right_inv ?_
  rw [quadraticMatrix_figureEight]
  have hz : ∀ i, figureEight.z i = w := fun _ => rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hz, h1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, Matrix.vecHead,
      Matrix.vecTail, -one_div] <;>
    grind [w_sq]

/-- The first coefficient of the series of the figure-eight knot, plus `1/8` out of the ambiguity
`ℤ / 24`, is `11 i / (72 √3)`, as the source's two-loop invariant. -/
theorem coeff_one_figureEight :
    PowerSeries.coeff 1 figureEight.perturbativeSeries + 1 / 8 =
      -(11 / (72 * (Complex.I * Real.sqrt 3))) := by
  have hI : Complex.I * (Real.sqrt 3 : ℂ) = 2 * w - 1 := by
    apply Complex.ext
    · simp [w]
    · simp [w]; ring
  have hB : (figureEight.B.map (Int.cast : ℤ → ℂ))⁻¹ = !![0, -1; 1, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [figureEight, Matrix.mul_apply, Fin.sum_univ_two]
  have hu : (1 / w) / (1 - 1 / w) = -w := by
    rw [one_sub_one_div_w, div_eq_iff w_ne_zero, one_div_w]
    linear_combination w_sq
  have hz : ∀ i, figureEight.z i = w := fun _ => rfl
  have hL : Complex.negPolylog 0 (1 / w) = -w ∧ Complex.negPolylog 1 (1 / w) = -1 ∧
      Complex.negPolylog 2 (1 / w) = 2 * w - 1 := by
    simp only [Complex.negPolylog, sum_range_succ, sum_range_zero, hu]
    norm_num [Nat.stirlingSecond, Nat.factorial]
    refine ⟨?_, ?_⟩ <;> grind [w_sq]
  have hν : ∀ i, figureEight.ν i = ![2, -1] i := fun _ => rfl
  have hf : ∀ i, figureEight.f i = 0 := fun i => by fin_cases i <;> rfl
  rw [perturbativeSeries, PowerSeries.coeff_mk,
    coeff_exp_subst _ (constantCoeff_exponentSeries figureEight)]
  have h1 : PowerSeries.coeff 1 figureEight.exponentSeries =
      MvPolynomial.C (1/6 : ℂ) * mono 3 0 + MvPolynomial.C ((w - 1)/2) * mono 1 0 +
      MvPolynomial.C (1/6 : ℂ) * mono 0 3 + MvPolynomial.C ((w - 1)/2) * mono 0 1 := by
    apply MvPolynomial.funext
    intro x
    simp [sum_range_succ, exponentSeries, hz, hL, hB, hν, Matrix.mulVec, dotProduct,
      Nat.factorial, Fin.sum_univ_two, mono_eq, -one_div]
    ring
  have h2 : PowerSeries.coeff 2 figureEight.exponentSeries =
      MvPolynomial.C ((2 * w - 1)/24) * mono 4 0 + MvPolynomial.C (-1/4 : ℂ) * mono 2 0 +
      MvPolynomial.C ((2 * w - 1)/24) * mono 0 4 + MvPolynomial.C (-1/4 : ℂ) * mono 0 2 +
      MvPolynomial.C (-w/6) * mono 0 0 := by
    apply MvPolynomial.funext
    intro x
    simp [sum_range_succ, exponentSeries, hz, hL, hf, Nat.factorial, Fin.sum_univ_two, mono_eq,
      -one_div]
    ring
  have h0 := constantCoeff_exponentSeries figureEight
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
  have hp : (∑ j ∈ range (2 * 1 + 1),
      (1 / (j ! : ℚ)) • PowerSeries.coeff (2 * 1) (figureEight.exponentSeries ^ j)) =
      MvPolynomial.C (1/72 : ℂ) * mono 6 0 + MvPolynomial.C (1/36 : ℂ) * mono 3 3 +
      MvPolynomial.C (1/72 : ℂ) * mono 0 6 +
      MvPolynomial.C ((2 * w - 1)/24 + (w - 1)/12) * mono 4 0 +
      MvPolynomial.C ((w - 1)/12) * mono 3 1 + MvPolynomial.C ((w - 1)/12) * mono 1 3 +
      MvPolynomial.C ((2 * w - 1)/24 + (w - 1)/12) * mono 0 4 +
      MvPolynomial.C (-1/4 + (w - 1)^2/8) * mono 2 0 + MvPolynomial.C ((w - 1)^2/4) * mono 1 1 +
      MvPolynomial.C (-1/4 + (w - 1)^2/8) * mono 0 2 + MvPolynomial.C (-w/6) * mono 0 0 := by
    have hsum : (∑ j ∈ range (2 * 1 + 1),
        (1 / (j ! : ℚ)) • PowerSeries.coeff (2 * 1) (figureEight.exponentSeries ^ j)) =
        PowerSeries.coeff 2 figureEight.exponentSeries + MvPolynomial.C (1/2 : ℂ) *
          (PowerSeries.coeff 1 figureEight.exponentSeries *
            PowerSeries.coeff 1 figureEight.exponentSeries) := by
      simp [sum_range_succ, pow_two figureEight.exponentSeries, PowerSeries.coeff_mul,
        Finset.Nat.antidiagonal_succ, h0, Algebra.smul_def]
    rw [hsum, h1, h2]
    apply MvPolynomial.funext
    intro x
    simp only [map_add, map_mul, MvPolynomial.eval_C, mono_eq, map_pow, MvPolynomial.eval_X]
    ring
  rw [hp, hI]
  simp only [gaussianAverage_add, gaussianAverage_C_mul, moment_6_0, moment_3_3, moment_0_6,
    moment_4_0, moment_3_1, moment_1_3, moment_0_4, moment_2_0, moment_1_1, moment_0_2,
    moment_0_0, propagator_figureEight]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  have h3 : (2 * w - 1) ^ 2 = -3 := by linear_combination 4 * w_sq
  have hne : (2 * w - 1 : ℂ) ≠ 0 := fun h => by rw [h] at h3; norm_num at h3
  push_cast
  field_simp
  grind [w_sq]

/-- In the equation the second parameter is `1 - 1/z`: two equal real shapes with
`(z² z'')² = 1` satisfy `z² = z + 1`. -/
theorem sq_of_real_shapes (D : NeumannZagierDatum (Fin 2)) (hA : D.A = !![2, 2; -2, 2])
    (hB : D.B = !![1, 1; -2, 2]) (hν : D.ν = ![2, 0]) (x : ℝ) (hz : ∀ i, D.z i = x) :
    x ^ 2 = x + 1 := by
  have h0 : x ≠ 0 := fun h => (D.z_ne 0).1 (by rw [hz, h]; simp)
  have h := D.equation 0
  rw [hA, hB, hν] at h
  simp [Fin.prod_univ_two, hz, zpow_ofNat] at h
  have hr : (x ^ 2 * (1 - x⁻¹)) ^ 2 = 1 := by
    have h' : ((x : ℂ) ^ 2 * (1 - (x : ℂ)⁻¹)) ^ 2 = 1 := by linear_combination h
    exact_mod_cast h'
  have hx : x ^ 2 * (1 - x⁻¹) = x ^ 2 - x := by field_simp
  rw [hx] at hr
  rcases sq_eq_one_iff.1 hr with h | h
  · linarith
  · nlinarith [sq_nonneg (2 * x - 1)]

/-- The complete figure-eight equations have no real solution with equal shapes: the sign
`(-1)^ν` in the equation of the meridian turns `z² z'' = ±1` into `z² - z + 1 = 0`. -/
theorem not_real_figureEightDG (D : NeumannZagierDatum (Fin 2)) (hA : D.A = !![2, 2; 1, 1])
    (hB : D.B = !![1, 1; 1, 0]) (hν : D.ν = ![2, 1]) (x : ℝ) : ¬∀ i, D.z i = x := fun hz => by
  have h0 : x ≠ 0 := fun h => (D.z_ne 0).1 (by rw [hz, h]; simp)
  have h := D.equation 1
  rw [hA, hB, hν] at h
  simp [Fin.prod_univ_two, hz] at h
  have hr : x * (1 - x⁻¹) * x = -1 := by exact_mod_cast h
  field_simp at hr
  nlinarith [sq_nonneg (2 * x - 1)]

/-- Two real shapes `(1 - √5) / 2` solve these equations. -/
theorem exists_datum_real : ∃ (D : NeumannZagierDatum (Fin 2)) (x : ℝ),
    D.A = !![2, 2; -2, 2] ∧ D.B = !![1, 1; -2, 2] ∧ ∀ i, D.z i = x :=
  ⟨goldenPair, goldenRoot, rfl, rfl, fun _ => rfl⟩

/-- The rows of `(A B)` pair to zero in the symplectic form; the columns need not. -/
theorem not_of_rows_not_orthogonal (D : NeumannZagierDatum (Fin 2)) :
    ¬(D.A = !![1, 0; 0, 0] ∧ D.B = !![1, 0; 1, 1]) := fun ⟨hA, hB⟩ => by
  have h := congrFun (congrFun D.mul_transpose_eq 0) 1
  rw [hA, hB] at h
  simp [Matrix.mul_apply] at h

/-- The exponent of `figureEightDG` in degree `1`. -/
theorem coeff_one_exponentSeries_figureEightDG (x : Fin 2 → ℂ) :
    MvPolynomial.eval x (PowerSeries.coeff 1 figureEightDG.exponentSeries) =
      (x 0 ^ 3 + x 1 ^ 3) / 6 + (w - 1) / 2 * (x 0 + x 1) := by
  have hB : (figureEightDG.B.map (Int.cast : ℤ → ℂ))⁻¹ = !![0, 1; 1, -1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [figureEightDG, Matrix.mul_apply, Fin.sum_univ_two]
  have hz : ∀ i, figureEightDG.z i = w := fun _ => rfl
  have hν : ∀ i, figureEightDG.ν i = ![2, 1] i := fun _ => rfl
  have hu : (1 / w) / (1 - 1 / w) = -w := by
    rw [one_sub_one_div_w, div_eq_iff w_ne_zero, one_div_w]
    linear_combination w_sq
  have hL : Complex.negPolylog 0 (1 / w) = -w ∧ Complex.negPolylog 1 (1 / w) = -1 := by
    simp only [Complex.negPolylog, sum_range_succ, sum_range_zero, hu]
    norm_num [Nat.stirlingSecond, Nat.factorial]
    grind [w_sq]
  simp [sum_range_succ, exponentSeries, hz, hL, hB, hν, Matrix.mulVec, dotProduct,
    Nat.factorial, Fin.sum_univ_two, -one_div]
  ring

/-- Its exponent in degree `2` at the origin: `-w / 6` and `fᵀ B⁻¹ A f / 8 = 1 / 8`. -/
theorem coeff_two_exponentSeries_figureEightDG :
    MvPolynomial.constantCoeff (PowerSeries.coeff 2 figureEightDG.exponentSeries) =
      -w / 6 + 1 / 8 := by
  have hB : (figureEightDG.B.map (Int.cast : ℤ → ℂ))⁻¹ = !![0, 1; 1, -1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [figureEightDG, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ : figureEightDG.quadraticMatrix = !![1, 1; 1, 1] := by
    rw [quadraticMatrix, hB]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [figureEightDG, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
  have hz : ∀ i, figureEightDG.z i = w := fun _ => rfl
  have hf : ∀ i, figureEightDG.f i = ![0, 1] i := fun _ => rfl
  have hu : (1 / w) / (1 - 1 / w) = -w := by
    rw [one_sub_one_div_w, div_eq_iff w_ne_zero, one_div_w]
    linear_combination w_sq
  have hL : Complex.negPolylog 0 (1 / w) = -w := by
    simp only [Complex.negPolylog, sum_range_succ, sum_range_zero, hu]
    norm_num [Nat.stirlingSecond, Nat.factorial]
  simp [sum_range_succ, exponentSeries, hz, hL, hf, hQ, Nat.factorial, Fin.sum_univ_two, -one_div]
  ring

/-- With the source's flattening the first coefficient is `11 i / (72 √3)`, the source's two-loop
invariant. -/
theorem coeff_one_figureEightDG :
    PowerSeries.coeff 1 figureEightDG.perturbativeSeries =
      -(11 / (72 * (Complex.I * Real.sqrt 3))) := by
  have hd : PowerSeries.coeff 1 figureEightDG.perturbativeSeries =
      PowerSeries.coeff 1 figureEight.perturbativeSeries + 1 / 8 := by
    have hB : (figureEightDG.B.map (Int.cast : ℤ → ℂ))⁻¹ = !![0, 1; 1, -1] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [figureEightDG, Matrix.mul_apply, Fin.sum_univ_two]
    have hB' : (figureEight.B.map (Int.cast : ℤ → ℂ))⁻¹ = !![0, -1; 1, 1] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [figureEight, Matrix.mul_apply, Fin.sum_univ_two]
    have hQ : figureEightDG.quadraticMatrix = figureEight.quadraticMatrix := by
      rw [quadraticMatrix_figureEight, quadraticMatrix, hB]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [figureEightDG, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
    have hz : ∀ i, figureEightDG.z i = figureEight.z i := fun _ => rfl
    have hP : figureEightDG.propagator = figureEight.propagator := by
      simp only [propagator, hQ, hz]
    have hν : ∀ i, figureEightDG.ν i = ![2, 1] i ∧ figureEight.ν i = ![2, -1] i :=
      fun _ => ⟨rfl, rfl⟩
    have hf : ∀ i, figureEightDG.f i = ![0, 1] i ∧ figureEight.f i = 0 :=
      fun i => ⟨rfl, by fin_cases i <;> rfl⟩
    have h1 : PowerSeries.coeff 1 figureEightDG.exponentSeries =
        PowerSeries.coeff 1 figureEight.exponentSeries := by
      apply MvPolynomial.funext
      intro x
      simp [sum_range_succ, exponentSeries, hz, hB, hB', hν, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      try ring
    have h2 : PowerSeries.coeff 2 figureEightDG.exponentSeries =
        PowerSeries.coeff 2 figureEight.exponentSeries + MvPolynomial.C (1 / 8 : ℂ) := by
      apply MvPolynomial.funext
      intro x
      simp [sum_range_succ, exponentSeries, hz, hQ, hf, quadraticMatrix_figureEight,
        Fin.sum_univ_two]
    have hsum : ∀ D : NeumannZagierDatum (Fin 2), (∑ j ∈ range (2 * 1 + 1),
        (1 / (j ! : ℚ)) • PowerSeries.coeff (2 * 1) (D.exponentSeries ^ j)) =
        PowerSeries.coeff 2 D.exponentSeries + MvPolynomial.C (1/2 : ℂ) *
          (PowerSeries.coeff 1 D.exponentSeries * PowerSeries.coeff 1 D.exponentSeries) := by
      intro D
      have h0 := constantCoeff_exponentSeries D
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
      simp [sum_range_succ, pow_two D.exponentSeries, PowerSeries.coeff_mul,
        Finset.Nat.antidiagonal_succ, h0, Algebra.smul_def]
    simp only [perturbativeSeries, PowerSeries.coeff_mk]
    rw [coeff_exp_subst _ (constantCoeff_exponentSeries figureEightDG),
      coeff_exp_subst _ (constantCoeff_exponentSeries figureEight), hsum, hsum, hP, h1, h2,
      add_right_comm, gaussianAverage_add,
      show MvPolynomial.C (1 / 8 : ℂ) = MvPolynomial.C (1 / 8 : ℂ) * mono 0 0 by simp [mono_eq],
      gaussianAverage_C_mul, moment_0_0, mul_one]
  rw [hd, coeff_one_figureEight]

/-- **Neumann–Zagier**: in every datum `(A B)` is the upper half of a symplectic matrix, so
`A Bᵀ = B Aᵀ` and the rows are independent. -/
theorem symplectic_datum (D : NeumannZagierDatum ι) :
    D.A * D.B.transpose = D.B * D.A.transpose ∧
      ∀ v : ι → ℤ, Matrix.vecMul v D.A = 0 → Matrix.vecMul v D.B = 0 → v = 0 :=
  ⟨D.mul_transpose_eq, D.full_rank⟩

open TuraevViro TuraevViro.GluedTetrahedra UpperHalfSpace in
/-- The source's meaning of a datum: there are a one-cusped triangulation and a peripheral simple
closed curve, the shapes solve all its gluing equations and that of the curve, and
`(f, 1 - f - f'', f'')` is a combinatorial flattening along the curve. -/
theorem exists_triangulation_of_datum (D : NeumannZagierDatum ι) :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : GluedTetrahedra M) (tet : ι ≃ T.Tet)
      (L : T.CuspLoop), T.IsOneCusped ∧ L.IsPeripheralCurve ∧
      T.HasNeumannZagierRows tet L D.A D.B D.ν ∧
      (∀ e, ∏ t, ∏ k, edgeParameters (D.z (tet.symm t)) k ^ T.edgeCount e t k = 1) ∧
      L.holonomy (fun t => D.z (tet.symm t)) = 1 ∧
      T.IsCombinatorialFlattening L fun t => ![D.f (tet.symm t),
        1 - D.f (tet.symm t) - D.f'' (tet.symm t), D.f'' (tet.symm t)] := by
  obtain ⟨M, _, T, tet, L, hT, hL, hR⟩ := D.attached
  obtain ⟨he, hH⟩ := (GluingRowsSanity.equations_iff_gluing hR D.z D.z_ne).1 D.equation
  exact ⟨M, _, T, tet, L, hT, hL, hR, he, hH,
    (GluingRowsSanity.flattening_iff hT hR D.f D.f'').1 D.flattening⟩

open TuraevViro TuraevViro.GluedTetrahedra UpperHalfSpace in
/-- The source's choices give a datum: a one-cusped triangulation, a quad type and omitted edge, a
peripheral simple closed curve, a solution and a flattening. -/
theorem exists_datum_of_choices {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M}
    {tet : ι ≃ T.Tet} {L : T.CuspLoop} {A B : Matrix ι ι ℤ} {ν f f'' : ι → ℤ} {z : ι → ℂ}
    (hT : T.IsOneCusped) (hL : L.IsPeripheralCurve) (hR : T.HasNeumannZagierRows tet L A B ν)
    (hz : ∀ j, z j ≠ 0 ∧ z j ≠ 1)
    (he : ∀ e, ∏ t, ∏ k, edgeParameters (z (tet.symm t)) k ^ T.edgeCount e t k = 1)
    (hH : L.holonomy (fun t => z (tet.symm t)) = 1)
    (hf : T.IsCombinatorialFlattening L fun t => ![f (tet.symm t),
      1 - f (tet.symm t) - f'' (tet.symm t), f'' (tet.symm t)]) :
    ∃ D : NeumannZagierDatum ι,
      D.A = A ∧ D.B = B ∧ D.ν = ν ∧ D.z = z ∧ D.f = f ∧ D.f'' = f'' :=
  ⟨⟨A, B, ν, z, f, f'', ⟨M, _, T, tet, L, hT, hL, hR⟩, hz,
    (GluingRowsSanity.equations_iff_gluing hR z hz).2 ⟨he, hH⟩,
    (GluingRowsSanity.flattening_iff hT hR f f'').2 hf⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

open TuraevViro TuraevViro.GluedTetrahedra UpperHalfSpace in
open scoped Manifold in
/-- The source's datum of a knot: on a one-cusped triangulation of the exterior the matrices of a
meridian loop, a solution and a flattening along the meridian give a datum. -/
theorem exists_datum_of_meridian
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {N : Knot.Tube K}
    {T : GluedTetrahedra ↥N.exterior} {tet : ι ≃ T.Tet} {L : T.CuspLoop} {A B : Matrix ι ι ℤ}
    {ν f f'' : ι → ℤ} {z : ι → ℂ}
    (hT : T.IsOneCusped) (hL : N.IsMeridianLoop T L) (hR : T.HasNeumannZagierRows tet L A B ν)
    (hz : ∀ j, z j ≠ 0 ∧ z j ≠ 1)
    (he : ∀ e, ∏ t, ∏ k, edgeParameters (z (tet.symm t)) k ^ T.edgeCount e t k = 1)
    (hH : L.holonomy (fun t => z (tet.symm t)) = 1)
    (hf : T.IsCombinatorialFlattening L fun t => ![f (tet.symm t),
      1 - f (tet.symm t) - f'' (tet.symm t), f'' (tet.symm t)]) :
    ∃ D : NeumannZagierDatum ι,
      D.A = A ∧ D.B = B ∧ D.ν = ν ∧ D.z = z ∧ D.f = f ∧ D.f'' = f'' :=
  exists_datum_of_choices hT
    (FurtherTheory.KnotResurgence.isPeripheralCurve_of_isMeridianLoop hT hL) hR hz he hH hf

/-- The flattenings of the figure-eight knot in the source's quad types are exactly
`(a, b, 1 - a - b; b, a, 1 - a - b)`. -/
theorem flattenings_figureEightDG (f f'' : Fin 2 → ℤ) :
    (∃ D : NeumannZagierDatum (Fin 2), D.A = !![2, 2; 1, 1] ∧ D.B = !![1, 1; 1, 0] ∧
        D.ν = ![2, 1] ∧ (∀ i, D.z i = w) ∧ D.f = f ∧ D.f'' = f'') ↔
      ∃ a b : ℤ, f = ![a, b] ∧ 1 - f - f'' = ![b, a] ∧ f'' = ![1 - a - b, 1 - a - b] := by
  constructor
  · rintro ⟨D, hA, hB, hν, -, rfl, rfl⟩
    have h0 := congrFun D.flattening 0
    have h1 := congrFun D.flattening 1
    rw [hA, hB, hν] at h0 h1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    refine ⟨D.f 0, D.f 1, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp <;> omega
  · rintro ⟨a, b, rfl, -, rfl⟩
    refine ⟨{ figureEightDG with f := ![a, b], f'' := ![1 - a - b, 1 - a - b], flattening := ?_ },
      rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
    funext i
    fin_cases i <;> simp [figureEightDG, Matrix.mulVec] <;> ring

/-- An edge row has entries and right-hand side that are small: no `B` with `7` in both rows
completes the first matrix of the figure-eight knot. -/
theorem not_datum_large (D : NeumannZagierDatum (Fin 2)) :
    ¬(D.A = !![2, 2; 1, 1] ∧ D.B = !![7, 7; 7, 0]) := fun ⟨hA, hB⟩ => by
  obtain ⟨i, hi⟩ := abs_le_two_of_attached D
  have := (hi 0).2
  rw [hB] at this
  fin_cases i <;> simp at this

open TuraevViro TuraevViro.GluedTetrahedra in
/-- With the right matrices a right-hand side `(8, 5)` gives no datum. -/
theorem not_datum_large_eta (D : NeumannZagierDatum (Fin 2)) :
    ¬(D.A = !![2, 2; 1, 1] ∧ D.B = !![1, 1; 1, 0] ∧ D.ν = ![8, 5]) := fun ⟨_, _, hν⟩ => by
  obtain ⟨M, _, T, tet, L, -, -, e, i₀, h⟩ := D.attached
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, i ≠ i₀ := exists_ne i₀
  have hi' := ((h i).1 hi).2
  have hpos : 0 ≤ ∑ t, (T.edgeCount (e i) t 1 : ℤ) := sum_nonneg fun t _ => by positivity
  rw [hν] at hi'
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp at hi'; omega

open TuraevViro TuraevViro.GluedTetrahedra in
/-- The datum of Dimofte and Garoufalidis has the rows of the short loop in their quad types. -/
theorem rows_figureEightDG :
    (FigureEightQuads.quad FigureEightQuads.sourceQuads).HasNeumannZagierRows finTwoEquiv
      (FigureEightCusp.shortLoop.relabel 1 fun t =>
        FigureEightQuads.shift (FigureEightQuads.sourceQuads t))
      figureEightDG.A figureEightDG.B figureEightDG.ν :=
  GluingRowsSanity.hasRows_source

open TuraevViro TuraevViro.GluedTetrahedra in
/-- The product along a loop of group elements at the sides through which it leaves the cusp
triangles: the image of its class in a group given by the faces. -/
def crossings {G : Type*} [Monoid G] (g : Bool → Fin 4 → G)
    (L : IdealExamples.figureEight.CuspLoop) : G :=
  (List.ofFn fun i => g (L.step i).1 ((L.step i).2 3)).prod

open TuraevViro TuraevViro.GluedTetrahedra in
/-- The curve of the figure-eight datum behaves as the meridian: in the group of the dual complex,
with the faces as generators and the circles around the edges as relations, killing it kills
everything, as filling a knot exterior along the meridian gives the sphere. -/
theorem shortLoop_kills_group {G : Type*} [Group G] (g : Bool → Fin 4 → G)
    (hinv : ∀ t b, g (IdealExamples.figureEight.neighbourSide t b).1 (IdealExamples.figureEight.neighbourSide t b).2 =
      (g t b)⁻¹)
    (htree : g false 0 = 1)
    (hedge : ∀ first, crossings g (FigureEightCusp.linkingLoop first) = 1)
    (hμ : crossings g FigureEightCusp.shortLoop = 1) : ∀ t b, g t b = 1 := by
  have n0 : IdealExamples.figureEight.neighbourSide false 0 = (true, 0) := by decide +kernel
  have n1 : IdealExamples.figureEight.neighbourSide false 1 = (true, 2) := by decide +kernel
  have n2 : IdealExamples.figureEight.neighbourSide false 2 = (true, 1) := by decide +kernel
  have n3 : IdealExamples.figureEight.neighbourSide false 3 = (true, 3) := by decide +kernel
  have t0 := hinv false 0
  have t2 := hinv false 1
  have t1 := hinv false 2
  have t3 := hinv false 3
  rw [n0, htree, inv_one] at t0
  rw [n1] at t2
  rw [n2] at t1
  rw [n3] at t3
  have e := hedge true
  have e' := hedge false
  simp [crossings, List.ofFn_succ, htree, t0, t1, t2, t3] at e e' hμ
  have bc : g false 2 = g false 3 := (mul_inv_eq_one.1 hμ).symm
  rw [bc] at e e'
  have ac : g false 1 = g false 3 := by
    simpa [mul_assoc] using congrArg (fun x => (g false 3)⁻¹ * x * (g false 3 * g false 3)) e
  rw [ac] at e'
  have c1 : g false 3 = 1 := by simpa using e'
  intro t b
  cases t <;> fin_cases b <;> simp [htree, t0, t1, t2, t3, bc, ac, c1]

open TuraevViro TuraevViro.GluedTetrahedra in
/-- Filling along the longer loop of `goldenPair`, which is no meridian, leaves a group of order
two, so the matrices do not forget the curve. -/
theorem eightLoop_keeps_group : ∃ g : Bool → Fin 4 → Multiplicative (ZMod 2),
    (∀ t b, g (IdealExamples.figureEight.neighbourSide t b).1 (IdealExamples.figureEight.neighbourSide t b).2 = (g t b)⁻¹) ∧
      g false 0 = 1 ∧ (∀ first, crossings g (FigureEightCusp.linkingLoop first) = 1) ∧
      crossings g FigureEightQuads.eightLoop = 1 ∧ g false 1 ≠ 1 := by
  refine ⟨fun t b => if (t = false ∧ (b = 1 ∨ b = 3)) ∨ (t = true ∧ (b = 2 ∨ b = 3))
    then Multiplicative.ofAdd 1 else 1, by decide +kernel, rfl, fun first => ?_, ?_, by decide⟩
  · cases first <;> decide +kernel
  · decide +kernel

/-- The golden datum with the flattening `f = 0`, `f'' = 1`. -/
def goldenFlat : NeumannZagierDatum (Fin 2) :=
  { goldenPair with f := ![0, 0], f'' := ![1, 1], flattening := by decide }

/-- At real shapes `x`, where `x`, `1/(1-x) = -x` and `1 - 1/x = 2 - x` differ, the invariant is
`det (A (2 - x) + B / x) x² / 2 = 5 - √5`. -/
theorem oneLoop_goldenFlat : goldenFlat.oneLoop = 5 - (Real.sqrt 5 : ℂ) := by
  have h : (goldenRoot : ℂ) ^ 2 = goldenRoot + 1 := by exact_mod_cast goldenRoot_sq
  have hne := goldenRoot_ne.1
  have hs : (Real.sqrt 5 : ℂ) = 1 - 2 * (goldenRoot : ℂ) := by
    rw [goldenRoot]; push_cast; ring
  have hi : (goldenRoot : ℂ)⁻¹ = goldenRoot - 1 := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination h
  simp only [oneLoop, goldenFlat, goldenPair, Fin.prod_univ_two]
  simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hi, hs, zpow_ofNat]
  grind

/-- The number `r = √((1 + √5) / 2)`. -/
def side : ℝ := Real.sqrt ((1 + Real.sqrt 5) / 2)

lemma side_sq : side ^ 2 = (1 + Real.sqrt 5) / 2 :=
  Real.sq_sqrt (by positivity)

lemma one_lt_side : 1 < side := by
  have h : (1 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- The matrices of the golden datum at two different shapes, `1 + r` and `1 - r`. -/
def unequal : NeumannZagierDatum (Fin 2) where
  A := !![2, 2; -2, 2]
  B := !![1, 1; -2, 2]
  ν := ![2, 0]
  z := ![((1 + side : ℝ) : ℂ), ((1 - side : ℝ) : ℂ)]
  f := ![0, 0]
  f'' := ![1, 1]
  attached := TuraevViro.GluedTetrahedra.FigureEightQuads.attached_eight
  z_ne i := by
    have h := one_lt_side
    fin_cases i
    · exact ⟨Complex.ofReal_ne_zero.2 (by linarith), Complex.ofReal_ne_one.2 (by linarith)⟩
    · exact ⟨Complex.ofReal_ne_zero.2 (by linarith), Complex.ofReal_ne_one.2 (by linarith)⟩
  equation i := by
    have h := one_lt_side
    have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have e : (side ^ 2) ^ 2 = side ^ 2 + 1 := by rw [side_sq]; linear_combination h5 / 4
    have h0 : (side : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans h).ne'
    have h1 : (1 + (side : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 + side).ne'
    have h2 : (1 - (side : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : 1 - side < (0 : ℝ)).ne
    have e' : ((side : ℂ) ^ 2) ^ 2 = (side : ℂ) ^ 2 + 1 := by exact_mod_cast e
    fin_cases i
    · simp [Fin.prod_univ_two, zpow_ofNat]
      field_simp
      linear_combination e'
    · simp [Fin.prod_univ_two, zpow_ofNat]
      field_simp
      rw [show (1 - (side : ℂ) - 1) ^ 2 = (1 + side - 1) ^ 2 by ring,
        div_self (pow_ne_zero 2 (by simpa using h0))]
  flattening := by decide

/-- At different shapes every column of `A` and of `B` is scaled by the numbers of its own
tetrahedron: `det (A diag z'' + B diag z⁻¹) z₀ z₁ / 2 = -2 √5`. -/
theorem oneLoop_unequal : unequal.oneLoop = -(2 * (Real.sqrt 5 : ℂ)) := by
  have h := one_lt_side
  have h1 : (1 + (side : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 + side).ne'
  have h2 : (1 - (side : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : 1 - side < (0 : ℝ)).ne
  have hs : (Real.sqrt 5 : ℂ) = 2 * (side : ℂ) ^ 2 - 1 := by
    have := side_sq
    exact_mod_cast (by linarith : Real.sqrt 5 = 2 * side ^ 2 - 1)
  simp only [oneLoop, unequal, Fin.prod_univ_two, hs]
  simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, zpow_ofNat]
  field_simp
  ring

/-- There the covariance inverts `-B⁻¹ A + diag (-x)`, `z' = 1/(1-x) = -x`. -/
theorem propagator_goldenFlat :
    goldenFlat.propagator * !![-(3 / 2) - (goldenRoot : ℂ), -(1 / 2);
      -(1 / 2), -(3 / 2) - (goldenRoot : ℂ)] = 1 := by
  have h : (goldenRoot : ℂ) ^ 2 = goldenRoot + 1 := by exact_mod_cast goldenRoot_sq
  have hz : 1 / (1 - (goldenRoot : ℂ)) = -(goldenRoot : ℂ) := by
    rw [div_eq_iff (sub_ne_zero.2 goldenRoot_ne.2.symm)]
    linear_combination -h
  have hB : (goldenFlat.B.map (Int.cast : ℤ → ℂ))⁻¹ = !![1 / 2, -(1 / 4); 1 / 2, 1 / 4] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [goldenFlat, goldenPair, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hq : -goldenFlat.quadraticMatrix + Matrix.diagonal (fun j => 1 / (1 - goldenFlat.z j)) =
      !![-(3 / 2) - (goldenRoot : ℂ), -(1 / 2); -(1 / 2), -(3 / 2) - (goldenRoot : ℂ)] := by
    rw [quadraticMatrix, hB]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [goldenFlat, goldenPair, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hz] <;> ring
  rw [propagator, hq]
  refine Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 ?_)
  have hx := goldenRoot_mem_Ioo
  have : (-(3 / 2) - goldenRoot) * (-(3 / 2) - goldenRoot) - -(1 / 2) * -(1 / 2) ≠ (0 : ℝ) := by
    nlinarith [hx.1, hx.2]
  rw [Matrix.det_fin_two_of]
  have := Complex.ofReal_ne_zero.2 this
  push_cast at this
  exact this

/-- The exponent in degree `1` at `goldenFlat`: `Li₀ (1/x) = x` and `Li₋₁ (1/x) = 2x + 1`. -/
theorem coeff_one_exponentSeries_goldenFlat (y : Fin 2 → ℂ) :
    MvPolynomial.eval y (PowerSeries.coeff 1 goldenFlat.exponentSeries) =
      -(2 * (goldenRoot : ℂ) + 1) / 6 * (y 0 ^ 3 + y 1 ^ 3) -
        ((goldenRoot : ℂ) + 1) / 2 * (y 0 + y 1) := by
  have h : (goldenRoot : ℂ) ^ 2 = goldenRoot + 1 := by exact_mod_cast goldenRoot_sq
  have hB : (goldenFlat.B.map (Int.cast : ℤ → ℂ))⁻¹ = !![1 / 2, -(1 / 4); 1 / 2, 1 / 4] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [goldenFlat, goldenPair, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hz : ∀ i, goldenFlat.z i = goldenRoot := fun _ => rfl
  have hν : ∀ i, goldenFlat.ν i = ![2, 0] i := fun _ => rfl
  have hu : (1 / (goldenRoot : ℂ)) / (1 - 1 / (goldenRoot : ℂ)) = goldenRoot := by
    have hd : ((2 - goldenRoot : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by linarith [goldenRoot_mem_Ioo.2])
    rw [one_sub_one_div_goldenRoot, div_eq_iff hd, one_div_goldenRoot]
    push_cast
    linear_combination h
  have hL : Complex.negPolylog 0 (1 / (goldenRoot : ℂ)) = goldenRoot ∧
      Complex.negPolylog 1 (1 / (goldenRoot : ℂ)) = 2 * goldenRoot + 1 := by
    simp only [Complex.negPolylog, sum_range_succ, sum_range_zero, hu]
    norm_num [Nat.stirlingSecond, Nat.factorial]
    linear_combination h
  simp [sum_range_succ, exponentSeries, hz, hL, hB, hν, Matrix.mulVec, dotProduct,
    Nat.factorial, Fin.sum_univ_two, -one_div]
  ring

/-- For `det B ≠ 0` the quadratic form `-B⁻¹ A + diag z'` of the Gaussian integral is symmetric, and
with it the covariance. -/
theorem isSymm_propagator (D : NeumannZagierDatum ι) (hB : D.B.det ≠ 0) :
    (-D.quadraticMatrix + Matrix.diagonal (fun j => 1 / (1 - D.z j))).IsSymm ∧
      D.propagator.IsSymm := by
  have hQ : D.quadraticMatrix.IsSymm := by
    set A := D.A.map (Int.cast : ℤ → ℂ)
    set B := D.B.map (Int.cast : ℤ → ℂ)
    have hu : IsUnit B.det := by
      rw [isUnit_iff_ne_zero]
      have : B.det = ((D.B.det : ℤ) : ℂ) := (RingHom.map_det (Int.castRingHom ℂ) D.B).symm
      rw [this]
      exact_mod_cast hB
    have hut : IsUnit B.transpose.det := by rwa [Matrix.det_transpose]
    have hAB : A * B.transpose = B * A.transpose := by
      have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (symplectic_datum D).1
      simp only [Matrix.map_mul, Matrix.transpose_map] at h
      exact h
    show (B⁻¹ * A).transpose = B⁻¹ * A
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    calc A.transpose * B.transpose⁻¹
        = B⁻¹ * (B * A.transpose) * B.transpose⁻¹ := by
          rw [← Matrix.mul_assoc B⁻¹, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = B⁻¹ * A := by
          rw [← hAB, ← Matrix.mul_assoc B⁻¹ A, Matrix.mul_assoc (B⁻¹ * A),
            Matrix.mul_nonsing_inv _ hut, Matrix.mul_one]
  have hH := hQ.neg.add (Matrix.isSymm_diagonal fun j => 1 / (1 - D.z j))
  refine ⟨hH, ?_⟩
  show (_⁻¹ : Matrix ι ι ℂ).transpose = _
  rw [Matrix.transpose_nonsing_inv, hH.eq]
  rfl

open MvPolynomial in
/-- The substitution `x ↦ -x` of the integration variables. -/
def negVars : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  aeval fun i => -X i

open MvPolynomial in
omit [Fintype ι] in
lemma pderiv_negVars (i : ι) (p : MvPolynomial ι ℂ) :
    pderiv i (negVars p) = -negVars (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [negVars]
  | add p q hp hq => simp only [map_add, hp, hq, neg_add]
  | mul_X p j hp =>
    have hj : negVars (X j : MvPolynomial ι ℂ) = -X j := by simp [negVars]
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp, hj, map_neg, pderiv_X]
    rcases eq_or_ne j i with rfl | hij
    · simp only [Pi.single_eq_same, map_one]; ring
    · simp only [Pi.single_eq_of_ne hij, map_zero]; ring

lemma laplacian_negVars (P : Matrix ι ι ℂ) (p : MvPolynomial ι ℂ) :
    laplacian P (negVars p) = negVars (laplacian P p) := by
  have hC : ∀ c : ℂ, negVars (MvPolynomial.C c : MvPolynomial ι ℂ) = MvPolynomial.C c :=
    fun c => by simp [negVars]
  simp [laplacian, pderiv_negVars, hC]

lemma iterate_laplacian_negVars (P : Matrix ι ι ℂ) (j : ℕ) (p : MvPolynomial ι ℂ) :
    (laplacian P)^[j] (negVars p) = negVars ((laplacian P)^[j] p) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply', ih, laplacian_negVars]

omit [Fintype ι] [DecidableEq ι] in
lemma constantCoeff_negVars (p : MvPolynomial ι ℂ) :
    MvPolynomial.constantCoeff (negVars p) = MvPolynomial.constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [negVars]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j _ => simp [negVars]

/-- The Gaussian average is even in the variables. -/
lemma gaussianAverage_negVars (P : Matrix ι ι ℂ) (p : MvPolynomial ι ℂ) :
    MvPolynomial.gaussianAverage P (negVars p) = MvPolynomial.gaussianAverage P p := by
  have h := iterate_laplacian_eq_zero P p
  rw [gaussianAverage_eq P _ _ (by rw [iterate_laplacian_negVars, h, map_zero]),
    gaussianAverage_eq P p _ h]
  simp only [iterate_laplacian_negVars, constantCoeff_negVars]

lemma map_negVars_exponentSeries (D : NeumannZagierDatum ι) :
    PowerSeries.map (negVars : MvPolynomial ι ℂ →ₐ[ℂ] _).toRingHom D.exponentSeries =
      PowerSeries.rescale (-1) D.exponentSeries := by
  have hC : ∀ c : ℂ, negVars (MvPolynomial.C c : MvPolynomial ι ℂ) = MvPolynomial.C c :=
    fun c => by simp [negVars]
  have hX : ∀ i, negVars (MvPolynomial.X i : MvPolynomial ι ℂ) = -MvPolynomial.X i :=
    fun i => by simp [negVars]
  ext1 m
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, exponentSeries, PowerSeries.coeff_mk]
  show negVars _ = _
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [if_neg hm, map_add negVars, map_add negVars, mul_add, mul_add]
  congr 1
  · congr 1
    · rw [map_sum negVars, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_sum negVars, Finset.mul_sum]
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨r, hr⟩ : ∃ r, m + 2 - 2 * n = r := ⟨_, rfl⟩
      have hrm : m + 2 = r + 2 * n := by
        have := Finset.mem_range.1 hn; omega
      have hsign : ((-1 : MvPolynomial ι ℂ)) ^ r = (-1) ^ m := by
        calc ((-1 : MvPolynomial ι ℂ)) ^ r = (-1) ^ (r + 2 * n) := by simp [pow_add, pow_mul]
          _ = (-1) ^ m := by rw [← hrm, pow_add]; simp
      have hone : ((-1 : MvPolynomial ι ℂ)) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
      rw [hr, map_mul negVars, map_pow negVars, map_neg negVars, hX, neg_neg, hC,
        neg_pow (MvPolynomial.X i : MvPolynomial ι ℂ), hsign, mul_left_comm (MvPolynomial.C _) ((-1) ^ m),
        ← mul_assoc ((-1 : MvPolynomial ι ℂ) ^ m), hone, one_mul]
    · split_ifs with h1
      · subst h1
        simp [map_sum negVars, hX, hC, Finset.mul_sum]
      · simp
  · split_ifs with h2
    · subst h2
      simp [hC]
    · simp

/-- The odd powers of `ħ^(1/2)` average to zero: the series is one in `ħ`. -/
theorem gaussianAverage_odd (D : NeumannZagierDatum ι) (k : ℕ) :
    MvPolynomial.gaussianAverage D.propagator
      (PowerSeries.coeff (2 * k + 1) ((PowerSeries.exp ℚ).subst D.exponentSeries)) = 0 := by
  have hE := constantCoeff_exponentSeries D
  have h : negVars (PowerSeries.coeff (2 * k + 1) ((PowerSeries.exp ℚ).subst D.exponentSeries)) =
      MvPolynomial.C (-1) *
        PowerSeries.coeff (2 * k + 1) ((PowerSeries.exp ℚ).subst D.exponentSeries) := by
    rw [coeff_exp_subst _ hE, map_sum, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_rat_smul]
    have : negVars (PowerSeries.coeff (2 * k + 1) (D.exponentSeries ^ j)) =
        MvPolynomial.C (-1) * PowerSeries.coeff (2 * k + 1) (D.exponentSeries ^ j) := by
      calc negVars (PowerSeries.coeff (2 * k + 1) (D.exponentSeries ^ j))
          = PowerSeries.coeff (2 * k + 1)
              (PowerSeries.map (negVars : MvPolynomial ι ℂ →ₐ[ℂ] _).toRingHom
                (D.exponentSeries ^ j)) := by
            rw [PowerSeries.coeff_map]; rfl
        _ = PowerSeries.coeff (2 * k + 1) (PowerSeries.rescale (-1) (D.exponentSeries ^ j)) := by
            rw [map_pow, map_negVars_exponentSeries, map_pow (PowerSeries.rescale _)]
        _ = _ := by
            rw [PowerSeries.coeff_rescale, Odd.neg_one_pow ⟨k, rfl⟩, map_neg, map_one]
    rw [this, mul_smul_comm]
  have h' := gaussianAverage_negVars D.propagator
    (PowerSeries.coeff (2 * k + 1) ((PowerSeries.exp ℚ).subst D.exponentSeries))
  rw [h, gaussianAverage_C_mul] at h'
  linear_combination (-1 / 2 : ℂ) * h'

end NeumannZagierDatum.Sanity

end
