/-
Lines that are preserved by a matrix near a regular nilpotent one.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Instances.Matrix

/-!
# The Grothendieck resolution near a regular nilpotent matrix

The lines in the plane are the cosets of the upper triangular matrices. A matrix that is near a
nilpotent matrix, not zero, preserves one or two lines; together these lines form a contractible
space over small neighbourhoods.

## Main definitions and results

* `ComplementaryLemmas.Springer.pairs`: the pairs of a line and a matrix that preserves it.
* `ComplementaryLemmas.Springer.homeomorph`: over a neighbourhood of the regular nilpotent matrix they are
  homeomorphic to a star-shaped set.
* `ComplementaryLemmas.Springer.exists_contractibleSpace_pairs`: over small neighbourhoods of every
  nilpotent matrix that is not zero they form a contractible space.
-/

open Matrix Set Topology
open scoped MatrixGroups

noncomputable section

namespace ComplementaryLemmas.Springer

/-- The pairs of a coset and a matrix in `U` that the coset makes upper triangular. -/
def pairs (B : Subgroup (GL (Fin 2) ℂ)) (U : Set (Matrix (Fin 2) (Fin 2) ℂ)) :
    Set ((GL (Fin 2) ℂ ⧸ B) × Matrix (Fin 2) (Fin 2) ℂ) :=
  {q | q.2 ∈ U ∧ ∃ g : GL (Fin 2) ℂ, (g : GL (Fin 2) ℂ ⧸ B) = q.1 ∧
    (((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * q.2 * g) 1 0 = 0}

/-- The lower triangular matrix with the entry `s`. -/
def lower (s : ℂ) : GL (Fin 2) ℂ :=
  ⟨!![1, 0; s, 1], !![1, 0; -s, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- The lower triangular matrix depends continuously on its entry. -/
theorem continuous_lower : Continuous lower := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [lower] <;> fun_prop
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [lower] <;> fun_prop

/-- The lower left entry of a product with an inverse vanishes exactly when the first columns are
proportional. -/
theorem inv_mul_apply_eq_zero_iff (g : GL (Fin 2) ℂ) (k : Matrix (Fin 2) (Fin 2) ℂ) :
    (((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * k) 1 0 = 0 ↔
      g.1 0 0 * k 1 0 = g.1 1 0 * k 0 0 := by
  have hd : g.1.det ≠ 0 := g.det_ne_zero
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    mul_eq_zero, or_iff_right (by simpa using hd), adjugate_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor <;> intro h <;> linear_combination h

/-- The first column of an invertible matrix is not zero. -/
theorem apply_ne_zero {g : GL (Fin 2) ℂ} (h : g.1 0 0 = 0) : g.1 1 0 ≠ 0 := fun h' =>
  g.det_ne_zero (by
    change g.1.det = 0
    rw [det_fin_two, h, h']
    ring)

variable {B : Subgroup (GL (Fin 2) ℂ)} (hB : ∀ g : GL (Fin 2) ℂ, g ∈ B ↔ g.1 1 0 = 0)

include hB in
/-- Two cosets agree exactly when the first columns are proportional. -/
theorem mk_eq_mk_iff (g k : GL (Fin 2) ℂ) : (g : GL (Fin 2) ℂ ⧸ B) = k ↔
    g.1 0 0 * k.1 1 0 = g.1 1 0 * k.1 0 0 := by
  rw [QuotientGroup.eq, hB, Units.val_mul, inv_mul_apply_eq_zero_iff]

/-- The slope of the line spanned by the first column. -/
def slope (L : GL (Fin 2) ℂ ⧸ B) : ℂ :=
  Quotient.liftOn' L (fun g => g.1 1 0 / g.1 0 0) fun g k h => by
    have h' := (mk_eq_mk_iff hB g k).1 (Quotient.sound' h)
    by_cases hg : g.1 0 0 = 0
    · have hk : k.1 0 0 = 0 := by
        rw [hg, zero_mul, eq_comm, mul_eq_zero] at h'
        exact h'.resolve_left (apply_ne_zero hg)
      simp only [hg, hk, div_zero]
    · have hk : k.1 0 0 ≠ 0 := fun hk => by
        rw [hk, mul_zero, mul_eq_zero] at h'
        exact apply_ne_zero hk (h'.resolve_left hg)
      rw [div_eq_div_iff hg hk]
      linear_combination -h'

/-- The slope is continuous away from the vertical line. -/
theorem continuousAt_slope {g : GL (Fin 2) ℂ} (hg : g.1 0 0 ≠ 0) :
    ContinuousAt (slope hB) (g : GL (Fin 2) ℂ ⧸ B) := by
  refine QuotientGroup.isOpenQuotientMap_mk.continuousAt_comp_iff.1 ?_
  have h : ∀ i j, Continuous fun g : GL (Fin 2) ℂ => g.1 i j := fun i j =>
    Units.continuous_val.matrix_elem i j
  exact (h 1 0).continuousAt.div (h 0 0).continuousAt hg

/-- **The lines that a matrix with an upper right entry preserves**: they are not vertical, and the
lower left entry is given by the slope. -/
theorem exists_slope {y : Matrix (Fin 2) (Fin 2) ℂ} (hy : y 0 1 ≠ 0) {g : GL (Fin 2) ℂ}
    (hg : (((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * y * g) 1 0 = 0) :
    g.1 0 0 ≠ 0 ∧ (g : GL (Fin 2) ℂ ⧸ B) = lower (slope hB g) ∧
      y 1 0 = slope hB g * (y 0 0 - y 1 1) + y 0 1 * slope hB g ^ 2 := by
  rw [mul_assoc, inv_mul_apply_eq_zero_iff, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two] at hg
  have h0 : g.1 0 0 ≠ 0 := fun h => by
    rw [h] at hg
    have := apply_ne_zero h
    simp_all
  have hs : slope hB g = g.1 1 0 / g.1 0 0 := rfl
  refine ⟨h0, (mk_eq_mk_iff hB _ _).2 ?_, ?_⟩
  · simp only [hs, lower]
    simp
    field_simp
  · rw [hs]
    field_simp
    linear_combination hg

/-- The neighbourhoods of the regular nilpotent matrix. -/
def nhd (r : ℝ) : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {y | ‖y 0 0‖ < r ∧ ‖y 1 1‖ < r ∧ ‖y 0 1 - 1‖ < r ∧ ‖y 0 1 * y 1 0‖ < r}

/-- The coordinates on the pairs over such a neighbourhood: the difference of the eigenvalue and the
upper left entry, and the entries. -/
def coordinates (r : ℝ) : Set (ℂ × ℂ × ℂ × ℂ) :=
  {p | ‖p.2.1‖ < r ∧ ‖p.2.2.1‖ < r ∧ ‖p.2.2.2‖ < r ∧ ‖p.1 * (p.2.1 - p.2.2.1) + p.1 ^ 2‖ < r}

/-- The coordinates fill a star-shaped set. -/
theorem starConvex_coordinates (r : ℝ) : StarConvex ℝ 0 (coordinates r) := by
  rw [starConvex_zero_iff]
  rintro ⟨s, a, d, b⟩ ⟨h1, h2, h3, h4⟩ t ht0 ht1
  have key : ∀ z : ℂ, ‖z‖ < r → ‖(t : ℂ) * z‖ < r := fun z hz => by
    rw [norm_mul, Complex.norm_of_nonneg ht0]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht1).trans_lt hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using key a h1
  · simpa using key d h2
  · simpa using key b h3
  · have := key _ (key _ h4)
    convert this using 2
    simp
    ring

/-- The upper right entry does not vanish in the neighbourhood. -/
theorem one_add_ne_zero {r : ℝ} (hr : r ≤ 1) {b : ℂ} (hb : ‖b‖ < r) : 1 + b ≠ 0 := fun h => by
  rw [← neg_eq_of_add_eq_zero_right h, norm_neg, norm_one] at hb
  exact hb.not_ge hr

include hB in
/-- The line of a pair over the neighbourhood, and the lower left entry. -/
theorem slope_of_mem {r : ℝ} (hr : r ≤ 1) {q : (GL (Fin 2) ℂ ⧸ B) × Matrix (Fin 2) (Fin 2) ℂ}
    (hq : q ∈ pairs B (nhd r)) : q.2 0 1 ≠ 0 ∧ ContinuousAt (slope hB) q.1 ∧
      q.1 = lower (slope hB q.1) ∧
      q.2 1 0 = slope hB q.1 * (q.2 0 0 - q.2 1 1) + q.2 0 1 * slope hB q.1 ^ 2 := by
  obtain ⟨⟨-, -, h3, -⟩, g, hg, h⟩ := hq
  have hy : q.2 0 1 ≠ 0 := by simpa using one_add_ne_zero hr h3
  rw [← hg]
  obtain ⟨h0, h1, h2⟩ := exists_slope hB hy h
  exact ⟨hy, continuousAt_slope hB h0, h1, h2⟩

/-- The pairs over a neighbourhood are homeomorphic to a star-shaped set. -/
def homeomorph {r : ℝ} (hr : r ≤ 1) : coordinates r ≃ₜ pairs B (nhd r) where
  toFun p := ⟨(lower (p.1.1 / (1 + p.1.2.2.2)), !![p.1.2.1, 1 + p.1.2.2.2;
    (p.1.1 * (p.1.2.1 - p.1.2.2.1) + p.1.1 ^ 2) / (1 + p.1.2.2.2), p.1.2.2.1]), by
    obtain ⟨⟨s, a, d, b⟩, h1, h2, h3, h4⟩ := p
    have hb := one_add_ne_zero hr h3
    refine ⟨⟨h1, h2, ?_, ?_⟩, _, rfl, ?_⟩
    · simpa using h3
    · simpa [mul_div_cancel₀ _ hb] using h4
    · rw [mul_assoc, inv_mul_apply_eq_zero_iff]
      simp [lower, Matrix.mul_apply]
      field_simp
      ring⟩
  invFun q := ⟨(q.1.2 0 1 * slope hB q.1.1, q.1.2 0 0, q.1.2 1 1, q.1.2 0 1 - 1), by
    obtain ⟨q, hq⟩ := q
    obtain ⟨-, -, -, h⟩ := slope_of_mem hB hr hq
    refine ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1, ?_⟩
    have h4 := hq.1.2.2.2
    rw [h] at h4
    convert h4 using 2
    ring⟩
  left_inv p := by
    obtain ⟨⟨s, a, d, b⟩, h1, h2, h3, h4⟩ := p
    have hb := one_add_ne_zero hr h3
    refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_)))
    · change (1 + b) * (s / (1 + b) / 1) = s
      field_simp
    · exact add_sub_cancel_left 1 b
  right_inv q := by
    obtain ⟨q, hq⟩ := q
    obtain ⟨h1, -, h2, h3⟩ := slope_of_mem hB hr hq
    have h4 : 1 + (q.2 0 1 - 1) = q.2 0 1 := add_sub_cancel _ _
    refine Subtype.ext (Prod.ext ?_ ?_)
    · refine Eq.trans ?_ h2.symm
      simp only [h4, mul_div_cancel_left₀ _ h1]
    · ext i j
      fin_cases i <;> fin_cases j
      · rfl
      · exact h4
      · simp only [h4]
        refine Eq.trans ?_ h3.symm
        simp
        field_simp
      · rfl
  continuous_toFun := by
    have hb : ∀ p : coordinates r, 1 + p.1.2.2.2 ≠ 0 := fun p => one_add_ne_zero hr p.2.2.2.1
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_quotient_mk'.comp
      (continuous_lower.comp (Continuous.div (by fun_prop) (by fun_prop) hb)))
      (continuous_matrix fun i j => ?_)) _
    fin_cases i <;> fin_cases j
    · simp
      fun_prop
    · simp
      fun_prop
    · simp
      exact Continuous.div (by fun_prop) (by fun_prop) hb
    · simp
      fun_prop
  continuous_invFun := by
    have h : ∀ i j, Continuous fun q : pairs B (nhd r) => q.1.2 i j := fun i j =>
      (continuous_snd.comp continuous_subtype_val).matrix_elem i j
    have hs : Continuous fun q : pairs B (nhd r) => slope hB q.1.1 :=
      continuous_iff_continuousAt.2 fun q => ContinuousAt.comp (slope_of_mem hB hr q.2).2.1
        (continuous_fst.comp continuous_subtype_val).continuousAt
    exact (((h 0 1).mul hs).prodMk ((h 0 0).prodMk ((h 1 1).prodMk
      ((h 0 1).sub continuous_const)))).subtype_mk _

/-- The neighbourhoods are open. -/
theorem isOpen_nhd (r : ℝ) : IsOpen (nhd r) := by
  have h : ∀ i j, Continuous fun y : Matrix (Fin 2) (Fin 2) ℂ => y i j := fun i j =>
    continuous_id.matrix_elem i j
  exact (isOpen_lt (h 0 0).norm continuous_const).inter ((isOpen_lt (h 1 1).norm
    continuous_const).inter ((isOpen_lt ((h 0 1).sub continuous_const).norm continuous_const).inter
      (isOpen_lt ((h 0 1).mul (h 1 0)).norm continuous_const)))

/-- The neighbourhoods are arbitrarily small. -/
theorem exists_nhd_subset {V : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hV : V ∈ 𝓝 !![0, 1; 0, 0]) :
    ∃ r, 0 < r ∧ r ≤ 1 ∧ nhd r ⊆ V := by
  have hV' : V ∈ 𝓝 (fun i j => (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j) := hV
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 hV'
  refine ⟨min (δ / 2) (1 / 2), by positivity, (min_le_right _ _).trans (by norm_num),
    fun y hy => h ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hy
  have hd : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
  have hd' : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have h5 : 1 / 2 ≤ ‖y 0 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - y 0 1)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
    linarith
  have h6 : ‖y 1 0‖ < δ := by
    rw [norm_mul] at h4
    nlinarith [norm_nonneg (y 1 0)]
  refine (dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => ?_
  rw [dist_eq_norm]
  fin_cases i <;> fin_cases j
  · simpa using h1.trans_le (hd.trans (by linarith))
  · simpa using h3.trans_le (hd.trans (by linarith))
  · simpa using h6
  · simpa using h2.trans_le (hd.trans (by linarith))

/-- Conjugation moves the pairs. -/
theorem smul_mem_pairs {k : GL (Fin 2) ℂ} {U W : Set (Matrix (Fin 2) (Fin 2) ℂ)}
    (h : ∀ y ∈ U, ((k : Matrix (Fin 2) (Fin 2) ℂ) * y * (k⁻¹ : GL (Fin 2) ℂ)) ∈ W)
    {q : (GL (Fin 2) ℂ ⧸ B) × Matrix (Fin 2) (Fin 2) ℂ} (hq : q ∈ pairs B U) :
    (k • q.1, (k : Matrix (Fin 2) (Fin 2) ℂ) * q.2 * (k⁻¹ : GL (Fin 2) ℂ)) ∈ pairs B W := by
  obtain ⟨hU, g, hg, hy⟩ := hq
  refine ⟨h _ hU, k * g, by rw [← hg]; rfl, ?_⟩
  have : (((k * g)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      ((k : Matrix (Fin 2) (Fin 2) ℂ) * q.2 * (k⁻¹ : GL (Fin 2) ℂ)) * (k * g : GL (Fin 2) ℂ) =
        ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * q.2 * g := by
    simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  exact (congrFun (congrFun this 1) 0).trans hy

/-- A nilpotent matrix that is not zero is conjugate to the regular nilpotent matrix. -/
theorem exists_conj {x : Matrix (Fin 2) (Fin 2) ℂ} (hx : IsNilpotent x) (hx0 : x ≠ 0) :
    ∃ k : GL (Fin 2) ℂ, x * k.1 = k.1 * !![0, 1; 0, 0] := by
  have h1 : x 0 0 + x 1 1 = 0 := by
    have := (isNilpotent_trace_of_isNilpotent hx).eq_zero
    rwa [trace_fin_two] at this
  have h2 : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 0 := by
    obtain ⟨n, hn⟩ := hx
    have := congrArg det hn
    rw [det_pow, det_zero] at this
    rw [← det_fin_two]
    exact eq_zero_of_pow_eq_zero this
  by_cases hc : x 1 0 = 0
  · rw [hc, mul_zero, sub_zero] at h2
    have ha : x 0 0 = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · rwa [h, add_zero] at h1
    have hd : x 1 1 = 0 := by rwa [ha, zero_add] at h1
    have hb : x 0 1 ≠ 0 := fun hb => hx0 (by
      ext i j
      fin_cases i <;> fin_cases j <;> assumption)
    refine ⟨GeneralLinearGroup.mkOfDetNeZero !![x 0 1, 0; 0, 1] (by simpa [det_fin_two] using hb),
      ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [GeneralLinearGroup.mkOfDetNeZero, mul_apply, ha, hd, hc]
  · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![x 0 0, 1; x 1 0, 0]
      (by simpa [det_fin_two] using hc), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.mkOfDetNeZero, mul_apply]
    · linear_combination x 0 0 * h1 - h2
    · linear_combination x 1 0 * h1

include hB in
/-- **The Grothendieck resolution near a regular nilpotent matrix**: over small neighbourhoods of it
the pairs of a line and a matrix preserving the line form a contractible space. -/
theorem exists_contractibleSpace_pairs {x : Matrix (Fin 2) (Fin 2) ℂ} (hx : IsNilpotent x)
    (hx0 : x ≠ 0) {V : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hV : V ∈ 𝓝 x) :
    ∃ U ⊆ V, IsOpen U ∧ x ∈ U ∧ ContractibleSpace (pairs B U) := by
  obtain ⟨k, hk⟩ := exists_conj hx hx0
  let φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun y =>
    k.1 * y * (k⁻¹ : GL (Fin 2) ℂ)
  let ψ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun y =>
    (k⁻¹ : GL (Fin 2) ℂ) * y * k.1
  have hφ : Continuous φ := by fun_prop
  have hψ : Continuous ψ := by fun_prop
  have hφψ : ∀ y, φ (ψ y) = y := fun y => by
    simp only [φ, ψ, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  have hψφ : ∀ y, ψ (φ y) = y := fun y => by
    simp only [φ, ψ, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have he : φ !![0, 1; 0, 0] = x := by
    simp only [φ]
    rw [← hk, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨r, h0, h1, hr⟩ := exists_nhd_subset (V := φ ⁻¹' V)
    (hφ.continuousAt.preimage_mem_nhds (he ▸ hV))
  refine ⟨ψ ⁻¹' nhd r, fun y hy => hφψ y ▸ hr hy, (isOpen_nhd r).preimage hψ, ?_, ?_⟩
  · rw [← he, mem_preimage, hψφ]
    simp [nhd, h0]
  · have : ContractibleSpace (coordinates r) :=
      (starConvex_coordinates r).contractibleSpace ⟨0, by simpa [coordinates] using h0⟩
    have hmem : ∀ q : pairs B (ψ ⁻¹' nhd r), (k⁻¹ • q.1.1, ψ q.1.2) ∈ pairs B (nhd r) := fun q => by
      have := smul_mem_pairs (k := k⁻¹) (W := nhd r) (fun y hy => by rwa [inv_inv]) q.2
      rwa [inv_inv] at this
    let e : pairs B (nhd r) ≃ₜ pairs B (ψ ⁻¹' nhd r) :=
      { toFun := fun q => ⟨(k • q.1.1, φ q.1.2),
          smul_mem_pairs (fun y hy => by rwa [mem_preimage, hψφ]) q.2⟩
        invFun := fun q => ⟨(k⁻¹ • q.1.1, ψ q.1.2), hmem q⟩
        left_inv := fun q => Subtype.ext (Prod.ext (inv_smul_smul k _) (hψφ _))
        right_inv := fun q => Subtype.ext (Prod.ext (smul_inv_smul k _) (hφψ _))
        continuous_toFun := (((continuous_fst.comp continuous_subtype_val).const_smul k).prodMk
          (hφ.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
        continuous_invFun := (((continuous_fst.comp continuous_subtype_val).const_smul k⁻¹).prodMk
          (hψ.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _ }
    exact ((homeomorph hB h1).trans e).symm.contractibleSpace

end ComplementaryLemmas.Springer
