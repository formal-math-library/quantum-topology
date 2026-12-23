/-
The leading parts at q = 0 of the values of the Macdonald polynomials at t^(-ρ).
-/
import Canon.Lemmas.DAHA.TypeA.Stable.InvariantBounds
import Canon.Lemmas.DAHA.TypeA.Stable.BoxColumns

/-!
# The values at `t^(-ρ)` at `q = 0`

The factor `q^(-arm) - t^(leg + 1)` of a box begins at `q^(-arm)` and the factor `q^(-j) t^i - a`
at `q^(-j)`.  The arms of a row are its column indices in reverse order, so the quotient of the
two products begins at `q^0`, where only the boxes at the ends of the rows and those of the first
column give more than a monomial.

## Main results

* `DAHA.TypeA.seriesPart_normalizedBoxValue_ne_zero`: its part there is not zero.
* `DAHA.TypeA.seriesPart_normalizedBoxValue_scaleRows`: multiples of the rows change the part by a
  power of `t`.
-/

noncomputable section

open YoungDiagram Polynomial

namespace DAHA.TypeA

variable {K F : Type*} [Field K] [Field F]

/-- The first parts of a finite product of polynomials multiply. -/
private theorem seriesPart_prod_aux {φ : K →+* LaurentSeries F} {ι : Type*} (s : Finset ι)
    {f : ι → K[X]} {g : ι → ℤ} (h : ∀ j ∈ s, ∀ i, HasOrderGE φ (g j) ((f j).coeff i)) :
    (∀ i, HasOrderGE φ (∑ j ∈ s, g j) ((∏ j ∈ s, f j).coeff i)) ∧
      seriesPart φ (∑ j ∈ s, g j) (∏ j ∈ s, f j) = ∏ j ∈ s, seriesPart φ (g j) (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun i => ?_, Polynomial.ext fun i => ?_⟩
    · rw [Finset.prod_empty, Finset.sum_empty, coeff_one]
      split_ifs
      exacts [hasOrderGE_of_eq_single (c := 1) (by simp), hasOrderGE_zero φ 0]
    · rw [coeff_seriesPart, Finset.prod_empty, Finset.prod_empty, Finset.sum_empty, coeff_one,
        coeff_one]
      split_ifs <;> simp
  | insert a s ha ih =>
    obtain ⟨h₁, h₂⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h₀ := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨fun i => ?_, Polynomial.ext fun i => ?_⟩
    · rw [coeff_mul]
      exact HasOrderGE.sum fun p _ => (h₀ p.1).mul (h₁ p.2)
    · rw [coeff_seriesPart, coeff_mul, ← h₂, coeff_mul, map_sum, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [coeff_mul_of_hasOrderGE (h₀ _) (h₁ _), coeff_seriesPart, coeff_seriesPart]

variable {φ : K →+* LaurentSeries F} {c v : Kˣ} {w : Fˣ}

/-- The image of a power of `q = c²`. -/
private theorem map_q_zpow_aux (hc : φ (c : K) = HahnSeries.single 1 1) (z : ℤ) :
    φ (((c ^ 2) ^ z : Kˣ) : K) = HahnSeries.single (2 * z) 1 := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, map_zpow₀, map_pow, hc,
    ← zpow_natCast, ← zpow_mul, ← RatFunc.single_zpow]
  simp

/-- The image of a power of `t = v²`. -/
private theorem map_t_pow_aux (hv : φ (v : K) = HahnSeries.single 0 (w : F)) (l : ℕ) :
    φ (((v : K) ^ 2) ^ l) = HahnSeries.single 0 ((w : F) ^ (2 * l)) := by
  rw [← pow_mul, map_pow, hv, HahnSeries.single_pow, nsmul_zero]

/-- Only the trivial power of `w` is `1`. -/
private theorem one_sub_pow_ne_zero_aux (hw : Function.Injective fun z : ℤ => w ^ z) {l : ℕ}
    (hl : 0 < l) : 1 - (w : F) ^ l ≠ 0 := by
  intro h
  have h' : w ^ (l : ℤ) = w ^ (0 : ℤ) := by
    refine Units.ext ?_
    simpa using (sub_eq_zero.1 h).symm
  have := hw h'
  omega

/-- The product over the ends of the rows is not zero. -/
private theorem rowEnds_ne_zero_aux (hw : Function.Injective fun z : ℤ => w ^ z)
    (ν : YoungDiagram) : (∏ i ∈ Finset.range (ν.colLen 0),
      (1 - (w : F) ^ (2 * (ν.colLen (ν.rowLen i - 1) - i)))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i hi => one_sub_pow_ne_zero_aux hw ?_
  have h := rowLen_pos_of_lt (Finset.mem_range.1 hi)
  have : i < ν.colLen (ν.rowLen i - 1) :=
    mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 (by omega))
  omega

variable (hc : φ (c : K) = HahnSeries.single 1 1) (hv : φ (v : K) = HahnSeries.single 0 (w : F))
include hc hv

/-- The product `∏ (q^(-arm) - t^(leg + 1))` begins at `q^(-∑ j)` with the product over the ends
of the rows. -/
private theorem boxNorm_lead_aux (ν : YoungDiagram) :
    HasOrderGE φ (∑ b ∈ ν.cells, -(2 * (b.2 : ℤ))) (boxNorm (c ^ 2) v ν) ∧
      (φ (boxNorm (c ^ 2) v ν)).coeff (∑ b ∈ ν.cells, -(2 * (b.2 : ℤ))) =
        ∏ i ∈ Finset.range (ν.colLen 0),
          (1 - (w : F) ^ (2 * (ν.colLen (ν.rowLen i - 1) - i))) := by
  set g : ℕ × ℕ → ℤ := fun b => -(2 * ((ν.rowLen b.1 - 1 - b.2 : ℕ) : ℤ)) with hg
  have himage : ∀ b ∈ ν.cells,
      φ ((((c ^ 2) ^ (-((ν.rowLen b.1 : ℤ) - b.2 - 1)) : Kˣ) : K) -
        ((v : K) ^ 2) ^ (ν.colLen b.2 - b.1)) =
      HahnSeries.single (g b) 1 - HahnSeries.single 0 ((w : F) ^ (2 * (ν.colLen b.2 - b.1))) :=
    fun b hb => by
      have := mem_iff_lt_rowLen.1 ((mem_cells _).1 hb)
      rw [map_sub, map_q_zpow_aux hc, map_t_pow_aux hv,
        show 2 * -((ν.rowLen b.1 : ℤ) - b.2 - 1) = g b by simp only [hg]; omega]
  obtain ⟨h₁, h₂⟩ := HasOrderGE.prod (φ := φ) (s := ν.cells) (g := g)
    (f := fun b => (((c ^ 2) ^ (-((ν.rowLen b.1 : ℤ) - b.2 - 1)) : Kˣ) : K) -
      ((v : K) ^ 2) ^ (ν.colLen b.2 - b.1))
    fun b hb i hi => by
      rw [himage b hb, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne hi.ne,
        HahnSeries.coeff_single_of_ne (by simp only [hg] at hi; omega), sub_zero]
  have hsum : ∑ b ∈ ν.cells, g b = ∑ b ∈ ν.cells, -(2 * (b.2 : ℤ)) := by
    rw [sum_cells g le_rfl, sum_cells (fun b => -(2 * (b.2 : ℤ))) le_rfl]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_range_reflect (fun j => -(2 * (j : ℤ))) (ν.rowLen i)
  rw [hsum] at h₁ h₂
  refine ⟨h₁, h₂.trans ?_⟩
  have hf : ∀ b ∈ ν.cells, (φ ((((c ^ 2) ^ (-((ν.rowLen b.1 : ℤ) - b.2 - 1)) : Kˣ) : K) -
      ((v : K) ^ 2) ^ (ν.colLen b.2 - b.1))).coeff (g b) =
      if b.2 = ν.rowLen b.1 - 1 then 1 - (w : F) ^ (2 * (ν.colLen b.2 - b.1)) else 1 := by
    intro b hb
    have := mem_iff_lt_rowLen.1 ((mem_cells _).1 hb)
    rw [himage b hb, HahnSeries.coeff_sub, HahnSeries.coeff_single_same]
    split_ifs with h
    · rw [show g b = 0 by simp only [hg]; omega, HahnSeries.coeff_single_same]
    · rw [HahnSeries.coeff_single_of_ne (by simp only [hg]; omega), sub_zero]
  rw [Finset.prod_congr rfl hf, prod_cells_eq ν le_rfl fun i j =>
    if j = ν.rowLen i - 1 then 1 - (w : F) ^ (2 * (ν.colLen j - i)) else 1]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.prod_ite_eq', if_pos]
  have := rowLen_pos_of_lt (Finset.mem_range.1 hi)
  exact Finset.mem_range.2 (by omega)

/-- The product `∏ (q^(-j) t^i - a)` begins at `q^(-∑ j)` with a monomial for every box outside the
first column. -/
private theorem boxValue_lead_aux (ν : YoungDiagram) :
    (∀ i, HasOrderGE φ (∑ b ∈ ν.cells, -(2 * (b.2 : ℤ))) ((boxValue (c ^ 2) v ν).coeff i)) ∧
      seriesPart φ (∑ b ∈ ν.cells, -(2 * (b.2 : ℤ))) (boxValue (c ^ 2) v ν) =
        ∏ i ∈ Finset.range (ν.colLen 0), (C ((w : F) ^ (2 * i)) - X) *
          C ((w : F) ^ (2 * i * (ν.rowLen i - 1))) := by
  have himage : ∀ b : ℕ × ℕ, ∀ i,
      φ ((C ((((c ^ 2) ^ (-(b.2 : ℤ)) : Kˣ) : K) * ((v : K) ^ 2) ^ b.1) - X).coeff i) =
        (if i = 0 then HahnSeries.single (-(2 * (b.2 : ℤ))) ((w : F) ^ (2 * b.1)) else 0) -
          if i = 1 then HahnSeries.single 0 1 else 0 := fun b i => by
    have hb : φ ((((c ^ 2) ^ (-(b.2 : ℤ)) : Kˣ) : K) * ((v : K) ^ 2) ^ b.1) =
        HahnSeries.single (-(2 * (b.2 : ℤ))) ((w : F) ^ (2 * b.1)) := by
      rw [map_mul, map_q_zpow_aux hc, map_t_pow_aux hv, HahnSeries.single_mul_single, add_zero,
        one_mul, mul_neg]
    rw [coeff_sub, map_sub, coeff_C, coeff_X]
    simp only [eq_comm (a := (1 : ℕ))]
    split_ifs <;> (try rw [hb]) <;> simp
  obtain ⟨h₁, h₂⟩ := seriesPart_prod_aux (φ := φ) ν.cells (g := fun b => -(2 * (b.2 : ℤ)))
    (f := fun b => C ((((c ^ 2) ^ (-(b.2 : ℤ)) : Kˣ) : K) * ((v : K) ^ 2) ^ b.1) - X)
    fun b _ i j hj => by
      rw [himage b i, HahnSeries.coeff_sub]
      split_ifs <;> simp [HahnSeries.coeff_single_of_ne, hj.ne, show j ≠ 0 by omega]
  refine ⟨h₁, h₂.trans ?_⟩
  have hf : ∀ b ∈ ν.cells, seriesPart φ (-(2 * (b.2 : ℤ)))
      (C ((((c ^ 2) ^ (-(b.2 : ℤ)) : Kˣ) : K) * ((v : K) ^ 2) ^ b.1) - X) =
      if b.2 = 0 then C ((w : F) ^ (2 * b.1)) - X else C ((w : F) ^ (2 * b.1)) := by
    intro b _
    ext i
    rw [coeff_seriesPart, himage b i, HahnSeries.coeff_sub, apply_ite (fun P : F[X] => P.coeff i),
      coeff_sub, coeff_C, coeff_X]
    simp only [eq_comm (a := (1 : ℕ))]
    split_ifs <;> simp_all [HahnSeries.coeff_single_same]
  rw [Finset.prod_congr rfl hf, prod_cells_eq ν le_rfl fun i j =>
    if j = 0 then C ((w : F) ^ (2 * i)) - X else C ((w : F) ^ (2 * i))]
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (rowLen_pos_of_lt (Finset.mem_range.1 hi)).ne'
  rw [hm, Finset.prod_range_succ']
  simp only [Nat.add_one_ne_zero, if_false, if_true, Finset.prod_const, Finset.card_range,
    ← C_pow, ← pow_mul, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [mul_comm]

variable (hw : Function.Injective fun z : ℤ => w ^ z)
include hw

/-- The normalised value begins at `q^0`, with this part. -/
private theorem normalizedBoxValue_lead_aux (ν : YoungDiagram) :
    (∀ i, HasOrderGE φ 0 ((C (boxNorm (c ^ 2) v ν)⁻¹ * boxValue (c ^ 2) v ν).coeff i)) ∧
      seriesPart φ 0 (C (boxNorm (c ^ 2) v ν)⁻¹ * boxValue (c ^ 2) v ν) =
        C ((∏ i ∈ Finset.range (ν.colLen 0),
            (1 - (w : F) ^ (2 * (ν.colLen (ν.rowLen i - 1) - i))))⁻¹) *
          ∏ i ∈ Finset.range (ν.colLen 0), (C ((w : F) ^ (2 * i)) - X) *
            C ((w : F) ^ (2 * i * (ν.rowLen i - 1))) := by
  obtain ⟨hN, hN'⟩ := boxNorm_lead_aux hc hv ν
  obtain ⟨hV, hV'⟩ := boxValue_lead_aux hc hv ν
  obtain ⟨hI, hI'⟩ := hN.inv (hN'.trans_ne (rowEnds_ne_zero_aux hw ν))
  rw [hN'] at hI'
  refine ⟨fun i => ?_, Polynomial.ext fun i => ?_⟩
  · rw [coeff_C_mul]
    exact (hI.mul (hV i)).mono (neg_add_cancel _).ge
  · rw [← hV', coeff_seriesPart, coeff_C_mul, coeff_C_mul, coeff_seriesPart, ← hI',
      ← coeff_mul_of_hasOrderGE hI (hV i), neg_add_cancel]

/-- **The normalised value does not vanish at `q = 0`.** -/
theorem seriesPart_normalizedBoxValue_ne_zero (ν : YoungDiagram) :
    seriesPart φ 0 (C (boxNorm (c ^ 2) v ν)⁻¹ * boxValue (c ^ 2) v ν) ≠ 0 := by
  rw [(normalizedBoxValue_lead_aux hc hv hw ν).2]
  exact mul_ne_zero (C_ne_zero.2 (inv_ne_zero (rowEnds_ne_zero_aux hw ν)))
    (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero
      (fun h => X_sub_C_ne_zero _ (sub_eq_zero.2 (sub_eq_zero.1 h).symm))
      (C_ne_zero.2 (pow_ne_zero _ w.ne_zero)))

/-- **The normalised values of the multiples of the rows differ by powers of `t` at `q = 0`.** -/
theorem seriesPart_normalizedBoxValue_scaleRows (ν : YoungDiagram) {b : ℕ} (hb : 1 ≤ b) :
    seriesPart φ 0 (C (boxNorm (c ^ 2) v (scaleRows b ν))⁻¹ *
        boxValue (c ^ 2) v (scaleRows b ν)) =
      C ((w : F) ^ (2 * ((b - 1) * rowMoment ν))) *
        seriesPart φ 0 (C (boxNorm (c ^ 2) v ν)⁻¹ * boxValue (c ^ 2) v ν) := by
  have hcol : (scaleRows b ν).colLen 0 = ν.colLen 0 := by
    refine eq_of_forall_lt_iff fun k => ?_
    rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen, mem_iff_lt_rowLen, mem_iff_lt_rowLen,
      rowLen_scaleRows]
    exact ⟨fun h => Nat.pos_of_mul_pos_left h, fun h => Nat.mul_pos hb h⟩
  have hend : ∀ i < ν.colLen 0,
      (scaleRows b ν).colLen ((scaleRows b ν).rowLen i - 1) = ν.colLen (ν.rowLen i - 1) := by
    intro i hi
    have h := rowLen_pos_of_lt hi
    refine eq_of_forall_lt_iff fun k => ?_
    rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen, mem_iff_lt_rowLen, mem_iff_lt_rowLen,
      rowLen_scaleRows, rowLen_scaleRows]
    have := Nat.mul_pos hb h
    constructor
    · intro hk
      have : ν.rowLen i ≤ ν.rowLen k :=
        Nat.le_of_mul_le_mul_left (show b * ν.rowLen i ≤ b * ν.rowLen k by omega) hb
      omega
    · intro hk
      have := Nat.mul_le_mul_left b (show ν.rowLen i ≤ ν.rowLen k by omega)
      omega
  have hexp : ∀ i ∈ Finset.range (ν.colLen 0), (C ((w : F) ^ (2 * i)) - X) *
      C ((w : F) ^ (2 * i * ((scaleRows b ν).rowLen i - 1))) =
      C ((w : F) ^ (2 * (b - 1) * (i * ν.rowLen i))) * ((C ((w : F) ^ (2 * i)) - X) *
        C ((w : F) ^ (2 * i * (ν.rowLen i - 1)))) := by
    intro i hi
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (rowLen_pos_of_lt (Finset.mem_range.1 hi)).ne'
    obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
    rw [mul_left_comm, ← C_mul, ← pow_add, rowLen_scaleRows, hm]
    congr 3
    rw [Nat.add_sub_cancel, show (a + 1) * (m + 1) - 1 = a * (m + 1) + m by
      rw [add_mul, one_mul]; omega, show m.succ - 1 = m from rfl, Nat.succ_eq_add_one]
    ring
  rw [(normalizedBoxValue_lead_aux hc hv hw _).2, (normalizedBoxValue_lead_aux hc hv hw ν).2,
    hcol, Finset.prod_congr rfl hexp, Finset.prod_mul_distrib, ← map_prod,
    Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← rowMoment_eq_sum le_rfl, ← mul_assoc 2,
    Finset.prod_congr rfl fun i hi => by rw [hend i (Finset.mem_range.1 hi)]]
  ring

end DAHA.TypeA
