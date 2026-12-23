/-
The regulator of the four subsimplices of a decorated tetrahedron on quadratic forms.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.Values
import Canon.Lemmas.ExtendedBloch.RegulatorHom
import Canon.Lemmas.Ptolemy.DecorationIndependenceFiveTerm

/-!
# Four times the Rogers dilogarithm of a decorated tetrahedron

A decorated tetrahedron `σ` has the vertices of quadratic forms, the squares of its vectors. Their
determinants are the squares of the areas and twice the products of three areas, and logarithms of
these give four flattenings with both integers even. The sum of their regulators is four times
`Li₂ z + ½ Log z Log (1 - z) + (πi/2) (q Log z + p Log (1 - z)) - π²/6` for the flattening
`(z; p, q)` of `σ`, up to a function of the faces, modulo `4π²`.

Route: with `T = Log 2 + ∑ ℓ + δ πi` at the faces the difference is `2π²` times an integer that has
the parity of the sum of the `δ / 2` rounded down; no sign of an area is chosen.

## Main definitions and results

* `FiniteTypeFoundations.rogersLift`, `FiniteTypeFoundations.fourRogers`.
* `FiniteTypeFoundations.sum_regulatorHom_subEdge`: the identity.
-/

noncomputable section

open Complex CrossRatioCocycle DecoratedSimplex Ptolemy Finset RogersSheets
open scoped Real

namespace FiniteTypeFoundations

/-! ### The numbers -/

/-- A representative of the extended Rogers dilogarithm of `(z; p, q)`. -/
def rogersLift (z : ℂ) (p q : ℤ) : ℂ :=
  dilog z + log z * log (1 - z) / 2 + π * I / 2 * (q * log z + p * log (1 - z)) - (π : ℂ) ^ 2 / 6

/-- The parity of the defect of four shifted flattenings. -/
theorem exists_defect_eq {P Q A B C D : ℤ} (h₁ : Even (P + (A - B))) (h₂ : Even (P + (C - D)))
    (h₃ : Even (Q - (C - B))) (h₄ : Even (Q - (D - A))) :
    ∃ k : ℤ, 4 * P * Q - (A - B + C - D) ^ 2 = 4 * (2 * k - (A / 2 + B / 2 + C / 2 + D / 2)) := by
  obtain ⟨M, hM⟩ : (2 : ℤ) ∣ A - B + C - D := by
    obtain ⟨s, hs⟩ := h₁
    obtain ⟨u, hu⟩ := h₂
    omega
  suffices h : Even (P * Q - M + (A / 2 + B / 2 + C / 2 + D / 2)) by
    obtain ⟨k, hk⟩ := h
    obtain ⟨j, hj⟩ := Int.even_mul_succ_self M
    exact ⟨k + M - j, by rw [hM]; linear_combination 4 * hk - 4 * hj⟩
  rw [Int.even_iff] at *
  rcases Int.even_or_odd' P with ⟨p, rfl | rfl⟩ <;>
    rcases Int.even_or_odd' Q with ⟨q, rfl | rfl⟩ <;>
    ring_nf <;> omega

/-- Four times the extended Rogers dilogarithm of the flattening of a decorated tetrahedron. -/
def fourRogers (σ : Simplex 4) : ℂ ⧸ periods :=
  ((4 * rogersLift σ.shape σ.flatP σ.flatQ : ℂ) : ℂ ⧸ periods)

/-- The regulator of the class of a flat pair. -/
theorem regulatorHom_flatClass {w : ℂ × ℂ} (h : IsFlat w) :
    ExtendedBloch.regulatorHom (flatClass w) =
      ((dilog (exp w.1) + w.1 * log (1 - exp w.1) - w.1 * w.2 / 2 - (π : ℂ) ^ 2 / 6 : ℂ) :
        ℂ ⧸ periods) := by
  rw [flatClass_eq h, ExtendedBloch.regulatorHom_mk]
  exact (Finsupp.sum_single_index (zero_smul ℤ (ExtendedBloch.regulator ⟨w, h⟩))).trans
    (one_smul ℤ _)

/-- A flat pair over a shape has even integers. -/
theorem even_of_isFlat {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) {a b : ℤ}
    (h : IsFlat (log z + a * (π * I), log (1 - z) + b * (π * I))) : Even a ∧ Even b := by
  have hz : 1 - z ≠ 0 := sub_ne_zero.2 hz₁.symm
  simp only [IsFlat, exp_add, exp_log hz₀, exp_log hz, exp_int_mul, exp_pi_mul_I] at h
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb <;>
    simp [ha.neg_one_zpow, hb.neg_one_zpow] at h
  · exact ⟨ha, hb⟩
  · exact absurd (by linear_combination -h / 2) hz
  · exact absurd (by linear_combination -h / 2) hz₀
  · exact absurd (by linear_combination -h / 2 : (1 : ℂ) = 0) one_ne_zero

/-- Four shifted flattenings add up to four times the Rogers dilogarithm. -/
theorem sum_regulatorHom_shift {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) {P Q A B C D : ℤ}
    (w : Fin 4 → ℂ × ℂ) (hw : ∀ m, IsFlat (w m))
    (he : ∀ m, w m = (flatFst z P + (![A - B, B - A, C - D, D - C] m : ℤ) * (π * I),
      -flatSnd z Q + (![C - B, D - A, A - D, B - C] m : ℤ) * (π * I))) :
    ∑ m, ExtendedBloch.regulatorHom (flatClass (w m)) =
      ((4 * rogersLift z P Q : ℂ) : ℂ ⧸ periods) +
        ((2 * π ^ 2 * ((A / 2 + B / 2 + C / 2 + D / 2 : ℤ) : ℂ) : ℂ) : ℂ ⧸ periods) := by
  set x : Fin 4 → ℤ := ![A - B, B - A, C - D, D - C]
  set y : Fin 4 → ℤ := ![C - B, D - A, A - D, B - C]
  have he' : ∀ m, w m = (log z + ((P + x m : ℤ) : ℂ) * (π * I),
      log (1 - z) + ((y m - Q : ℤ) : ℂ) * (π * I)) := fun m => by
    rw [he m, flatFst, flatSnd]
    exact Prod.ext (by push_cast; ring) (by push_cast; ring)
  have hev : ∀ m, Even (P + x m) ∧ Even (y m - Q) := fun m =>
    even_of_isFlat hz₀ hz₁ (he' m ▸ hw m)
  have hterm : ∀ m, ExtendedBloch.regulatorHom (flatClass (w m)) =
      ((rogersLift z P Q + π * I / 2 * ((x m : ℂ) * log (1 - z) - y m * log z) +
        (π : ℂ) ^ 2 / 2 * ((P + x m) * (y m - Q) : ℤ) : ℂ) : ℂ ⧸ periods) := fun m => by
    have hexp : exp (w m).1 = z := by
      rw [he' m]
      simp only [exp_add, exp_log hz₀, exp_int_mul, exp_pi_mul_I, (hev m).1.neg_one_zpow, mul_one]
    rw [regulatorHom_flatClass (hw m), hexp, he' m, rogersLift]
    congr 1
    push_cast
    linear_combination (-((P : ℂ) + x m) * ((y m : ℂ) - Q) * (π : ℂ) ^ 2 / 2) * I_sq
  obtain ⟨k, hk⟩ := exists_defect_eq (P := P) (Q := Q) (A := A) (B := B) (C := C) (D := D)
    (hev 0).1 (hev 2).1 (by simpa [y] using (hev 0).2.neg) (by simpa [y] using (hev 1).2.neg)
  rw [Finset.sum_congr rfl fun m _ => hterm m, Fin.sum_univ_four, ← QuotientAddGroup.mk_add,
    ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
  refine mk_eq_mk (-k) ?_
  have hk' := congrArg (fun n : ℤ => (n : ℂ)) hk
  simp only [x, y, Matrix.cons_val]
  push_cast at hk' ⊢
  linear_combination (-(π : ℂ) ^ 2 / 2) * hk'

/-! ### The logarithms of a decorated simplex on quadratic forms -/

variable {k : ℕ}

/-- Twice the product of the areas of three vectors, read in the given order. -/
def tripleArea (σ : Simplex k) (i j l : Fin k) : ℂ :=
  2 * (area (σ.vertex i).rep (σ.vertex j).rep * area (σ.vertex i).rep (σ.vertex l).rep *
    area (σ.vertex j).rep (σ.vertex l).rep)

/-- The logarithm at the exponent made of `x`, `a` and `b`, for `a < b`. -/
def subEdge (σ : Simplex k) (x a b : Fin k) : ℂ :=
  if x = a then 2 * σ.len x b else if x = b then 2 * σ.len x a
  else if x < a then log (tripleArea σ x a b)
  else if x < b then log (tripleArea σ a x b) else log (tripleArea σ a b x)

/-- Different vertices give a triple area that is not zero. -/
theorem tripleArea_ne_zero (σ : Simplex k) {i j l : Fin k} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) : tripleArea σ i j l ≠ 0 := by
  simp [tripleArea, σ.area_ne_zero hij, σ.area_ne_zero hil, σ.area_ne_zero hjl]

/-- The exponential at two different exponents. -/
theorem exp_two_mul_len (σ : Simplex k) {i j : Fin k} (h : i ≠ j) :
    exp (2 * σ.len i j) = area (σ.vertex i).rep (σ.vertex j).rep ^ 2 :=
  σ.exp_len i j h

/-- The four pairs of a decorated tetrahedron are flat. -/
theorem isFlat_subEdge (σ : Simplex 4) (m : Fin 4) :
    IsFlat (pairFlattening fun a b => subEdge σ m a b) := by
  rw [isFlat_pairFlattening_iff]
  fin_cases m <;>
    simp [subEdge, exp_two_mul_len, exp_log, tripleArea_ne_zero] <;>
    simp only [tripleArea, area] <;> ring

/-- The triangle logarithm of a face. -/
def triLog (τ : Simplex 3) : ℂ :=
  log (tripleArea τ 0 1 2)

/-- The integer by which the triangle logarithm differs from the sum of the three numbers. -/
def triShift (τ : Simplex 3) : ℤ :=
  ⌊((triLog τ - log 2 - (τ.len 0 1 + τ.len 0 2 + τ.len 1 2)) / (π * I)).re⌋

/-- The triangle logarithm through the three numbers. -/
theorem triLog_eq (τ : Simplex 3) : triLog τ =
    log 2 + (τ.len 0 1 + τ.len 0 2 + τ.len 1 2) + triShift τ * (π * I) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨n, hn⟩ : ∃ n : ℤ,
      triLog τ - log 2 - (τ.len 0 1 + τ.len 0 2 + τ.len 1 2) = n * (π * I) := by
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (show
      exp (2 * (triLog τ - log 2 - (τ.len 0 1 + τ.len 0 2 + τ.len 1 2))) = 1 by
        simp only [mul_sub, mul_add, exp_sub, exp_add, exp_two_mul_len τ h01,
          exp_two_mul_len τ h02, exp_two_mul_len τ h12]
        simp only [two_mul, exp_add, triLog, exp_log (tripleArea_ne_zero τ h01 h02 h12),
          exp_log (two_ne_zero (α := ℂ))]
        simp only [tripleArea]
        field_simp [τ.area_ne_zero h01, τ.area_ne_zero h02, τ.area_ne_zero h12]
        norm_num)
    exact ⟨n, by linear_combination hn / 2⟩
  have hne : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  rw [triShift, hn, mul_div_cancel_right₀ _ hne, intCast_re, Int.floor_intCast]
  linear_combination hn

/-- The correction of a face. -/
def faceTerm (τ : Simplex 3) : ℂ ⧸ periods :=
  ((2 * π ^ 2 * ((triShift τ / 2 : ℤ) : ℂ) : ℂ) : ℂ ⧸ periods)

/-- The correction has order two. -/
theorem neg_faceTerm (τ : Simplex 3) : -faceTerm τ = faceTerm τ := by
  rw [faceTerm, ← QuotientAddGroup.mk_neg]
  exact mk_eq_mk (-(triShift τ / 2)) (by push_cast; ring)

/-- The logarithm at three different exponents is that of the face. -/
theorem subEdge_eq_triLog (σ : Simplex 4) :
    subEdge σ 0 1 2 = triLog (σ.face 3) ∧ subEdge σ 1 0 2 = triLog (σ.face 3) ∧
      subEdge σ 2 0 1 = triLog (σ.face 3) ∧ subEdge σ 0 1 3 = triLog (σ.face 2) ∧
      subEdge σ 1 0 3 = triLog (σ.face 2) ∧ subEdge σ 3 0 1 = triLog (σ.face 2) ∧
      subEdge σ 0 2 3 = triLog (σ.face 1) ∧ subEdge σ 2 0 3 = triLog (σ.face 1) ∧
      subEdge σ 3 0 2 = triLog (σ.face 1) ∧ subEdge σ 1 2 3 = triLog (σ.face 0) ∧
      subEdge σ 2 1 3 = triLog (σ.face 0) ∧ subEdge σ 3 1 2 = triLog (σ.face 0) := by
  simp [subEdge, triLog, tripleArea, Fin.succAbove]

/-- **The identity**: the regulators of the four pairs of a decorated tetrahedron add up to four
times its Rogers dilogarithm and the corrections of its faces. -/
theorem sum_regulatorHom_subEdge (σ : Simplex 4) :
    ∑ m, ExtendedBloch.regulatorHom (flatClass (pairFlattening fun a b => subEdge σ m a b)) =
      fourRogers σ + ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • faceTerm (σ.face a) := by
  obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃⟩ := subEdge_eq_triLog σ
  rw [sum_regulatorHom_shift σ.shape_ne_zero σ.shape_ne_one (P := σ.flatP) (Q := σ.flatQ)
    (A := triShift (σ.face 3)) (B := triShift (σ.face 2)) (C := triShift (σ.face 1))
    (D := triShift (σ.face 0)) _ (isFlat_subEdge σ) fun m => ?_]
  · rw [fourRogers]
    simp [Fin.sum_univ_four, neg_faceTerm]
    simp only [faceTerm, ← QuotientAddGroup.mk_add]
    congr 1
    ring
  · rw [σ.flatFst_flatP, σ.flatSnd_flatQ]
    have hdiag : ∀ x b, subEdge σ x x b = 2 * σ.len x b := fun x b => if_pos rfl
    have hlast : ∀ x a, x ≠ a → subEdge σ x a x = 2 * σ.len x a := fun x a h => by
      rw [subEdge, if_neg h, if_pos rfl]
    fin_cases m <;>
      simp [pairFlattening, hdiag, hlast, a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃,
        triLog_eq, Simplex.w0, Simplex.w1, Fin.succAbove, σ.len_comm 1 0, σ.len_comm 2 0,
        σ.len_comm 3 0, σ.len_comm 2 1, σ.len_comm 3 1, σ.len_comm 3 2] <;>
      constructor <;> ring

end FiniteTypeFoundations

end
