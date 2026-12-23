/-
The level two group as a group of isometries of the hyperbolic plane.
-/
import Canon.Lemmas.ComplementaryLemmas.Horocycles

/-!
# The level two group as a group of isometries of the hyperbolic plane

The integral matrices with determinant one which are congruent to the identity modulo two, up to
sign, act on the hyperboloid without fixed points. The ideal square with the corners `∞, -1, 0, 1` is
a fundamental domain, and the horocycles of the vectors `(p² + q², p² - q², 2pq)` for coprime `p`
and `q` decorate the quotient, which is a sphere with three punctures.
-/

noncomputable section

open Set Topology Real Matrix Hyperboloid

namespace ComplementaryLemmas.ThricePunctured

open Hyperboloid.FuchsianAction

open scoped MatrixGroups

/-- `ξ₀ − ξ₁ > 0` on `𝐇`. -/
theorem sub_pos_of_mem {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2) :
    0 < ξ 0 - ξ 1 := by
  rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hξ
  nlinarith [hξ.1, hξ.2, sq_nonneg (ξ 2), sq_nonneg (ξ 0 + ξ 1)]

/-- `Γ(2)/{±1}` inside `SL(2, ℤ)`: off-diagonal entries even, diagonal entries `≡ 1` mod `4`. -/
def level2 : Subgroup SL(2, ℤ) where
  carrier := {M | ∃ i j k l : ℤ, M 0 0 = 4 * i + 1 ∧ M 1 1 = 4 * j + 1 ∧ M 0 1 = 2 * k ∧
    M 1 0 = 2 * l}
  one_mem' := ⟨0, 0, 0, 0, by simp⟩
  mul_mem' := by
    rintro M N ⟨i, j, k, l, h00, h11, h01, h10⟩ ⟨i', j', k', l', h00', h11', h01', h10'⟩
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, h00, h11, h01, h10, h00', h11', h01', h10']
    exact ⟨4 * i * i' + i + i' + k * l', 4 * j * j' + j + j' + l * k',
      4 * i * k' + k' + k * (4 * j' + 1), l * (4 * i' + 1) + (4 * j + 1) * l',
      by ring, by ring, by ring, by ring⟩
  inv_mem' := by
    rintro M ⟨i, j, k, l, h00, h11, h01, h10⟩
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, h00, h11, h01, h10]
    exact ⟨j, i, -k, -l, by ring, by ring, by ring, by ring⟩

theorem level2_entries (g : level2) : ∃ i j k l : ℤ, (g : SL(2, ℤ)) 0 0 = 4 * i + 1 ∧
    (g : SL(2, ℤ)) 1 1 = 4 * j + 1 ∧ (g : SL(2, ℤ)) 0 1 = 2 * k ∧ (g : SL(2, ℤ)) 1 0 = 2 * l :=
  g.2

theorem level2_det (g : level2) :
    (g : SL(2, ℤ)) 0 0 * (g : SL(2, ℤ)) 1 1 - (g : SL(2, ℤ)) 0 1 * (g : SL(2, ℤ)) 1 0 = 1 := by
  have := (g : SL(2, ℤ)).2
  rwa [Matrix.det_fin_two] at this

theorem level2_ext {g h : level2} (H : ∀ i j, (g : SL(2, ℤ)) i j = (h : SL(2, ℤ)) i j) :
    g = h :=
  Subtype.ext (Matrix.SpecialLinearGroup.ext _ _ H)

/-- An element of `level2` with vanishing off-diagonal entries is `1`. -/
theorem level2_eq_one {g : level2} (hb : (g : SL(2, ℤ)) 0 1 = 0) (hc : (g : SL(2, ℤ)) 1 0 = 0) :
    g = 1 := by
  obtain ⟨i, j, -, -, h00, h11, -, -⟩ := level2_entries g
  have hd := level2_det g
  rw [hb, hc, mul_zero, sub_zero] at hd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨ha, hd'⟩ | ⟨ha, -⟩
  · refine level2_ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [ha, hd', hb, hc]
  · omega

/-- `1 ≤ a²` for an odd integer `a`. -/
theorem one_le_sq_of_odd {a : ℤ} (k : ℤ) (h : a = 2 * k + 1) : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
  have : (1 : ℤ) ≤ a ^ 2 := by
    rcases le_or_gt k (-1) with hk | hk
    · nlinarith
    · nlinarith
  exact_mod_cast this

/-- The symmetric square of `M = [[a, b], [c, d]]` on forms `[[ξ₀ + ξ₁, ξ₂], [ξ₂, ξ₀ − ξ₁]]`. -/
def symSqMatrix (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a : ℝ := M 0 0; let b : ℝ := M 0 1; let c : ℝ := M 1 0; let d : ℝ := M 1 1
  !![(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2, (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2, a * b + c * d;
    (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2, (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2, a * b - c * d;
    a * c + b * d, a * c - b * d, a * d + b * c]

theorem symSqMatrix_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    symSqMatrix (M * N) = symSqMatrix M * symSqMatrix N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symSqMatrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

theorem symSqMatrix_one : symSqMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symSqMatrix]

theorem det_symSqMatrix (M : SL(2, ℤ)) : (symSqMatrix M).det = 1 := by
  have h := M.2
  rw [Matrix.det_fin_two] at h
  have h' : ((M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0) = 1 := by exact_mod_cast h
  simp only [symSqMatrix, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  set e := (M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0
  linear_combination (e ^ 2 + e + 1) * h'

/-- The homomorphism `level2 → SL(3, ℝ)`. -/
def symSqHom : level2 →* Matrix.SpecialLinearGroup (Fin 3) ℝ where
  toFun g := ⟨symSqMatrix (g : SL(2, ℤ)), det_symSqMatrix _⟩
  map_one' := Subtype.ext (by simpa using symSqMatrix_one)
  map_mul' g h := Subtype.ext (by
    change symSqMatrix ((g : SL(2, ℤ)) * (h : SL(2, ℤ)) : SL(2, ℤ)) = _
    rw [Matrix.SpecialLinearGroup.coe_mul, symSqMatrix_mul]; rfl)

/-- The action in coordinates, `a, b, c, d` the entries of `g`. -/
theorem symSq_apply (g : level2) (ξ : Fin 3 → ℝ) :
    (Matrix.SpecialLinearGroup.toLin'.comp symSqHom) g ξ =
      let a : ℝ := (g : SL(2, ℤ)) 0 0; let b : ℝ := (g : SL(2, ℤ)) 0 1
      let c : ℝ := (g : SL(2, ℤ)) 1 0; let d : ℝ := (g : SL(2, ℤ)) 1 1
      ![(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2 * ξ 1 +
          (a * b + c * d) * ξ 2,
        (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2 * ξ 1 +
          (a * b - c * d) * ξ 2,
        (a * c + b * d) * ξ 0 + (a * c - b * d) * ξ 1 + (a * d + b * c) * ξ 2] := by
  rw [MonoidHom.comp_apply, Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply]
  change symSqMatrix (g : SL(2, ℤ)) *ᵥ ξ = _
  ext i
  fin_cases i <;> simp [symSqMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The coordinates of `symSqMatrix [[a, b], [c, d]] *ᵥ ξ`. -/
def sv (a b c d : ℝ) (ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2 * ξ 1 +
      (a * b + c * d) * ξ 2,
    (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2 * ξ 1 +
      (a * b - c * d) * ξ 2,
    (a * c + b * d) * ξ 0 + (a * c - b * d) * ξ 1 + (a * d + b * c) * ξ 2]

@[simp] theorem sv_zero (a b c d : ℝ) (ξ : Fin 3 → ℝ) : sv a b c d ξ 0 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2 * ξ 1 +
      (a * b + c * d) * ξ 2 := rfl

@[simp] theorem sv_one (a b c d : ℝ) (ξ : Fin 3 → ℝ) : sv a b c d ξ 1 =
    (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2 * ξ 1 +
      (a * b - c * d) * ξ 2 := rfl

@[simp] theorem sv_two (a b c d : ℝ) (ξ : Fin 3 → ℝ) : sv a b c d ξ 2 =
    (a * c + b * d) * ξ 0 + (a * c - b * d) * ξ 1 + (a * d + b * c) * ξ 2 := rfl

/-- The entries of `g ∈ level2` as reals. -/
abbrev ent (g : level2) (i j : Fin 2) : ℝ := ((g : SL(2, ℤ)) i j : ℝ)

theorem ent_det (g : level2) : ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 = 1 := by
  exact_mod_cast level2_det g

theorem symSq_apply' (g : level2) (ξ : Fin 3 → ℝ) :
    (Matrix.SpecialLinearGroup.toLin'.comp symSqHom) g ξ =
      sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ := by
  rw [symSq_apply]; rfl

/-- On `𝐇`, `|ξ₁| < ξ₀`. -/
theorem lt_of_mem {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2) :
    ξ 1 < ξ 0 ∧ -ξ 0 < ξ 1 := by
  have h1 := sub_pos_of_mem hξ
  rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hξ
  refine ⟨by linarith, ?_⟩
  nlinarith [sq_nonneg (ξ 2)]

theorem pairing_sv (g : level2) (x y : Fin 3 → ℝ) :
    mostlyMinusPairing (sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) x)
      (sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) y) = mostlyMinusPairing x y := by
  have h := ent_det g
  simp only [mostlyMinusPairing_apply, sv_zero, sv_one, sv_two]
  set e := ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0
  linear_combination (e + 1) * (x 0 * y 0 - x 1 * y 1 - x 2 * y 2) * h

theorem sv_mem (g : level2) {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2) :
    sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ ∈
      SpaceForm.quadricSheet (-1 : SignType) 2 := by
  have hp := lt_of_mem hξ
  have hdet := ent_det g
  rw [mem_quadricSheet_iff] at hξ ⊢
  refine ⟨by rw [pairing_sv]; exact hξ.1, ?_⟩
  have h1 := hξ.1
  rw [mostlyMinusPairing_apply] at h1
  simp only [sv_zero]
  set a := ent g 0 0; set b := ent g 0 1; set c := ent g 1 0; set d := ent g 1 1
  set p := ξ 0 + ξ 1; set r := ξ 2
  have hbd : 0 < b ^ 2 + d ^ 2 := by
    by_contra hle
    have hb : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
    rw [hb, hd] at hdet; linarith
  have key : p * (2 * ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 * ξ 0 +
      (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2 * ξ 1 + (a * b + c * d) * ξ 2)) =
      (p * a + r * b) ^ 2 + (p * c + r * d) ^ 2 + (b ^ 2 + d ^ 2) := by
    simp only [p, r]; linear_combination (b ^ 2 + d ^ 2) * h1
  have hp0 : 0 < p := by simp only [p]; linarith
  by_contra hle; push Not at hle
  nlinarith [sq_nonneg (p * a + r * b), sq_nonneg (p * c + r * d)]

/-- The two rows of `g` against the form of `ξ`. -/
theorem row_bounds (a b p q r P : ℝ) (hpq : p * q - r ^ 2 = 1)
    (hP : P = a ^ 2 * p + 2 * a * b * r + b ^ 2 * q) : a ^ 2 ≤ q * P ∧ b ^ 2 ≤ p * P := by
  have e1 : q * P - a ^ 2 = (r * a + q * b) ^ 2 := by rw [hP]; linear_combination a ^ 2 * hpq
  have e2 : p * P - b ^ 2 = (p * a + r * b) ^ 2 := by rw [hP]; linear_combination b ^ 2 * hpq
  exact ⟨by nlinarith [sq_nonneg (r * a + q * b)], by nlinarith [sq_nonneg (p * a + r * b)]⟩

/-- `x y ≤ (2M)²` for `0 ≤ x, y < 2M`. -/
theorem mul_le_sq {x y M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 2 * M) (hy' : y ≤ 2 * M) :
    x * y ≤ (2 * M) ^ 2 := by
  rw [sq]; exact mul_le_mul hx' hy' hy (hx.trans hx')

/-- The entries of `g` are bounded by `2M` if `ξ₀ ≤ M` and `(g ξ)₀ ≤ M`. -/
theorem abs_ent_le (g : level2) {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2)
    {M : ℝ} (h1 : ξ 0 ≤ M) (h2 : sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ 0 ≤ M)
    (i j : Fin 2) : |ent g i j| ≤ 2 * M := by
  have hη := sv_mem g hξ
  have hp := lt_of_mem hξ
  have hq := lt_of_mem hη
  have hξ' := hξ
  rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hξ'
  have hpq : (ξ 0 + ξ 1) * (ξ 0 - ξ 1) - ξ 2 ^ 2 = 1 := by linear_combination hξ'.1
  have hP : sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ 0 +
      sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ 1 = ent g 0 0 ^ 2 * (ξ 0 + ξ 1) +
      2 * ent g 0 0 * ent g 0 1 * ξ 2 + ent g 0 1 ^ 2 * (ξ 0 - ξ 1) := by
    simp only [sv_zero, sv_one]; ring
  have hQ : sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ 0 -
      sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ 1 = ent g 1 0 ^ 2 * (ξ 0 + ξ 1) +
      2 * ent g 1 0 * ent g 1 1 * ξ 2 + ent g 1 1 ^ 2 * (ξ 0 - ξ 1) := by
    simp only [sv_zero, sv_one]; ring
  generalize sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ = η at hη hq h2 hP hQ
  obtain ⟨ha, hb⟩ := row_bounds _ _ _ _ _ _ hpq hP
  obtain ⟨hc, hd⟩ := row_bounds _ _ _ _ _ _ hpq hQ
  have hM : 0 ≤ 2 * M := by linarith [hp.1, hp.2]
  have b1 := mul_le_sq (x := ξ 0 - ξ 1) (y := η 0 + η 1) (M := M) (by linarith [hp.1])
    (by linarith [hq.2]) (by linarith [hp.2]) (by linarith [hq.1])
  have b2 := mul_le_sq (x := ξ 0 + ξ 1) (y := η 0 + η 1) (M := M) (by linarith [hp.2])
    (by linarith [hq.2]) (by linarith [hp.1]) (by linarith [hq.1])
  have b3 := mul_le_sq (x := ξ 0 - ξ 1) (y := η 0 - η 1) (M := M) (by linarith [hp.1])
    (by linarith [hq.1]) (by linarith [hp.2]) (by linarith [hq.2])
  have b4 := mul_le_sq (x := ξ 0 + ξ 1) (y := η 0 - η 1) (M := M) (by linarith [hp.2])
    (by linarith [hq.1]) (by linarith [hp.1]) (by linarith [hq.2])
  fin_cases i <;> fin_cases j
  · exact abs_le_of_sq_le_sq (ha.trans b1) hM
  · exact abs_le_of_sq_le_sq (hb.trans b2) hM
  · exact abs_le_of_sq_le_sq (hc.trans b3) hM
  · exact abs_le_of_sq_le_sq (hd.trans b4) hM

/-- Finitely many elements of `level2` have entries bounded by `N`. -/
theorem finite_of_bound (N : ℝ) : {g : level2 | ∀ i j, |ent g i j| ≤ N}.Finite := by
  have hfin : (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 =>
      Set.Icc (-⌈N⌉) ⌈N⌉ : Set (Fin 2 → Fin 2 → ℤ)).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hfin.preimage (f := fun g : level2 =>
    ((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ?_).subset ?_
  · intro g _ h _ e; exact Subtype.ext (Subtype.ext e)
  · intro g hg
    refine Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => ?_
    have h : -N ≤ ((g : SL(2, ℤ)) i j : ℝ) ∧ ((g : SL(2, ℤ)) i j : ℝ) ≤ N := abs_le.mp (hg i j)
    have hN := Int.le_ceil N
    have h1 : (-(⌈N⌉ : ℝ)) ≤ ((g : SL(2, ℤ)) i j : ℝ) := by linarith [h.1]
    have h2 : ((g : SL(2, ℤ)) i j : ℝ) ≤ (⌈N⌉ : ℝ) := by linarith [h.2]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- The algebra of a fixed point: `(a + d)² ≤ 4`, with equality only if `b = c = 0`. -/
theorem fix_core (a b c d x0 x1 x2 : ℝ) (hdet : a * d - b * c = 1)
    (hx : x0 * x0 - x1 * x1 - x2 * x2 = 1) (hp0 : 0 < x0 + x1)
    (E0 : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 * x0 + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2 * x1 +
      (a * b + c * d) * x2 = x0)
    (E1 : (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2 * x0 + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2 * x1 +
      (a * b - c * d) * x2 = x1)
    (E2 : (a * c + b * d) * x0 + (a * c - b * d) * x1 + (a * d + b * c) * x2 = x2) :
    (a + d) ^ 2 ≤ 4 ∧ ((a + d) ^ 2 = 4 → b = 0 ∧ c = 0) := by
  set p := x0 + x1; set q := x0 - x1; set r := x2
  have hpq : p * q - r ^ 2 = 1 := by linear_combination hx
  have F2 : p * c + q * b = 0 := by
    simp only [p, q]
    linear_combination (-c) * E0 + (-c) * E1 + a * E2 - (a * x2 + b * (x0 - x1)) * hdet
  have F1 : p * (a - d) + 2 * b * r = 0 := by
    simp only [p, r]
    linear_combination d * E0 + d * E1 - b * E2 - (a * (x0 + x1) + b * x2) * hdet
  have key : p ^ 2 * (a + d) ^ 2 - 4 * p ^ 2 + 4 * b ^ 2 = 0 := by
    linear_combination (p * (a - d) - 2 * b * r) * F1 + 4 * p ^ 2 * hdet + 4 * p * b * F2 -
      4 * b ^ 2 * hpq
  refine ⟨?_, fun h4 => ?_⟩
  · by_contra hlt
    push Not at hlt
    nlinarith [sq_nonneg b, mul_pos hp0 hp0]
  · have hb0 : b = 0 := by rw [h4] at key; nlinarith [sq_nonneg b]
    refine ⟨hb0, ?_⟩
    rw [hb0, mul_zero, add_zero] at F2
    exact (mul_eq_zero.mp F2).resolve_left hp0.ne'

/-- The thrice-punctured sphere `𝐇/Γ(2)`: `Γ(2)/{±1}` acting on `ℝ³` by the symmetric square,
the standard complete finite-area hyperbolic surface with cusps (the modular curve of level `2`). -/
def sphereAction : FuchsianAction level2 where
  toHom := Matrix.SpecialLinearGroup.toLin'.comp symSqHom
  det_eq_one g := by
    rw [MonoidHom.comp_apply, Matrix.SpecialLinearGroup.toLin'_to_linearMap, LinearMap.det_toLin']
    exact (symSqHom g).2
  pairing_apply g x y := by rw [symSq_apply', symSq_apply']; exact pairing_sv g x y
  apply_mem g ξ hξ := by rw [symSq_apply']; exact sv_mem g hξ
  eq_one_of_apply_eq g ξ hξ h := by
    rw [symSq_apply'] at h
    have hp := lt_of_mem hξ
    rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hξ
    have E0 := congrFun h 0
    have E1 := congrFun h 1
    have E2 := congrFun h 2
    simp only [sv_zero, sv_one, sv_two] at E0 E1 E2
    obtain ⟨ht, heq⟩ := fix_core _ _ _ _ _ _ _ (ent_det g) hξ.1 (by linarith) E0 E1 E2
    obtain ⟨i, j, k, l, h00, h11, h01, h10⟩ := level2_entries g
    have htz : ((g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1) ^ 2 ≤ 4 := by
      have : (((g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1 : ℤ) : ℝ) ^ 2 ≤ 4 := by
        push_cast; exact ht
      exact_mod_cast this
    rw [h00, h11] at htz
    have hs1 : -1 ≤ i + j := by nlinarith
    have hs2 : i + j ≤ 0 := by nlinarith
    have htz' : ((g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1) ^ 2 = 4 := by
      rw [h00, h11]
      rcases (by omega : i + j = -1 ∨ i + j = 0) with hs | hs
      · rw [show 4 * i + 1 + (4 * j + 1) = -2 by omega]; norm_num
      · rw [show 4 * i + 1 + (4 * j + 1) = 2 by omega]; norm_num
    have ht4 : (ent g 0 0 + ent g 1 1) ^ 2 = 4 := by
      have : (((g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1 : ℤ) : ℝ) ^ 2 = 4 := by
        exact_mod_cast htz'
      push_cast at this; exact this
    obtain ⟨hb0, hc0⟩ := heq ht4
    exact level2_eq_one (Int.cast_eq_zero.mp hb0) (Int.cast_eq_zero.mp hc0)
  finite_setOf K hK hc := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (f := fun ξ : Fin 3 → ℝ => ξ 0)
      (by fun_prop)
    refine (finite_of_bound (2 * C)).subset ?_
    rintro g ⟨_, ⟨ξ, hξK, rfl⟩, hK'⟩
    have h1 := hC ξ hξK
    have h2 := hC _ hK'
    simp only [Real.norm_eq_abs] at h1 h2
    rw [symSq_apply'] at h2
    exact abs_ent_le g (hK hξK) (abs_le.mp h1).2 (abs_le.mp h2).2

theorem sphereAction_apply (g : level2) (ξ : Fin 3 → ℝ) :
    sphereAction.toHom g ξ = sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ :=
  symSq_apply' g ξ

/-- The corners: face `0` is the Farey triangle `(∞, 0, 1)`, face `1` is `(0, ∞, −1)`; the cusp
`v ∈ ℙ¹(ℚ)` is the null vector `(v₀² + v₁², v₀² − v₁², 2v₀v₁)`. -/
def corner : Fin 2 → Fin 3 → Fin 3 → ℝ :=
  ![![![1, 1, 0], ![1, -1, 0], ![2, 0, 2]], ![![1, -1, 0], ![1, 1, 0], ![2, 0, -2]]]

/-- The element `[[4i + 1, 2k], [2l, 4j + 1]]` of `level2`. -/
def mk (i j k l : ℤ) (h : (4 * i + 1) * (4 * j + 1) - 2 * k * (2 * l) = 1) : level2 :=
  ⟨⟨!![4 * i + 1, 2 * k; 2 * l, 4 * j + 1], by rw [Matrix.det_fin_two_of]; exact h⟩,
    ⟨i, j, k, l, rfl, rfl, rfl, rfl⟩⟩

theorem apply_mk (i j k l : ℤ) (h) (ξ : Fin 3 → ℝ) : sphereAction.toHom (mk i j k l h) ξ =
    sv ((4 * i + 1 : ℤ) : ℝ) ((2 * k : ℤ) : ℝ) ((2 * l : ℤ) : ℝ) ((4 * j + 1 : ℤ) : ℝ) ξ :=
  sphereAction_apply _ _

theorem mk_ne_one_of_k {i j k l : ℤ} {h} (hk : k ≠ 0) : mk i j k l h ≠ 1 := by
  intro e
  have h1 : ((mk i j k l h : level2) : SL(2, ℤ)) 0 1 = 2 * k := rfl
  rw [e] at h1
  simp at h1
  omega

theorem mk_ne_one_of_l {i j k l : ℤ} {h} (hl : l ≠ 0) : mk i j k l h ≠ 1 := by
  intro e
  have h1 : ((mk i j k l h : level2) : SL(2, ℤ)) 1 0 = 2 * l := rfl
  rw [e] at h1
  simp at h1
  omega

/-- `T² = [[1, 2], [0, 1]]`. -/
def uP : level2 := mk 0 0 1 0 (by norm_num)

/-- `T⁻² = [[1, −2], [0, 1]]`. -/
def uM : level2 := mk 0 0 (-1) 0 (by norm_num)

/-- `[[1, 0], [2, 1]]`. -/
def lP : level2 := mk 0 0 0 1 (by norm_num)

/-- `[[1, 0], [−2, 1]]`. -/
def lM : level2 := mk 0 0 0 (-1) (by norm_num)

/-- Every orbit meets the reduced forms `|ξ₂| ≤ ξ₀ ± ξ₁` (the ideal square
`∞, −1, 0, 1`), at a point of least `ξ₀` (half the trace of the form). -/
theorem exists_reduced {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2) :
    ∃ g : level2, |sphereAction.toHom g ξ 2| ≤
        sphereAction.toHom g ξ 0 - sphereAction.toHom g ξ 1 ∧
      |sphereAction.toHom g ξ 2| ≤ sphereAction.toHom g ξ 0 + sphereAction.toHom g ξ 1 := by
  set S := {g : level2 | sphereAction.toHom g ξ 0 ≤ ξ 0}
  have hS : S.Finite := (finite_of_bound (2 * ξ 0)).subset fun g hg =>
    abs_ent_le g hξ le_rfl (by rw [← sphereAction_apply]; exact hg)
  have h1S : (1 : level2) ∈ S := by
    show sphereAction.toHom 1 ξ 0 ≤ ξ 0
    rw [map_one]; exact le_rfl
  obtain ⟨g, hgS, hmin⟩ := Set.exists_min_image S (fun g => sphereAction.toHom g ξ 0) hS ⟨1, h1S⟩
  have key : ∀ h : level2,
      sphereAction.toHom g ξ 0 ≤ sphereAction.toHom h (sphereAction.toHom g ξ) 0 := by
    intro h
    have e : sphereAction.toHom (h * g) ξ = sphereAction.toHom h (sphereAction.toHom g ξ) := by
      rw [map_mul]; rfl
    rw [← e]
    by_cases hh : h * g ∈ S
    · exact hmin _ hh
    · have hh' : ξ 0 < sphereAction.toHom (h * g) ξ 0 := not_le.mp hh
      exact (lt_of_le_of_lt hgS hh').le
  refine ⟨g, ?_⟩
  have k1 := key uP
  have k2 := key uM
  have k3 := key lP
  have k4 := key lM
  generalize sphereAction.toHom g ξ = η at k1 k2 k3 k4 ⊢
  simp only [uP, uM, lP, lM, apply_mk, sv_zero] at k1 k2 k3 k4
  push_cast at k1 k2 k3 k4
  norm_num at k1 k2 k3 k4
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- On the open cone over a face, `ξ₀` strictly increases under every `g ≠ 1`. -/
theorem trace_lt (v : Fin 2) (c : Fin 3 → ℝ) (hc : ∀ k, 0 < c k) (g : level2) (hg : g ≠ 1) :
    (∑ k, c k • corner v k) 0 < sphereAction.toHom g (∑ k, c k • corner v k) 0 := by
  obtain ⟨i, j, k, l, h00, h11, h01, h10⟩ := level2_entries g
  have ha : 1 ≤ ent g 0 0 ^ 2 := one_le_sq_of_odd (2 * i) (by rw [h00]; ring)
  have hd : 1 ≤ ent g 1 1 ^ 2 := one_le_sq_of_odd (2 * j) (by rw [h11]; ring)
  have hab : 1 ≤ (ent g 0 0 + ent g 0 1) ^ 2 := by
    have := one_le_sq_of_odd (a := (g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 0 1) (2 * i + k)
      (by rw [h00, h01]; ring)
    push_cast at this; exact this
  have hcd : 1 ≤ (ent g 1 0 + ent g 1 1) ^ 2 := by
    have := one_le_sq_of_odd (a := (g : SL(2, ℤ)) 1 0 + (g : SL(2, ℤ)) 1 1) (l + 2 * j)
      (by rw [h10, h11]; ring)
    push_cast at this; exact this
  have hba : 1 ≤ (ent g 0 1 - ent g 0 0) ^ 2 := by
    have := one_le_sq_of_odd (a := (g : SL(2, ℤ)) 0 1 - (g : SL(2, ℤ)) 0 0) (k - 2 * i - 1)
      (by rw [h00, h01]; ring)
    push_cast at this; exact this
  have hdc : 1 ≤ (ent g 1 1 - ent g 1 0) ^ 2 := by
    have := one_le_sq_of_odd (a := (g : SL(2, ℤ)) 1 1 - (g : SL(2, ℤ)) 1 0) (2 * j - l)
      (by rw [h10, h11]; ring)
    push_cast at this; exact this
  have hb2 := sq_nonneg (ent g 0 1)
  have hc2 := sq_nonneg (ent g 1 0)
  rw [sphereAction_apply]
  by_contra hle
  push Not at hle
  apply hg
  have hX : ent g 0 0 ^ 2 - 1 + ent g 1 0 ^ 2 ≤ 0 ∧ ent g 0 1 ^ 2 + ent g 1 1 ^ 2 - 1 ≤ 0 := by
    fin_cases v
    · simp only [corner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
        sv_zero] at hle
      simp at hle
      constructor
      · by_contra H; push Not at H
        nlinarith [mul_pos (hc 0) H, mul_nonneg (hc 1).le (by linarith :
          0 ≤ ent g 0 1 ^ 2 + ent g 1 1 ^ 2 - 1), mul_nonneg (hc 2).le (by linarith :
          0 ≤ (ent g 0 0 + ent g 0 1) ^ 2 + (ent g 1 0 + ent g 1 1) ^ 2 - 2)]
      · by_contra H; push Not at H
        nlinarith [mul_pos (hc 1) H, mul_nonneg (hc 0).le (by linarith :
          0 ≤ ent g 0 0 ^ 2 - 1 + ent g 1 0 ^ 2), mul_nonneg (hc 2).le (by linarith :
          0 ≤ (ent g 0 0 + ent g 0 1) ^ 2 + (ent g 1 0 + ent g 1 1) ^ 2 - 2)]
    · simp only [corner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
        sv_zero] at hle
      simp at hle
      constructor
      · by_contra H; push Not at H
        nlinarith [mul_pos (hc 1) H, mul_nonneg (hc 0).le (by linarith :
          0 ≤ ent g 0 1 ^ 2 + ent g 1 1 ^ 2 - 1), mul_nonneg (hc 2).le (by linarith :
          0 ≤ (ent g 0 1 - ent g 0 0) ^ 2 + (ent g 1 1 - ent g 1 0) ^ 2 - 2)]
      · by_contra H; push Not at H
        nlinarith [mul_pos (hc 0) H, mul_nonneg (hc 1).le (by linarith :
          0 ≤ ent g 0 0 ^ 2 - 1 + ent g 1 0 ^ 2), mul_nonneg (hc 2).le (by linarith :
          0 ≤ (ent g 0 1 - ent g 0 0) ^ 2 + (ent g 1 1 - ent g 1 0) ^ 2 - 2)]
  have hb0 : ent g 0 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    (le_antisymm (by linarith [hX.2]) hb2)
  have hc0 : ent g 1 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    (le_antisymm (by linarith [hX.1]) hc2)
  exact level2_eq_one (Int.cast_eq_zero.mp hb0) (Int.cast_eq_zero.mp hc0)

/-- The null vector `(p² + q², p² − q², 2pq)` of `(p, q) ∈ ℝ²` (FG's `v²`). -/
def sq (p q : ℝ) : Fin 3 → ℝ := ![p ^ 2 + q ^ 2, p ^ 2 - q ^ 2, 2 * p * q]

theorem sv_sq (a b c d p q : ℝ) : sv a b c d (sq p q) = sq (a * p + b * q) (c * p + d * q) := by
  ext m; fin_cases m <;> simp [sq] <;> ring

theorem exists_primitive (w0 w1 : ℤ) (hw : w0 ≠ 0 ∨ w1 ≠ 0) :
    ∃ u0 u1 k : ℤ, 0 < k ∧ IsCoprime u0 u1 ∧ w0 = k * u0 ∧ w1 = k * u1 := by
  have hg : 0 < Int.gcd w0 w1 := Int.gcd_pos_iff.mpr hw
  exact ⟨w0 / Int.gcd w0 w1, w1 / Int.gcd w0 w1, Int.gcd w0 w1, by exact_mod_cast hg,
    Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hg),
    (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm,
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm⟩

theorem one_le_sq_of_ne {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
  have : (1 : ℤ) ≤ z ^ 2 := by nlinarith [Int.one_le_abs hz, sq_abs z]
  exact_mod_cast this

/-- A primitive vector is the only primitive vector on its null ray. -/
theorem eq_one_of_sq_eq_smul {u0 u1 v0 v1 : ℤ} (hu : IsCoprime u0 u1) (hv : IsCoprime v0 v1)
    {s : ℝ} (h : sq v0 v1 = s • sq u0 u1) : s = 1 := by
  have A := congrFun h 0
  have B := congrFun h 1
  have C := congrFun h 2
  simp only [sq, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at A B C
  obtain ⟨m, n, hmn⟩ := hu
  obtain ⟨m', n', hmn'⟩ := hv
  have hmnR : (m : ℝ) * u0 + n * u1 = 1 := by exact_mod_cast hmn
  have hmnR' : (m' : ℝ) * v0 + n' * v1 = 1 := by exact_mod_cast hmn'
  have hK : (((m * v0 + n * v1 : ℤ)) : ℝ) ^ 2 = s := by
    push_cast
    linear_combination (m ^ 2 / 2 : ℝ) * (A + B) + (n ^ 2 / 2 : ℝ) * (A - B) + (m * n : ℝ) * C +
      s * ((m : ℝ) * u0 + n * u1 + 1) * hmnR
  have hK' : s * (((m' * u0 + n' * u1 : ℤ)) : ℝ) ^ 2 = 1 := by
    push_cast
    linear_combination (-(m' : ℝ) ^ 2 / 2) * (A + B) + (-(n' : ℝ) ^ 2 / 2) * (A - B) -
      (m' * n' : ℝ) * C + ((m' : ℝ) * v0 + n' * v1 + 1) * hmnR'
  have h1 : m * v0 + n * v1 ≠ 0 := by
    intro h0; rw [h0] at hK; push_cast at hK; rw [← hK] at hK'; simp at hK'
  have h2 : m' * u0 + n' * u1 ≠ 0 := by
    intro h0; rw [h0] at hK'; simp at hK'
  have e1 := one_le_sq_of_ne h1
  have e2 := one_le_sq_of_ne h2
  rw [hK] at e1
  nlinarith

/-- Every cusp vector of `𝐇/Γ(2)` lies on a rational null ray. -/
theorem cusp_ray {x : Fin 3 → ℝ} (hx : x ∈ sphereAction.cuspVectors) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ w0 w1 : ℤ, (w0 ≠ 0 ∨ w1 ≠ 0) ∧ x = lam • sq w0 w1 := by
  obtain ⟨⟨hnull, hpos⟩, g, hg, hfix⟩ := hx
  rw [sphereAction_apply] at hfix
  have E0 := congrFun hfix 0
  have E1 := congrFun hfix 1
  have E2 := congrFun hfix 2
  simp only [sv_zero, sv_one, sv_two] at E0 E1 E2
  rw [mostlyMinusPairing_apply] at hnull
  have hdet := ent_det g
  obtain ⟨i, j, k, l, h00, h11, h01, h10⟩ := level2_entries g
  have F2 : (x 0 + x 1) * ent g 1 0 + (x 0 - x 1) * ent g 0 1 = 0 := by
    linear_combination (-ent g 1 0) * E0 + (-ent g 1 0) * E1 + ent g 0 0 * E2 -
      (ent g 0 0 * x 2 + ent g 0 1 * (x 0 - x 1)) * hdet
  have F1 : (x 0 + x 1) * (ent g 0 0 - ent g 1 1) + 2 * ent g 0 1 * x 2 = 0 := by
    linear_combination ent g 1 1 * E0 + ent g 1 1 * E1 - ent g 0 1 * E2 -
      (ent g 0 0 * (x 0 + x 1) + ent g 0 1 * x 2) * hdet
  have hpq : (x 0 + x 1) * (x 0 - x 1) = x 2 ^ 2 := by linear_combination hnull
  have hp : 0 ≤ x 0 + x 1 := by
    by_contra hneg; push Not at hneg
    nlinarith [sq_nonneg (x 2)]
  rcases hp.lt_or_eq with hp | hp
  · have hb : ent g 0 1 ≠ 0 := by
      intro hb
      rw [hb, mul_zero, add_zero] at F2
      have hc : ent g 1 0 = 0 := (mul_eq_zero.mp F2).resolve_left hp.ne'
      exact hg (level2_eq_one (Int.cast_eq_zero.mp hb) (Int.cast_eq_zero.mp hc))
    have hβ : ((2 * (j - i) : ℤ) : ℝ) = (ent g 1 1 - ent g 0 0) / 2 := by
      simp only [ent, h00, h11]; push_cast; ring
    set B := ent g 0 1
    set β : ℝ := ((2 * (j - i) : ℤ) : ℝ)
    have hr : B * x 2 = (x 0 + x 1) * β := by rw [hβ]; linear_combination F1 / 2
    have hq0 : (x 0 + x 1) * (B ^ 2 * (x 0 - x 1) - (x 0 + x 1) * β ^ 2) = 0 := by
      linear_combination B ^ 2 * hpq + (B * x 2 + (x 0 + x 1) * β) * hr
    have hq : B ^ 2 * (x 0 - x 1) = (x 0 + x 1) * β ^ 2 := by
      have := (mul_eq_zero.mp hq0).resolve_left hp.ne'; linarith
    have hB2 : 0 < 2 * B ^ 2 := by positivity
    refine ⟨(x 0 + x 1) / (2 * B ^ 2), by positivity, (g : SL(2, ℤ)) 0 1, 2 * (j - i),
      Or.inl (fun h => hb (by simp only [B, ent, h, Int.cast_zero])), ?_⟩
    have e0 : x 0 = (x 0 + x 1) / (2 * B ^ 2) * (B ^ 2 + β ^ 2) := by
      rw [div_mul_eq_mul_div, eq_div_iff hB2.ne']; linear_combination hq
    have e1 : x 1 = (x 0 + x 1) / (2 * B ^ 2) * (B ^ 2 - β ^ 2) := by
      rw [div_mul_eq_mul_div, eq_div_iff hB2.ne']; linear_combination (-1 : ℝ) * hq
    have e2 : x 2 = (x 0 + x 1) / (2 * B ^ 2) * (2 * B * β) := by
      rw [div_mul_eq_mul_div, eq_div_iff hB2.ne']; linear_combination 2 * B * hr
    ext m; fin_cases m
    · exact e0
    · exact e1
    · exact e2
  · have hr : x 2 = 0 := by
      have : x 2 ^ 2 = 0 := by rw [← hpq, ← hp, zero_mul]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    refine ⟨x 0, hpos, 0, 1, Or.inr one_ne_zero, ?_⟩
    ext m; fin_cases m <;> simp [sq, hr]
    linarith

theorem sq_mem_cuspVectors {u0 u1 : ℤ} (h : IsCoprime u0 u1) :
    sq u0 u1 ∈ sphereAction.cuspVectors := by
  have hne : u0 ≠ 0 ∨ u1 ≠ 0 := by
    by_contra h'; push Not at h'
    rw [h'.1, h'.2] at h; exact not_isCoprime_zero_zero h
  have hpos : (0 : ℝ) < (u0 : ℝ) ^ 2 + (u1 : ℝ) ^ 2 := by
    rcases hne with h0 | h1
    · have := one_le_sq_of_ne h0; positivity
    · have := one_le_sq_of_ne h1; positivity
  refine ⟨⟨by simp [sq, mostlyMinusPairing_apply]; ring, by simpa [sq] using hpos⟩,
    mk (-(u0 * u1)) (u0 * u1) (2 * u0 ^ 2) (-(2 * u1 ^ 2)) (by ring), ?_, ?_⟩
  · rcases hne with h0 | h1
    · exact mk_ne_one_of_k (by positivity)
    · exact mk_ne_one_of_l (by simpa using h1)
  · rw [apply_mk, sv_sq]
    congr 1 <;> push_cast <;> ring

/-- The decoration of the thrice-punctured sphere `𝐇/Γ(2)` by the horocycles `h_{v²}`, `v` a
primitive vector of `ℤ²` (Penner's integral decoration: all Penner coordinates of the Farey
triangulation vanish, `λ = |Δ(v, w)| = 1` on Farey edges). -/
def sphereDecoration : sphereAction.Decoration where
  vectors := {x | ∃ u0 u1 : ℤ, IsCoprime u0 u1 ∧ x = sq u0 u1}
  subset_cuspVectors := by
    rintro _ ⟨u0, u1, h, rfl⟩; exact sq_mem_cuspVectors h
  existsUnique_smul_mem x hx := by
    obtain ⟨lam, hlam, w0, w1, hw, rfl⟩ := cusp_ray hx
    obtain ⟨u0, u1, k, hk, hcop, rfl, rfl⟩ := exists_primitive w0 w1 hw
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hsq : sq ((k * u0 : ℤ) : ℝ) ((k * u1 : ℤ) : ℝ) = ((k : ℝ) ^ 2) • sq u0 u1 := by
      ext m; fin_cases m <;> simp [sq] <;> ring
    refine ⟨1 / (lam * k ^ 2), ⟨by positivity, u0, u1, hcop, ?_⟩, ?_⟩
    · rw [hsq, smul_smul, smul_smul]
      rw [show 1 / (lam * (k : ℝ) ^ 2) * lam * (k : ℝ) ^ 2 = 1 by field_simp, one_smul]
    · rintro t ⟨ht, v0, v1, hv, he⟩
      rw [hsq, smul_smul, smul_smul] at he
      have := eq_one_of_sq_eq_smul hcop hv he.symm
      field_simp
      linarith
  apply_mem g := by
    rintro _ ⟨u0, u1, ⟨m, n, hmn⟩, rfl⟩
    refine ⟨(g : SL(2, ℤ)) 0 0 * u0 + (g : SL(2, ℤ)) 0 1 * u1,
      (g : SL(2, ℤ)) 1 0 * u0 + (g : SL(2, ℤ)) 1 1 * u1,
      ⟨m * (g : SL(2, ℤ)) 1 1 - n * (g : SL(2, ℤ)) 1 0,
        n * (g : SL(2, ℤ)) 0 0 - m * (g : SL(2, ℤ)) 0 1, ?_⟩, ?_⟩
    · linear_combination (m * u0 + n * u1) * level2_det g + hmn
    · rw [sphereAction_apply, sv_sq]; push_cast; rfl

theorem toHom_inv_apply (g : level2) (x : Fin 3 → ℝ) :
    sphereAction.toHom g (sphereAction.toHom g⁻¹ x) = x := by
  show (sphereAction.toHom g * sphereAction.toHom g⁻¹) x = x
  rw [← map_mul, mul_inv_cancel, map_one]; rfl

theorem inv_toHom_apply (g : level2) (x : Fin 3 → ℝ) :
    sphereAction.toHom g⁻¹ (sphereAction.toHom g x) = x := by
  show (sphereAction.toHom g⁻¹ * sphereAction.toHom g) x = x
  rw [← map_mul, inv_mul_cancel, map_one]; rfl

theorem symSqHom_mulVec (g : level2) (ξ : Fin 3 → ℝ) :
    ((symSqHom g : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ξ =
      sphereAction.toHom g ξ := by
  show _ = (Matrix.SpecialLinearGroup.toLin'.comp symSqHom) g ξ
  rw [MonoidHom.comp_apply, Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply]

theorem toHom_mem_iff (g : level2) (x : Fin 3 → ℝ) :
    sphereAction.toHom g x ∈ SpaceForm.quadricSheet (-1 : SignType) 2 ↔
      x ∈ SpaceForm.quadricSheet (-1 : SignType) 2 := by
  refine ⟨fun h => ?_, fun h => sphereAction.apply_mem g x h⟩
  have := sphereAction.apply_mem g⁻¹ _ h
  rwa [inv_toHom_apply] at this

theorem symSqGL_mem (g : level2) :
    Matrix.SpecialLinearGroup.toGL (symSqHom g) ∈ isometryGroup 2 := by
  refine ⟨fun x => ?_, ?_⟩
  · change ((symSqHom g : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x ∈
      upperSheet 2 ↔ x ∈ upperSheet 2
    rw [symSqHom_mulVec, mem_upperSheet_iff, mem_upperSheet_iff, toHom_mem_iff]
  · simp only [GeneralLinearGroup.val_det_apply]
    change (0 : ℝ) < ((symSqHom g : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ).det
    rw [(symSqHom g).2]; exact one_pos

/-- The symmetric square `Γ(2)/{±1} → SO⁺(2, 1)`. -/
def isoHom : level2 →* isometryGroup 2 where
  toFun g := ⟨Matrix.SpecialLinearGroup.toGL (symSqHom g), symSqGL_mem g⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp)

theorem isoHom_mulVec (g : level2) (x : Fin 3 → ℝ) :
    ((isoHom g).1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = sphereAction.toHom g x :=
  symSqHom_mulVec g x

/-- `e₀ = (1, 0, 0) ∈ H²`. -/
def eZero : Fin 3 → ℝ := ![1, 0, 0]

theorem eZero_mem : eZero ∈ SpaceForm.quadricSheet (-1 : SignType) 2 := by
  rw [mem_quadricSheet_iff, mostlyMinusPairing_apply]; simp [eZero]

theorem isoHom_injective : Function.Injective isoHom := by
  rw [injective_iff_map_eq_one]
  intro g hg
  refine sphereAction.eq_one_of_apply_eq g eZero eZero_mem ?_
  rw [← isoHom_mulVec, hg]
  simp

/-- The Fuchsian group `Γ = Γ(2)/{±1} ≤ SO⁺(2, 1)` of the thrice-punctured sphere `H²/Γ(2)`. -/
abbrev gamma2 : Subgroup (isometryGroup 2) := isoHom.range

/-- `g ↦ Sym² g ∈ Γ`. -/
def toG : level2 →* gamma2 := isoHom.rangeRestrict

theorem toG_surjective : Function.Surjective toG := MonoidHom.rangeRestrict_surjective _

theorem toG_injective : Function.Injective toG :=
  MonoidHom.rangeRestrict_injective_iff.2 isoHom_injective

theorem toG_mulVec (g : level2) (x : Fin 3 → ℝ) :
    ((toG g).1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = sphereAction.toHom g x :=
  isoHom_mulVec g x

/-- `g ↦ (g e₀)₀` on `Γ`. -/
def height0 (g : gamma2) : ℝ := (((g.1.1 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ eZero) 0

theorem continuous_height0 : Continuous height0 :=
  (continuous_apply 0).comp ((Units.continuous_val.comp
    (continuous_subtype_val.comp continuous_subtype_val)).matrix_mulVec continuous_const)

theorem finite_height0_lt (M : ℝ) : {g : gamma2 | height0 g < M}.Finite := by
  refine ((finite_of_bound (2 * (|M| + 1))).image toG).subset ?_
  intro g hg
  obtain ⟨k, rfl⟩ := toG_surjective g
  have hk : height0 (toG k) = sv (ent k 0 0) (ent k 0 1) (ent k 1 0) (ent k 1 1) eZero 0 := by
    rw [height0, toG_mulVec, sphereAction_apply]
  have hg' : height0 (toG k) < M := hg
  refine ⟨k, fun i j => abs_ent_le k eZero_mem ?_ ?_ i j, rfl⟩
  · have := abs_nonneg M
    simp only [eZero, Matrix.cons_val_zero]; linarith
  · rw [← hk]; linarith [le_abs_self M]

instance : DiscreteTopology gamma2 := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro g
  have hV : IsOpen {h : gamma2 | height0 h < height0 g + 1} :=
    isOpen_lt continuous_height0 continuous_const
  have hF : ({h : gamma2 | height0 h < height0 g + 1} \ {g}).Finite :=
    (finite_height0_lt _).subset sdiff_subset
  convert hV.inter hF.isClosed.isOpen_compl using 1
  ext h
  simp only [mem_singleton_iff, mem_inter_iff, mem_compl_iff, mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro rfl; exact ⟨lt_add_one _, fun h' => h'.2 rfl⟩
  · rintro ⟨h1, h2⟩; by_contra hne; exact h2 ⟨h1, hne⟩

theorem pairing_pos_of_timelike {x y : Fin 3 → ℝ} (hx : 0 < mostlyMinusPairing x x)
    (hx0 : 0 < x 0) (hy : 0 < mostlyMinusPairing y y) (hy0 : 0 < y 0) :
    0 < mostlyMinusPairing x y := by
  rw [mostlyMinusPairing_apply] at hx hy ⊢
  have ha : x 1 ^ 2 + x 2 ^ 2 < x 0 ^ 2 := by nlinarith
  have hb : y 1 ^ 2 + y 2 ^ 2 < y 0 ^ 2 := by nlinarith
  have h1 : (x 1 * y 1 + x 2 * y 2) ^ 2 < (x 0 * y 0) ^ 2 := by
    calc (x 1 * y 1 + x 2 * y 2) ^ 2 ≤ (x 1 ^ 2 + x 2 ^ 2) * (y 1 ^ 2 + y 2 ^ 2) := by
          nlinarith [sq_nonneg (x 1 * y 2 - x 2 * y 1)]
      _ < x 0 ^ 2 * y 0 ^ 2 := mul_lt_mul'' ha hb (by positivity) (by positivity)
      _ = (x 0 * y 0) ^ 2 := by ring
  have h2 := abs_lt_of_sq_lt_sq h1 (by positivity)
  linarith [le_abs_self (x 1 * y 1 + x 2 * y 2)]

theorem timelike_add {x y : Fin 3 → ℝ} (hx : 0 < mostlyMinusPairing x x) (hx0 : 0 < x 0)
    (hy : 0 < mostlyMinusPairing y y) (hy0 : 0 < y 0) :
    0 < mostlyMinusPairing (x + y) (x + y) ∧ 0 < (x + y) 0 := by
  have h := pairing_pos_of_timelike hx hx0 hy hy0
  rw [mostlyMinusPairing_apply] at hx hy h ⊢
  simp only [Pi.add_apply]
  constructor <;> nlinarith

theorem timelike_sum (f : ℕ → Fin 3 → ℝ)
    (hf : ∀ i, 0 < mostlyMinusPairing (f i) (f i) ∧ 0 < f i 0) (n : ℕ) :
    0 < mostlyMinusPairing (∑ i ∈ Finset.range (n + 1), f i) (∑ i ∈ Finset.range (n + 1), f i) ∧
      0 < (∑ i ∈ Finset.range (n + 1), f i) 0 := by
  induction n with
  | zero => simpa using hf 0
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact timelike_add ih.1 ih.2 (hf _).1 (hf _).2

theorem level2_eq_one_of_pow {g : level2} {n : ℕ} (hn : 0 < n) (h : g ^ n = 1) : g = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set f : ℕ → Fin 3 → ℝ := fun i => sphereAction.toHom (g ^ i) eZero with hfdef
  have hf : ∀ i, 0 < mostlyMinusPairing (f i) (f i) ∧ 0 < f i 0 := fun i => by
    have := sphereAction.apply_mem (g ^ i) eZero eZero_mem
    rw [mem_quadricSheet_iff] at this
    exact ⟨this.1 ▸ one_pos, this.2⟩
  have hψ := timelike_sum f hf m
  set ψ := ∑ i ∈ Finset.range (m + 1), f i with hψdef
  have hg : ∀ i, sphereAction.toHom g (f i) = f (i + 1) := fun i => by
    simp only [hfdef, pow_succ', map_mul]; rfl
  have hlast : f (m + 1) = f 0 := by simp only [hfdef, h, pow_zero]
  have hfix : sphereAction.toHom g ψ = ψ := by
    calc sphereAction.toHom g ψ = ∑ i ∈ Finset.range (m + 1), f (i + 1) := by
          simp only [hψdef, map_sum, hg]
      _ = ψ := by rw [Finset.sum_range_succ, hlast, hψdef, Finset.sum_range_succ' f]
  have hPpos : 0 < mostlyMinusPairing ψ ψ := hψ.1
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 * mostlyMinusPairing ψ ψ = 1 :=
    ⟨(√(mostlyMinusPairing ψ ψ))⁻¹, inv_pos.2 (Real.sqrt_pos.2 hPpos), by
      rw [inv_pow, Real.sq_sqrt hPpos.le, inv_mul_cancel₀ hPpos.ne']⟩
  have hq : s • ψ ∈ SpaceForm.quadricSheet (-1 : SignType) 2 := by
    rw [mem_quadricSheet_iff]
    refine ⟨?_, ?_⟩
    · rw [mostlyMinusPairing_apply] at hs
      simp only [mostlyMinusPairing_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hs
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_pos hs0 hψ.2
  exact sphereAction.eq_one_of_apply_eq g _ hq (by rw [map_smul, hfix])

theorem gamma2_torsionFree (g : gamma2) (hg : IsOfFinOrder g) : g = 1 := by
  obtain ⟨k, rfl⟩ := toG_surjective g
  obtain ⟨n, hn, h⟩ := hg.exists_pow_eq_one
  have : k ^ n = 1 := toG_injective (by rw [map_pow, h, map_one])
  rw [level2_eq_one_of_pow hn this, map_one]

theorem fix_iff (x : Fin 3 → ℝ) :
    (∃ g : gamma2, g ≠ 1 ∧ ((g.1.1 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = x) ↔
      ∃ k : level2, k ≠ 1 ∧ sphereAction.toHom k x = x := by
  constructor
  · rintro ⟨g, hg, hx⟩
    obtain ⟨k, rfl⟩ := toG_surjective g
    exact ⟨k, fun h => hg (by rw [h, map_one]), by rwa [← toG_mulVec]⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨toG k, fun h => hk (toG_injective (by rw [h, map_one])), by rwa [toG_mulVec]⟩

theorem decoration_null (x : Fin 3 → ℝ) (hx : x ∈ sphereDecoration.vectors) :
    minkowskiForm x x = 0 ∧ 0 < x 0 :=
  mem_futureNullCone_iff.1 (sphereDecoration.subset_cuspVectors hx).1

/-- The group permutes the horocycles of the decoration. -/
theorem decoration_mulVec (g : gamma2) (x : Fin 3 → ℝ) (hx : x ∈ sphereDecoration.vectors) :
    (g.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x ∈ sphereDecoration.vectors := by
  obtain ⟨k, rfl⟩ := toG_surjective g
  rw [toG_mulVec]
  exact sphereDecoration.apply_mem k x hx

theorem decoration_fix (x : Fin 3 → ℝ) (hx : x ∈ sphereDecoration.vectors) :
    ∃ g : gamma2, g ≠ 1 ∧ (g.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = x :=
  (fix_iff x).2 (sphereDecoration.subset_cuspVectors hx).2

/-- Each cusp has one horocycle of the decoration. -/
theorem decoration_cusp (x : Fin 3 → ℝ) (h0 : minkowskiForm x x = 0) (h1 : 0 < x 0) :
    (∃ g : gamma2, g ≠ 1 ∧ (g.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = x) ↔
      ∃! c : ℝ, 0 < c ∧ c • x ∈ sphereDecoration.vectors := by
  rw [fix_iff]
  refine ⟨fun h => sphereDecoration.existsUnique_smul_mem x
    ⟨mem_futureNullCone_iff.2 ⟨h0, h1⟩, h⟩, ?_⟩
  rintro ⟨c, ⟨hc, hcx⟩, -⟩
  obtain ⟨-, k, hk, hfix⟩ := sphereDecoration.subset_cuspVectors hcx
  rw [map_smul] at hfix
  exact ⟨k, hk, smul_right_injective _ hc.ne' hfix⟩

/-- The thick part of the ideal square `∞, −1, 0, 1`, outside the four horoballs
`-⟪ξ, x⟫ < 1` of the decoration at its corners. -/
def thick : Set (Fin 3 → ℝ) :=
  {ξ | minkowskiForm ξ ξ = -1 ∧ 0 ≤ ξ 0 ∧ |ξ 2| ≤ ξ 0 - ξ 1 ∧ |ξ 2| ≤ ξ 0 + ξ 1 ∧
    1 ≤ ξ 0 - ξ 1 ∧ 1 ≤ ξ 0 + ξ 1 ∧ 1 ≤ 2 * ξ 0 - 2 * ξ 2 ∧ 1 ≤ 2 * ξ 0 + 2 * ξ 2}

theorem thick_bound {ξ : Fin 3 → ℝ} (h : ξ ∈ thick) : ξ 0 + |ξ 1| + |ξ 2| ≤ 6 := by
  obtain ⟨hm, h0, hB1, hB2, hA, hC, hP1, hP2⟩ := h
  rw [minkowskiForm_three] at hm
  have hAC : (ξ 0 + ξ 1) * (ξ 0 - ξ 1) = 1 + ξ 2 ^ 2 := by linear_combination -hm
  have hB2A : ξ 2 ^ 2 ≤ (ξ 0 + ξ 1) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB2 2
  have hB2C : ξ 2 ^ 2 ≤ (ξ 0 - ξ 1) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB1 2
  have hd : (ξ 1) ^ 2 ≤ 1 / 4 := by
    rcases le_total 0 (ξ 1) with h1 | h1
    · have e : (ξ 0 - ξ 1) * (2 * ξ 1) ≤ 1 := by nlinarith
      nlinarith
    · have e : (ξ 0 + ξ 1) * (-(2 * ξ 1)) ≤ 1 := by nlinarith
      nlinarith
  have hB : 4 * ξ 2 ^ 2 ≤ (2 * ξ 0 - 1) ^ 2 := by nlinarith
  have h03 : ξ 0 ≤ 3 / 2 := by nlinarith
  have := abs_le.2 (⟨by linarith [abs_nonneg (ξ 2)], by linarith [abs_nonneg (ξ 2)]⟩ :
    -ξ 0 ≤ ξ 1 ∧ ξ 1 ≤ ξ 0)
  linarith

theorem isCompact_thick : IsCompact thick := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [thick, minkowskiForm_three, ofPred_and]
    refine (isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop)
      (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le
      (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop)
      (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))))))))
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨6, fun ξ hξ => ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    have hb := thick_bound hξ
    have h0 := hξ.2.1
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · simp only [Fin.zero_eta]; rw [abs_of_nonneg h0]
      linarith [abs_nonneg (ξ 1), abs_nonneg (ξ 2)]
    · simp only [Fin.mk_one]; linarith [abs_nonneg (ξ 2)]
    · show |ξ 2| ≤ 6
      linarith [abs_nonneg (ξ 1)]

theorem thick_subset : thick ⊆ upperSheet 2 := by
  intro ξ h
  refine ⟨h.1, ?_⟩
  have hm := h.1
  rw [minkowskiForm_three] at hm
  rcases h.2.1.lt_or_eq with h0 | h0
  · exact h0
  · rw [← h0] at hm; nlinarith [sq_nonneg (ξ 1), sq_nonneg (ξ 2)]

theorem isCompact_thick' : IsCompact (Subtype.val ⁻¹' thick : Set (upperSheet 2)) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
    inter_eq_right.2 thick_subset]
  exact isCompact_thick

theorem neg_mf_sq (η : Fin 3 → ℝ) (p q : ℝ) : -minkowskiForm η (sq p q) =
    η 0 * (p ^ 2 + q ^ 2) - η 1 * (p ^ 2 - q ^ 2) - η 2 * (2 * p * q) := by
  rw [minkowskiForm_three]; simp [sq]; ring

theorem cusped_gamma2 : ∃ K : Set ((Quot fun x y : upperSheet 2 => ∃ γ ∈ gamma2,
      (γ.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.1 = y.1)), IsCompact K ∧ ∀ ξ : upperSheet 2,
    Quot.mk _ ξ ∉ K → ∃ x ∈ sphereDecoration.vectors, -minkowskiForm ξ.1 x < 1 := by
  refine ⟨Quot.mk _ '' (Subtype.val ⁻¹' thick), isCompact_thick'.image continuous_quot_mk, ?_⟩
  intro ξ hξ
  by_contra hcon
  push Not at hcon
  have hm : ξ.1 ∈ SpaceForm.quadricSheet (-1 : SignType) 2 := (mem_upperSheet_iff _).1 ξ.2
  obtain ⟨k, h1, h2⟩ := exists_reduced hm
  set η := sphereAction.toHom k ξ.1 with hηdef
  have hη : η ∈ upperSheet 2 := (mem_upperSheet_iff _).2 (sphereAction.apply_mem k _ hm)
  have hx : ∀ u0 u1 : ℤ, IsCoprime u0 u1 → 1 ≤ -minkowskiForm η (sq u0 u1) := by
    intro u0 u1 hu
    have := hcon _ (sphereDecoration.apply_mem k⁻¹ _ ⟨u0, u1, hu, rfl⟩)
    rwa [minkowskiForm_eq, ← sphereAction.pairing_apply k, toHom_inv_apply,
      ← minkowskiForm_eq] at this
  have a1 := hx 1 0 isCoprime_one_left
  have a2 := hx 0 1 isCoprime_one_right
  have a3 := hx 1 1 isCoprime_one_left
  have a4 := hx (-1) 1 isCoprime_one_right
  rw [neg_mf_sq] at a1 a2 a3 a4
  push_cast at a1 a2 a3 a4
  norm_num at a1 a2 a3 a4
  have hth : η ∈ thick := by
    refine ⟨hη.1, hη.2.le, h1, h2, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine hξ ⟨⟨η, hη⟩, hth, Quot.sound ⟨isoHom k⁻¹, ⟨k⁻¹, rfl⟩, ?_⟩⟩
  rw [isoHom_mulVec]
  exact inv_toHom_apply k ξ.1

theorem row_ge {A B C a b : ℝ} (hBA : |B| ≤ A) (hBC : |B| ≤ C) (ha : 1 ≤ a ^ 2)
    (hp : 1 ≤ (a + b) ^ 2) (hm : 1 ≤ (a - b) ^ 2) :
    A ≤ a ^ 2 * A + b ^ 2 * C + 2 * a * b * B := by
  rcases le_total 0 B with hB | hB
  · rw [abs_of_nonneg hB] at hBA hBC
    nlinarith [mul_nonneg (sub_nonneg.2 hBA) (sub_nonneg.2 ha),
      mul_nonneg (sub_nonneg.2 hBC) (sq_nonneg b), mul_nonneg hB (sub_nonneg.2 hp)]
  · rw [abs_of_nonpos hB] at hBA hBC
    nlinarith [mul_nonneg (by linarith : 0 ≤ A + B) (sub_nonneg.2 ha),
      mul_nonneg (by linarith : 0 ≤ C + B) (sq_nonneg b),
      mul_nonneg (neg_nonneg.2 hB) (sub_nonneg.2 hm)]

/-- On a reduced vector both `ξ₀ + ξ₁` and `ξ₀ − ξ₁` weakly increase under `Γ`. -/
theorem rows_ge (g : level2) {ξ : Fin 3 → ℝ} (h1 : |ξ 2| ≤ ξ 0 - ξ 1) (h2 : |ξ 2| ≤ ξ 0 + ξ 1) :
    ξ 0 + ξ 1 ≤ sphereAction.toHom g ξ 0 + sphereAction.toHom g ξ 1 ∧
      ξ 0 - ξ 1 ≤ sphereAction.toHom g ξ 0 - sphereAction.toHom g ξ 1 := by
  obtain ⟨i, j, k, l, h00, h11, h01, h10⟩ := level2_entries g
  have ha : 1 ≤ ent g 0 0 ^ 2 := one_le_sq_of_odd (2 * i) (by rw [h00]; ring)
  have hd : 1 ≤ ent g 1 1 ^ 2 := one_le_sq_of_odd (2 * j) (by rw [h11]; ring)
  have hab : 1 ≤ (ent g 0 0 + ent g 0 1) ^ 2 := by
    have := one_le_sq_of_odd (a := (g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 0 1) (2 * i + k)
      (by rw [h00, h01]; ring)
    push_cast at this; exact this
  have hcd : 1 ≤ (ent g 1 0 + ent g 1 1) ^ 2 := by
    have := one_le_sq_of_odd (a := (g : SL(2, ℤ)) 1 0 + (g : SL(2, ℤ)) 1 1) (l + 2 * j)
      (by rw [h10, h11]; ring)
    push_cast at this; exact this
  have hba : 1 ≤ (ent g 0 1 - ent g 0 0) ^ 2 := by
    have := one_le_sq_of_odd (a := (g : SL(2, ℤ)) 0 1 - (g : SL(2, ℤ)) 0 0) (k - 2 * i - 1)
      (by rw [h00, h01]; ring)
    push_cast at this; exact this
  have hdc : 1 ≤ (ent g 1 1 - ent g 1 0) ^ 2 := by
    have := one_le_sq_of_odd (a := (g : SL(2, ℤ)) 1 1 - (g : SL(2, ℤ)) 1 0) (2 * j - l)
      (by rw [h10, h11]; ring)
    push_cast at this; exact this
  have r1 := row_ge (a := ent g 0 0) (b := ent g 0 1) h2 h1 ha hab
    (by rw [← neg_sub, neg_sq]; exact hba)
  have r2 := row_ge (a := ent g 1 1) (b := ent g 1 0) h1 h2 hd (by rw [add_comm]; exact hcd) hdc
  rw [sphereAction_apply]
  simp only [sv_zero, sv_one]
  constructor <;> nlinarith [r1, r2]

/-- The side pairings of the ideal square. If `ξ` and `k ξ` are both reduced, then
`k ξ = ξ`, or `ξ` lies on a side of the square and `k ξ` is its mirror `(ξ₀, ξ₁, −ξ₂)`. -/
theorem reduced_pair {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2)
    (h1 : |ξ 2| ≤ ξ 0 - ξ 1) (h2 : |ξ 2| ≤ ξ 0 + ξ 1) (k : level2)
    (h1' : |sphereAction.toHom k ξ 2| ≤ sphereAction.toHom k ξ 0 - sphereAction.toHom k ξ 1)
    (h2' : |sphereAction.toHom k ξ 2| ≤ sphereAction.toHom k ξ 0 + sphereAction.toHom k ξ 1) :
    sphereAction.toHom k ξ = ξ ∨ (sphereAction.toHom k ξ = ![ξ 0, ξ 1, -ξ 2] ∧
      (|ξ 2| = ξ 0 - ξ 1 ∨ |ξ 2| = ξ 0 + ξ 1)) := by
  have hηm := sphereAction.apply_mem k ξ hξ
  have hr := rows_ge k h1 h2
  have hr' := rows_ge k⁻¹ h1' h2'
  rw [inv_toHom_apply] at hr'
  set η := sphereAction.toHom k ξ with hηdef
  have e0 : η 0 = ξ 0 := by linarith [hr.1, hr.2, hr'.1, hr'.2]
  have e1 : η 1 = ξ 1 := by linarith [hr.1, hr.2, hr'.1, hr'.2]
  rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hηm hξ
  have e2 : η 2 ^ 2 = ξ 2 ^ 2 := by rw [e0, e1] at hηm; nlinarith [hηm.1, hξ.1]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with h | h
  · left; ext m; fin_cases m
    · exact e0
    · exact e1
    · exact h
  by_cases hz : ξ 2 = 0
  · left; ext m; fin_cases m
    · exact e0
    · exact e1
    · show η 2 = ξ 2
      rw [h, hz, neg_zero]
  right
  refine ⟨by ext m; fin_cases m <;> simp [e0, e1, h], ?_⟩
  by_contra hside
  push Not at hside
  have hC : |ξ 2| < ξ 0 - ξ 1 := lt_of_le_of_ne h1 hside.1
  have hA : |ξ 2| < ξ 0 + ξ 1 := lt_of_le_of_ne h2 hside.2
  have hk : k ≠ 1 := by
    rintro rfl
    have : η = ξ := by rw [hηdef, map_one]; rfl
    rw [this] at h
    exact hz (by linarith)
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · rw [abs_of_neg hneg] at hC hA
    set c : Fin 3 → ℝ := ![(ξ 0 - ξ 1 + ξ 2) / 2, (ξ 0 + ξ 1 + ξ 2) / 2, -ξ 2 / 2]
    have hc : ∀ m, 0 < c m := by intro m; fin_cases m <;> simp [c] <;> linarith
    have he : ξ = ∑ m, c m • corner 1 m := by
      ext m; fin_cases m <;> simp [c, corner, Fin.sum_univ_three] <;> ring
    have := trace_lt 1 c hc k hk
    rw [← he, ← hηdef] at this
    linarith
  · rw [abs_of_pos hpos] at hC hA
    set c : Fin 3 → ℝ := ![(ξ 0 + ξ 1 - ξ 2) / 2, (ξ 0 - ξ 1 - ξ 2) / 2, ξ 2 / 2]
    have hc : ∀ m, 0 < c m := by intro m; fin_cases m <;> simp [c] <;> linarith
    have he : ξ = ∑ m, c m • corner 0 m := by
      ext m; fin_cases m <;> simp [c, corner, Fin.sum_univ_three] <;> ring
    have := trace_lt 0 c hc k hk
    rw [← he, ← hηdef] at this
    linarith

end ComplementaryLemmas.ThricePunctured
