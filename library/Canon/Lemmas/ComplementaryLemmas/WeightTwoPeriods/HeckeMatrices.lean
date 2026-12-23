import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Data.ZMod.Units

/-!
# The matrices of the Hecke operators of level `N`

The operator `Tₙ` of level `N` belongs to the integral matrices `(a b; c d)` of determinant `n` with
`N ∣ c` and `(a, N) = 1`. They have representatives `(a b; 0 d)`, `0 ≤ b < d`, for multiplication by
`Γ₀(N)` from the left, and `diag(a, d)`, `a ∣ d`, for multiplication from both sides.

## Main results

* `ComplementaryLemmas.HeckeMatrices.exists_eq_mul_upper`, `ComplementaryLemmas.HeckeMatrices.upper_unique`,
  `ComplementaryLemmas.HeckeMatrices.exists_upper_mul_eq`
* `ComplementaryLemmas.HeckeMatrices.exists_eq_mul_diag_mul`, `ComplementaryLemmas.HeckeMatrices.diag_unique`
-/

open CongruenceSubgroup
open scoped MatrixGroups

namespace ComplementaryLemmas.HeckeMatrices

variable {N n : ℕ}

/-- The integral matrices `(a b; c d)` of determinant `n` with `N ∣ c` and `(a, N) = 1`. -/
def heckeSet (N n : ℕ) : Set (Matrix (Fin 2) (Fin 2) ℤ) :=
  {M | M.det = n ∧ (N : ℤ) ∣ M 1 0 ∧ IsCoprime (M 0 0) N}

/-- An element of `Γ₀(N)` is a matrix of the operator `T₁`. -/
theorem coe_mem_heckeSet {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) ∈ heckeSet N 1 := by
  have hN : (N : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hγ)
  refine ⟨by simp, hN, ?_⟩
  obtain ⟨c, hc⟩ := hN
  have h := γ.det_coe
  rw [Matrix.det_fin_two] at h
  exact ⟨γ 1 1, -(γ 0 1 * c), by linear_combination h + γ 0 1 * hc⟩

/-- The product of a matrix of `Tₘ` and one of `Tₙ` is one of `Tₘₙ`. -/
theorem mul_mem_heckeSet {m : ℕ} {A B : Matrix (Fin 2) (Fin 2) ℤ} (hA : A ∈ heckeSet N m)
    (hB : B ∈ heckeSet N n) : A * B ∈ heckeSet N (m * n) := by
  obtain ⟨hA, ⟨c, hc⟩, hA'⟩ := hA
  obtain ⟨hB, ⟨c', hc'⟩, hB'⟩ := hB
  refine ⟨by rw [Matrix.det_mul, hA, hB, Nat.cast_mul], ?_, ?_⟩
  · exact ⟨c * B 0 0 + A 1 1 * c', by
      rw [Matrix.mul_apply, Fin.sum_univ_two, hc, hc']; ring⟩
  · have h : (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * c' * N := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, hc']; ring
    rw [h]
    exact (hA'.mul_left hB').add_mul_right_left _

/-- The `(a, d, b)` with `ad = n`, `(a, N) = 1` and `0 ≤ b < d`. -/
def heckeIndex (N n : ℕ) : Finset ((_ : ℕ × ℕ) × ℕ) :=
  ({p ∈ n.divisorsAntidiagonal | p.1.Coprime N}).sigma fun p ↦ Finset.range p.2

/-- Membership in the index set. -/
theorem mem_heckeIndex {x : (_ : ℕ × ℕ) × ℕ} :
    x ∈ heckeIndex N n ↔ (x.1.1 * x.1.2 = n ∧ n ≠ 0) ∧ x.1.1.Coprime N ∧ x.2 < x.1.2 := by
  rw [heckeIndex, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal,
    Finset.mem_range, and_assoc]

/-- The matrix `(a b; 0 d)`. -/
def upper (x : (_ : ℕ × ℕ) × ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(x.1.1 : ℤ), x.2; 0, x.1.2]

/-- The matrices `(a b; 0 d)` are matrices of `Tₙ`. -/
theorem upper_mem_heckeSet {x : (_ : ℕ × ℕ) × ℕ} (hx : x ∈ heckeIndex N n) :
    upper x ∈ heckeSet N n := by
  obtain ⟨⟨h, -⟩, h', -⟩ := mem_heckeIndex.1 hx
  refine ⟨?_, by simp [upper], by simpa [upper] using Nat.isCoprime_iff_coprime.2 h'⟩
  rw [upper, Matrix.det_fin_two_of, mul_zero, sub_zero]
  exact_mod_cast h

/-- Every matrix of `Tₙ` is `(a b; 0 d)` with `0 ≤ b < d` up to multiplication by `Γ₀(N)` from the
left. -/
theorem exists_eq_mul_upper (hn : n ≠ 0) {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M ∈ heckeSet N n) :
    ∃ γ ∈ Gamma0 N, ∃ x ∈ heckeIndex N n, M = γ * upper x := by
  obtain ⟨hdet, hN, hcop⟩ := hM
  rw [Matrix.det_fin_two] at hdet
  have hpos : 0 < Int.gcd (M 0 0) (M 1 0) := by
    refine Nat.pos_of_ne_zero fun h => hn ?_
    rw [Int.gcd_eq_zero_iff] at h
    rw [h.1, h.2, zero_mul, mul_zero, sub_zero] at hdet
    exact_mod_cast hdet.symm
  obtain ⟨x, y, hxy, hx, hy⟩ := Int.exists_gcd_one hpos
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 hxy
  generalize Int.gcd (M 0 0) (M 1 0) = a at hpos hx hy
  have hac : IsCoprime (a : ℤ) N := by
    rw [hx] at hcop
    exact hcop.of_mul_left_right
  have hNy : (N : ℤ) ∣ y := hac.symm.dvd_of_dvd_mul_right (hy ▸ hN)
  have had : a * (x * M 1 1 - y * M 0 1) = n := by rw [← hdet, hx, hy]; ring
  have hd : 0 < x * M 1 1 - y * M 0 1 := by
    have h : 0 < a * (x * M 1 1 - y * M 0 1) := by
      rw [had]; exact_mod_cast Nat.pos_of_ne_zero hn
    exact pos_of_mul_pos_right h (Int.natCast_nonneg a)
  obtain ⟨d, hd'⟩ := Int.eq_ofNat_of_zero_le hd.le
  rw [hd'] at had hd
  have hb := Int.emod_nonneg (u * M 0 1 + v * M 1 1) hd.ne'
  have hbd := Int.emod_lt_of_pos (u * M 0 1 + v * M 1 1) hd
  have hq := Int.emod_add_mul_ediv (u * M 0 1 + v * M 1 1) d
  obtain ⟨b, hb'⟩ := Int.eq_ofNat_of_zero_le hb
  generalize (u * M 0 1 + v * M 1 1) / d = q at hq
  rw [hb'] at hbd hq
  refine ⟨⟨!![x, x * q - v; y, y * q + u], by rw [Matrix.det_fin_two_of]; linear_combination huv⟩,
    Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by simpa using hNy)), ⟨(a, d), b⟩,
    mem_heckeIndex.2 ⟨⟨by exact_mod_cast had, hn⟩, Nat.isCoprime_iff_coprime.1 hac,
      by exact_mod_cast hbd⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [upper, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero]
  · exact hx
  · linear_combination -x * hq - v * hd' - M 0 1 * huv
  · exact hy
  · linear_combination -y * hq + u * hd' - M 1 1 * huv

/-- The matrices `(a b; 0 d)` with `0 ≤ b < d` are inequivalent under multiplication from the left.
-/
theorem upper_unique {γ : SL(2, ℤ)} {x y : (_ : ℕ × ℕ) × ℕ} (hx : x ∈ heckeIndex N n)
    (hy : y ∈ heckeIndex N n) (h : (γ : Matrix (Fin 2) (Fin 2) ℤ) * upper x = upper y) : x = y := by
  obtain ⟨⟨a, d⟩, b⟩ := x
  obtain ⟨⟨a', d'⟩, b'⟩ := y
  obtain ⟨⟨hx, hn⟩, -, hb⟩ := mem_heckeIndex.1 hx
  obtain ⟨⟨hy, -⟩, -, hb'⟩ := mem_heckeIndex.1 hy
  dsimp only at hx hy hb hb'
  have ha : a ≠ 0 := left_ne_zero_of_mul (hx.trans_ne hn)
  have ha' : a' ≠ 0 := left_ne_zero_of_mul (hy.trans_ne hn)
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  simp only [upper, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero] at h00 h01 h10 h11
  have h10' : γ 1 0 = 0 := (mul_eq_zero.1 h10).resolve_right (by exact_mod_cast ha)
  rw [h10', mul_zero, sub_zero] at hdet
  rw [h10', zero_mul, zero_add] at h11
  have hp : 0 < γ 0 0 := by
    have : 0 < γ 0 0 * a := by rw [h00]; exact_mod_cast Nat.pos_of_ne_zero ha'
    exact pos_of_mul_pos_left this (Int.natCast_nonneg a)
  have h1 : γ 0 0 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h | h <;> omega
  rw [h1, one_mul] at h00 h01 hdet
  rw [hdet, one_mul] at h11
  obtain rfl : a = a' := by exact_mod_cast h00
  obtain rfl : d = d' := by exact_mod_cast h11
  have hz : γ 0 1 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · nlinarith [(by exact_mod_cast hb : (b : ℤ) < d), Int.natCast_nonneg b']
    · nlinarith [(by exact_mod_cast hb' : (b' : ℤ) < d), Int.natCast_nonneg b]
  rw [hz, zero_mul, add_zero] at h01
  obtain rfl : b = b' := by exact_mod_cast h01
  rfl

/-- Multiplication by an element of `Γ₀(N)` from the right permutes the matrices `(a b; 0 d)`, up to
multiplication by `Γ₀(N)` from the left. -/
theorem exists_upper_mul_eq (N n : ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ∃ σ : (_ : ℕ × ℕ) × ℕ → (_ : ℕ × ℕ) × ℕ, Set.BijOn σ (heckeIndex N n) (heckeIndex N n) ∧
      ∀ x ∈ heckeIndex N n, ∃ δ ∈ Gamma0 N,
        upper x * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
          (δ : Matrix (Fin 2) (Fin 2) ℤ) * upper (σ x) := by
  have key : ∀ x ∈ heckeIndex N n, ∃ δ ∈ Gamma0 N, ∃ y ∈ heckeIndex N n,
      upper x * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * upper y := by
    intro x hx
    refine exists_eq_mul_upper (mem_heckeIndex.1 hx).1.2 ?_
    rw [← mul_one n]
    exact mul_mem_heckeSet (upper_mem_heckeSet hx) (coe_mem_heckeSet hγ)
  choose! δ hδ σ hσ h using key
  have hinj : Set.InjOn σ (heckeIndex N n) := by
    intro x hx y hy hxy
    refine (upper_unique (γ := δ x * (δ y)⁻¹) hy hx ?_).symm
    have h1 : ((δ x * (δ y)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        (δ y : Matrix (Fin 2) (Fin 2) ℤ) = δ x := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right]
    have h2 : (γ : Matrix (Fin 2) (Fin 2) ℤ) *
        ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [← mul_one (upper y), ← h2, ← mul_assoc (upper y), h y hy, ← hxy, ← mul_assoc, ← mul_assoc,
      h1, ← h x hx, mul_assoc, h2, mul_one]
  exact ⟨σ, ⟨hσ, hinj, Finset.surjOn_of_injOn_of_card_le σ hσ hinj le_rfl⟩,
    fun x hx ↦ ⟨δ x, hδ x hx, h x hx⟩⟩

/-- If `(a, b, d) = 1` and `a ≠ 0`, then `b + t d` is prime to `a` for some `t`. -/
theorem exists_isCoprime_add_mul {a : ℕ} (ha : a ≠ 0) {b d : ℤ} (h : IsCoprime b (Int.gcd a d)) :
    ∃ t : ℤ, IsCoprime (b + t * d) a := by
  have : NeZero a := ⟨ha⟩
  have hdvd : Int.gcd a d ∣ a := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_left ..)
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hdvd (ZMod.unitOfIsCoprime b h)
  obtain ⟨w, hw⟩ := ZMod.intCast_surjective (u : ZMod a)
  have hwa : IsCoprime w a := (ZMod.coe_int_isUnit_iff_isCoprime w a).1 (hw ▸ u.isUnit) |>.symm
  have hwb : ((w - b : ℤ) : ZMod (Int.gcd a d)) = 0 := by
    have h1 := congrArg Units.val hu
    rw [ZMod.unitsMap_def, Units.coe_map, ← hw, ZMod.coe_unitOfIsCoprime] at h1
    rw [Int.cast_sub, sub_eq_zero, ← h1, MonoidHom.coe_coe, map_intCast]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hwb
  rw [Int.gcd_eq_gcd_ab] at hk
  refine ⟨Int.gcdB a d * k, ?_⟩
  rw [show b + Int.gcdB a d * k * d = w + -(Int.gcdA a d * k) * a by linear_combination -hk]
  exact hwa.add_mul_right_left _

/-- Every matrix of `Tₙ` is `diag(a, d)` with `a ∣ d` up to multiplication by `Γ₀(N)` from both
sides. -/
theorem exists_eq_mul_diag_mul (hn : n ≠ 0) {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M ∈ heckeSet N n) :
    ∃ γ ∈ Gamma0 N, ∃ δ ∈ Gamma0 N, ∃ a d : ℕ, a * d = n ∧ a ∣ d ∧ a.Coprime N ∧
      M = γ * !![(a : ℤ), 0; 0, d] * δ := by
  obtain ⟨γ, hγ, ⟨⟨a, d⟩, b⟩, hx, rfl⟩ := exists_eq_mul_upper hn hM
  obtain ⟨⟨had, -⟩, haN, -⟩ := mem_heckeIndex.1 hx
  dsimp only at had haN
  have ha : a ≠ 0 := by rintro rfl; simp [eq_comm, hn] at had
  obtain ⟨c, hc⟩ : ∃ c, c = Nat.gcd (Nat.gcd a d) b := ⟨_, rfl⟩
  have hpos : 0 < c :=
    hc ▸ Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha))
  obtain ⟨a', rfl⟩ : c ∣ a := hc ▸ (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
  obtain ⟨d', rfl⟩ : c ∣ d := hc ▸ (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)
  obtain ⟨b', rfl⟩ : c ∣ b := hc ▸ Nat.gcd_dvd_right ..
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left] at hc
  have hcop : Nat.gcd (Nat.gcd a' d') b' = 1 := (Nat.mul_eq_left hpos.ne').1 hc.symm
  have ha' : a' ≠ 0 := (mul_ne_zero_iff.1 ha).2
  obtain ⟨t, ht⟩ := exists_isCoprime_add_mul ha' (b := b') (d := d')
    (Nat.isCoprime_iff_coprime.2 (Nat.coprime_comm.1 hcop))
  obtain ⟨x, y, hxy⟩ := (IsCoprime.mul_left ht
    (Nat.isCoprime_iff_coprime.2 (haN.coprime_mul_left).symm))
  obtain ⟨E, hE⟩ : ∃ E : SL(2, ℤ), (E : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1 - t * (d' * N * x), -t; d' * N * x, 1] :=
    ⟨⟨_, by rw [Matrix.det_fin_two_of]; ring⟩, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : SL(2, ℤ), (F : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(a' : ℤ), b' + t * d'; -(N * x), y] :=
    ⟨⟨_, by rw [Matrix.det_fin_two_of]; linear_combination hxy⟩, rfl⟩
  refine ⟨γ * E, mul_mem hγ (Gamma0_mem.2 (by simp [hE])), F, Gamma0_mem.2 (by simp [hF]),
    c, c * (a' * d'), by rw [← had]; ring, Nat.dvd_mul_right .., haN.coprime_mul_right, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, mul_assoc, mul_assoc, hE, hF, upper]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add, Nat.cast_mul]
  · ring
  · linear_combination t * c * d' * hxy
  · ring
  · linear_combination -c * d' * hxy

/-- The representatives `diag(a, d)`, `a ∣ d`, are inequivalent under multiplication from both
sides. -/
theorem diag_unique {γ δ : SL(2, ℤ)} {a d a' d' : ℕ} (had : a ∣ d) (had' : a' ∣ d')
    (h : (γ : Matrix (Fin 2) (Fin 2) ℤ) * !![(a : ℤ), 0; 0, d] * δ = !![(a' : ℤ), 0; 0, d']) :
    a = a' := by
  have key : ∀ {γ δ : SL(2, ℤ)} {a d a' d' : ℕ}, a ∣ d →
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * !![(a : ℤ), 0; 0, d] * δ = !![(a' : ℤ), 0; 0, d'] →
      a ∣ a' := by
    rintro γ δ a _ a' d' ⟨e, rfl⟩ h
    have h00 := congrFun (congrFun h 0) 0
    simp only [Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add, Nat.cast_mul] at h00
    exact Int.natCast_dvd_natCast.1 ⟨γ 0 0 * δ 0 0 + γ 0 1 * e * δ 1 0, by
      rw [← h00]; ring⟩
  refine Nat.dvd_antisymm (key had h) (key (γ := γ⁻¹) (δ := δ⁻¹) had' (d' := d) ?_)
  rw [← h, ← mul_assoc, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
  simp

end ComplementaryLemmas.HeckeMatrices
