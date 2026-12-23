/-
Quadratic Gauss sums of symmetric integer matrices over `ZMod N`.
-/
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Gauss sums of symmetric integer matrices

For a root of unity `ζ` with `ζ ^ (2 N) = 1` and `ζ ^ (N N) = 1` and a symmetric integer matrix
`A`, the number `ζ ^ (vᵀ A v)` depends only on the vector `v` modulo `N`, so the Gauss sum
`∑ x, ζ ^ (xᵀ A x)` over `x : ι → ZMod N` is defined.  It is unchanged by a congruence with an
integer matrix of determinant `±1` and by relabelling, and it is multiplicative on block diagonal
matrices.

## Main results

* `Matrix.zpow_dotProduct_mulVec_eq_of_intCast_eq`: the summand is periodic modulo `N`.
* `Matrix.sum_zpow_dotProduct_mul_mul_transpose`: invariance under unimodular congruence.
* `Matrix.sum_zpow_dotProduct_submatrix`, `Matrix.sum_zpow_dotProduct_fromBlocks`: relabelling and
  block diagonal matrices.
* `ZMod.sum_zpow_sq_mul_sum_zpow_neg_sq`: the product of the Gauss sums of `(1)` and `(-1)`; it is
  `N`, or `2 N`, for the roots of unity of the abelian invariants of 3-manifolds.
-/

open scoped Matrix

namespace Matrix

variable {R : Type*} [Field R] {ι κ : Type*} [Fintype ι] [Fintype κ] {ζ : R} {N : ℕ}

/-- For a symmetric integer matrix `A`, if `ζ ^ (2 N) = 1` and `ζ ^ (N N) = 1` then
`ζ ^ (vᵀ A v)` depends only on `v` modulo `N`. -/
theorem zpow_dotProduct_mulVec_eq_of_intCast_eq [NeZero N] (h₂ : ζ ^ (2 * N) = 1)
    (hN : ζ ^ (N * N) = 1) {A : Matrix ι ι ℤ} (hA : A.IsSymm) {u v : ι → ℤ}
    (h : ∀ i, (u i : ZMod N) = v i) : ζ ^ (u ⬝ᵥ A *ᵥ u) = ζ ^ (v ⬝ᵥ A *ᵥ v) := by
  have hζ : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (mul_ne_zero (NeZero.ne N) (NeZero.ne N))] at hN
    exact zero_ne_one hN
  have hd : ∀ i, ∃ k, u i = v i + N * k := fun i => by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h i).symm
    exact ⟨k, by omega⟩
  choose w hw using hd
  have hu : u = v + (N : ℤ) • w := funext fun i => by simp [hw i]
  have hs : w ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
  have he : u ⬝ᵥ A *ᵥ u = v ⬝ᵥ A *ᵥ v + ((2 * N : ℕ) : ℤ) * (v ⬝ᵥ A *ᵥ w) +
      ((N * N : ℕ) : ℤ) * (w ⬝ᵥ A *ᵥ w) := by
    rw [hu]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hs, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [he, zpow_add₀ hζ, zpow_add₀ hζ, _root_.zpow_mul ζ ((2 * N : ℕ) : ℤ),
    _root_.zpow_mul ζ ((N * N : ℕ) : ℤ),
    zpow_natCast, zpow_natCast, h₂, hN, _root_.one_zpow, _root_.one_zpow, mul_one, mul_one]

/-- **The Gauss sum is invariant under unimodular congruence.** -/
theorem sum_zpow_dotProduct_mul_mul_transpose [DecidableEq ι] [NeZero N] (h₂ : ζ ^ (2 * N) = 1)
    (hN : ζ ^ (N * N) = 1) {A : Matrix ι ι ℤ} (hA : A.IsSymm) {M : Matrix ι ι ℤ}
    (hM : IsUnit M.det) :
    ∑ x : ι → ZMod N,
        ζ ^ ((fun i => ((x i).val : ℤ)) ⬝ᵥ (M * A * Mᵀ) *ᵥ fun i => ((x i).val : ℤ)) =
      ∑ x : ι → ZMod N, ζ ^ ((fun i => ((x i).val : ℤ)) ⬝ᵥ A *ᵥ fun i => ((x i).val : ℤ)) := by
  have hu : IsUnit (Mᵀ.map (Int.castRingHom (ZMod N))) := by
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_transpose]
    exact hM.map _
  have hbij : Function.Bijective (Mᵀ.map (Int.castRingHom (ZMod N))).mulVec :=
    Finite.injective_iff_bijective.1 (mulVec_injective_of_isUnit hu)
  refine Fintype.sum_bijective _ hbij _ _ fun x => ?_
  set v : ι → ℤ := fun i => ((x i).val : ℤ)
  have hv : v ⬝ᵥ (M * A * Mᵀ) *ᵥ v = (Mᵀ *ᵥ v) ⬝ᵥ A *ᵥ (Mᵀ *ᵥ v) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  rw [hv]
  refine zpow_dotProduct_mulVec_eq_of_intCast_eq h₂ hN hA fun i => ?_
  rw [Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]
  simp [mulVec, dotProduct, v]

/-- The Gauss sum is invariant under relabelling. -/
theorem sum_zpow_dotProduct_submatrix [NeZero N] [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι)
    (A : Matrix ι ι ℤ) :
    ∑ x : κ → ZMod N,
        ζ ^ ((fun i => ((x i).val : ℤ)) ⬝ᵥ A.submatrix e e *ᵥ fun i => ((x i).val : ℤ)) =
      ∑ x : ι → ZMod N, ζ ^ ((fun i => ((x i).val : ℤ)) ⬝ᵥ A *ᵥ fun i => ((x i).val : ℤ)) := by
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun x => ?_
  congr 1
  simp only [dotProduct, mulVec, submatrix_apply, Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.refl_apply]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [e.symm_apply_apply]
  congr 1
  exact Fintype.sum_equiv e _ _ fun j => by rw [e.symm_apply_apply]

/-- The Gauss sum is multiplicative on block diagonal matrices. -/
theorem sum_zpow_dotProduct_fromBlocks [NeZero N] [DecidableEq ι] [DecidableEq κ] (hζ : ζ ≠ 0)
    (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    ∑ x : ι ⊕ κ → ZMod N,
        ζ ^ ((fun i => ((x i).val : ℤ)) ⬝ᵥ fromBlocks A 0 0 B *ᵥ fun i => ((x i).val : ℤ)) =
      (∑ x : ι → ZMod N, ζ ^ ((fun i => ((x i).val : ℤ)) ⬝ᵥ A *ᵥ fun i => ((x i).val : ℤ))) *
        ∑ x : κ → ZMod N, ζ ^ ((fun i => ((x i).val : ℤ)) ⬝ᵥ B *ᵥ fun i => ((x i).val : ℤ)) := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ (ZMod N)) _ _ fun x => ?_
  rw [← zpow_add₀ hζ]
  congr 1
  simp [dotProduct, mulVec, Fintype.sum_sum_type]

end Matrix

namespace ZMod

variable {R : Type*} [Field R] {ζ : R} {N : ℕ}

/-- The Gauss sum of a one by one matrix is a sum over `ZMod N`. -/
theorem sum_zpow_dotProduct_unique [NeZero N] {κ : Type*} [Fintype κ] [Unique κ] [DecidableEq κ]
    (a : ℤ) :
    ∑ x : κ → ZMod N, ζ ^ ((fun i => ((x i).val : ℤ)) ⬝ᵥ (Matrix.of fun _ _ => a) *ᵥ
        fun i => ((x i).val : ℤ)) = ∑ y : ZMod N, ζ ^ (a * (y.val : ℤ) ^ 2) := by
  refine Fintype.sum_equiv (Equiv.funUnique κ (ZMod N)) _ _ fun x => ?_
  congr 1
  simp [dotProduct, Matrix.mulVec]
  ring

/-- **The product of the Gauss sums of `(1)` and `(-1)`**: it is `N` times the sum of `ζ ^ (d d)`
over the residues `d` with `ζ ^ (2 d) = 1`. -/
theorem sum_zpow_sq_mul_sum_zpow_neg_sq [NeZero N] [DecidableEq R] (h₂ : ζ ^ (2 * N) = 1)
    (hN : ζ ^ (N * N) = 1) :
    (∑ y : ZMod N, ζ ^ (1 * (y.val : ℤ) ^ 2)) * ∑ y : ZMod N, ζ ^ (-1 * (y.val : ℤ) ^ 2) =
      N * ∑ d : ZMod N, if ζ ^ (2 * d.val) = 1 then ζ ^ (d.val ^ 2) else 0 := by
  have hζ : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (mul_ne_zero (NeZero.ne N) (NeZero.ne N))] at hN
    exact zero_ne_one hN
  have hper : ∀ u v : ℤ, (u : ZMod N) = v → ζ ^ u ^ 2 = ζ ^ v ^ 2 := fun u v h => by
    have key := Matrix.zpow_dotProduct_mulVec_eq_of_intCast_eq h₂ hN
      (A := (1 : Matrix Unit Unit ℤ)) Matrix.isSymm_one (u := fun _ => u) (v := fun _ => v)
      fun _ => h
    simpa [dotProduct, sq] using key
  rw [Finset.mul_sum, Finset.mul_sum]
  have step : ∀ y : ZMod N,
      (∑ x : ZMod N, ζ ^ (1 * (x.val : ℤ) ^ 2)) * ζ ^ (-1 * (y.val : ℤ) ^ 2) =
        ∑ d : ZMod N, ζ ^ (d.val ^ 2) * (ζ ^ (2 * d.val)) ^ y.val := fun y => by
    rw [Finset.sum_mul]
    refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun d => ?_).symm
    rw [Equiv.coe_addLeft, ← pow_mul, ← pow_add, ← zpow_natCast, one_mul,
      hper ((y + d).val : ℤ) ((y.val : ℤ) + d.val) (by simp), ← zpow_add₀ hζ]
    congr 1
    push_cast
    ring
  rw [Fintype.sum_congr _ _ step, Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun d => ?_
  rw [← Finset.mul_sum]
  have hgeom : ∑ y : ZMod N, (ζ ^ (2 * d.val)) ^ y.val =
      ∑ i ∈ Finset.range N, (ζ ^ (2 * d.val)) ^ i :=
    Finset.sum_bij' (fun y _ => y.val) (fun i _ => (i : ZMod N))
      (fun y _ => Finset.mem_range.2 (val_lt y)) (fun i _ => Finset.mem_univ _)
      (fun y _ => natCast_zmod_val y) (fun i hi => val_cast_of_lt (Finset.mem_range.1 hi))
      fun _ _ => rfl
  rw [hgeom]
  split_ifs with hd
  · simp [hd, mul_comm]
  · rw [geom_sum_eq hd, ← pow_mul, show 2 * d.val * N = 2 * N * d.val by ring, pow_mul ζ (2 * N),
      h₂, one_pow, sub_self, zero_div, mul_zero, mul_zero]

/-- If `ζ ^ (2 d) ≠ 1` for `0 < d < N`, the Gauss sums of `(1)` and of `(-1)` multiply to `N`. -/
theorem sum_zpow_sq_mul_sum_zpow_neg_sq_eq [NeZero N] (h₂ : ζ ^ (2 * N) = 1)
    (hN : ζ ^ (N * N) = 1) (hd : ∀ d, 0 < d → d < N → ζ ^ (2 * d) ≠ 1) :
    (∑ y : ZMod N, ζ ^ (1 * (y.val : ℤ) ^ 2)) * ∑ y : ZMod N, ζ ^ (-1 * (y.val : ℤ) ^ 2) = N := by
  classical
  rw [sum_zpow_sq_mul_sum_zpow_neg_sq h₂ hN, Fintype.sum_eq_single (0 : ZMod N)]
  · simp
  · intro d h0
    exact if_neg (hd _ (Nat.pos_of_ne_zero fun h => h0 ((val_eq_zero d).1 h)) (val_lt d))

/-- For a primitive root of unity of odd order `N`, the Gauss sums of `(1)` and of `(-1)` multiply
to `N`. -/
theorem sum_zpow_sq_mul_sum_zpow_neg_sq_of_odd [NeZero N] (hζ : IsPrimitiveRoot ζ N) (h : Odd N) :
    (∑ y : ZMod N, ζ ^ (1 * (y.val : ℤ) ^ 2)) * ∑ y : ZMod N, ζ ^ (-1 * (y.val : ℤ) ^ 2) = N := by
  refine sum_zpow_sq_mul_sum_zpow_neg_sq_eq ((hζ.pow_eq_one_iff_dvd _).2 (dvd_mul_left N 2))
    ((hζ.pow_eq_one_iff_dvd _).2 (dvd_mul_left N N)) fun d h0 hdN h2 => ?_
  have hdvd := (Nat.coprime_two_right.2 h).dvd_of_dvd_mul_left ((hζ.pow_eq_one_iff_dvd _).1 h2)
  exact absurd (Nat.le_of_dvd h0 hdvd) (by omega)

/-- For a primitive root of unity of order `2 N`, `N` even, the Gauss sums of `(1)` and of `(-1)`
multiply to `N`. -/
theorem sum_zpow_sq_mul_sum_zpow_neg_sq_of_even [NeZero N] (hζ : IsPrimitiveRoot ζ (2 * N))
    (h : Even N) :
    (∑ y : ZMod N, ζ ^ (1 * (y.val : ℤ) ^ 2)) * ∑ y : ZMod N, ζ ^ (-1 * (y.val : ℤ) ^ 2) = N := by
  refine sum_zpow_sq_mul_sum_zpow_neg_sq_eq hζ.pow_eq_one ((hζ.pow_eq_one_iff_dvd _).2
    (mul_dvd_mul_right h.two_dvd N)) fun d h0 hdN h2 => ?_
  have := Nat.le_of_dvd (by omega) ((hζ.pow_eq_one_iff_dvd _).1 h2)
  omega

/-- For a primitive root of unity of order `N`, a multiple of `4`, the Gauss sums of `(1)` and of
`(-1)` multiply to `2 N`. -/
theorem sum_zpow_sq_mul_sum_zpow_neg_sq_of_four_dvd [NeZero N] (hζ : IsPrimitiveRoot ζ N)
    (h : 4 ∣ N) :
    (∑ y : ZMod N, ζ ^ (1 * (y.val : ℤ) ^ 2)) * ∑ y : ZMod N, ζ ^ (-1 * (y.val : ℤ) ^ 2) =
      2 * N := by
  classical
  rw [sum_zpow_sq_mul_sum_zpow_neg_sq ((hζ.pow_eq_one_iff_dvd _).2 (dvd_mul_left N 2))
    ((hζ.pow_eq_one_iff_dvd _).2 (dvd_mul_left N N))]
  have hpos := Nat.pos_of_neZero N
  obtain ⟨k, hk⟩ := h
  have hhalf : ((2 * k : ℕ) : ZMod N).val = 2 * k := val_cast_of_lt (by omega)
  have hne : (0 : ZMod N) ≠ ((2 * k : ℕ) : ZMod N) := by
    intro h
    rw [← h, val_zero] at hhalf
    omega
  rw [Fintype.sum_eq_add (0 : ZMod N) ((2 * k : ℕ) : ZMod N) hne]
  · rw [val_zero, hhalf, if_pos (by simp), if_pos ((hζ.pow_eq_one_iff_dvd _).2 ⟨1, by omega⟩),
      (hζ.pow_eq_one_iff_dvd _).2 (show N ∣ (2 * k) ^ 2 from ⟨k, by rw [hk]; ring⟩)]
    simp
    ring
  · rintro d ⟨hd0, hd1⟩
    refine if_neg fun hd => ?_
    obtain ⟨c, hc⟩ := (hζ.pow_eq_one_iff_dvd _).1 hd
    have hlt := val_lt d
    have hv : d.val ≠ 0 := fun hz => hd0 ((val_eq_zero d).1 hz)
    rcases c with _ | _ | c
    · omega
    · exact hd1 (by rw [← natCast_zmod_val d, show d.val = 2 * k by omega])
    · nlinarith

end ZMod
