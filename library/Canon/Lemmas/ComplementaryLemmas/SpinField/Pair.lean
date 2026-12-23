import Canon.Lemmas.ComplementaryLemmas.SpinField.Inner

/-!
# The modes of a fermion without a branch cut at the origin

A pair `(x, y)` of Laurent series in `z` stands for `x + (-z) ^ (1 / 2) y`. On such pairs the inner
modes, multiplied by the half-integral powers of `-z` that belong to them, satisfy the relations of
the Neveu-Schwarz modes of a free fermion, and their commutators with the Virasoro modes are those
of the modes of a field of weight `1 / 2`.
-/

noncomputable section

namespace ComplementaryLemmas.SpinField

open HahnSeries

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable (F V) in
/-- Multiplication by `z ^ p`. -/
def shift (p : ℤ) : Module.End F (HahnSeries ℤ V) := act (single p 1)

@[simp] theorem coeff_shift (p : ℤ) (u : HahnSeries ℤ V) (k : ℤ) :
    (shift F V p u).coeff k = u.coeff (k - p) := by
  rw [shift, coeff_act_single, Module.End.one_apply]

/-- Exponents add up. -/
theorem shift_shift (p q : ℤ) (u : HahnSeries ℤ V) :
    shift F V p (shift F V q u) = shift F V (p + q) u := by
  ext k
  rw [coeff_shift, coeff_shift, coeff_shift, sub_sub]

/-- Powers of `z` commute with series of operators. -/
theorem act_shift (r : HahnSeries ℤ (Module.End F V)) (p : ℤ) (u : HahnSeries ℤ V) :
    act r (shift F V p u) = shift F V p (act r u) := by
  rw [shift, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul act, ← map_mul act]
  congr 2
  ext1; funext k
  rw [coeff_single_mul, coeff_mul_single, mul_one, one_mul]

/-- The commutator of `vir` with the powers of `z`. -/
theorem vir_shift (L : ℤ → Module.End F V) (h : F) (m p : ℤ) (u : HahnSeries ℤ V) :
    vir L h m (shift F V p u) = shift F V p (vir L h m u) - (p : F) • shift F V p u := by
  ext k
  rw [coeff_vir, coeff_sub, coeff_smul]
  simp only [coeff_shift]
  rw [coeff_vir, show k + m - p = k - p + m by ring]
  push_cast
  module

variable [CharZero F] {ψ : ℤ → Module.End F V}

/-- Multiplication by a power of `z` preserves the smooth part. -/
theorem shift_mem_inner (p : ℤ) {u : HahnSeries ℤ V} (hu : u ∈ Inner ψ) :
    shift F V p u ∈ Inner ψ := by
  obtain ⟨N, hN⟩ := hu
  exact ⟨N, fun j hj => by rw [twisted, act_shift, ← twisted, hN j hj, map_zero]⟩

variable (ψ) in
/-- Multiplication by `z ^ p` on the smooth part. -/
def innerShift (p : ℤ) : Inner ψ →ₗ[F] Inner ψ :=
  (shift F V p).restrict fun _ hu => shift_mem_inner p hu

@[simp] theorem coe_innerShift (p : ℤ) (u : Inner ψ) :
    (innerShift ψ p u : HahnSeries ℤ V) = shift F V p u := rfl

/-- Exponents add up. -/
theorem innerShift_innerShift (p q : ℤ) (u : Inner ψ) :
    innerShift ψ p (innerShift ψ q u) = innerShift ψ (p + q) u :=
  Subtype.ext (shift_shift p q (u : HahnSeries ℤ V))

/-- `z ^ 0 = 1` -/
theorem innerShift_zero (u : Inner ψ) : innerShift ψ 0 u = u := by
  refine Subtype.ext ?_
  ext k
  simp

variable (hψ : ∀ j k, ψ j * ψ k + ψ k * ψ j = if j + k = 0 then 1 else 0)

/-- The inner modes commute with the powers of `z`. -/
theorem inner_innerShift (k p : ℤ) (u : Inner ψ) :
    inner hψ k (innerShift ψ p u) = innerShift ψ p (inner hψ k u) := by
  refine Subtype.ext ?_
  rw [coe_inner, coe_innerShift, coe_inner, map_comb, comb_apply]
  exact finsum_congr fun j => by rw [coe_innerShift, twisted, act_shift]

/-- The mode `ψ_{n + 1/2}` of a fermion without branch cut at the origin, on the pairs `(x, y)` that
stand for `x + (-z) ^ (1 / 2) y`. -/
def pairMode (n : ℤ) : Module.End F (Inner ψ × Inner ψ) :=
  LinearMap.prod (innerShift ψ (n + 1) ∘ₗ inner hψ (n + 1) ∘ₗ LinearMap.snd F _ _)
    (-(innerShift ψ n ∘ₗ inner hψ (n + 1) ∘ₗ LinearMap.fst F _ _))

/-- The components of `pairMode`. -/
theorem pairMode_apply (n : ℤ) (u : Inner ψ × Inner ψ) :
    pairMode hψ n u = (innerShift ψ (n + 1) (inner hψ (n + 1) u.2),
      -innerShift ψ n (inner hψ (n + 1) u.1)) := rfl

/-- The anticommutators of a fermion without branch cut. -/
theorem pairMode_mul_add_swap (m n : ℤ) :
    pairMode hψ m * pairMode hψ n + pairMode hψ n * pairMode hψ m =
      if m + n + 1 = 0 then 1 else 0 := by
  refine LinearMap.ext fun u => ?_
  have h1 := inner_inner_add hψ (m + 1) (n + 1) u.1
  have h2 := inner_inner_add hψ (m + 1) (n + 1) u.2
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, pairMode_apply,
    pairMode_apply, pairMode_apply, pairMode_apply]
  simp only [map_neg, inner_innerShift, innerShift_innerShift]
  rw [show n + 1 + m = m + 1 + n by ring, show m + (n + 1) = m + 1 + n by ring,
    show n + (m + 1) = m + 1 + n by ring]
  have h3 : ∀ v : Inner ψ, -(if m + 1 + (n + 1) = 1 then -v else 0) =
      if m + n + 1 = 0 then v else 0 := fun v => by
    split_ifs <;> first | (exfalso; omega) | simp
  refine Prod.ext ?_ ?_
  · change -_ + -_ = _
    rw [← neg_add, ← map_add, h1, ← map_neg, h3]
    split_ifs with h
    · rw [show m + 1 + n = 0 by omega, innerShift_zero]; rfl
    · exact map_zero _
  · change -_ + -_ = _
    rw [← neg_add, ← map_add, h2, ← map_neg, h3]
    split_ifs with h
    · rw [show m + 1 + n = 0 by omega, innerShift_zero]; rfl
    · exact map_zero _

/-- The Virasoro mode `L_m` minus `z ^ (m + 1) ∂/∂z + h (m + 1) z ^ m`, on pairs of series. -/
def pairVir (L : ℤ → Module.End F V) (h : F) (m : ℤ) :
    Module.End F (HahnSeries ℤ V × HahnSeries ℤ V) :=
  LinearMap.prodMap (shift F V m ∘ₗ vir L h m)
    (shift F V m ∘ₗ (vir L h m - (1 / 2 : F) • LinearMap.id))

/-- The pair of series that underlies a pair of smooth series. -/
def pairCoe : Inner ψ × Inner ψ →ₗ[F] HahnSeries ℤ V × HahnSeries ℤ V :=
  LinearMap.prodMap (Inner ψ).subtype (Inner ψ).subtype

variable {L : ℤ → Module.End F V} {h : F}
  (hL : ∀ m k, L m * ψ k - ψ k * L m = -((m : F) / 2 + k) • ψ (m + k))

include hL in
/-- The modes `pairMode` are those of a field of weight `1 / 2`. -/
theorem pairVir_pairMode {m : ℤ} (hm : m = -1 ∨ m = 2 ∨ m = -2) (n : ℤ) (u v : Inner ψ × Inner ψ)
    (huv : pairVir L h m (pairCoe u) = pairCoe v) :
    pairVir L h m (pairCoe (pairMode hψ n u)) =
      pairCoe (pairMode hψ n v - ((m : F) / 2 + n + 1 / 2) • pairMode hψ (m + n) u) := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  have h1 : shift F V m (vir L h m x) = x' := congrArg Prod.fst huv
  have h2 : shift F V m (vir L h m y - (1 / 2 : F) • (y : HahnSeries ℤ V)) = y' :=
    congrArg Prod.snd huv
  have h3 : vir L h m x = innerShift ψ (-m) x' := by
    rw [coe_innerShift, ← h1, shift_shift]
    ext k; simp
  have h4 : vir L h m y = (innerShift ψ (-m) y' + (1 / 2 : F) • y : Inner ψ) := by
    rw [Submodule.coe_add, coe_innerShift, ← h2, shift_shift]
    ext k; simp
  refine Prod.ext ?_ ?_
  · change shift F V m (vir L h m (shift F V (n + 1) (inner hψ (n + 1) y))) =
      shift F V (n + 1) (inner hψ (n + 1) y') -
        ((m : F) / 2 + n + 1 / 2) • shift F V (m + n + 1) (inner hψ (m + n + 1) y)
    rw [vir_shift, vir_inner hψ hL hm _ _ _ h4, map_add, map_smul, inner_innerShift]
    simp only [Submodule.coe_add, Submodule.coe_smul, coe_innerShift, map_add, map_sub, map_smul,
      shift_shift]
    rw [show m + (n + 1 + -m) = n + 1 by ring, show m + (n + 1) = m + n + 1 by ring,
      show n + 1 + m = m + n + 1 by ring]
    push_cast
    module
  · change shift F V m (vir L h m (-shift F V n (inner hψ (n + 1) x)) -
        (1 / 2 : F) • -shift F V n (inner hψ (n + 1) x)) =
      -shift F V n (inner hψ (n + 1) x') -
        ((m : F) / 2 + n + 1 / 2) • -shift F V (m + n) (inner hψ (m + n + 1) x)
    rw [map_neg, vir_shift, vir_inner hψ hL hm _ _ _ h3, inner_innerShift]
    simp only [coe_innerShift, map_add, map_sub, map_smul, map_neg, shift_shift]
    rw [show m + (n + -m) = n by ring, show n + 1 + m = m + n + 1 by ring]
    push_cast
    module

end ComplementaryLemmas.SpinField
