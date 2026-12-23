/-
The singular vector of a highest weight vector.
-/
import Canon.Lemmas.ConformalBlock.Propagation.Loops

/-!
# The singular vector of a highest weight vector

In a module of level `ℓ` let `v₀` be killed by the loops of `E` without poles, where `E` satisfies
`[E, [E, x]] = -2 κ(E, x) E` as a root vector of the highest root does, and have weight `m` for
it: `[x, E]` acts on it by `-m κ(E, x)`.  A loop `r ⊗ x` with `r(0) = 0` killing `v₀` sends
`(E t⁻¹) ^ n v₀` to a multiple of `(E t⁻¹) ^ (n - 1) v₀` with coefficient
`n (ℓ - m + 1 - n) κ(E, x) r'(0)`; so at `n = ℓ - m + 1` the vector is singular.  The vacuum is
the case `m = 0`.
-/

noncomputable section

open scoped TensorProduct
open HahnSeries

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance] LieRing.ofAssociativeRing

namespace CFT.Propagation

open LieAlgebra

/-- The series vanishes below `m`. -/
def VanishesBelow (m : ℤ) (f : LaurentSeries ℂ) : Prop := ∀ n < m, f.coeff n = 0

namespace VanishesBelow

variable {a b : ℤ} {f h : LaurentSeries ℂ}

/-- Lowering the bound. -/
theorem mono (hf : VanishesBelow a f) (hab : b ≤ a) : VanishesBelow b f :=
  fun n hn => hf n (hn.trans_le hab)

/-- Zero vanishes everywhere. -/
theorem zero (a : ℤ) : VanishesBelow a 0 := fun _ _ => rfl

/-- A monomial vanishes below its degree. -/
theorem single (a : ℤ) (r : ℂ) : VanishesBelow a (HahnSeries.single a r) :=
  fun _ hn => HahnSeries.coeff_single_of_ne hn.ne

/-- Differences of series vanishing below a bound. -/
theorem sub (hf : VanishesBelow a f) (hh : VanishesBelow a h) : VanishesBelow a (f - h) :=
  fun n hn => by rw [HahnSeries.coeff_sub, hf n hn, hh n hn, sub_zero]

/-- Bounds add under multiplication. -/
theorem mul (hf : VanishesBelow a f) (hh : VanishesBelow b h) :
    VanishesBelow (a + b) (f * h) := fun n hn => by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have hsum := (Finset.mem_antidiagonal.mp hij).2.2
  rcases lt_or_ge ij.1 a with h1 | h1
  · rw [hf _ h1, zero_mul]
  · rw [hh _ (by omega), mul_zero]

/-- The lowest coefficient of a product. -/
theorem coeff_mul (hf : VanishesBelow a f) (hh : VanishesBelow b h) :
    (f * h).coeff (a + b) = f.coeff a * h.coeff b := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (a, b) (fun ij hij hne => ?_) fun hnot => ?_
  · have hsum := (Finset.mem_antidiagonal.mp hij).2.2
    rcases lt_or_ge ij.1 a with h1 | h1
    · rw [hf _ h1, zero_mul]
    · rcases lt_or_ge ij.2 b with h2 | h2
      · rw [hh _ h2, mul_zero]
      · exact absurd (Prod.ext (by simp only; omega) (by simp only; omega)) hne
  · by_contra hne
    exact hnot (Finset.mem_antidiagonal.mpr ⟨HahnSeries.mem_support _ _ |>.2 (left_ne_zero_of_mul hne),
      HahnSeries.mem_support _ _ |>.2 (right_ne_zero_of_mul hne), rfl⟩)

/-- The Euler derivative keeps the bound. -/
theorem euler (hf : VanishesBelow a f) :
    VanishesBelow a (LaurentSeries.eulerDerivation ℂ f) := fun n hn => by
  show (n : ℂ) * f.coeff n = 0
  rw [hf n hn, mul_zero]

/-- The residue pairing in terms of the product with the Euler derivative. -/
theorem residuePairing_apply (f h : LaurentSeries ℂ) :
    LaurentSeries.residuePairing ℂ f h = (LaurentSeries.eulerDerivation ℂ f * h).coeff 0 :=
  rfl

/-- The pairing of series whose bounds have positive sum. -/
theorem residue_eq_zero (hf : VanishesBelow a f) (hh : VanishesBelow b h) (hab : 0 < a + b) :
    LaurentSeries.residuePairing ℂ f h = 0 := by
  rw [residuePairing_apply]
  exact hf.euler.mul hh 0 hab

/-- The pairing of series whose bounds have sum zero. -/
theorem residue_eq (hf : VanishesBelow a f) (hh : VanishesBelow b h) (hab : a + b = 0) :
    LaurentSeries.residuePairing ℂ f h = a * f.coeff a * h.coeff b := by
  rw [residuePairing_apply, ← hab, hf.euler.coeff_mul hh]
  rfl

/-- Two series without poles pair to zero. -/
theorem residue_nonneg (hf : VanishesBelow 0 f) (hh : VanishesBelow 0 h) :
    LaurentSeries.residuePairing ℂ f h = 0 := by
  rw [hf.residue_eq hh (add_zero 0), Int.cast_zero, zero_mul, zero_mul]

/-- A series without poles is its value plus a series vanishing at zero. -/
theorem sub_const (hf : VanishesBelow 0 f) :
    VanishesBelow 1 (f - HahnSeries.single 0 (f.coeff 0)) := fun n hn => by
  rw [HahnSeries.coeff_sub]
  rcases (show n < 0 ∨ n = 0 by omega) with hn | rfl
  · rw [hf n hn, HahnSeries.coeff_single_of_ne hn.ne, sub_zero]
  · rw [HahnSeries.coeff_single_same, sub_self]

end VanishesBelow

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : AffineLaurent.LevelModule hκ hκs ℓ M)

/-- The action of a loop. -/
abbrev op (f : LaurentSeries ℂ) (x : g) : Module.End ℂ M :=
  ρ.toLieHom (AffineLaurent.loop hκ hκs (f ⊗ₜ x))

/-- The action of the mode `E t⁻¹`. -/
abbrev lowering (E : g) : Module.End ℂ M := op ρ (HahnSeries.single (-1 : ℤ) (1 : ℂ)) E

variable {ρ} {E : g} {v₀ : M}

/-- The loops of `E` without poles kill the powers of `E t⁻¹` applied to a vector which they
kill. -/
theorem op_self_pow (hEE : κ E E = 0)
    (hv : ∀ f, VanishesBelow 0 f → op ρ f E v₀ = 0) {f : LaurentSeries ℂ}
    (hf : VanishesBelow 0 f) (n : ℕ) : op ρ f E ((lowering ρ E ^ n) v₀) = 0 := by
  induction n with
  | zero => rw [pow_zero, Module.End.one_apply, hv f hf]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, loop_loop_apply, ih, map_zero, zero_add, lie_self,
      TensorProduct.tmul_zero, map_zero, map_zero, LinearMap.zero_apply, hEE, zero_mul, zero_mul,
      zero_smul, add_zero]

/-- A loop without poles of an element `y` of which `E` is an eigenvector, on the powers of `E t⁻¹`
applied to an eigenvector of the loops of `y` without poles. -/
theorem op_eigen_pow (hEE : κ E E = 0)
    (hv : ∀ f, VanishesBelow 0 f → op ρ f E v₀ = 0) {y : g} {μ ν : ℂ}
    (hy : ⁅y, E⁆ = μ • E) (hκy : κ y E = 0)
    (hνy : ∀ f, VanishesBelow 0 f → op ρ f y v₀ = (f.coeff 0 * ν) • v₀)
    {f : LaurentSeries ℂ} (hf : VanishesBelow 0 f) (n : ℕ) :
    op ρ f y ((lowering ρ E ^ n) v₀) =
      (f.coeff 0 * (ν + (n : ℂ) * μ)) • (lowering ρ E ^ n) v₀ := by
  have hrest : VanishesBelow 0
      (f * HahnSeries.single (-1 : ℤ) 1 - f.coeff 0 • HahnSeries.single (-1 : ℤ) (1 : ℂ)) := by
    intro k hk
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
    rcases (show k < -1 ∨ k = -1 by omega) with hk | rfl
    · rw [HahnSeries.coeff_single_of_ne hk.ne, mul_zero, sub_zero,
        (hf.mul (VanishesBelow.single (-1) 1)) k (by omega)]
    · have hc := hf.coeff_mul (VanishesBelow.single (-1) 1)
      rw [zero_add, HahnSeries.coeff_single_same, mul_one] at hc
      rw [HahnSeries.coeff_single_same, mul_one, hc, sub_self]
  induction n with
  | zero => rw [pow_zero, Module.End.one_apply, hνy f hf, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    have h2 : op ρ (f * HahnSeries.single (-1 : ℤ) 1) ⁅y, E⁆ ((lowering ρ E ^ n) v₀) =
        (μ * f.coeff 0) • (lowering ρ E ^ (n + 1)) v₀ := by
      rw [hy, show f * HahnSeries.single (-1 : ℤ) 1 =
          (f * HahnSeries.single (-1 : ℤ) 1 - f.coeff 0 • HahnSeries.single (-1 : ℤ) (1 : ℂ)) +
            f.coeff 0 • HahnSeries.single (-1 : ℤ) (1 : ℂ) from (sub_add_cancel _ _).symm,
        op, TensorProduct.tmul_smul, map_smul, map_smul, TensorProduct.add_tmul,
        ← TensorProduct.smul_tmul', map_add, map_smul, map_add, map_smul, LinearMap.smul_apply,
        LinearMap.add_apply, LinearMap.smul_apply]
      rw [show ρ.toLieHom (AffineLaurent.loop hκ hκs
          ((f * HahnSeries.single (-1 : ℤ) 1 - f.coeff 0 • HahnSeries.single (-1 : ℤ) (1 : ℂ))
            ⊗ₜ E)) ((lowering ρ E ^ n) v₀) = 0 from op_self_pow hEE hv hrest n,
        zero_add, smul_smul, pow_succ', Module.End.mul_apply]
    rw [pow_succ', Module.End.mul_apply, loop_loop_apply, hκy, zero_mul, zero_mul, zero_smul,
      add_zero, h2, ih, map_smul, ← Module.End.mul_apply, ← pow_succ', ← add_smul]
    congr 1
    push_cast
    ring

/-- A loop vanishing at zero lowers the power of `E t⁻¹` applied to a vector of weight `m`. -/
theorem op_pow_succ (hE : ∀ x, ⁅E, ⁅E, x⁆⁆ = (-2 * κ E x) • E) (hEE : κ E E = 0)
    (hv : ∀ f, VanishesBelow 0 f → op ρ f E v₀ = 0) {m : ℂ} (x : g)
    (hx : ∀ f, VanishesBelow 0 f → op ρ f ⁅x, E⁆ v₀ = (f.coeff 0 * (-m * κ E x)) • v₀)
    {r : LaurentSeries ℂ} (hr : VanishesBelow 1 r) (hrx : op ρ r x v₀ = 0) (n : ℕ) :
    op ρ r x ((lowering ρ E ^ (n + 1)) v₀) =
      (((n : ℂ) + 1) * (ℓ - m - n) * (κ E x * r.coeff 1)) • (lowering ρ E ^ n) v₀ := by
  have hy : ⁅⁅x, E⁆, E⁆ = (-2 * κ E x) • E := by
    rw [← hE x, ← lie_skew ⁅x, E⁆ E, ← lie_skew x E, lie_neg, neg_neg]
  have hκy : κ ⁅x, E⁆ E = 0 := by
    have h := hκ x E E
    rw [hκs.eq E ⁅x, E⁆] at h
    linear_combination h / 2
  have hres : LaurentSeries.residuePairing ℂ r (HahnSeries.single (-1 : ℤ) 1) = r.coeff 1 := by
    rw [hr.residue_eq (VanishesBelow.single (-1) 1) (by omega), HahnSeries.coeff_single_same]
    simp
  have hq : VanishesBelow 0 (r * HahnSeries.single (-1 : ℤ) 1) :=
    (hr.mul (VanishesBelow.single (-1) 1)).mono (by omega)
  have hq0 : (r * HahnSeries.single (-1 : ℤ) 1).coeff 0 = r.coeff 1 := by
    rw [show (0 : ℤ) = 1 + -1 by omega, hr.coeff_mul (VanishesBelow.single (-1) 1),
      HahnSeries.coeff_single_same, mul_one]
  induction n with
  | zero =>
    rw [pow_succ', Module.End.mul_apply, loop_loop_apply, pow_zero, Module.End.one_apply,
      hrx, map_zero, zero_add, hx _ hq, hq0, hres, hκs.eq x E, ← add_smul]
    congr 1
    push_cast
    ring
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, loop_loop_apply, ih, map_smul,
      ← Module.End.mul_apply, ← pow_succ']
    rw [show ρ.toLieHom (AffineLaurent.loop hκ hκs
          ((r * HahnSeries.single (-1 : ℤ) 1) ⊗ₜ ⁅x, E⁆)) ((lowering ρ E ^ (n + 1)) v₀) = _ from
        op_eigen_pow hEE hv hy hκy hx hq (n + 1), hq0, hres, hκs.eq x E, ← add_smul, ← add_smul]
    congr 1
    push_cast
    ring

end CFT.Propagation
