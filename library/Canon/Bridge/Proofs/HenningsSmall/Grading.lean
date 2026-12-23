/-
The grading of the truncated quantum group by the degree in `E` minus that in `F`.
-/
import Canon.Bridge.Proofs.HenningsSmall.Truncated
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The grading of `U_q(sl₂) / (E^ℓ, F^ℓ)`

The algebra `U'` is graded by the integers, with `E` in degree `1`, `F` in degree `-1` and `K` in
degree `0`.  The grading is given by the algebra map `x ↦ ∑ x_d T^d` into the Laurent polynomials
over `U'`; conjugation by `K` multiplies a homogeneous element of degree `d` by `q^(2d)`.

## Main results

* `UqSl2.TruncU.grade`: the algebra map to Laurent polynomials.
* `UqSl2.TruncU.IsHom`: homogeneous elements, with their products.
* `UqSl2.TruncU.IsHom.repr_eq_zero`: a homogeneous element has coordinates only at monomials of
  its degree.
* `UqSl2.TruncU.IsHom.K_zpow_mul`: `K^b x = q^(2db) x K^b`.
-/

noncomputable section

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

namespace TruncU

/-- The degree of a generator: `1` for `E`, `-1` for `F`, `0` for `K` and `K⁻¹`. -/
def genDeg : Gen → ℤ
  | .E => 1
  | .F => -1
  | .K => 0
  | .Kinv => 0

/-- The degree `c - a` of the monomial `F^a K^b E^c`. -/
def pbwDeg (σ : Fin ℓ × ℤ × Fin ℓ) : ℤ := (σ.2.2 : ℕ) - (σ.1 : ℕ)

/-- The generators, each times `T` to its degree. -/
def gradeGen (q : kˣ) (ℓ : ℕ) (g : Gen) : AddMonoidAlgebra (TruncU q ℓ) ℤ :=
  .single (genDeg g) (toTrunc q ℓ (gen g))

/-- The images of the generators satisfy the relations of `U_q(sl₂)`. -/
theorem gradeGen_rel ⦃x y : FreeAlgebra k Gen⦄ (h : Rel q x y) :
    FreeAlgebra.lift k (gradeGen q ℓ) x = FreeAlgebra.lift k (gradeGen q ℓ) y := by
  cases h with
  | E_F =>
    simp only [sub_eq_add_neg (FreeAlgebra.ι k _ * _), sub_eq_add_neg (FreeAlgebra.ι k _),
      ← neg_one_smul k (FreeAlgebra.ι k _ * _), ← neg_one_smul k (FreeAlgebra.ι k _), map_add,
      map_smul, map_mul, FreeAlgebra.lift_ι_apply, gradeGen, genDeg,
      AddMonoidAlgebra.single_mul_single, add_neg_cancel, neg_add_cancel,
      AddMonoidAlgebra.smul_single, ← AddMonoidAlgebra.single_add]
    congr 1
    have h := E_F_comm (q := q)
    have e : ∀ x y : U q, x - y = x + (-1 : k) • y := fun x y =>
      (sub_eq_add_neg x y).trans (congrArg (x + ·) (neg_one_smul k y).symm)
    simp only [e] at h
    simpa only [map_add, map_smul, map_mul] using congrArg (toTrunc q ℓ) h
  | K_Kinv =>
    simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, gradeGen, genDeg,
      AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.one_def]
    rw [← map_mul, K_mul_Kinv, map_one]
  | Kinv_K =>
    simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, gradeGen, genDeg,
      AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.one_def]
    rw [← map_mul, Kinv_mul_K, map_one]
  | K_E =>
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, gradeGen, genDeg,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.smul_single, zero_add, add_zero]
    rw [← map_mul, K_mul_E, map_smul, map_mul]
  | K_F =>
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, gradeGen, genDeg,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.smul_single, zero_add, add_zero]
    rw [← map_mul, K_mul_F, map_smul, map_mul]

/-- The grading map on `U_q(sl₂)`. -/
def gradeU (q : kˣ) (ℓ : ℕ) : U q →ₐ[k] AddMonoidAlgebra (TruncU q ℓ) ℤ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (gradeGen q ℓ), gradeGen_rel⟩

/-- The grading map on a generator. -/
theorem gradeU_gen (g : Gen) :
    gradeU q ℓ (gen g) = .single (genDeg g) (toTrunc q ℓ (gen g)) := by
  simp [gradeU, gradeGen]

/-- The grading map respects the relations of `U'`. -/
theorem gradeU_rel ⦃x y : U q⦄ (h : TruncRel q ℓ x y) : gradeU q ℓ x = gradeU q ℓ y := by
  cases h <;>
    rw [map_pow (gradeU q ℓ), gradeU_gen, AddMonoidAlgebra.single_pow, map_zero,
      ← map_pow (toTrunc q ℓ)]
  · rw [toTrunc_E_pow, AddMonoidAlgebra.single_zero]
  · rw [toTrunc_F_pow, AddMonoidAlgebra.single_zero]

variable (q ℓ) in
/-- The grading of `U'`: the algebra map `x ↦ ∑ x_d T^d` into Laurent polynomials over `U'`. -/
def grade : TruncU q ℓ →ₐ[k] AddMonoidAlgebra (TruncU q ℓ) ℤ :=
  RingQuot.liftAlgHom k ⟨gradeU q ℓ, gradeU_rel⟩

/-- The grading map on the class of an element of `U_q(sl₂)`. -/
theorem grade_toTrunc (x : U q) : grade q ℓ (toTrunc q ℓ x) = gradeU q ℓ x := by
  simp [grade]

/-- `x` is homogeneous of degree `d`. -/
def IsHom (d : ℤ) (x : TruncU q ℓ) : Prop := grade q ℓ x = .single d x

/-- A generator is homogeneous of its degree. -/
theorem isHom_gen (g : Gen) : IsHom (genDeg g) (toTrunc q ℓ (gen g)) := by
  rw [IsHom, grade_toTrunc, gradeU_gen]

/-- The unit is homogeneous of degree `0`. -/
theorem isHom_one : IsHom 0 (1 : TruncU q ℓ) := map_one _

/-- Zero is homogeneous of every degree. -/
theorem isHom_zero (d : ℤ) : IsHom d (0 : TruncU q ℓ) := by simp [IsHom]

namespace IsHom

variable {d e : ℤ} {x y : TruncU q ℓ}

/-- The product of homogeneous elements has the sum of their degrees. -/
theorem mul (hx : IsHom d x) (hy : IsHom e y) : IsHom (d + e) (x * y) := by
  rw [IsHom, map_mul, hx, hy, AddMonoidAlgebra.single_mul_single]

/-- A power of a homogeneous element. -/
theorem pow (hx : IsHom d x) (n : ℕ) : IsHom (n • d) (x ^ n) := by
  rw [IsHom, map_pow, hx, AddMonoidAlgebra.single_pow]

/-- The sum of homogeneous elements of one degree. -/
theorem add (hx : IsHom d x) (hy : IsHom d y) : IsHom d (x + y) := by
  rw [IsHom, map_add, hx, hy, AddMonoidAlgebra.single_add]

/-- The negative of a homogeneous element. -/
theorem neg (hx : IsHom d x) : IsHom d (-x) := by
  have h : (-1 : k) • x = -x := neg_one_smul k x
  have h' : grade q ℓ ((-1 : k) • x) = .single d ((-1 : k) • x) := by
    rw [map_smul, hx, AddMonoidAlgebra.smul_single]
  exact h ▸ h'

/-- A multiple of a homogeneous element. -/
theorem smul (c : k) (hx : IsHom d x) : IsHom d (c • x) := by
  rw [IsHom, map_smul, hx, AddMonoidAlgebra.smul_single]

/-- The difference of homogeneous elements of one degree. -/
theorem sub (hx : IsHom d x) (hy : IsHom d y) : IsHom d (x - y) := by
  have h := hx.add hy.neg
  exact (sub_eq_add_neg x y).symm ▸ h

/-- A finite sum of homogeneous elements of one degree. -/
theorem sum {ι : Type*} {s : Finset ι} {f : ι → TruncU q ℓ} (h : ∀ i ∈ s, IsHom d (f i)) :
    IsHom d (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsHom d) (fun _ _ => IsHom.add) (isHom_zero d) h

end IsHom

/-- The powers of `K` have degree `0`. -/
theorem isHom_kUnit_zpow (b : ℤ) :
    IsHom 0 ((kUnit q ℓ ^ b : (TruncU q ℓ)ˣ) : TruncU q ℓ) := by
  induction b with
  | zero => simpa using isHom_one
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, kUnit_val]
    simpa [genDeg] using ih.mul (isHom_gen .K)
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, kUnit_inv_val]
    simpa [genDeg] using ih.mul (isHom_gen .Kinv)

/-- The monomial `F^a K^b E^c` has degree `c - a`. -/
theorem isHom_truncPbw (σ : Fin ℓ × ℤ × Fin ℓ) : IsHom (pbwDeg σ) (truncPbw q ℓ σ) := by
  rw [truncPbw_eq]
  have h := (((isHom_gen (q := q) (ℓ := ℓ) .F).pow σ.1).mul (isHom_kUnit_zpow σ.2.1)).mul
    ((isHom_gen .E).pow σ.2.2)
  convert h using 1
  simp [pbwDeg, genDeg]
  ring

variable [IsSmallRoot q ℓ]

/-- A homogeneous element of degree `d` has coordinates only at monomials of degree `d`. -/
theorem IsHom.repr_eq_zero (hℓ : 2 ≤ ℓ) {d : ℤ} {x : TruncU q ℓ} (hx : IsHom d x)
    {σ : Fin ℓ × ℤ × Fin ℓ} (hσ : pbwDeg σ ≠ d) : (truncPbwBasis q ℓ hℓ).repr x σ = 0 := by
  classical
  let b := truncPbwBasis q ℓ hℓ
  let g : TruncU q ℓ →ₗ[k] TruncU q ℓ :=
    { toFun := fun y => (grade q ℓ y).coeff (pbwDeg σ)
      map_add' := fun y z => by simp
      map_smul' := fun c y => by simp }
  have hg : g x = 0 := by
    show (grade q ℓ x).coeff (pbwDeg σ) = 0
    rw [hx]
    simp [Ne.symm hσ]
  have hb : ∀ τ, b τ = truncPbw q ℓ τ := fun τ => congrFun (truncPbwBasis_eq hℓ) τ
  have hgb : ∀ τ, g (b τ) = if pbwDeg τ = pbwDeg σ then b τ else 0 := fun τ => by
    show (grade q ℓ (b τ)).coeff (pbwDeg σ) = _
    rw [hb τ, isHom_truncPbw τ]
    simp [Finsupp.single_apply]
  have key : (b.coord σ).comp g = b.coord σ := b.ext fun τ => by
    rw [LinearMap.comp_apply, hgb]
    split_ifs with h
    · rfl
    · simp [show τ ≠ σ from fun e => h (by rw [e])]
  calc b.repr x σ = b.coord σ (g x) := (LinearMap.congr_fun key x).symm
    _ = 0 := by rw [hg, map_zero]

/-- A homogeneous element is a combination of monomials of its degree. -/
theorem IsHom.mem_span (hℓ : 2 ≤ ℓ) {d : ℤ} {x : TruncU q ℓ} (hx : IsHom d x) :
    x ∈ Submodule.span k (truncPbw q ℓ '' {σ | pbwDeg σ = d}) := by
  rw [← truncPbwBasis_eq hℓ, Module.Basis.mem_span_image]
  intro σ hσ
  by_contra h
  exact (Finsupp.mem_support_iff.mp hσ) (hx.repr_eq_zero hℓ h)

/-- A property of the elements of degree `d` need only be checked on the monomials. -/
theorem IsHom.induction_on (hℓ : 2 ≤ ℓ) {d : ℤ} {p : TruncU q ℓ → Prop} {x : TruncU q ℓ}
    (hx : IsHom d x) (zero : p 0) (add : ∀ y z, p y → p z → p (y + z))
    (smul : ∀ (c : k) y, p y → p (c • y)) (mono : ∀ σ, pbwDeg σ = d → p (truncPbw q ℓ σ)) :
    p x := by
  refine Submodule.span_induction (p := fun y _ => p y) ?_ zero (fun y z _ _ => add y z)
    (fun c y _ => smul c y) (hx.mem_span hℓ)
  rintro _ ⟨σ, hσ, rfl⟩
  exact mono σ hσ

end TruncU

namespace TruncU

variable (q ℓ) in
/-- `x` is moved past `K` with the scalar `q^(2d)`. -/
def HasWeight (d : ℤ) (x : TruncU q ℓ) : Prop :=
  toTrunc q ℓ (gen .K) * x = (q : k) ^ (2 * d) • (x * toTrunc q ℓ (gen .K))

/-- Weights add under products. -/
theorem HasWeight.mul {d e : ℤ} {x y : TruncU q ℓ} (hx : HasWeight q ℓ d x)
    (hy : HasWeight q ℓ e y) : HasWeight q ℓ (d + e) (x * y) := by
  rw [HasWeight] at *
  rw [← mul_assoc, hx, smul_mul_assoc, mul_assoc, hy, mul_smul_comm, smul_smul, ← mul_assoc,
    ← zpow_add₀ (Units.ne_zero q), mul_add]

/-- The monomial `F^a K^b E^c` has weight `c - a`. -/
theorem hasWeight_truncPbw (σ : Fin ℓ × ℤ × Fin ℓ) :
    HasWeight q ℓ (pbwDeg σ) (truncPbw q ℓ σ) := by
  have hF : ∀ n : ℕ, HasWeight q ℓ (-(n : ℤ)) (toTrunc q ℓ (gen .F) ^ n) := fun n => by
    have h := congrArg (toTrunc q ℓ) (K_mul_F_pow (q := q) n)
    simp only [map_mul, map_pow, map_smul] at h
    rw [HasWeight, h, qm, Units.val_zpow_eq_zpow_val, ← zpow_natCast ((q : k) ^ (-2 : ℤ)),
      ← zpow_mul]
    congr 2
    ring
  have hE : ∀ n : ℕ, HasWeight q ℓ (n : ℤ) (toTrunc q ℓ (gen .E) ^ n) := fun n => by
    have h := congrArg (toTrunc q ℓ) (K_mul_E_pow (q := q) n)
    simp only [map_mul, map_pow, map_smul] at h
    rw [HasWeight, h, zpow_mul, zpow_natCast]
    simp
  have hK : ∀ b : ℤ, HasWeight q ℓ 0 ((kUnit q ℓ ^ b : (TruncU q ℓ)ˣ) : TruncU q ℓ) := fun b => by
    rw [HasWeight, mul_zero, zpow_zero, one_smul, ← kUnit_val, ← Units.val_mul, ← Units.val_mul,
      mul_zpow_self, mul_self_zpow, add_comm b 1]
  have h := ((hF σ.1).mul (hK σ.2.1)).mul (hE σ.2.2)
  rw [truncPbw_eq]
  convert h using 1
  simp [pbwDeg]
  ring

/-- `K x = q^(2d) x K` for `x` of degree `d`. -/
theorem IsHom.hasWeight [IsSmallRoot q ℓ] (hℓ : 2 ≤ ℓ) {d : ℤ} {x : TruncU q ℓ}
    (hx : IsHom d x) : HasWeight q ℓ d x := by
  refine hx.induction_on hℓ (p := HasWeight q ℓ d) (by simp [HasWeight]) (fun y z hy hz => ?_)
    (fun c y hy => ?_) fun σ hσ => hσ ▸ hasWeight_truncPbw σ
  · rw [HasWeight] at *
    rw [mul_add, hy, hz, add_mul, smul_add]
  · rw [HasWeight] at *
    rw [mul_smul_comm, hy, smul_mul_assoc, smul_comm]

/-- `K^b x = q^(2db) x K^b` for `x` of degree `d`. -/
theorem IsHom.K_zpow_mul [IsSmallRoot q ℓ] (hℓ : 2 ≤ ℓ) {d : ℤ} {x : TruncU q ℓ}
    (hx : IsHom d x) (b : ℤ) :
    ((kUnit q ℓ ^ b : (TruncU q ℓ)ˣ) : TruncU q ℓ) * x =
      (q : k) ^ (2 * d * b) • (x * ((kUnit q ℓ ^ b : (TruncU q ℓ)ˣ) : TruncU q ℓ)) := by
  have h1 : toTrunc q ℓ (gen .K) * x = (q : k) ^ (2 * d) • (x * toTrunc q ℓ (gen .K)) :=
    hx.hasWeight hℓ
  have h2 : toTrunc q ℓ (gen .Kinv) * x =
      (q : k) ^ (-(2 * d)) • (x * toTrunc q ℓ (gen .Kinv)) := by
    have e1 : toTrunc q ℓ (gen .Kinv : U q) * toTrunc q ℓ (gen .K) = 1 := by
      rw [← map_mul, Kinv_mul_K, map_one]
    have e2 : toTrunc q ℓ (gen .K : U q) * toTrunc q ℓ (gen .Kinv) = 1 := by
      rw [← map_mul, K_mul_Kinv, map_one]
    have e3 : x * toTrunc q ℓ (gen .Kinv) =
        (q : k) ^ (2 * d) • (toTrunc q ℓ (gen .Kinv) * x) := by
      calc x * toTrunc q ℓ (gen .Kinv)
          = toTrunc q ℓ (gen .Kinv) * (toTrunc q ℓ (gen .K) * x) * toTrunc q ℓ (gen .Kinv) := by
            rw [← mul_assoc (toTrunc q ℓ (gen .Kinv)), e1, one_mul]
        _ = (q : k) ^ (2 * d) • (toTrunc q ℓ (gen .Kinv) * x) := by
            rw [h1, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, e2, mul_one]
    rw [e3, smul_smul, ← zpow_add₀ (Units.ne_zero q), neg_add_cancel, zpow_zero, one_smul]
  induction b with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, kUnit_val, mul_assoc, h1, mul_smul_comm, ← mul_assoc, ih,
      smul_mul_assoc, smul_smul, ← zpow_add₀ (Units.ne_zero q), mul_assoc x]
    congr 2
    ring
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, kUnit_inv_val, mul_assoc, h2, mul_smul_comm, ← mul_assoc, ih,
      smul_mul_assoc, smul_smul, ← zpow_add₀ (Units.ne_zero q), mul_assoc x]
    congr 2
    ring

end TruncU

end UqSl2

end
