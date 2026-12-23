/-
The values of the monomials of `O_q(SL₂)` on the ordered monomials of the quantum group of `sl₂`.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.PBWSpan
import Canon.Lemmas.QuantumGroup.OqSL2.Basic
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.QuantumGroup.QuantumSlTwo.Hopf

/-!
# Values of the monomials `c ^ l a ^ m b ^ n` and `c ^ l d ^ m b ^ n`

Let `U = QuantumGroup.QuantumSlTwo q` be the quantum group of `sl₂` and let the linear forms on `U`
be multiplied through Kashiwara's coproduct `E ↦ E ⊗ K⁻¹ + 1 ⊗ E`, `F ↦ F ⊗ 1 + K ⊗ F`,
`K ↦ K ⊗ K`.  The matrix coefficients `a`, `b`, `c`, `d` of the two-dimensional module satisfy the
relations of `O_{q⁻¹}(SL₂)`.  A linear map `Ψ` from `O_{q⁻¹}(SL₂)` to the linear forms on `U` that
respects products and sends the generators to these matrix coefficients is described by
`IsPairing`.

## Main results

* `IsPairing.monomial_a_wordFE`: the value of `c ^ l a ^ m b ^ n` at
  `F ^ i (K ^ s K⁻¹ ^ r) E ^ j`, which is zero unless `i = l` and `j = n`.
* `IsPairing.monomial_d_wordEF`: the value of `c ^ l d ^ m b ^ n` at
  `E ^ j (K ^ s K⁻¹ ^ r) F ^ i`, which is zero unless `i = l` and `j = n`.

Translating a linear form by `E` on the right or by `F` on the left acts on products as a twisted
derivation, and these derivations lower the exponents of `b` and of `c` by one.
-/

open scoped TensorProduct

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo OqSL2

variable {k : Type*} [Field k] {q : kˣ}

/-- A linear map `Ψ` from `O_{q⁻¹}(SL₂)` to the linear forms on the quantum group of `sl₂` that
sends products to the products of linear forms for Kashiwara's coproduct `D` and the generators
`a`, `b`, `c`, `d` to the matrix coefficients of the two-dimensional module `ρ`. -/
structure IsPairing (D : QuantumSlTwo q →ₐ[k] QuantumSlTwo q ⊗[k] QuantumSlTwo q)
    (ρ : QuantumSlTwo q →ₐ[k] Matrix (Fin 2) (Fin 2) k)
    (Ψ : OqSL2 k q⁻¹ →ₗ[k] Module.Dual k (QuantumSlTwo q)) : Prop where
  /-- The coproduct of `E`. -/
  D_E : D (E q) = E q ⊗ₜ Kinv q + 1 ⊗ₜ E q
  /-- The coproduct of `F`. -/
  D_F : D (F q) = F q ⊗ₜ 1 + K q ⊗ₜ F q
  /-- The coproduct of `K`. -/
  D_K : D (K q) = K q ⊗ₜ K q
  /-- The matrix of `E`. -/
  ρ_E : ρ (E q) = !![0, 1; 0, 0]
  /-- The matrix of `F`. -/
  ρ_F : ρ (F q) = !![0, 0; 1, 0]
  /-- The matrix of `K`. -/
  ρ_K : ρ (K q) = !![(q : k), 0; 0, (q : k)⁻¹]
  /-- The unit is sent to the counit. -/
  apply_one : ∀ u, Ψ 1 u = counitAlgHom q u
  /-- Products are sent to products of linear forms. -/
  apply_mul : ∀ x y u, Ψ (x * y) u = LinearMap.mul' k k (TensorProduct.map (Ψ x) (Ψ y) (D u))
  /-- The linear form of `a`. -/
  apply_a : ∀ u, Ψ a u = ρ u 0 0
  /-- The linear form of `b`. -/
  apply_b : ∀ u, Ψ b u = ρ u 0 1
  /-- The linear form of `c`. -/
  apply_c : ∀ u, Ψ c u = ρ u 1 0
  /-- The linear form of `d`. -/
  apply_d : ∀ u, Ψ d u = ρ u 1 1

variable {D : QuantumSlTwo q →ₐ[k] QuantumSlTwo q ⊗[k] QuantumSlTwo q}
  {ρ : QuantumSlTwo q →ₐ[k] Matrix (Fin 2) (Fin 2) k}
  {Ψ : OqSL2 k q⁻¹ →ₗ[k] Module.Dual k (QuantumSlTwo q)}

/-- The right translate of the linear form of `x` by `w` is the linear form of `y`. -/
def RightTranslate (Ψ : OqSL2 k q⁻¹ →ₗ[k] Module.Dual k (QuantumSlTwo q)) (w : QuantumSlTwo q)
    (x y : OqSL2 k q⁻¹) : Prop :=
  ∀ u, Ψ x (u * w) = Ψ y u

/-- The left translate of the linear form of `x` by `w` is the linear form of `y`. -/
def LeftTranslate (Ψ : OqSL2 k q⁻¹ →ₗ[k] Module.Dual k (QuantumSlTwo q)) (w : QuantumSlTwo q)
    (x y : OqSL2 k q⁻¹) : Prop :=
  ∀ u, Ψ x (w * u) = Ψ y u

/-- The value of a pair of linear forms on a tensor multiplied on the right by a pure tensor. -/
theorem mul'_map_mul_tmul {φ φ' ψ ψ' : Module.Dual k (QuantumSlTwo q)} {w w' : QuantumSlTwo q}
    (h : ∀ u, φ (u * w) = φ' u) (h' : ∀ u, ψ (u * w') = ψ' u)
    (t : QuantumSlTwo q ⊗[k] QuantumSlTwo q) :
    LinearMap.mul' k k (TensorProduct.map φ ψ (t * w ⊗ₜ w')) =
      LinearMap.mul' k k (TensorProduct.map φ' ψ' t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [h, h']
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, map_add, map_add]

/-- The value of a pair of linear forms on a tensor multiplied on the left by a pure tensor. -/
theorem mul'_map_tmul_mul {φ φ' ψ ψ' : Module.Dual k (QuantumSlTwo q)} {w w' : QuantumSlTwo q}
    (h : ∀ u, φ (w * u) = φ' u) (h' : ∀ u, ψ (w' * u) = ψ' u)
    (t : QuantumSlTwo q ⊗[k] QuantumSlTwo q) :
    LinearMap.mul' k k (TensorProduct.map φ ψ (w ⊗ₜ w' * t)) =
      LinearMap.mul' k k (TensorProduct.map φ' ψ' t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [h, h']
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, map_add, map_add]

namespace IsPairing

variable (h : IsPairing D ρ Ψ)

include h

/-- The coproduct of `K⁻¹`. -/
theorem D_Kinv : D (Kinv q) = Kinv q ⊗ₜ Kinv q := by
  have h1 : D (Kinv q) * (K q ⊗ₜ K q) = 1 := by rw [← h.D_K, ← map_mul, Kinv_mul_K, map_one]
  have h2 : (K q ⊗ₜ[k] K q) * (Kinv q ⊗ₜ[k] Kinv q) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, K_mul_Kinv, Algebra.TensorProduct.one_def]
  calc D (Kinv q) = D (Kinv q) * ((K q ⊗ₜ[k] K q) * (Kinv q ⊗ₜ[k] Kinv q)) := by rw [h2, mul_one]
    _ = Kinv q ⊗ₜ Kinv q := by rw [← mul_assoc, h1, one_mul]

/-- The matrix of `K⁻¹`. -/
theorem ρ_Kinv : ρ (Kinv q) = !![(q : k)⁻¹, 0; 0, (q : k)] := by
  have hq : (q : k) ≠ 0 := q.ne_zero
  have h1 : ρ (Kinv q) * !![(q : k), 0; 0, (q : k)⁻¹] = 1 := by
    rw [← h.ρ_K, ← map_mul, Kinv_mul_K, map_one]
  have h2 : !![(q : k), 0; 0, (q : k)⁻¹] * !![(q : k)⁻¹, 0; 0, (q : k)] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hq]
  calc ρ (Kinv q) = ρ (Kinv q) *
        (!![(q : k), 0; 0, (q : k)⁻¹] * !![(q : k)⁻¹, 0; 0, (q : k)]) := by rw [h2, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

/-! ### Translates of products -/

variable {x x' x'' y y' y'' : OqSL2 k q⁻¹}

/-- The right translate of a product by `K`. -/
theorem right_K_mul (hx : RightTranslate Ψ (K q) x x') (hy : RightTranslate Ψ (K q) y y') :
    RightTranslate Ψ (K q) (x * y) (x' * y') := fun u => by
  rw [h.apply_mul, map_mul, h.D_K, mul'_map_mul_tmul hx hy, h.apply_mul]

/-- The right translate of a product by `K⁻¹`. -/
theorem right_Kinv_mul (hx : RightTranslate Ψ (Kinv q) x x')
    (hy : RightTranslate Ψ (Kinv q) y y') : RightTranslate Ψ (Kinv q) (x * y) (x' * y') :=
  fun u => by rw [h.apply_mul, map_mul, h.D_Kinv, mul'_map_mul_tmul hx hy, h.apply_mul]

/-- The left translate of a product by `K`. -/
theorem left_K_mul (hx : LeftTranslate Ψ (K q) x x') (hy : LeftTranslate Ψ (K q) y y') :
    LeftTranslate Ψ (K q) (x * y) (x' * y') := fun u => by
  rw [h.apply_mul, map_mul, h.D_K, mul'_map_tmul_mul hx hy, h.apply_mul]

/-- The left translate of a product by `K⁻¹`. -/
theorem left_Kinv_mul (hx : LeftTranslate Ψ (Kinv q) x x')
    (hy : LeftTranslate Ψ (Kinv q) y y') : LeftTranslate Ψ (Kinv q) (x * y) (x' * y') :=
  fun u => by rw [h.apply_mul, map_mul, h.D_Kinv, mul'_map_tmul_mul hx hy, h.apply_mul]

/-- The right translate of a product by `E`. -/
theorem right_E_mul (hx : RightTranslate Ψ (E q) x x') (hy' : RightTranslate Ψ (Kinv q) y y')
    (hy : RightTranslate Ψ (E q) y y'') :
    RightTranslate Ψ (E q) (x * y) (x' * y' + x * y'') := fun u => by
  rw [h.apply_mul, map_mul, h.D_E, mul_add, map_add, map_add, mul'_map_mul_tmul hx hy',
    mul'_map_mul_tmul (fun u => by rw [mul_one]) hy, map_add, LinearMap.add_apply,
    h.apply_mul, h.apply_mul]

/-- The right translate of a product by `F`. -/
theorem right_F_mul (hx : RightTranslate Ψ (F q) x x') (hx' : RightTranslate Ψ (K q) x x'')
    (hy : RightTranslate Ψ (F q) y y') :
    RightTranslate Ψ (F q) (x * y) (x' * y + x'' * y') := fun u => by
  rw [h.apply_mul, map_mul, h.D_F, mul_add, map_add, map_add, mul'_map_mul_tmul hx' hy,
    mul'_map_mul_tmul hx (fun u => by rw [mul_one]), map_add, LinearMap.add_apply,
    h.apply_mul, h.apply_mul]

/-- The left translate of a product by `E`. -/
theorem left_E_mul (hx : LeftTranslate Ψ (E q) x x') (hy' : LeftTranslate Ψ (Kinv q) y y')
    (hy : LeftTranslate Ψ (E q) y y'') :
    LeftTranslate Ψ (E q) (x * y) (x' * y' + x * y'') := fun u => by
  rw [h.apply_mul, map_mul, h.D_E, add_mul, map_add, map_add, mul'_map_tmul_mul hx hy',
    mul'_map_tmul_mul (fun u => by rw [one_mul]) hy, map_add, LinearMap.add_apply,
    h.apply_mul, h.apply_mul]

/-- The left translate of a product by `F`. -/
theorem left_F_mul (hx : LeftTranslate Ψ (F q) x x') (hx' : LeftTranslate Ψ (K q) x x'')
    (hy : LeftTranslate Ψ (F q) y y') :
    LeftTranslate Ψ (F q) (x * y) (x' * y + x'' * y') := fun u => by
  rw [h.apply_mul, map_mul, h.D_F, add_mul, map_add, map_add, mul'_map_tmul_mul hx' hy,
    mul'_map_tmul_mul hx (fun u => by rw [one_mul]), map_add, LinearMap.add_apply,
    h.apply_mul, h.apply_mul]

/-! ### Translates of the generators -/

/-- The right translates of `a`. -/
theorem right_a : RightTranslate Ψ (K q) a ((q : k) • a) ∧
    RightTranslate Ψ (Kinv q) a ((q : k)⁻¹ • a) ∧ RightTranslate Ψ (E q) a 0 ∧
    RightTranslate Ψ (F q) a b := by
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩ <;>
  simp [h.apply_a, h.apply_b, h.ρ_K, h.ρ_Kinv, h.ρ_E, h.ρ_F, Matrix.mul_apply, mul_comm]

/-- The right translates of `b`. -/
theorem right_b : RightTranslate Ψ (K q) b ((q : k)⁻¹ • b) ∧
    RightTranslate Ψ (Kinv q) b ((q : k) • b) ∧ RightTranslate Ψ (E q) b a ∧
    RightTranslate Ψ (F q) b 0 := by
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩ <;>
  simp [h.apply_a, h.apply_b, h.ρ_K, h.ρ_Kinv, h.ρ_E, h.ρ_F, Matrix.mul_apply, mul_comm]

/-- The right translates of `c`. -/
theorem right_c : RightTranslate Ψ (K q) c ((q : k) • c) ∧
    RightTranslate Ψ (Kinv q) c ((q : k)⁻¹ • c) ∧ RightTranslate Ψ (E q) c 0 ∧
    RightTranslate Ψ (F q) c d := by
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩ <;>
  simp [h.apply_c, h.apply_d, h.ρ_K, h.ρ_Kinv, h.ρ_E, h.ρ_F, Matrix.mul_apply, mul_comm]

/-- The right translates of `d`. -/
theorem right_d : RightTranslate Ψ (K q) d ((q : k)⁻¹ • d) ∧
    RightTranslate Ψ (Kinv q) d ((q : k) • d) ∧ RightTranslate Ψ (E q) d c ∧
    RightTranslate Ψ (F q) d 0 := by
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩ <;>
  simp [h.apply_c, h.apply_d, h.ρ_K, h.ρ_Kinv, h.ρ_E, h.ρ_F, Matrix.mul_apply, mul_comm]

/-- The left translates of `a`. -/
theorem left_a : LeftTranslate Ψ (K q) a ((q : k) • a) ∧
    LeftTranslate Ψ (Kinv q) a ((q : k)⁻¹ • a) ∧ LeftTranslate Ψ (E q) a c ∧
    LeftTranslate Ψ (F q) a 0 := by
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩ <;>
  simp [h.apply_a, h.apply_c, h.ρ_K, h.ρ_Kinv, h.ρ_E, h.ρ_F, Matrix.mul_apply]

/-- The left translates of `b`. -/
theorem left_b : LeftTranslate Ψ (K q) b ((q : k) • b) ∧
    LeftTranslate Ψ (Kinv q) b ((q : k)⁻¹ • b) ∧ LeftTranslate Ψ (E q) b d ∧
    LeftTranslate Ψ (F q) b 0 := by
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩ <;>
  simp [h.apply_b, h.apply_d, h.ρ_K, h.ρ_Kinv, h.ρ_E, h.ρ_F, Matrix.mul_apply]

/-- The left translates of `c`. -/
theorem left_c : LeftTranslate Ψ (K q) c ((q : k)⁻¹ • c) ∧
    LeftTranslate Ψ (Kinv q) c ((q : k) • c) ∧ LeftTranslate Ψ (E q) c 0 ∧
    LeftTranslate Ψ (F q) c a := by
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩ <;>
  simp [h.apply_a, h.apply_c, h.ρ_K, h.ρ_Kinv, h.ρ_E, h.ρ_F, Matrix.mul_apply]

/-- The left translates of `d`. -/
theorem left_d : LeftTranslate Ψ (K q) d ((q : k)⁻¹ • d) ∧
    LeftTranslate Ψ (Kinv q) d ((q : k) • d) ∧ LeftTranslate Ψ (E q) d 0 ∧
    LeftTranslate Ψ (F q) d b := by
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩ <;>
  simp [h.apply_b, h.apply_d, h.ρ_K, h.ρ_Kinv, h.ρ_E, h.ρ_F, Matrix.mul_apply]

/-! ### Translates of powers -/

/-- The right translates by `K` of the powers of an element that `K` multiplies by a scalar. -/
theorem right_K_pow {r : k} (hx : RightTranslate Ψ (K q) x (r • x)) (n : ℕ) :
    RightTranslate Ψ (K q) (x ^ n) (r ^ n • x ^ n) := by
  induction n with
  | zero =>
    intro u
    rw [pow_zero, pow_zero, one_smul, h.apply_one, h.apply_one, map_mul, counitAlgHom_K, mul_one]
  | succ n ih =>
    have h1 := h.right_K_mul ih hx
    rwa [smul_mul_smul_comm, ← pow_succ, ← pow_succ] at h1

/-- The right translates by `K⁻¹` of the powers of an element that `K⁻¹` multiplies by a
scalar. -/
theorem right_Kinv_pow {r : k} (hx : RightTranslate Ψ (Kinv q) x (r • x)) (n : ℕ) :
    RightTranslate Ψ (Kinv q) (x ^ n) (r ^ n • x ^ n) := by
  induction n with
  | zero =>
    intro u
    rw [pow_zero, pow_zero, one_smul, h.apply_one, h.apply_one, map_mul, counitAlgHom_Kinv,
      mul_one]
  | succ n ih =>
    have h1 := h.right_Kinv_mul ih hx
    rwa [smul_mul_smul_comm, ← pow_succ, ← pow_succ] at h1

/-- The left translates by `K` of the powers of an element that `K` multiplies by a scalar. -/
theorem left_K_pow {r : k} (hx : LeftTranslate Ψ (K q) x (r • x)) (n : ℕ) :
    LeftTranslate Ψ (K q) (x ^ n) (r ^ n • x ^ n) := by
  induction n with
  | zero =>
    intro u
    rw [pow_zero, pow_zero, one_smul, h.apply_one, h.apply_one, map_mul, counitAlgHom_K, one_mul]
  | succ n ih =>
    have h1 := h.left_K_mul ih hx
    rwa [smul_mul_smul_comm, ← pow_succ, ← pow_succ] at h1

/-- The left translates by `K⁻¹` of the powers of an element that `K⁻¹` multiplies by a scalar. -/
theorem left_Kinv_pow {r : k} (hx : LeftTranslate Ψ (Kinv q) x (r • x)) (n : ℕ) :
    LeftTranslate Ψ (Kinv q) (x ^ n) (r ^ n • x ^ n) := by
  induction n with
  | zero =>
    intro u
    rw [pow_zero, pow_zero, one_smul, h.apply_one, h.apply_one, map_mul, counitAlgHom_Kinv,
      one_mul]
  | succ n ih =>
    have h1 := h.left_Kinv_mul ih hx
    rwa [smul_mul_smul_comm, ← pow_succ, ← pow_succ] at h1

/-- The right translate by `E` of a power of `b`. -/
theorem right_E_b_pow (n : ℕ) :
    RightTranslate Ψ (E q) (b ^ n) (qInt q n • (a * b ^ (n - 1))) := by
  induction n with
  | zero =>
    intro u
    rw [pow_zero, h.apply_one, map_mul, counitAlgHom_E, mul_zero, Nat.cast_zero, qInt_zero,
      zero_smul, map_zero, LinearMap.zero_apply]
  | succ n ih =>
    have h1 := h.right_E_mul ih h.right_b.2.1 h.right_b.2.2.1
    have h2 : (b ^ n * a : OqSL2 k q⁻¹) = ((q ^ (-(n : ℤ)) : kˣ) : k) • (a * b ^ n) := by
      rw [pow_mul_eq_smul (r := ((q⁻¹ : kˣ) : k)) b_mul_a, zpow_neg, zpow_natCast, ← inv_pow,
        Units.val_pow_eq_pow_val]
    have h3 : qInt q n • (a * b ^ (n - 1)) * (q : k) • b =
        ((q : k) * qInt q n) • (a * b ^ n : OqSL2 k q⁻¹) := by
      rcases n with _ | n
      · simp
      · rw [smul_mul_smul_comm, mul_assoc, Nat.add_sub_cancel, ← pow_succ, mul_comm (q : k)]
    rwa [h2, h3, ← add_smul, ← qInt_natCast_succ, ← pow_succ] at h1

/-- The left translate by `F` of a power of `c`. -/
theorem left_F_c_pow (l : ℕ) :
    LeftTranslate Ψ (F q) (c ^ l) (qInt q l • (c ^ (l - 1) * a)) := by
  induction l with
  | zero =>
    intro u
    rw [pow_zero, h.apply_one, map_mul, counitAlgHom_F, zero_mul, Nat.cast_zero, qInt_zero,
      zero_smul, map_zero, LinearMap.zero_apply]
  | succ n ih =>
    have h1 := h.left_F_mul h.left_c.2.2.2 h.left_c.1 ih
    have h2 : (a * c ^ n : OqSL2 k q⁻¹) = ((q ^ (n : ℤ) : kˣ) : k) • (c ^ n * a) := by
      rw [a_mul_c_pow, inv_inv, Units.smul_def, zpow_natCast]
    have h3 : (q : k)⁻¹ • c * qInt q n • (c ^ (n - 1) * a) =
        (((q⁻¹ : kˣ) : k) * qInt q n) • (c ^ n * a : OqSL2 k q⁻¹) := by
      rcases n with _ | n
      · simp
      · rw [smul_mul_smul_comm, ← mul_assoc, Nat.add_sub_cancel, ← pow_succ',
          Units.val_inv_eq_inv_val]
    rwa [h2, h3, ← add_smul, add_comm, ← qInt_natCast_succ', ← pow_succ'] at h1

/-- The right translate by `F` of a power of `c`. -/
theorem right_F_c_pow (l : ℕ) :
    RightTranslate Ψ (F q) (c ^ l) (qInt q l • (c ^ (l - 1) * d)) := by
  induction l with
  | zero =>
    intro u
    rw [pow_zero, h.apply_one, map_mul, counitAlgHom_F, mul_zero, Nat.cast_zero, qInt_zero,
      zero_smul, map_zero, LinearMap.zero_apply]
  | succ n ih =>
    have h1 := h.right_F_mul ih (h.right_K_pow h.right_c.1 n) h.right_c.2.2.2
    have h3 : qInt q n • (c ^ (n - 1) * d) * c =
        (((q⁻¹ : kˣ) : k) * qInt q n) • (c ^ n * d : OqSL2 k q⁻¹) := by
      rcases n with _ | n
      · simp
      · rw [smul_mul_assoc, mul_assoc, d_mul_c, Nat.add_sub_cancel, Units.smul_def, mul_smul_comm,
          smul_smul, ← mul_assoc, ← pow_succ, mul_comm (qInt _ _)]
    rwa [h3, smul_mul_assoc, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← add_smul,
      ← qInt_natCast_succ', ← pow_succ] at h1

/-- The left translate by `E` of a power of `b`. -/
theorem left_E_b_pow (n : ℕ) :
    LeftTranslate Ψ (E q) (b ^ n) (qInt q n • (d * b ^ (n - 1))) := by
  induction n with
  | zero =>
    intro u
    rw [pow_zero, h.apply_one, map_mul, counitAlgHom_E, zero_mul, Nat.cast_zero, qInt_zero,
      zero_smul, map_zero, LinearMap.zero_apply]
  | succ n ih =>
    have h1 := h.left_E_mul h.left_b.2.2.1 (h.left_Kinv_pow h.left_b.2.1 n) ih
    have h3 : b * qInt q n • (d * b ^ (n - 1)) =
        ((q : k) * qInt q n) • (d * b ^ n : OqSL2 k q⁻¹) := by
      rcases n with _ | n
      · simp
      · rw [mul_smul_comm, ← mul_assoc, b_mul_d, Nat.add_sub_cancel, Units.smul_def,
          smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ', mul_comm (qInt _ _), inv_inv]
    have h4 : ((q : k)⁻¹) ^ n = ((q ^ (-(n : ℤ)) : kˣ) : k) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    rwa [h3, mul_smul_comm, h4, ← add_smul, add_comm, ← qInt_natCast_succ, ← pow_succ'] at h1

/-! ### Translates of monomials -/

/-- If the right translate by `E` of `x` is zero, so are those of its powers. -/
theorem right_E_pow_eq_zero {r : k} (hx : RightTranslate Ψ (E q) x 0)
    (hx' : RightTranslate Ψ (Kinv q) x (r • x)) (n : ℕ) : RightTranslate Ψ (E q) (x ^ n) 0 := by
  induction n with
  | zero =>
    intro u
    rw [pow_zero, h.apply_one, map_mul, counitAlgHom_E, mul_zero, map_zero, LinearMap.zero_apply]
  | succ n ih =>
    have h1 := h.right_E_mul ih hx' hx
    rwa [zero_mul, mul_zero, add_zero, ← pow_succ] at h1

/-- If the right translate by `F` of `x` is zero, so are those of its powers. -/
theorem right_F_pow_eq_zero {r : k} (hx : RightTranslate Ψ (F q) x 0)
    (hx' : RightTranslate Ψ (K q) x (r • x)) (n : ℕ) : RightTranslate Ψ (F q) (x ^ n) 0 := by
  induction n with
  | zero =>
    intro u
    rw [pow_zero, h.apply_one, map_mul, counitAlgHom_F, mul_zero, map_zero, LinearMap.zero_apply]
  | succ n ih =>
    have h1 := h.right_F_mul ih (h.right_K_pow hx' n) hx
    rwa [zero_mul, mul_zero, add_zero, ← pow_succ] at h1

/-- If the left translate by `E` of `x` is zero, so are those of its powers. -/
theorem left_E_pow_eq_zero {r : k} (hx : LeftTranslate Ψ (E q) x 0)
    (hx' : LeftTranslate Ψ (Kinv q) x (r • x)) (n : ℕ) : LeftTranslate Ψ (E q) (x ^ n) 0 := by
  induction n with
  | zero =>
    intro u
    rw [pow_zero, h.apply_one, map_mul, counitAlgHom_E, zero_mul, map_zero, LinearMap.zero_apply]
  | succ n ih =>
    have h1 := h.left_E_mul ih hx' hx
    rwa [zero_mul, mul_zero, add_zero, ← pow_succ] at h1

/-- If the left translate by `F` of `x` is zero, so are those of its powers. -/
theorem left_F_pow_eq_zero {r : k} (hx : LeftTranslate Ψ (F q) x 0)
    (hx' : LeftTranslate Ψ (K q) x (r • x)) (n : ℕ) : LeftTranslate Ψ (F q) (x ^ n) 0 := by
  induction n with
  | zero =>
    intro u
    rw [pow_zero, h.apply_one, map_mul, counitAlgHom_F, zero_mul, map_zero, LinearMap.zero_apply]
  | succ n ih =>
    have h1 := h.left_F_mul ih (h.left_K_pow hx' n) hx
    rwa [zero_mul, mul_zero, add_zero, ← pow_succ] at h1

/-- The right translate by `E` of `c ^ l a ^ m b ^ n` is `[n] c ^ l a ^ (m + 1) b ^ (n - 1)`. -/
theorem right_E_monomial_a (l m n : ℕ) : RightTranslate Ψ (E q) (c ^ l * a ^ m * b ^ n)
    (qInt q n • (c ^ l * a ^ (m + 1) * b ^ (n - 1))) := by
  have h1 := h.right_E_mul (h.right_E_pow_eq_zero h.right_c.2.2.1 h.right_c.2.1 l)
    (h.right_Kinv_pow h.right_a.2.1 m) (h.right_E_pow_eq_zero h.right_a.2.2.1 h.right_a.2.1 m)
  rw [zero_mul, mul_zero, add_zero] at h1
  have h2 := h.right_E_mul h1 (h.right_Kinv_pow h.right_b.2.1 n) (h.right_E_b_pow n)
  rwa [zero_mul, zero_add, mul_smul_comm, ← mul_assoc (c ^ l * a ^ m), mul_assoc (c ^ l) _ a,
    ← pow_succ] at h2

/-- The left translate by `F` of `c ^ l a ^ m b ^ n` is `[l] c ^ (l - 1) a ^ (m + 1) b ^ n`. -/
theorem left_F_monomial_a (l m n : ℕ) : LeftTranslate Ψ (F q) (c ^ l * a ^ m * b ^ n)
    (qInt q l • (c ^ (l - 1) * a ^ (m + 1) * b ^ n)) := by
  have h1 := h.left_F_mul (h.left_F_pow_eq_zero h.left_a.2.2.2 h.left_a.1 m)
    (h.left_K_pow h.left_a.1 m) (h.left_F_pow_eq_zero h.left_b.2.2.2 h.left_b.1 n)
  rw [zero_mul, mul_zero, add_zero] at h1
  have h2 := h.left_F_mul (h.left_F_c_pow l) (h.left_K_pow h.left_c.1 l) h1
  rwa [mul_zero, add_zero, smul_mul_assoc, mul_assoc (c ^ (l - 1)), ← mul_assoc a, ← pow_succ',
    ← mul_assoc, ← mul_assoc] at h2

/-- The right translate by `F` of `c ^ l d ^ m b ^ n` is `[l] c ^ (l - 1) d ^ (m + 1) b ^ n`. -/
theorem right_F_monomial_d (l m n : ℕ) : RightTranslate Ψ (F q) (c ^ l * d ^ m * b ^ n)
    (qInt q l • (c ^ (l - 1) * d ^ (m + 1) * b ^ n)) := by
  have h1 := h.right_F_mul (h.right_F_pow_eq_zero h.right_d.2.2.2 h.right_d.1 m)
    (h.right_K_pow h.right_d.1 m) (h.right_F_pow_eq_zero h.right_b.2.2.2 h.right_b.1 n)
  rw [zero_mul, mul_zero, add_zero] at h1
  have h2 := h.right_F_mul (h.right_F_c_pow l) (h.right_K_pow h.right_c.1 l) h1
  rwa [mul_zero, add_zero, smul_mul_assoc, mul_assoc (c ^ (l - 1)), ← mul_assoc d, ← pow_succ',
    ← mul_assoc, ← mul_assoc] at h2

/-- The left translate by `E` of `c ^ l d ^ m b ^ n` is `[n] c ^ l d ^ (m + 1) b ^ (n - 1)`. -/
theorem left_E_monomial_d (l m n : ℕ) : LeftTranslate Ψ (E q) (c ^ l * d ^ m * b ^ n)
    (qInt q n • (c ^ l * d ^ (m + 1) * b ^ (n - 1))) := by
  have h1 := h.left_E_mul (h.left_E_pow_eq_zero h.left_c.2.2.1 h.left_c.2.1 l)
    (h.left_Kinv_pow h.left_d.2.1 m) (h.left_E_pow_eq_zero h.left_d.2.2.1 h.left_d.2.1 m)
  rw [zero_mul, mul_zero, add_zero] at h1
  have h2 := h.left_E_mul h1 (h.left_Kinv_pow h.left_b.2.1 n) (h.left_E_b_pow n)
  rwa [zero_mul, zero_add, mul_smul_comm, ← mul_assoc (c ^ l * d ^ m), mul_assoc (c ^ l) _ d,
    ← pow_succ] at h2

/-! ### Values -/

/-- The value at `1` of the linear form of a product is the product of the values. -/
theorem apply_mul_one (x y : OqSL2 k q⁻¹) : Ψ (x * y) 1 = Ψ x 1 * Ψ y 1 := by
  rw [h.apply_mul, map_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
    LinearMap.mul'_apply]

/-- The value at `1` of the linear form of a power is the power of the value. -/
theorem apply_pow_one (x : OqSL2 k q⁻¹) (n : ℕ) : Ψ (x ^ n) 1 = Ψ x 1 ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, h.apply_one, map_one]
  | succ n ih => rw [pow_succ, h.apply_mul_one, ih, pow_succ]

omit h in
/-- The value at `K ^ s K⁻¹ ^ r` of the linear form of an element that `K` multiplies by a
scalar. -/
theorem apply_torus {e : kˣ} (hx : RightTranslate Ψ (K q) x ((e : k) • x)) (s r : ℕ) :
    Ψ x (torus q s r) = ((e ^ ((s : ℤ) - r) : kˣ) : k) * Ψ x 1 := by
  have h1 := apply_mul_torus (φ := Ψ x) (e := e)
    (fun u => by rw [hx, map_smul, LinearMap.smul_apply, smul_eq_mul]) 1 s r
  rwa [one_mul] at h1

/-- The value of `c ^ l a ^ m b ^ n` at `K ^ s K⁻¹ ^ r`. -/
theorem monomial_a_torus (l m n s r : ℕ) : Ψ (c ^ l * a ^ m * b ^ n) (torus q s r) =
    if 0 = l ∧ 0 = n then ((q ^ (((l + m + n : ℕ) : ℤ) * ((s : ℤ) - r)) : kˣ) : k) else 0 := by
  have hK := h.right_K_mul (h.right_K_mul (h.right_K_pow h.right_c.1 l)
    (h.right_K_pow h.right_a.1 m)) (h.right_K_pow h.right_b.1 n)
  rw [smul_mul_smul_comm, smul_mul_smul_comm] at hK
  have h1 := apply_torus (e := q ^ l * q ^ m * q⁻¹ ^ n) (by simpa using hK) s r
  rw [h1, h.apply_mul_one, h.apply_mul_one, h.apply_pow_one, h.apply_pow_one, h.apply_pow_one,
    h.apply_a, h.apply_b, h.apply_c, map_one]
  split_ifs with h2
  · obtain ⟨rfl, rfl⟩ := h2
    simp [zpow_mul]
  · have h3 : l ≠ 0 ∨ n ≠ 0 := by omega
    rcases h3 with h3 | h3 <;> simp [h3]

/-- The value of `c ^ l d ^ m b ^ n` at `K ^ s K⁻¹ ^ r`. -/
theorem monomial_d_torus (l m n s r : ℕ) : Ψ (c ^ l * d ^ m * b ^ n) (torus q s r) =
    if 0 = l ∧ 0 = n then ((q ^ (-((l + m + n : ℕ) : ℤ) * ((s : ℤ) - r)) : kˣ) : k) else 0 := by
  have hK := h.right_K_mul (h.right_K_mul (h.right_K_pow h.right_c.1 l)
    (h.right_K_pow h.right_d.1 m)) (h.right_K_pow h.right_b.1 n)
  rw [smul_mul_smul_comm, smul_mul_smul_comm] at hK
  have h1 := apply_torus (e := q ^ l * q⁻¹ ^ m * q⁻¹ ^ n) (by simpa using hK) s r
  rw [h1, h.apply_mul_one, h.apply_mul_one, h.apply_pow_one, h.apply_pow_one, h.apply_pow_one,
    h.apply_d, h.apply_b, h.apply_c, map_one]
  split_ifs with h2
  · obtain ⟨rfl, rfl⟩ := h2
    have h3 : (q ^ 0 * q⁻¹ ^ m * q⁻¹ ^ 0) ^ ((s : ℤ) - r) =
        q ^ (-((0 + m + 0 : ℕ) : ℤ) * ((s : ℤ) - r)) := by
      rw [pow_zero, pow_zero, one_mul, mul_one, zpow_mul, zpow_neg, Nat.add_zero, Nat.zero_add,
        zpow_natCast, inv_pow]
    rw [h3]
    simp
  · have h3 : l ≠ 0 ∨ n ≠ 0 := by omega
    rcases h3 with h3 | h3 <;> simp [h3]

/-- The value of `c ^ l a ^ m b ^ n` at `F ^ i (K ^ s K⁻¹ ^ r) E ^ j` is zero unless `i = l` and
`j = n`, and then it is `[l]! [n]! q ^ ((l + m + n) (s - r))`. -/
theorem monomial_a_wordFE (l m n i s r j : ℕ) : Ψ (c ^ l * a ^ m * b ^ n) (wordFE q i s r j) =
    if i = l ∧ j = n then qFactorial q l * qFactorial q n *
      ((q ^ (((l + m + n : ℕ) : ℤ) * ((s : ℤ) - r)) : kˣ) : k) else 0 := by
  induction j generalizing m n with
  | zero =>
    induction i generalizing l m with
    | zero =>
      rw [wordFE, pow_zero, pow_zero, one_mul, mul_one, h.monomial_a_torus]
      split_ifs with h1
      · obtain ⟨rfl, rfl⟩ := h1
        rw [qFactorial_zero, one_mul, one_mul]
      · rfl
    | succ i ih =>
      have h1 : wordFE q (i + 1) s r 0 = F q * wordFE q i s r 0 := by
        rw [wordFE, wordFE, ← mul_assoc, ← mul_assoc, ← pow_succ']
      rw [h1, h.left_F_monomial_a, map_smul, LinearMap.smul_apply, ih, smul_eq_mul]
      rcases l with _ | l
      · simp
      · rw [Nat.add_sub_cancel, Nat.cast_succ]
        by_cases h2 : i = l ∧ 0 = n
        · rw [if_pos h2, if_pos (by omega), qFactorial_succ,
            show l + (m + 1) + n = l + 1 + m + n by omega]
          ring
        · rw [if_neg h2, if_neg (by omega), mul_zero]
  | succ j ih =>
    have h1 : wordFE q i s r (j + 1) = wordFE q i s r j * E q := by
      rw [wordFE, wordFE, mul_assoc _ (E q ^ j), ← pow_succ]
    rw [h1, h.right_E_monomial_a, map_smul, LinearMap.smul_apply, ih, smul_eq_mul]
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, Nat.cast_succ]
      by_cases h2 : i = l ∧ j = n
      · rw [if_pos h2, if_pos (by omega), qFactorial_succ,
          show l + (m + 1) + n = l + m + (n + 1) by omega]
        ring
      · rw [if_neg h2, if_neg (by omega), mul_zero]

/-- The value of `c ^ l d ^ m b ^ n` at `E ^ j (K ^ s K⁻¹ ^ r) F ^ i` is zero unless `i = l` and
`j = n`, and then it is `[l]! [n]! q ^ (-(l + m + n) (s - r))`. -/
theorem monomial_d_wordEF (l m n j s r i : ℕ) : Ψ (c ^ l * d ^ m * b ^ n) (wordEF q j s r i) =
    if i = l ∧ j = n then qFactorial q l * qFactorial q n *
      ((q ^ (-((l + m + n : ℕ) : ℤ) * ((s : ℤ) - r)) : kˣ) : k) else 0 := by
  induction i generalizing l m with
  | zero =>
    induction j generalizing m n with
    | zero =>
      rw [wordEF, pow_zero, pow_zero, one_mul, mul_one, h.monomial_d_torus]
      split_ifs with h1
      · obtain ⟨rfl, rfl⟩ := h1
        rw [qFactorial_zero, one_mul, one_mul]
      · rfl
    | succ j ih =>
      have h1 : wordEF q (j + 1) s r 0 = E q * wordEF q j s r 0 := by
        rw [wordEF, wordEF, ← mul_assoc, ← mul_assoc, ← pow_succ']
      rw [h1, h.left_E_monomial_d, map_smul, LinearMap.smul_apply, ih, smul_eq_mul]
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel, Nat.cast_succ]
        by_cases h2 : 0 = l ∧ j = n
        · rw [if_pos h2, if_pos (by omega), qFactorial_succ,
            show l + (m + 1) + n = l + m + (n + 1) by omega]
          ring
        · rw [if_neg h2, if_neg (by omega), mul_zero]
  | succ i ih =>
    have h1 : wordEF q j s r (i + 1) = wordEF q j s r i * F q := by
      rw [wordEF, wordEF, mul_assoc _ (F q ^ i), ← pow_succ]
    rw [h1, h.right_F_monomial_d, map_smul, LinearMap.smul_apply, ih, smul_eq_mul]
    rcases l with _ | l
    · simp
    · rw [Nat.add_sub_cancel, Nat.cast_succ]
      by_cases h2 : i = l ∧ j = n
      · rw [if_pos h2, if_pos (by omega), qFactorial_succ,
          show l + (m + 1) + n = l + 1 + m + n by omega]
        ring
      · rw [if_neg h2, if_neg (by omega), mul_zero]

end IsPairing

end ComparisonTheorems.KashiwaraBasis
