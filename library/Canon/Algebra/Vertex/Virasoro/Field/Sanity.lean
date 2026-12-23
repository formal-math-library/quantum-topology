/-
Tests for Virasoro fields and their modes.
-/
import Canon.Algebra.Vertex.Virasoro.Field
import Canon.Algebra.Vertex.Virasoro.Basic
import Canon.Lemmas.Lie.PresentationLift
import Canon.Lemmas.Virasoro.DensityField
import Canon.Lemmas.Virasoro.OscillatorField
import Canon.Lemmas.Virasoro.OscillatorPair
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Tests for Virasoro fields and their modes

The stress–energy field of the free boson on the Fock space `ℂ[x₁, x₂, …]` is a Virasoro field of
central charge `1`, and of no other central charge; its modes are the oscillator operators, with
their values on the vacuum.  The same series with its coefficients shifted by one place is not a
Virasoro field.  The zero field has central charge `0` only.  On the tensor product of two Fock
spaces the stress–energy fields of the two factors are a holomorphic and an antiholomorphic
Virasoro field whose modes commute.  The vector fields on the densities on the punctured plane
satisfy the relations with central term `0` but are not the modes of a field.

The modes of a Virasoro field are the coefficients of `T(z) = ∑ L_n z^{-n-2}` and the residues of
`z^{n+1} T(z)`; they satisfy the Virasoro relations, `L_1, L_0, L_{-1}` span a copy of `sl₂`, and
`L_n` lowers the eigenvalue of `L_0` by `n`.  They make the space of states a module over the
Virasoro algebra `VirasoroAlgebra` on which `C` acts as the central charge.  On a space with an
inner product for which `L_n` and `L_{-n}` are adjoint, a highest weight vector of weight `h`
satisfies `‖L_{-n} v‖² = (2 n h + (c / 12) (n³ - n)) ‖v‖²`.
-/

namespace VirasoroFieldSanity

open VertexOperator MvPolynomial Virasoro.Oscillator TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-! ### The modes as coefficients and as residues -/

/-- Property. The expansion `T(z) v = ∑ (L_n v) z^{-n-2}`: the coefficient of `z^k` in `T(z) v` is
`L_{-k-2} v`. -/
theorem coeff_toVertexOperator_apply (T : VirasoroField V) (v : V) (k : ℤ) :
    ((HahnModule.of ℂ).symm (T.toVertexOperator v)).coeff k = T.mode (-k - 2) v := by
  rw [VirasoroField.mode, ncoeff_apply]
  have h : -(-k - 2 + 1) - 1 = k := by ring
  rw [h]
  rfl

/-- Property. The mode `L_n` is the residue at the origin of `z^{n+1} T(z)`: the coefficient of
`z^{-1}` in `z^{n+1} T(z) v` is `L_n v`. -/
theorem mode_apply_eq_residue (T : VirasoroField V) (n : ℤ) (v : V) :
    T.mode n v =
      ((HahnModule.of ℂ).symm
        (HahnSeries.single (n + 1) (1 : ℂ) • T.toVertexOperator v)).coeff (-1) := by
  have h := HahnModule.coeff_single_smul_vadd (r := (1 : ℂ)) (x := T.toVertexOperator v)
    (a := -n - 2) (b := n + 1)
  have e : (n + 1) +ᵥ (-n - 2) = (-1 : ℤ) := by
    rw [vadd_eq_add]
    ring
  rw [e, one_smul, coeff_toVertexOperator_apply] at h
  rw [h]
  congr 2
  ring

/-- Link. The mode is the coefficient `VertexOperator.stressCoeff` of the underlying field. -/
theorem mode_eq_virasoroMode (T : VirasoroField V) (n : ℤ) :
    T.mode n = VertexOperator.stressCoeff T.toVertexOperator n :=
  rfl

/-- Property. The field of a Virasoro field is determined by its modes. -/
theorem toVertexOperator_eq_of_mode_eq (T T' : VirasoroField V) (h : ∀ n, T.mode n = T'.mode n) :
    T.toVertexOperator = T'.toVertexOperator := by
  ext v k
  rw [coeff_toVertexOperator_apply, coeff_toVertexOperator_apply, h]

/-! ### The Virasoro relations -/

/-- Property. The modes satisfy the Virasoro relations
`L_m L_n - L_n L_m = (m - n) L_{m+n} + (c / 12) (m³ - m) δ_{m+n,0}`. -/
theorem mode_mul_sub (T : VirasoroField V) (m n : ℤ) :
    T.mode m * T.mode n - T.mode n * T.mode m =
      ((m - n : ℤ) : ℂ) • T.mode (m + n) +
        (if m + n = 0 then T.centralCharge / 12 * ((m ^ 3 - m : ℤ) : ℂ) else 0) •
          (1 : Module.End ℂ V) :=
  T.ncoeff_mul_sub_ncoeff_mul m n

/-- Property. `L_1 L_{-1} - L_{-1} L_1 = 2 L_0`: no central term. -/
theorem mode_one_mul_mode_neg_one_sub (T : VirasoroField V) :
    T.mode 1 * T.mode (-1) - T.mode (-1) * T.mode 1 = (2 : ℂ) • T.mode 0 := by
  have h := mode_mul_sub T 1 (-1)
  norm_num at h
  exact h

/-- Property. `L_2 L_{-2} - L_{-2} L_2 = 4 L_0 + c / 2`. -/
theorem mode_two_mul_mode_neg_two_sub (T : VirasoroField V) :
    T.mode 2 * T.mode (-2) - T.mode (-2) * T.mode 2 =
      (4 : ℂ) • T.mode 0 + (T.centralCharge / 2) • (1 : Module.End ℂ V) := by
  have h := mode_mul_sub T 2 (-2)
  norm_num at h
  rw [h]
  congr 2
  ring

/-- Property. `L_0 L_n - L_n L_0 = -n L_n`. -/
theorem mode_zero_mul_mode_sub (T : VirasoroField V) (n : ℤ) :
    T.mode 0 * T.mode n - T.mode n * T.mode 0 = (-(n : ℂ)) • T.mode n := by
  have h := mode_mul_sub T 0 n
  simp only [zero_add, zero_sub, Int.cast_neg] at h
  rw [h]
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [if_neg hn, zero_smul, add_zero]

/-- Property. The mode `L_n` lowers the eigenvalue of `L_0` by `n`: if `L_0 v = h v`, then
`L_0 (L_n v) = (h - n) L_n v`. -/
theorem mode_zero_apply_mode_apply (T : VirasoroField V) (n : ℤ) {v : V} {h : ℂ}
    (hv : T.mode 0 v = h • v) : T.mode 0 (T.mode n v) = (h - n) • T.mode n v := by
  have h1 := congrArg (fun A : Module.End ℂ V => A v) (mode_zero_mul_mode_sub T n)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hv, map_smul] at h1
  rw [sub_eq_iff_eq_add.mp h1, sub_smul, neg_smul]
  abel

/-- Property. The central charge of a Virasoro field on a space other than `0` is determined by
the field. -/
theorem centralCharge_eq_of_toVertexOperator_eq [Nontrivial V] (T T' : VirasoroField V)
    (h : T.toVertexOperator = T'.toVertexOperator) : T.centralCharge = T'.centralCharge := by
  have h1 := mode_two_mul_mode_neg_two_sub T
  have h2 := mode_two_mul_mode_neg_two_sub T'
  simp only [VirasoroField.mode, h] at h1
  simp only [VirasoroField.mode] at h2
  rw [h1] at h2
  have h3 : (T.centralCharge / 2) • (1 : Module.End ℂ V) =
      (T'.centralCharge / 2) • (1 : Module.End ℂ V) := add_left_cancel h2
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h4 := congrArg (fun A : Module.End ℂ V => A v) h3
  simp only [LinearMap.smul_apply, Module.End.one_apply] at h4
  have h5 := smul_left_injective ℂ hv h4
  linear_combination 2 * h5

/-! ### The zero field -/

/-- Example. The zero field is a Virasoro field of central charge `0`. -/
theorem exists_toVertexOperator_eq_zero :
    ∃ T : VirasoroField V, T.toVertexOperator = 0 ∧ T.centralCharge = 0 :=
  ⟨⟨0, 0, fun m n => by simp⟩, rfl, rfl⟩

/-- Non-example. On a space other than `0` the zero field is a Virasoro field of no central charge
other than `0`. -/
theorem centralCharge_eq_zero_of_toVertexOperator_eq_zero [Nontrivial V] (T : VirasoroField V)
    (h : T.toVertexOperator = 0) : T.centralCharge = 0 := by
  obtain ⟨T', hT', hc⟩ := exists_toVertexOperator_eq_zero (V := V)
  rw [← hc]
  exact centralCharge_eq_of_toVertexOperator_eq T T' (h.trans hT'.symm)

/-! ### The free boson -/

/-- The stress–energy field of the free boson with momentum `μ`, a Virasoro field of central
charge `1` on the Fock space. -/
noncomputable def freeBoson (μ : ℂ) : VirasoroField Fock :=
  ⟨field μ, 1, ncoeff_field_mul_sub μ⟩

/-- Value. The modes of the stress–energy field of the free boson are the oscillator
operators. -/
theorem freeBoson_mode (μ : ℂ) (n : ℤ) : (freeBoson μ).mode n = L μ n :=
  ncoeff_field μ n

/-- Example. The free boson: a Virasoro field of central charge `1` whose modes are the
oscillator operators `L μ n`. -/
theorem exists_centralCharge_eq_one_and_mode_eq (μ : ℂ) :
    ∃ T : VirasoroField Fock, T.centralCharge = 1 ∧ ∀ n, T.mode n = L μ n :=
  ⟨freeBoson μ, rfl, freeBoson_mode μ⟩

/-- Value. A Virasoro field whose modes are the oscillator operators has central charge `1`. -/
theorem centralCharge_eq_one_of_mode_eq (μ : ℂ) (T : VirasoroField Fock)
    (h : ∀ n, T.mode n = L μ n) : T.centralCharge = 1 := by
  exact centralCharge_eq_of_toVertexOperator_eq T (freeBoson μ)
    (toVertexOperator_eq_of_mode_eq _ _ fun n => (h n).trans (freeBoson_mode μ n).symm)

/-- Value. `L_0` multiplies the vacuum of momentum `μ` by `μ² / 2`. -/
theorem freeBoson_mode_zero_apply_one (μ : ℂ) :
    (freeBoson μ).mode 0 1 = (μ ^ 2 / 2) • (1 : Fock) := by
  rw [freeBoson_mode, L_zero_apply_one]

/-- Value. The modes `L_n` with `n > 0` kill the vacuum. -/
theorem freeBoson_mode_apply_one_of_pos (μ : ℂ) {n : ℤ} (hn : 0 < n) :
    (freeBoson μ).mode n 1 = 0 := by
  rw [freeBoson_mode, L_apply_one_of_pos μ hn]

/-- Value. `L_{-1}` sends the vacuum of momentum `μ` to `μ x₁`; it kills the vacuum exactly when
`μ = 0`. -/
theorem freeBoson_mode_neg_one_apply_one (μ : ℂ) :
    (freeBoson μ).mode (-1) 1 = μ • (X 0 : Fock) := by
  rw [freeBoson_mode, L_neg_one_apply_one]

/-- Value. `L_1 x₂ = x₁` and `L_2 x₂ = μ`: the modes `L_1` and `L_2` differ. -/
theorem freeBoson_mode_apply_X_one (μ : ℂ) :
    (freeBoson μ).mode 1 (X 1 : Fock) = X 0 ∧ (freeBoson μ).mode 2 (X 1 : Fock) = μ • 1 := by
  have e2 : x 2 = (X 1 : Fock) := by simpa using x_natCast_add_one 1
  have e1 : x 1 = (X 0 : Fock) := by simpa using x_natCast_add_one 0
  constructor
  · have h := L_apply_x_of_pos μ (n := 1) (k := 2) one_pos two_pos
    norm_num at h
    rw [freeBoson_mode, ← e2, h, e1]
  · have h := L_apply_x_of_pos μ (n := 2) (k := 2) two_pos two_pos
    norm_num at h
    rw [freeBoson_mode, ← e2, h]

/-- Non-example. The series `∑ L μ n z^{-n-1}`, the stress–energy field of the free boson with
its coefficients moved by one place, is not a Virasoro field. -/
theorem not_exists_ncoeff_eq_L (μ : ℂ) :
    ¬ ∃ T : VirasoroField Fock, ∀ n, ncoeff T.toVertexOperator n = L μ n := by
  rintro ⟨T, hT⟩
  have h1 := T.ncoeff_mul_sub_ncoeff_mul 1 (-1)
  have h2 := ncoeff_field_mul_sub μ 1 (-1)
  simp only [hT] at h1
  norm_num at h1 h2
  have h3 := ncoeff_field_mul_sub μ 2 0
  rw [ncoeff_field, ncoeff_field, ncoeff_field] at h3
  norm_num at h3
  have h4 : (2 : ℂ) • L μ 1 = (2 : ℂ) • L μ 2 := by rw [← h1, ← h3]
  have h5 : L μ 1 = L μ 2 := smul_right_injective _ (two_ne_zero) h4
  have h6 := (freeBoson_mode_apply_X_one μ).1
  have h7 := (freeBoson_mode_apply_X_one μ).2
  rw [freeBoson_mode] at h6 h7
  rw [h5, h7] at h6
  have h8 := congrArg (MvPolynomial.coeff (Finsupp.single 0 1)) h6
  have hne : (0 : ℕ →₀ ℕ) ≠ Finsupp.single 0 1 := fun h0 => by
    have := congrArg (fun g : ℕ →₀ ℕ => g 0) h0
    simp at this
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_one, if_neg hne, smul_zero,
    MvPolynomial.coeff_X, if_pos rfl] at h8
  exact zero_ne_one h8

/-! ### Both chiralities -/

/-- The holomorphic stress–energy field `T(z) ⊗ 1` of the free boson with both chiralities, on the
tensor product of two Fock spaces; `μ` is the momentum of the first factor. -/
noncomputable def freeBosonLeft (μ : ℂ) : VirasoroField (Fock ⊗[ℂ] Fock) :=
  ⟨fieldLeft μ, 1, ncoeff_fieldLeft_mul_sub μ⟩

/-- The antiholomorphic stress–energy field `1 ⊗ T(z̄)` of the free boson with both chiralities;
`ν` is the momentum of the second factor. -/
noncomputable def freeBosonRight (ν : ℂ) : VirasoroField (Fock ⊗[ℂ] Fock) :=
  ⟨fieldRight ν, 1, ncoeff_fieldRight_mul_sub ν⟩

/-- Value. The holomorphic modes act on the first factor: `L_n (p ⊗ r) = (L_n p) ⊗ r`. -/
theorem freeBosonLeft_mode_tmul (μ : ℂ) (n : ℤ) (p r : Fock) :
    (freeBosonLeft μ).mode n (p ⊗ₜ[ℂ] r) = L μ n p ⊗ₜ[ℂ] r := by
  change ncoeff (fieldLeft μ) (n + 1) (p ⊗ₜ[ℂ] r) = _
  rw [ncoeff_fieldLeft, LinearMap.rTensor_tmul]

/-- Value. The antiholomorphic modes act on the second factor: `L̄_n (p ⊗ r) = p ⊗ (L_n r)`. -/
theorem freeBosonRight_mode_tmul (ν : ℂ) (n : ℤ) (p r : Fock) :
    (freeBosonRight ν).mode n (p ⊗ₜ[ℂ] r) = p ⊗ₜ[ℂ] L ν n r := by
  change ncoeff (fieldRight ν) (n + 1) (p ⊗ₜ[ℂ] r) = _
  rw [ncoeff_fieldRight, LinearMap.lTensor_tmul]

/-- Example. A theory with both chiralities: on the tensor product of two Fock spaces the
holomorphic and the antiholomorphic stress–energy field of the free boson are Virasoro fields of
central charge `1`, and every mode `L_m` of the first commutes with every mode `L̄_n` of the
second. -/
theorem freeBosonLeft_mode_mul_freeBosonRight_mode (μ ν : ℂ) (m n : ℤ) :
    (freeBosonLeft μ).mode m * (freeBosonRight ν).mode n =
      (freeBosonRight ν).mode n * (freeBosonLeft μ).mode m :=
  ncoeff_fieldLeft_mul_ncoeff_fieldRight μ ν m n

/-- Value. On the vacuum with momenta `(μ, ν)` the energy `L_0 + L̄_0` is `(μ² + ν²) / 2` and the
spin `L_0 - L̄_0` is `(μ² - ν²) / 2`. -/
theorem freeBoson_mode_zero_add_sub_apply_one_tmul_one (μ ν : ℂ) :
    ((freeBosonLeft μ).mode 0 + (freeBosonRight ν).mode 0) ((1 : Fock) ⊗ₜ[ℂ] (1 : Fock)) =
        ((μ ^ 2 + ν ^ 2) / 2) • ((1 : Fock) ⊗ₜ[ℂ] (1 : Fock)) ∧
      ((freeBosonLeft μ).mode 0 - (freeBosonRight ν).mode 0) ((1 : Fock) ⊗ₜ[ℂ] (1 : Fock)) =
        ((μ ^ 2 - ν ^ 2) / 2) • ((1 : Fock) ⊗ₜ[ℂ] (1 : Fock)) := by
  simp only [LinearMap.add_apply, LinearMap.sub_apply, freeBosonLeft_mode_tmul,
    freeBosonRight_mode_tmul, L_zero_apply_one]
  constructor
  · rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]
    congr 1
    ring
  · rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul' (ν ^ 2 / 2),
      TensorProduct.smul_tmul' ((μ ^ 2 - ν ^ 2) / 2), ← TensorProduct.sub_tmul, ← sub_smul]
    congr 2
    ring

/-! ### The modes of a field kill each vector from some index on -/

/-- Property. For each vector `v` the modes `L_n v` vanish for all large `n`: the series `T(z) v`
has only finitely many negative powers of `z` below any bound. -/
theorem exists_forall_lt_mode_apply_eq_zero (T : VirasoroField V) (v : V) :
    ∃ N : ℤ, ∀ n : ℤ, N < n → T.mode n v = 0 := by
  refine ⟨-HahnSeries.order ((HahnModule.of ℂ).symm (T.toVertexOperator v)) - 2, fun n hn => ?_⟩
  exact ncoeff_eq_zero_of_lt_order T.toVertexOperator (n + 1) v (by omega)

/-- Non-example. The vector fields `ℓ_m` on the densities on the punctured plane satisfy the
relations of the Virasoro algebra with central term `0`, but they are not the modes of a Virasoro
field: `ℓ_m` does not kill the density `e_{1,0,0}` for any `m`. -/
theorem not_exists_mode_eq_vectorField (h : ℝ) :
    (∀ m n : ℤ, WittDensity.vectorField h m * WittDensity.vectorField h n -
        WittDensity.vectorField h n * WittDensity.vectorField h m =
      ((m - n : ℤ) : ℂ) • WittDensity.vectorField h (m + n)) ∧
    ¬ ∃ T : VirasoroField WittDensity.Space, ∀ n, T.mode n = WittDensity.vectorField h n := by
  refine ⟨WittDensity.vectorField_comm h, ?_⟩
  rintro ⟨T, hT⟩
  obtain ⟨N, hN⟩ := exists_forall_lt_mode_apply_eq_zero T (Finsupp.single (1, 0, 0) 1)
  have h1 := hN (max N 0 + 1) (by omega)
  rw [hT, WittDensity.vectorField_single] at h1
  have h2 := congrArg (fun w : WittDensity.Space => w (1 + (max N 0 + 1), 0, 0)) h1
  simp at h2

/-! ### The module over the Virasoro algebra -/

/-- Link. The modes of a Virasoro field make the space of states a module over the Virasoro
algebra `VirasoroAlgebra`, on which the generator `L n` acts as the mode `L_n` and the central
element `C` as the central charge. -/
theorem exists_lieModule_virasoroAlgebra (T : VirasoroField V) :
    ∃ (_ : LieRingModule VirasoroAlgebra V) (_ : LieModule ℂ VirasoroAlgebra V),
      (∀ (n : ℤ) (v : V), ⁅VirasoroAlgebra.L n, v⁆ = T.mode n v) ∧
        VirasoroAlgebra.HasCentralCharge V T.centralCharge := by
  let f : Option ℤ → Module.End ℂ V := fun o => o.elim (T.centralCharge • 1) T.mode
  have hf : ∀ r ∈ VirasoroAlgebra.relations, FreeLieAlgebra.lift ℂ f r = 0 := by
    rintro r (⟨p, rfl⟩ | ⟨n, rfl⟩)
    · simp only [map_sub, LieHom.map_lie, map_smul, FreeLieAlgebra.lift_of_apply, f,
        Option.elim_some, Option.elim_none, LieRing.of_associative_ring_bracket, mode_mul_sub]
      split_ifs
      · simp only [smul_smul]
        rw [add_sub_cancel_left, sub_eq_zero]
        congr 1
        push_cast
        ring
      · simp
    · simp only [LieHom.map_lie, FreeLieAlgebra.lift_of_apply, f, Option.elim_some,
        Option.elim_none, LieRing.of_associative_ring_bracket]
      simp
  let φ := FreeLieAlgebra.liftQuot VirasoroAlgebra.relations f hf
  refine ⟨LieRingModule.compLieHom V φ, LieModule.compLieHom V φ, fun n v => ?_, fun v => ?_⟩
  · change φ (VirasoroAlgebra.L n) v = T.mode n v
    have : φ (VirasoroAlgebra.L n) = T.mode n :=
      FreeLieAlgebra.liftQuot_mk_of VirasoroAlgebra.relations f hf (some n)
    rw [this]
  · change φ VirasoroAlgebra.C v = T.centralCharge • v
    have : φ VirasoroAlgebra.C = T.centralCharge • (1 : Module.End ℂ V) :=
      FreeLieAlgebra.liftQuot_mk_of VirasoroAlgebra.relations f hf none
    rw [this]
    rfl

/-! ### Unitary theories -/

/-- Property. On a space with an inner product for which `L_n` and `L_{-n}` are adjoint to each
other, a vector `v` with `L_0 v = h v` that the modes `L_n`, `n > 0`, kill satisfies
`‖L_{-n} v‖² = (2 n h + (c / 12) (n³ - n)) ‖v‖²` for `n > 0`. -/
theorem norm_sq_mode_neg_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : VirasoroField H)
    (hT : ∀ (n : ℤ) (v w : H), inner ℂ (T.mode n v) w = inner ℂ v (T.mode (-n) w))
    {v : H} {h : ℂ} (hv0 : T.mode 0 v = h • v) (hv : ∀ n : ℤ, 0 < n → T.mode n v = 0)
    {n : ℤ} (hn : 0 < n) :
    ((‖T.mode (-n) v‖ ^ 2 : ℝ) : ℂ) =
      (2 * n * h + T.centralCharge / 12 * ((n : ℂ) ^ 3 - n)) * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := congrArg (fun A : Module.End ℂ H => A v) (mode_mul_sub T n (-n))
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply, hv n hn, map_zero, sub_zero, add_neg_cancel,
    if_true, hv0] at h1
  have key : ∀ w : H, inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w => by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : inner ℂ (T.mode (-n) v) (T.mode (-n) v) = inner ℂ v (T.mode n (T.mode (-n) v)) := by
    have := hT (-n) v (T.mode (-n) v)
    rwa [neg_neg] at this
  rw [h1, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, key, key] at h2
  rw [h2]
  push_cast
  ring

/-- Property. In the same setting the weight `h` of a nonzero such vector is a real number that
is not negative. -/
theorem weight_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : VirasoroField H)
    (hT : ∀ (n : ℤ) (v w : H), inner ℂ (T.mode n v) w = inner ℂ v (T.mode (-n) w))
    {v : H} {h : ℂ} (hv0 : T.mode 0 v = h • v) (hv : ∀ n : ℤ, 0 < n → T.mode n v = 0)
    (hne : v ≠ 0) : 0 ≤ h.re ∧ h.im = 0 := by
  have h1 := norm_sq_mode_neg_apply T hT hv0 hv one_pos
  have hpos : (0 : ℝ) < ‖v‖ ^ 2 := by positivity
  have h2 : h = ((‖T.mode (-1) v‖ ^ 2 / (2 * ‖v‖ ^ 2) : ℝ) : ℂ) := by
    have hne' : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [Complex.ofReal_div, h1, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp
    push_cast
    ring
  rw [h2]
  exact ⟨by rw [Complex.ofReal_re]; positivity, Complex.ofReal_im _⟩

end VirasoroFieldSanity
