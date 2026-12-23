/-
Homomorphisms from the moduli algebra of SL₂ that send the boundary matrix to one.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.InvariantMultiplication
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiActionRankOne
import Canon.Lemmas.QuantumGroup.LusztigRep.VectorBraid

/-!
# The boundary matrix of `SL₂` away from `q = ± 1`

Let `q = s²` with `q² ≠ 1` and let a homomorphism from the moduli algebra of `SL₂` send the
boundary matrix on the vector representation to `1`.  By the moment map equation the matrices of
the loops commute with `R₂₁ R`, which makes them scalar, and then the exchange of a handle says
that their entries are zero.  So the values of the homomorphism lie in the zero ring.

* `ChainFactorization.SLTwoMoment.rMatrix_one_zero`, `rMatrix_zero_one`: the R-matrix on the vector
  representation.
* `ChainFactorization.SLTwoMoment.one_eq_zero_of_mapMatrix_momentMatrix`: the target is zero.
-/

open TensorProduct QuantumGroup
open QuantumGroup.LusztigRep (tmulCoord tmulCoord_tmul)

noncomputable section

namespace ChainFactorization.SLTwoMoment

section Loops

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {B : Type*} [Ring B] [Algebra ℂ B] (φ : moduliAlgebra D g →ₐ[ℂ] B) (V W : FreeLusztigRep G ℂ q)

/-- The values of a homomorphism at the entries of a matrix. -/
abbrev mapMatrix {M : Type*} [AddCommGroup M] [Module ℂ M] :
    Module.End ℂ M ⊗[ℂ] moduliAlgebra D g →ₐ[ℂ] Module.End ℂ M ⊗[ℂ] B :=
  Algebra.TensorProduct.map (AlgHom.id ℂ _) φ

theorem leftFactor_one {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] : leftFactor W (1 : Module.End ℂ V ⊗[ℂ] B) = 1 :=
  (leftFactor W).toRingHom.map_one

theorem mul_mul_eq_of_conj_eq {M : Type*} [Monoid M] {r o : Mˣ} {x : M}
    (h : r.val * x * r⁻¹.val = o⁻¹.val * x * o.val) : o.val * r.val * x = x * (o.val * r.val) := by
  have h1 := congrArg (fun t => o.val * t * r.val) h
  simpa [mul_assoc] using h1

/-- The boundary matrix goes to `1` when its entries go to those of `1`. -/
theorem mapMatrix_momentMatrix_eq_one
    (h : ∀ ξ, φ (entriesOf (momentMatrix D g V - 1) ξ) = 0) :
    mapMatrix φ (momentMatrix D g V) = 1 := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have h1 : ∀ ξ, φ (entriesOf (momentMatrix D g V - 1) ξ) =
      entriesOf (mapMatrix φ (momentMatrix D g V) - 1) ξ := fun ξ => by
    rw [← entriesOf_map, map_sub, map_one]
  exact sub_eq_zero.1 (eq_of_entriesOf fun ξ => (h1 ξ).symm.trans ((h ξ).trans (by simp)))

/-- `R₂₁ R`, from its factors. -/
theorem mapMatrix_rOpUnit_mul_rUnit :
    mapMatrix φ (rOpUnit D V W).val * mapMatrix φ (rUnit D V W).val =
      (rMatrixOp D V W * rMatrix D V W) ⊗ₜ[ℂ] (1 : B) := by
  simp only [rOpUnit, rUnit, scalarMatrix, mapMatrix, Algebra.TensorProduct.map_tmul, map_one,
    AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- If the boundary matrix goes to `1`, then the matrices of the loops commute with `R₂₁ R`. -/
theorem double_mul_loop (h : mapMatrix φ (momentMatrix D g V) = 1) (l : SurfaceLoop g) :
    (rMatrixOp D V W * rMatrix D V W) ⊗ₜ[ℂ] (1 : B) *
        rightFactor V.obj.V (mapMatrix φ (loopMatrix D g l W)) =
      rightFactor V.obj.V (mapMatrix φ (loopMatrix D g l W)) *
        (rMatrixOp D V W * rMatrix D V W) ⊗ₜ[ℂ] (1 : B) := by
  have h1 := congrArg (mapMatrix φ) (momentMatrix_mul_loopMatrix D V W l).eq
  simp only [map_mul, map_leftFactor, h, leftFactor_one, one_mul, mul_one, pushed, pulled,
    map_rightFactor] at h1
  rw [← mapMatrix_rOpUnit_mul_rUnit φ]
  exact mul_mul_eq_of_conj_eq (r := Units.map (mapMatrix φ).toMonoidHom (rUnit D V W))
    (o := Units.map (mapMatrix φ).toMonoidHom (rOpUnit D V W)) h1

/-- The exchange of a handle for scalar matrices. -/
theorem double_tmul_mul {i : Fin g} {a b : B}
    (ha : mapMatrix φ (loopMatrix D g (.a i) V) = 1 ⊗ₜ a)
    (hb : mapMatrix φ (loopMatrix D g (.b i) W) = 1 ⊗ₜ b) :
    (rMatrixOp D V W * rMatrix D V W) ⊗ₜ[ℂ] (b * a) = 1 ⊗ₜ (a * b) := by
  have h1 := congrArg (mapMatrix φ) (handle_semiconjBy D V W i).2.eq
  simp only [map_mul, map_leftFactor, map_rightFactor, ha, hb, pushed, crossed] at h1
  simp only [rUnit, rOpUnit, Units.inv_mk, scalarMatrix, mapMatrix, leftFactor, rightFactor,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, rMatrix_mul_rMatrixInv] at h1
  have h2 := congrArg (fun t => rMatrixOp D V W ⊗ₜ[ℂ] (1 : B) * t *
    rMatrixOpInv D V W ⊗ₜ[ℂ] (1 : B)) h1
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_assoc,
    (rMatrixOp_mul_rMatrixOpInv_eq D V W).1] at h2
  exact h2.symm

/-- The matrix of a loop goes to an invertible matrix. -/
theorem mapMatrix_loop_mul_inv (l : SurfaceLoop g) :
    mapMatrix φ (loopMatrix D g l V) * mapMatrix φ (loopMatrix D g l.inv V) = 1 ∧
      mapMatrix φ (loopMatrix D g l.inv V) * mapMatrix φ (loopMatrix D g l V) = 1 := by
  rw [← map_mul, ← map_mul, loopMatrix_mul_loopMatrix_inv, loopMatrix_inv_mul_loopMatrix]
  exact ⟨(mapMatrix φ).toRingHom.map_one, (mapMatrix φ).toRingHom.map_one⟩

end Loops

variable (s : ℂˣ)

/-- The vector representation of `SL₂` as an object of finite rank. -/
abbrev vec : FreeLusztigRep ReductiveDatum.sl2 ℂ (s ^ 2) :=
  ⟨LusztigRep.sl2Vector ℂ (s ^ 2), inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ)),
    inferInstanceAs (Module.Free ℂ (Fin 2 → ℂ))⟩

/-- The basis vectors `e₀`, `e₁`. -/
def e (i : Fin 2) : (vec s).obj.V :=
  (Pi.single i 1 : Fin 2 → ℂ)

theorem e_zero_mem : e s 0 ∈ (vec s).obj.weight (1 : ℤ) :=
  LusztigRep.sl2Vector_single_zero_mem ℂ (s ^ 2) 1

theorem e_one_mem : e s 1 ∈ (vec s).obj.weight (-1 : ℤ) :=
  LusztigRep.sl2Vector_single_one_mem ℂ (s ^ 2) 1

/-- The R-matrix on a tensor whose second factor is killed by the higher powers of `E`. -/
theorem rMatrix_tmul (V W : FreeLusztigRep ReductiveDatum.sl2 ℂ (s ^ 2)) {x y : ℤ} {v : V.obj.V}
    {w : W.obj.V} (hv : v ∈ V.obj.weight x) (hw : w ∈ W.obj.weight y)
    (hE : ∀ n, 1 < n →
      W.obj.ρ (RestrictedUq.E ReductiveDatum.sl2.latticeDatum ℂ (s ^ 2) default n) w = 0) :
    rMatrix (LusztigRep.sl2RibbonDatum ℂ s) V W (v ⊗ₜ[ℂ] w) = ((s ^ (-(x * y)) : ℂˣ) : ℂ) •
      (v ⊗ₜ[ℂ] w - (((s ^ 2 : ℂˣ) : ℂ) - (((s ^ 2)⁻¹ : ℂˣ) : ℂ)) •
        (V.obj.ρ (RestrictedUq.F ReductiveDatum.sl2.latticeDatum ℂ (s ^ 2) default 1) v ⊗ₜ[ℂ]
          W.obj.ρ (RestrictedUq.E ReductiveDatum.sl2.latticeDatum ℂ (s ^ 2) default 1) w)) := by
  let op : ℕ → Module.End ℂ (W.obj.V ⊗[ℂ] V.obj.V) := fun n =>
    quasiRTermCoeff ((s ^ 2) ^ ReductiveDatum.sl2.cartan.d default) n • TensorProduct.map
      (W.obj.ρ (RestrictedUq.E ReductiveDatum.sl2.latticeDatum ℂ (s ^ 2) default n))
      (V.obj.ρ (RestrictedUq.F ReductiveDatum.sl2.latticeDatum ℂ (s ^ 2) default n))
  have : Module.Finite ℂ W.obj.V := W.property.1
  have hop : op.HasFiniteSupport :=
    (W.obj.finite_rho_E default).subset fun n hn h0 => hn (by
      change _ • TensorProduct.map _ _ = 0
      rw [h0, TensorProduct.map_zero_left, smul_zero])
  have key : (∑ᶠ n, op n) (w ⊗ₜ[ℂ] v) = op 0 (w ⊗ₜ v) + op 1 (w ⊗ₜ v) := by
    refine (map_finsum (LinearMap.applyₗ (R := ℂ) (w ⊗ₜ[ℂ] v)) hop).trans ?_
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 2) fun n hn => ?_,
      Finset.sum_range_succ, Finset.sum_range_one]
    · rfl
    · rw [Finset.mem_coe, Finset.mem_range]
      by_contra h
      refine hn ?_
      simp only [op, LinearMap.applyₗ_apply_apply, LinearMap.smul_apply, TensorProduct.map_tmul]
      rw [hE n (by omega), TensorProduct.zero_tmul, smul_zero]
  rw [rMatrix, Module.End.mul_apply, diagonalOperator_tmul _ V W hv hw, map_smul,
    quasiOperator_eq_conj, FreeLusztigRep.finsum_flipAction_eq_sum W V isQuasiRMatrix_quasiFamily,
    LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.comm_symm, TensorProduct.comm_tmul]
  refine congrArg₂ (· • ·) ?_ ((congrArg _ key).trans ?_)
  · rw [LusztigRep.sl2RibbonDatum_bicharacter, zpow_neg]
  · have hd : (s ^ 2) ^ ReductiveDatum.sl2.cartan.d default = s ^ 2 := pow_one _
    simp only [op, hd, quasiRTermCoeff_zero, quasiRTermCoeff_one, RestrictedUq.E_zero,
      RestrictedUq.F_zero, map_one, TensorProduct.map_one, LinearMap.smul_apply, one_smul,
      Module.End.one_apply, TensorProduct.map_tmul, map_add, map_neg, map_smul,
      TensorProduct.comm_tmul, neg_smul, sub_eq_add_neg]

theorem E_e_zero {n : ℕ} (hn : n ≠ 0) :
    (vec s).obj.ρ (RestrictedUq.E ReductiveDatum.sl2.latticeDatum ℂ (s ^ 2) default n) (e s 0) = 0 :=
  LusztigRep.sl2Vector_E_single_zero ℂ (s ^ 2) default hn

theorem E_e_one {n : ℕ} (hn : 1 < n) :
    (vec s).obj.ρ (RestrictedUq.E ReductiveDatum.sl2.latticeDatum ℂ (s ^ 2) default n) (e s 1) = 0 := by
  obtain ⟨h0, h1⟩ := LusztigRep.sl2Vector_mem_weight_iff.1
    ((vec s).obj.E_mem default n (-1 : ℤ) (e s 1) (e_one_mem s))
  have hr : n • ReductiveDatum.sl2.root default = (n : ℤ) * 2 := by
    rw [nsmul_eq_mul]
    rfl
  rw [hr] at h0 h1
  funext i
  fin_cases i
  · exact h0 (by omega)
  · exact h1 (by omega)

theorem E_one_e_one :
    (vec s).obj.ρ (RestrictedUq.E ReductiveDatum.sl2.latticeDatum ℂ (s ^ 2) default 1) (e s 1) =
      e s 0 :=
  LusztigRep.sl2Vector_E_single_one ℂ (s ^ 2) default

theorem F_one_e_zero :
    (vec s).obj.ρ (RestrictedUq.F ReductiveDatum.sl2.latticeDatum ℂ (s ^ 2) default 1) (e s 0) =
      e s 1 :=
  LusztigRep.sl2Vector_F_single_zero ℂ (s ^ 2) default

theorem F_one_e_one :
    (vec s).obj.ρ (RestrictedUq.F ReductiveDatum.sl2.latticeDatum ℂ (s ^ 2) default 1) (e s 1) =
      0 :=
  LusztigRep.sl2Vector_F_single_one ℂ (s ^ 2) default

/-- `R (e₁ ⊗ e₀) = s e₁ ⊗ e₀`. -/
theorem rMatrix_one_zero : rMatrix (LusztigRep.sl2RibbonDatum ℂ s) (vec s) (vec s)
    (e s 1 ⊗ₜ[ℂ] e s 0) = (s : ℂ) • (e s 1 ⊗ₜ[ℂ] e s 0) := by
  rw [rMatrix_tmul s _ _ (e_one_mem s) (e_zero_mem s) fun n hn => E_e_zero s (by omega),
    E_e_zero s one_ne_zero, TensorProduct.tmul_zero, smul_zero, sub_zero]
  simp

/-- `R (e_i ⊗ e_i) = s⁻¹ e_i ⊗ e_i`. -/
theorem rMatrix_diag (i : Fin 2) : rMatrix (LusztigRep.sl2RibbonDatum ℂ s) (vec s) (vec s)
    (e s i ⊗ₜ[ℂ] e s i) = ((s⁻¹ : ℂˣ) : ℂ) • (e s i ⊗ₜ[ℂ] e s i) := by
  fin_cases i
  · refine (rMatrix_tmul s _ _ (e_zero_mem s) (e_zero_mem s)
      fun n hn => E_e_zero s (by omega)).trans ?_
    rw [E_e_zero s one_ne_zero, TensorProduct.tmul_zero, smul_zero, sub_zero]
    simp
  · refine (rMatrix_tmul s _ _ (e_one_mem s) (e_one_mem s) fun n hn => E_e_one s hn).trans ?_
    rw [F_one_e_one, TensorProduct.zero_tmul, smul_zero, sub_zero]
    simp

/-- `R (e₀ ⊗ e₁) = s (e₀ ⊗ e₁ - (q - q⁻¹) e₁ ⊗ e₀)`. -/
theorem rMatrix_zero_one : rMatrix (LusztigRep.sl2RibbonDatum ℂ s) (vec s) (vec s)
    (e s 0 ⊗ₜ[ℂ] e s 1) = (s : ℂ) • (e s 0 ⊗ₜ[ℂ] e s 1 -
      (((s ^ 2 : ℂˣ) : ℂ) - (((s ^ 2)⁻¹ : ℂˣ) : ℂ)) • (e s 1 ⊗ₜ[ℂ] e s 0)) := by
  rw [rMatrix_tmul s _ _ (e_zero_mem s) (e_one_mem s) fun n hn => E_e_one s hn,
    F_one_e_zero, E_one_e_one]
  simp

/-- `R₂₁ R (e₁ ⊗ e₀) = q (e₁ ⊗ e₀ - (q - q⁻¹) e₀ ⊗ e₁)`. -/
theorem double_one_zero :
    (rMatrixOp (LusztigRep.sl2RibbonDatum ℂ s) (vec s) (vec s) *
      rMatrix (LusztigRep.sl2RibbonDatum ℂ s) (vec s) (vec s)) (e s 1 ⊗ₜ[ℂ] e s 0) =
        ((s : ℂ) * s) • (e s 1 ⊗ₜ[ℂ] e s 0 -
          (((s ^ 2 : ℂˣ) : ℂ) - (((s ^ 2)⁻¹ : ℂˣ) : ℂ)) • (e s 0 ⊗ₜ[ℂ] e s 1)) := by
  rw [Module.End.mul_apply, rMatrix_one_zero, map_smul, rMatrixOp, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, rMatrix_zero_one, map_smul,
    map_sub, map_smul, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
    smul_smul]

/-- `R₂₁ R (e₁ ⊗ e₁) = q⁻¹ e₁ ⊗ e₁`. -/
theorem double_one_one :
    (rMatrixOp (LusztigRep.sl2RibbonDatum ℂ s) (vec s) (vec s) *
      rMatrix (LusztigRep.sl2RibbonDatum ℂ s) (vec s) (vec s)) (e s 1 ⊗ₜ[ℂ] e s 1) =
        (((s⁻¹ : ℂˣ) : ℂ) * ((s⁻¹ : ℂˣ) : ℂ)) • (e s 1 ⊗ₜ[ℂ] e s 1) := by
  rw [Module.End.mul_apply, rMatrix_diag, map_smul, rMatrixOp, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, rMatrix_diag, map_smul,
    TensorProduct.comm_tmul, smul_smul]

variable {s} {B : Type*} [Ring B] [Algebra ℂ B]

/-- The entry of a matrix at `(i, j)`. -/
def entry (X : Module.End ℂ (vec s).obj.V ⊗[ℂ] B) (i j : Fin 2) : B :=
  entriesOf X ((LinearMap.proj i : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) ∘ₗ LinearMap.applyₗ (R := ℂ) (e s j))

theorem applyMatrix_e (X : Module.End ℂ (vec s).obj.V ⊗[ℂ] B) (j : Fin 2) :
    applyMatrix X (e s j) = e s 0 ⊗ₜ entry X 0 j + e s 1 ⊗ₜ entry X 1 j := by
  induction X using TensorProduct.induction_on with
  | zero => simp [entry]
  | tmul f b =>
    have h : f (e s j) = f (e s j) 0 • e s 0 + f (e s j) 1 • e s 1 :=
      LusztigRep.sl2Vector_eq_add ℂ (f (e s j))
    rw [applyMatrix_tmul, h, TensorProduct.add_tmul, TensorProduct.smul_tmul,
      TensorProduct.smul_tmul]
    simp [entry, entriesOf_tmul]
  | add X Y hX hY =>
    have h : ∀ i, entry (X + Y) i j = entry X i j + entry Y i j := fun i => by
      rw [entry, map_add, LinearMap.add_apply]
      rfl
    rw [map_add, LinearMap.add_apply, hX, hY, h, h, TensorProduct.tmul_add, TensorProduct.tmul_add]
    abel

/-- The coefficient of `e_i ⊗ e_j`. -/
def coordAt (i j : Fin 2) : ((vec s).obj.V ⊗[ℂ] (vec s).obj.V) ⊗[ℂ] B →ₗ[ℂ] B :=
  (TensorProduct.lid ℂ B).toLinearMap ∘ₗ (tmulCoord (k := ℂ) i j).rTensor B

theorem coordAt_tmul (i j a b : Fin 2) (x : B) :
    coordAt i j ((e s a ⊗ₜ[ℂ] e s b) ⊗ₜ[ℂ] x) = if i = a ∧ j = b then x else 0 := by
  have h : tmulCoord i j (e s a ⊗ₜ[ℂ] e s b) = e s a i * e s b j := tmulCoord_tmul i j _ _
  rw [coordAt, LinearMap.comp_apply, LinearMap.rTensor_tmul]
  refine (TensorProduct.lid_tmul _ _).trans ?_
  rw [h, e, e, Pi.single_apply, Pi.single_apply]
  by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj]

theorem applyMatrix_rightFactor_e (X : Module.End ℂ (vec s).obj.V ⊗[ℂ] B) (i j : Fin 2) :
    applyMatrix (rightFactor (vec s).obj.V X) (e s i ⊗ₜ[ℂ] e s j) =
      (e s i ⊗ₜ[ℂ] e s 0) ⊗ₜ entry X 0 j + (e s i ⊗ₜ[ℂ] e s 1) ⊗ₜ entry X 1 j := by
  rw [applyMatrix_rightFactor, applyMatrix_e, TensorProduct.tmul_add, map_add,
    TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul]

theorem sub_inv_ne_zero (hs : s ^ 4 ≠ 1) :
    ((s ^ 2 : ℂˣ) : ℂ) - (((s ^ 2)⁻¹ : ℂˣ) : ℂ) ≠ 0 := fun h => hs <| by
  rw [sub_eq_zero, Units.val_inj, eq_inv_iff_mul_eq_one, ← pow_add] at h
  exact h

/-- **A matrix on the second factor that commutes with `R₂₁ R` is scalar.** -/
theorem exists_eq_scalar (hs : s ^ 4 ≠ 1) {X : Module.End ℂ (vec s).obj.V ⊗[ℂ] B}
    (h : (rMatrixOp (LusztigRep.sl2RibbonDatum ℂ s) (vec s) (vec s) *
        rMatrix (LusztigRep.sl2RibbonDatum ℂ s) (vec s) (vec s)) ⊗ₜ[ℂ] (1 : B) *
          rightFactor (vec s).obj.V X =
      rightFactor (vec s).obj.V X * (rMatrixOp (LusztigRep.sl2RibbonDatum ℂ s) (vec s) (vec s) *
        rMatrix (LusztigRep.sl2RibbonDatum ℂ s) (vec s) (vec s)) ⊗ₜ[ℂ] (1 : B)) :
    ∃ x : B, X = 1 ⊗ₜ x := by
  have h1 := congrArg (fun T => applyMatrix T (e s 1 ⊗ₜ[ℂ] e s 0)) h
  dsimp only at h1
  rw [applyMatrix_const_mul, applyMatrix_mul_const, double_one_zero, map_smul, map_sub, map_smul,
    applyMatrix_rightFactor_e, applyMatrix_rightFactor_e, map_add, LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul, double_one_one, double_one_zero] at h1
  have h2 := fun i j => congrArg (coordAt i j) h1
  simp only [map_add, map_sub, map_smul, TensorProduct.sub_tmul,
    ← TensorProduct.smul_tmul'] at h2
  have h00 := h2 0 0
  have h01 := h2 0 1
  have h11 := h2 1 1
  rw [coordAt_tmul, coordAt_tmul, coordAt_tmul, coordAt_tmul, coordAt_tmul] at h00 h01 h11
  simp only [zero_ne_one, one_ne_zero, and_false, false_and, and_self, if_true, if_false,
    smul_zero, sub_zero, zero_sub, add_zero, zero_add, smul_neg, neg_inj] at h00 h01 h11
  have hs2 : (s : ℂ) * s ≠ 0 := mul_ne_zero s.ne_zero s.ne_zero
  have x01 : entry X 0 1 = 0 :=
    (smul_eq_zero.1 ((smul_eq_zero.1 (neg_eq_zero.1 h00.symm)).resolve_left hs2)).resolve_left
      (sub_inv_ne_zero hs)
  have x00 : entry X 0 0 = entry X 1 1 :=
    smul_right_injective B (sub_inv_ne_zero hs) (smul_right_injective B hs2 h01)
  have x10 : entry X 1 0 = 0 := by
    have h3 : (((s ^ 2 : ℂˣ) : ℂ) - (((s ^ 2)⁻¹ : ℂˣ) : ℂ)) • entry X 1 0 = 0 := by
      rw [sub_smul, sub_eq_zero, pow_two, mul_inv, Units.val_mul, Units.val_mul, h11]
    exact (smul_eq_zero.1 h3).resolve_left (sub_inv_ne_zero hs)
  have : Module.Finite ℂ (vec s).obj.V := (vec s).property.1
  have : Module.Free ℂ (vec s).obj.V := (vec s).property.2
  refine ⟨entry X 0 0, matrix_ext_apply fun v => ?_⟩
  have hv : v = v 0 • e s 0 + v 1 • e s 1 := LusztigRep.sl2Vector_eq_add ℂ v
  rw [hv, map_add, map_smul, map_smul, applyMatrix_e, applyMatrix_e, x01, x10, ← x00]
  simp [TensorProduct.add_tmul, TensorProduct.smul_tmul']

theorem one_tmul_injective {x y : B}
    (h : (1 : Module.End ℂ (vec s).obj.V) ⊗ₜ[ℂ] x = 1 ⊗ₜ y) : x = y := by
  have h1 := congrArg (fun X => entry X 0 0) h
  simpa [entry, entriesOf_tmul, e] using h1

/-- **A homomorphism from the moduli algebra of `SL₂` at `q² ≠ 1` that sends the boundary matrix
to `1` is zero**, as soon as there is a handle. -/
theorem one_eq_zero_of_mapMatrix_momentMatrix {g : ℕ}
    {φ : moduliAlgebra (LusztigRep.sl2RibbonDatum ℂ s) g →ₐ[ℂ] B} (hs : s ^ 4 ≠ 1) (i : Fin g)
    (h : mapMatrix φ (momentMatrix (LusztigRep.sl2RibbonDatum ℂ s) g (vec s)) = 1) :
    (1 : B) = 0 := by
  have hl := fun l => exists_eq_scalar hs (double_mul_loop φ (vec s) (vec s) h l)
  obtain ⟨a, ha⟩ := hl (.a i)
  obtain ⟨a', ha'⟩ := hl (SurfaceLoop.a i).inv
  obtain ⟨b, hb⟩ := hl (.b i)
  obtain ⟨b', hb'⟩ := hl (SurfaceLoop.b i).inv
  have haa : a * a' = 1 := by
    have h1 := (mapMatrix_loop_mul_inv φ (vec s) (.a i)).1
    rw [ha, ha', Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h1
    exact one_tmul_injective h1
  have hbb : b' * b = 1 := by
    have h1 := (mapMatrix_loop_mul_inv φ (vec s) (.b i)).2
    rw [hb, hb', Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h1
    exact one_tmul_injective h1
  have hba : b * a = 0 := by
    have h1 := congrArg (fun T => coordAt 0 1 (applyMatrix T (e s 1 ⊗ₜ[ℂ] e s 0)))
      (double_tmul_mul φ (vec s) (vec s) ha hb)
    dsimp only at h1
    rw [applyMatrix_tmul, applyMatrix_tmul, double_one_zero, Module.End.one_apply, coordAt_tmul,
      ← TensorProduct.smul_tmul', TensorProduct.sub_tmul, ← TensorProduct.smul_tmul', map_smul,
      map_sub, map_smul, coordAt_tmul, coordAt_tmul] at h1
    simp only [zero_ne_one, one_ne_zero, and_self, if_true, if_false, zero_sub, smul_neg] at h1
    exact (smul_eq_zero.1 ((smul_eq_zero.1 (neg_eq_zero.1 h1)).resolve_left
      (mul_ne_zero s.ne_zero s.ne_zero))).resolve_left (sub_inv_ne_zero hs)
  calc (1 : B) = b' * b * (a * a') := by rw [haa, hbb, one_mul]
    _ = b' * (b * a) * a' := by simp only [mul_assoc]
    _ = 0 := by rw [hba, mul_zero, zero_mul]

end ChainFactorization.SLTwoMoment

end
