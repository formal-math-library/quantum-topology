import Canon.Algebra.Lie.UniversalEnveloping.Symmetrization
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.NoncommRing
import Canon.LinearAlgebra.SymmetricAlgebra.Completion

noncomputable section

open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra.Sanity

open UniversalEnvelopingAlgebra

variable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

section Symmetrization

variable [Algebra ℚ R]

/-- The symmetrization on a pure tensor is the symmetrized product. -/
theorem symmetrizationTensor_tprod (n : ℕ) (v : Fin n → L) :
    symmetrizationTensor R L (TensorAlgebra.tprod R L n v) = symmetrizedProduct R L n v := by
  simp only [symmetrizationTensor, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, TensorAlgebra.toDirectSum_tensorPower_tprod]
  exact (DirectSum.toModule_lof R n _).trans (PiTensorProduct.lift.tprod _)

/-- `χ` on the class of `a ∈ T(g)` is the symmetrization of `a`. -/
theorem symmetrization_algHom (a : TensorAlgebra R L) :
    symmetrization R L (SymmetricAlgebra.algHom R L a) = symmetrizationTensor R L a := by
  have h : (SymmetricAlgebra.lift ((RingCon.mkₐ R (symmetrizationCon R L)).toLinearMap ∘ₗ
      TensorAlgebra.ι R)).comp (SymmetricAlgebra.algHom R L) = RingCon.mkₐ R _ :=
    TensorAlgebra.hom_ext (LinearMap.ext fun x ↦ SymmetricAlgebra.lift_ι_apply
      ((RingCon.mkₐ R (symmetrizationCon R L)).toLinearMap ∘ₗ TensorAlgebra.ι R) x)
  simp only [symmetrization, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, h]
  rfl

/-- On `S¹(g) = g` the PBW map is the identity, `χ(x) = x`. -/
theorem symmetrization_ι (x : L) :
    symmetrization R L (SymmetricAlgebra.ι R L x) = ι R x := by
  have h : TensorAlgebra.tprod R L 1 ![x] = TensorAlgebra.ι R x := by
    simp only [TensorAlgebra.tprod_apply, Matrix.cons_val_fin_one, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one]
  rw [show SymmetricAlgebra.ι R L x = SymmetricAlgebra.algHom R L (TensorAlgebra.ι R x) from rfl,
    ← h, symmetrization_algHom, symmetrizationTensor_tprod]
  simp only [symmetrizedProduct, Nat.factorial_one, Nat.cast_one, inv_one, map_one,
    Finset.univ_unique, Equiv.Perm.default_eq, Finset.sum_singleton, one_smul,
    MultilinearMap.domDomCongr_apply, Equiv.Perm.coe_one, id_eq, Matrix.cons_val_fin_one,
    MultilinearMap.compLinearMap_apply, LieHom.coe_toLinearMap, ι_apply,
    MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one]

/-- `χ(xⁿ) = xⁿ` for `x ∈ g`: the symmetrization of `n` equal factors, with the `1/n!`. -/
theorem symmetrization_ι_pow (x : L) (n : ℕ) :
    symmetrization R L (SymmetricAlgebra.ι R L x ^ n) = ι R x ^ n := by
  have h : SymmetricAlgebra.ι R L x ^ n =
      SymmetricAlgebra.algHom R L (TensorAlgebra.tprod R L n fun _ ↦ x) := by
    rw [TensorAlgebra.tprod_apply, List.ofFn_const, List.prod_replicate, map_pow]
    rfl
  rw [h, symmetrization_algHom, symmetrizationTensor_tprod]
  simp only [symmetrizedProduct, _root_.smul_apply, _root_.sum_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, LieHom.coe_toLinearMap, List.ofFn_const,
    List.prod_replicate, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_smul]

/-- `2 χ(x y) = x y + y x` for `x, y ∈ g`: `χ` is the symmetrization, not the ordered product, so
`χ(x) χ(y) - χ(x y) = ½ ⁅x, y⁆` and `χ` is not multiplicative for non-abelian `g`. -/
theorem two_nsmul_symmetrization_ι_mul (x y : L) :
    2 • symmetrization R L (SymmetricAlgebra.ι R L x * SymmetricAlgebra.ι R L y) =
      ι R x * ι R y + ι R y * ι R x := by
  have e₁ : SymmetricAlgebra.ι R L (x + y) ^ 2 = SymmetricAlgebra.ι R L x ^ 2 +
      2 • (SymmetricAlgebra.ι R L x * SymmetricAlgebra.ι R L y) + SymmetricAlgebra.ι R L y ^ 2 := by
    rw [map_add]; ring
  have e₂ := symmetrization_ι_pow R L (x + y) 2
  rw [e₁, map_add, map_add, map_nsmul, symmetrization_ι_pow, symmetrization_ι_pow, map_add] at e₂
  have e₃ : (ι R x + ι R y) ^ 2 = ι R x ^ 2 + (ι R x * ι R y + ι R y * ι R x) + ι R y ^ 2 := by
    noncomm_ring
  exact add_left_cancel (add_right_cancel (e₂.trans e₃))

/-- The empty monomial goes to `1`: `χ(1) = 1`. -/
theorem symmetrization_one : symmetrization R L 1 = 1 := by
  simpa only [pow_zero] using symmetrization_ι_pow R L (0 : L) 0

/-- The formula of the source on every monomial:
`χ(x₁ ⋯ xₙ) = 1/n! ∑_{σ ∈ Sₙ} x_{σ 1} ⋯ x_{σ n}`, the products on the right taken in `U(g)`. -/
theorem symmetrization_prod (n : ℕ) (x : Fin n → L) :
    symmetrization R L (List.ofFn fun i ↦ SymmetricAlgebra.ι R L (x i)).prod =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin n), (List.ofFn fun i ↦ ι R (x (σ i))).prod := by
  have h : (List.ofFn fun i ↦ SymmetricAlgebra.ι R L (x i)).prod =
      SymmetricAlgebra.algHom R L (TensorAlgebra.tprod R L n x) := by
    rw [TensorAlgebra.tprod_apply, map_list_prod, List.map_ofFn]
    rfl
  rw [h, symmetrization_algHom, symmetrizationTensor_tprod]
  simp only [symmetrizedProduct, _root_.smul_apply, _root_.sum_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, LieHom.coe_toLinearMap]

/-- The commutator with a product is the sum of the products with one factor replaced by
its commutator, `a (b₁ ⋯ bₙ) - (b₁ ⋯ bₙ) a = ∑ₖ b₁ ⋯ (a bₖ - bₖ a) ⋯ bₙ`, in any ring. -/
theorem mul_prod_sub_prod_mul {A : Type*} [Ring A] (a : A) :
    ∀ (n : ℕ) (b : Fin n → A), a * (List.ofFn b).prod - (List.ofFn b).prod * a =
      ∑ k : Fin n, (List.ofFn (Function.update b k (a * b k - b k * a))).prod
  | 0, b => by simp
  | n + 1, b => by
    have ih := mul_prod_sub_prod_mul a n fun i ↦ b i.succ
    have h0 : (List.ofFn (Function.update b 0 (a * b 0 - b 0 * a))).prod =
        (a * b 0 - b 0 * a) * (List.ofFn fun i : Fin n ↦ b i.succ).prod := by
      have e : (fun i : Fin n ↦ Function.update b 0 (a * b 0 - b 0 * a) i.succ) =
          fun i ↦ b i.succ :=
        funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
      rw [List.ofFn_succ, List.prod_cons, Function.update_self, e]
    have hs : ∀ k : Fin n,
        (List.ofFn (Function.update b k.succ (a * b k.succ - b k.succ * a))).prod =
          b 0 * (List.ofFn (Function.update (fun i : Fin n ↦ b i.succ) k
            (a * b k.succ - b k.succ * a))).prod := by
      intro k
      have e : (fun i : Fin n ↦ Function.update b k.succ (a * b k.succ - b k.succ * a) i.succ) =
          Function.update (fun i : Fin n ↦ b i.succ) k (a * b k.succ - b k.succ * a) := by
        funext i
        by_cases h : i = k
        · subst h
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h, Function.update_of_ne fun h' ↦ h (Fin.succ_inj.mp h')]
      rw [List.ofFn_succ, List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero k).symm, e]
    rw [Fin.sum_univ_succ, h0, Finset.sum_congr rfl fun k _ ↦ hs k, ← Finset.mul_sum, ← ih,
      List.ofFn_succ, List.prod_cons]
    noncomm_ring

/-- `χ` commutes with the actions of `g`, on every monomial: the adjoint action of `y ∈ g` on
`S(g)` is the derivation `x₁ ⋯ xₙ ↦ ∑ᵢ x₁ ⋯ ⁅y, xᵢ⁆ ⋯ xₙ`, that on `U(g)` is `u ↦ y u - u y`, and
`χ(∑ᵢ x₁ ⋯ ⁅y, xᵢ⁆ ⋯ xₙ) = y χ(x₁ ⋯ xₙ) - χ(x₁ ⋯ xₙ) y`. -/
theorem symmetrization_lie (n : ℕ) (x : Fin n → L) (y : L) :
    ∑ i : Fin n, symmetrization R L
        (List.ofFn fun j ↦ SymmetricAlgebra.ι R L (Function.update x i ⁅y, x i⁆ j)).prod =
      ι R y * symmetrization R L (List.ofFn fun j ↦ SymmetricAlgebra.ι R L (x j)).prod -
        symmetrization R L (List.ofFn fun j ↦ SymmetricAlgebra.ι R L (x j)).prod * ι R y := by
  have hι : ∀ z : L, ι R y * ι R z - ι R z * ι R y = ι R ⁅y, z⁆ := fun z ↦ by
    rw [LieHom.map_lie, Ring.lie_def]
  have hterm : ∀ (σ : Equiv.Perm (Fin n)) (k : Fin n),
      (List.ofFn fun j ↦ ι R (Function.update x (σ k) ⁅y, x (σ k)⁆ (σ j))).prod =
        (List.ofFn (Function.update (fun j ↦ ι R (x (σ j))) k
          (ι R y * ι R (x (σ k)) - ι R (x (σ k)) * ι R y))).prod := by
    intro σ k
    have e : (fun j ↦ ι R (Function.update x (σ k) ⁅y, x (σ k)⁆ (σ j))) =
        Function.update (fun j ↦ ι R (x (σ j))) k
          (ι R y * ι R (x (σ k)) - ι R (x (σ k)) * ι R y) := by
      funext j
      by_cases h : j = k
      · subst h
        rw [Function.update_self, Function.update_self, hι]
      · rw [Function.update_of_ne h, Function.update_of_ne fun h' ↦ h (σ.injective h')]
    rw [e]
  simp only [symmetrization_prod]
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← Finset.smul_sum, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [mul_prod_sub_prod_mul, ← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun k _ ↦ hterm σ k

/-- For the Lie algebra `gl₂(ℚ)` of `2 × 2` matrices the map `χ` is not multiplicative:
`χ(x y) ≠ χ(x) χ(y)` for the matrix units `x = E₁₂`, `y = E₂₁`, because `⁅x, y⁆ = E₁₁ - E₂₂ ≠ 0`
survives in `U(gl₂)`. The ordered product `x₁ ⋯ xₙ ↦ x₁ ⋯ xₙ` would be multiplicative here. -/
theorem symmetrization_not_multiplicative :
    symmetrization ℚ (Matrix (Fin 2) (Fin 2) ℚ)
        (SymmetricAlgebra.ι ℚ _ !![0, 1; 0, 0] * SymmetricAlgebra.ι ℚ _ !![0, 0; 1, 0]) ≠
      symmetrization ℚ (Matrix (Fin 2) (Fin 2) ℚ) (SymmetricAlgebra.ι ℚ _ !![0, 1; 0, 0]) *
        symmetrization ℚ (Matrix (Fin 2) (Fin 2) ℚ) (SymmetricAlgebra.ι ℚ _ !![0, 0; 1, 0]) := by
  intro h
  set x : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0] with hx
  set y : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0] with hy
  have h2 := two_nsmul_symmetrization_ι_mul ℚ (Matrix (Fin 2) (Fin 2) ℚ) x y
  rw [h, symmetrization_ι, symmetrization_ι, two_nsmul] at h2
  have h3 : ι ℚ x * ι ℚ y = ι ℚ y * ι ℚ x := add_left_cancel h2
  have h4 := congrArg (lift ℚ (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ))
    h3
  simp only [map_mul, lift_ι_apply, LieHom.id_apply] at h4
  have h5 := congrFun (congrFun h4 0) 0
  simp [hx, hy, Matrix.mul_apply, Fin.sum_univ_two] at h5

end Symmetrization

/-- `δ₂(x) = x ⊗ 1 + 1 ⊗ x` for `x ∈ g`: both slots, i.e. the coproduct of `U(g)`. -/
theorem iteratedDiagonal_two_ι (x : L) :
    iteratedDiagonal R L 2 (ι R x) =
      PiTensorProduct.tprod R ![ι R x, 1] + PiTensorProduct.tprod R ![1, ι R x] := by
  simp only [iteratedDiagonal, lift_ι_apply, LieHom.coe_mk,
    Fin.sum_univ_two, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
  congr 2 <;> funext k <;> fin_cases k <;>
    simp only [Fin.isValue, ι_apply, Fin.zero_eta, Fin.mk_one, ne_eq, one_ne_zero, zero_ne_one,
      not_false_eq_true, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Degenerate case `p = 0`: `δ₀(x) = 0` for `x ∈ g` (`δ₀` is the counit `U(g) → R`). -/
theorem iteratedDiagonal_zero_ι (x : L) : iteratedDiagonal R L 0 (ι R x) = 0 := by
  simp only [iteratedDiagonal, Finset.univ_eq_empty, ι_apply,
    PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply, Finset.sum_empty, lift_ι_apply',
    LieHom.coe_mk]

/-- `μ₂(a ⊗ b) = a b`, in this order, for all `a, b ∈ U(g)`. -/
theorem iteratedMul_two_tprod (a b : UniversalEnvelopingAlgebra R L) :
    iteratedMul R L 2 (PiTensorProduct.tprod R ![a, b]) = a * b := by
  simp only [iteratedMul, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebraFin_apply,
    List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]

/-- Degenerate case `p = 0`: `μ₀` sends the empty tensor `1 ∈ U(g)^{⊗ 0} = R` to `1`. -/
theorem iteratedMul_zero :
    iteratedMul R L 0 (PiTensorProduct.tprod R ![]) = 1 := by
  simp only [iteratedMul, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebraFin_apply,
    List.ofFn_zero, List.prod_nil]

/-- `μ₂ (δ₂ x) = 2 x` for `x ∈ g`. -/
theorem iteratedMul_iteratedDiagonal_two_ι (x : L) :
    iteratedMul R L 2 (iteratedDiagonal R L 2 (ι R x)) = 2 • ι R x := by
  rw [iteratedDiagonal_two_ι, map_add, iteratedMul_two_tprod, iteratedMul_two_tprod, mul_one,
    one_mul, two_nsmul]

end UniversalEnvelopingAlgebra.Sanity

namespace HopfAlgebra.Sanity

/-- On the group algebra `R[G]` (antipode `g ↦ g⁻¹`) the left dual of the regular module is the
contragredient: `(g · f)(v) = f(g⁻¹ v)`. -/
theorem leftDualRep_single {R G : Type*} [CommRing R] [Group G] (g : G)
    (f : Module.Dual R (MonoidAlgebra R G)) (v : MonoidAlgebra R G) :
    leftDualRep R (MonoidAlgebra R G) (MonoidAlgebra.single g (1 : R) : MonoidAlgebra R G) f v =
      f (MonoidAlgebra.single g⁻¹ (1 : R) * v) := by
  simp only [leftDualRep, transposeRep, AlgHom.ofLinearMap_apply, LinearMap.coe_comp,
    AlgHom.coe_toLinearMap, Function.comp_apply, MonoidAlgebra.antipode_single,
    CommSemiring.antipode_eq_id, LinearMap.id_coe, id_eq, Module.Dual.transpose_apply,
    Algebra.lsmul_coe, smul_eq_mul]

variable {R A V : Type*} [CommRing R] [Ring A] [HopfAlgebra R A] [AddCommGroup V] [Module R V]
  [Module A V] [IsScalarTower R A V]

/-- The right dual undoes the antipode: `(S(a) · f)(v) = f(a v)` on `V°`. -/
theorem rightDualRep_antipode (hS : Function.Bijective (antipode R (A := A))) (a : A)
    (f : Module.Dual R V) (v : V) :
    rightDualRep R V hS (antipode R a) f v = f (a • v) := by
  simp only [rightDualRep, transposeRep, AlgHom.ofLinearMap_apply, LinearMap.coe_comp,
    AlgHom.coe_toLinearMap, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.ofBijective_symm_apply_apply, Module.Dual.transpose_apply, Algebra.lsmul_coe]

/-- Left and right duals differ by `S²`: `ρ_{V*}(a) = ρ_{V°}(S² a)`. -/
theorem leftDualRep_eq_rightDualRep (hS : Function.Bijective (antipode R (A := A))) (a : A) :
    leftDualRep R V a = rightDualRep R V hS (antipode R (antipode R a)) := by
  ext f v
  simp only [leftDualRep, transposeRep, AlgHom.ofLinearMap_apply, LinearMap.coe_comp,
    AlgHom.coe_toLinearMap, Function.comp_apply, Module.Dual.transpose_apply, Algebra.lsmul_coe,
    rightDualRep, LinearEquiv.coe_coe, LinearEquiv.ofBijective_symm_apply_apply]

end HopfAlgebra.Sanity

namespace UniversalEnvelopingAlgebra.Sanity

open UniversalEnvelopingAlgebra

section Agreement

variable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Agreement: Mathlib's `LieHom` is the source's notion, a linear map preserving the bracket: a
linear map `f : L → L'` underlies a Lie homomorphism iff `f ⁅x, y⁆ = ⁅f x, f y⁆` for all `x, y`.
Catalogue: qt-def-lie-algebra-homomorphism. -/
theorem lieHom_agreement {L' : Type*} [LieRing L'] [LieAlgebra R L'] (f : L →ₗ[R] L') :
    (∃ φ : LieHom R L L', (φ : L →ₗ[R] L') = f) ↔ ∀ x y : L, f ⁅x, y⁆ = ⁅f x, f y⁆ := by
  constructor
  · rintro ⟨φ, rfl⟩ x y
    exact φ.map_lie x y
  · intro h
    exact ⟨{ f with map_lie' := fun {x y} ↦ h x y }, rfl⟩

/-- Agreement (`n = 1`): Mathlib's model `ι : L → U(L)` satisfies the universal
property `LieHom.IsUniversalEnveloping`: every Lie homomorphism `φ : L → B` into an associative
algebra factors as `ψ ∘ ι` through a unique algebra map `ψ : U(L) → B`, namely `lift R φ`.
Catalogue: qt-con-universal-enveloping-algebra. -/
theorem isUniversalEnveloping_agreement :
    LieHom.IsUniversalEnveloping (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L) := by
  intro B _ _ φ
  refine ⟨lift R φ, (lift R).symm_apply_apply φ, fun ψ hψ ↦ ?_⟩
  exact (lift R).symm_apply_eq.mp hψ

end Agreement

section CompletedAgreement

variable (R : Type*) {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Agreement: `CompletedSymmetricAlgebra R V` is the source's `Ŝ(V)`: its coproduct extends that
of `S(V)`, `Δ(v) = v ⊗ 1 + 1 ⊗ v` (as `(v, 0) + (0, v)` in `Ŝ(V × V) = Ŝ(V) ⊗̂ Ŝ(V)`); its counit
extends that of `S(V)` (the constant term); and its elements are power series, not polynomials:
`1 - v` is a unit for `v ∈ V`, with inverse `∑ vᵏ`.
Catalogue: qt-con-completed-symmetric-algebra. -/
theorem completedSymmetricAlgebra_agreement (v : V) (y : SymmetricAlgebra R V) :
    CompletedSymmetricAlgebra.comul R
        (AdicCompletion.of _ _ (SymmetricAlgebra.ι R V v) : CompletedSymmetricAlgebra R V) =
      AdicCompletion.of _ _ (SymmetricAlgebra.ι R (V × V) (v, 0)) +
        AdicCompletion.of _ _ (SymmetricAlgebra.ι R (V × V) (0, v)) ∧
    CompletedSymmetricAlgebra.counit R
        (AdicCompletion.of _ _ y : CompletedSymmetricAlgebra R V) =
      SymmetricAlgebra.algebraMapInv y ∧
    IsUnit (1 - algebraMap (SymmetricAlgebra R V) (CompletedSymmetricAlgebra R V)
      (SymmetricAlgebra.ι R V v)) := by
  refine ⟨?_, AdicCompletion.kerProj_of _ y, ?_⟩
  · have hmap : ∀ (n : ℕ) (z : SymmetricAlgebra R V),
        AdicCompletion.evalₐ _ n (CompletedSymmetricAlgebra.map R
          (LinearMap.inl R V V + LinearMap.inr R V V) (AdicCompletion.of _ _ z)) =
        Ideal.Quotient.mk _ (SymmetricAlgebra.lift
          (SymmetricAlgebra.ι R (V × V) ∘ₗ (LinearMap.inl R V V + LinearMap.inr R V V)) z) := by
      intro n z
      rw [CompletedSymmetricAlgebra.map, AdicCompletion.evalₐ_liftAlgHom]
      · simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
          AdicCompletion.evalₐ_of, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]
      · intro m n hle
        refine AlgHom.ext fun x ↦ ?_
        obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ n x)
        have hm : AdicCompletion.evalₐ _ m x = Ideal.Quotient.mk _ y := by
          rw [← Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right hle), hy,
            ← AdicCompletion.factor_eval_eq_evalₐ _ x (le_of_eq (Ideal.mul_top _)),
            ← AdicCompletion.factor_eval_eq_evalₐ _ x (le_of_eq (Ideal.mul_top _)),
            AdicCompletion.eval_apply, AdicCompletion.eval_apply,
            ← AdicCompletion.transitionMap_comp_eval_apply _ _ hle x]
          induction x.1 n using Submodule.Quotient.induction_on with
          | H y => rfl
        simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, ← hy, hm,
          Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.factorₐ_apply,
          Ideal.Quotient.factor_mk]
    refine AdicCompletion.ext_evalₐ fun n ↦ ?_
    rw [CompletedSymmetricAlgebra.comul, hmap, map_add, AdicCompletion.evalₐ_of,
      AdicCompletion.evalₐ_of, ← map_add, ← map_add, SymmetricAlgebra.lift_ι_apply]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, LinearMap.coe_inl,
      LinearMap.coe_inr, Prod.mk_add_mk, add_zero, zero_add]
  · let I := RingHom.ker (SymmetricAlgebra.algebraMapInv (R := R) (M := V))
    have hpow : ∀ n, SymmetricAlgebra.ι R V v ^ n ∈ I ^ n := fun n ↦
      Ideal.pow_mem_pow (by simp only [RingHom.mem_ker, SymmetricAlgebra.algebraMapInv_ι, I]) n
    let f : AdicCompletion.AdicCauchySequence I (SymmetricAlgebra R V) :=
      AdicCompletion.AdicCauchySequence.mk I _
        (fun n ↦ ∑ k ∈ Finset.range n, SymmetricAlgebra.ι R V v ^ k) fun n ↦ by
          rw [SModEq.sub_mem, Finset.sum_range_succ, sub_add_cancel_left, neg_mem_iff,
            smul_eq_mul, Ideal.mul_top]
          exact hpow n
    refine isUnit_iff_exists_inv.mpr
      ⟨AdicCompletion.mkₐ I f, AdicCompletion.ext_evalₐ fun n ↦ ?_⟩
    have hf : f.val n = ∑ k ∈ Finset.range n, SymmetricAlgebra.ι R V v ^ k := rfl
    have key : (1 - SymmetricAlgebra.ι R V v) *
        (∑ k ∈ Finset.range n, SymmetricAlgebra.ι R V v ^ k) - 1 ∈ I ^ n := by
      rw [mul_neg_geom_sum, sub_sub_cancel_left, neg_mem_iff]
      exact hpow n
    have hq := Ideal.Quotient.eq.mpr key
    rw [map_mul, map_sub, map_one] at hq
    simp only [map_mul, map_sub, map_one]
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_mkₐ, hf,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact hq

end CompletedAgreement

end UniversalEnvelopingAlgebra.Sanity
