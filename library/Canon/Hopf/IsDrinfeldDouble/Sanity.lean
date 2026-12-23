/-
Tests for Drinfeld doubles characterised by their embeddings and their R-matrix.
-/
import Canon.Hopf.IsDrinfeldDouble
import Canon.Hopf.QuantumDouble.Sanity

/-!
# Tests for `HopfAlgebra.IsDrinfeldDouble`

* The quantum double `Hopf.quantumDouble k A` is a Drinfeld double of `A`; a double exists for
  every `A`, for instance for group algebras and for Sweedler's Hopf algebra, whose double is
  not commutative in `A` and `A°`.
* In every double both morphisms are injective, the dimension is `(dim A)²`, the coproduct of
  the dual is reversed, `R` is the sum over every basis, `R` is invertible, and the commutation
  rule `∑ iA a₁ * iDual (f (a₂ ·)) = ∑ iDual (f (· a₁)) * iA a₂` holds.
* Non-examples: `A` itself is not its double when `dim A > 1`, and the trivial two-tensor is
  not the R-matrix of a double.
-/

namespace HopfAlgebra.IsDrinfeldDoubleSanity

open scoped TensorProduct

open Hopf Hopf.DrinfeldDouble

section QuantumDouble

variable (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

/-- The inclusion of `A` in the quantum double. -/
noncomputable def inA : A →ₐc[k] DrinfeldDouble k A :=
  BialgHom.ofAlgHom
    (AlgHom.ofLinearMap (inr k A) (Hopf.DrinfeldDouble.inr_one k A)
      fun a b => (inr_mul_inr k A a b).symm)
    (AlgHom.ext fun a => DrinfeldDoubleHopfAlgebraSanity.counit_inr k A a)
    (AlgHom.ext fun a => (DrinfeldDoubleHopfAlgebraSanity.comul_inr k A a).symm)

/-- The inclusion of `A°` in the quantum double. -/
noncomputable def inDual : Cop k (Hopf.Dual k A) →ₐc[k] DrinfeldDouble k A :=
  BialgHom.ofAlgHom
    (AlgHom.ofLinearMap (inl k A : Cop k (Hopf.Dual k A) →ₗ[k] DrinfeldDouble k A)
      (Hopf.DrinfeldDouble.inl_one k A) fun f g => (inl_mul_inl k A f g).symm)
    (AlgHom.ext fun f => DrinfeldDoubleHopfAlgebraSanity.counit_inl k A f)
    (AlgHom.ext fun f => (DrinfeldDoubleHopfAlgebraSanity.comul_inl k A f).symm)

theorem inA_apply (a : A) : inA k A a = inr k A a := rfl

theorem inDual_apply (f : Hopf.Dual k A) : inDual k A f = inl k A f := rfl

/-- Example: the quantum double with its R-matrix is a Drinfeld double. -/
theorem isDrinfeldDouble_quantumDouble :
    IsDrinfeldDouble (D := (quantumDouble k A).1) (quantumDouble k A).2 (inA k A)
      (inDual k A) where
  isUniversalRMatrix := QuantumDoubleSanity.isUniversalRMatrix_quantumDouble_snd k A
  rMatrix_eq := by
    rw [coevaluation_apply_one, map_sum, QuantumDoubleSanity.quantumDouble_snd,
      Hopf.DrinfeldDouble.rMatrix_eq_sum k A (Module.Basis.ofVectorSpace k A)]
    rfl
  bijective := by
    have e : LinearMap.mul' k (DrinfeldDouble k A) ∘ₗ
        TensorProduct.map (inA k A : A →ₗ[k] DrinfeldDouble k A)
          (inDual k A : Cop k (Hopf.Dual k A) →ₗ[k] DrinfeldDouble k A) =
        TensorProduct.lift ((LinearMap.mul k (DrinfeldDouble k A)).compl₁₂ (inr k A) (inl k A)) :=
      TensorProduct.ext' fun a f => rfl
    exact e ▸ DrinfeldDoubleHopfAlgebraSanity.bijective_lift_mul_inr_inl k A

/-- The quantum double is one, so doubles exist. -/
theorem exists_isDrinfeldDouble :
    ∃ (iA : A →ₐc[k] DrinfeldDouble k A)
      (iDual : Cop k (Hopf.Dual k A) →ₐc[k] DrinfeldDouble k A),
      IsDrinfeldDouble (rMatrix k A) iA iDual :=
  ⟨inA k A, inDual k A,
    QuantumDoubleSanity.quantumDouble_snd k A ▸ isDrinfeldDouble_quantumDouble k A⟩

/-- Non-example: the trivial two-tensor is not the R-matrix of the quantum double. -/
theorem not_isDrinfeldDouble_one (h : 1 < Module.finrank k A) :
    ¬ IsDrinfeldDouble (1 : DrinfeldDouble k A ⊗[k] DrinfeldDouble k A) (inA k A)
      (inDual k A) := fun H =>
  QuantumDoubleSanity.quantumDouble_snd_ne_one k A h
    ((isDrinfeldDouble_quantumDouble k A).rMatrix_eq.trans H.rMatrix_eq.symm)

end QuantumDouble

/-- Example: in the double of Sweedler's Hopf algebra the two Hopf subalgebras do not commute. -/
theorem not_commute_sweedler (k : Type*) [Field k] :
    ∃ (a : Sweedler k) (f : Cop k (Hopf.Dual k (Sweedler k))),
      inA k (Sweedler k) a * inDual k (Sweedler k) f ≠
        inDual k (Sweedler k) f * inA k (Sweedler k) a :=
  ⟨Sweedler.x, (Dual.linearEquiv k (Sweedler k)).symm Sweedler.coeffOneLin, fun e => by
    rw [inA_apply, inDual_apply] at e
    refine DrinfeldDoubleHopfAlgebraSanity.mul_inr_x_inl_coeffOne_ne k ?_
    rw [LinearMap.mul_apply', LinearMap.mul_apply']
    exact e⟩

section General

variable {k A D : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring D] [HopfAlgebra k D]

/-- The dimension of a double is `(dim A)²`. -/
theorem finrank_eq : ∀ {R : D ⊗[k] D} {iA : A →ₐc[k] D}
    {iDual : Cop k (Hopf.Dual k A) →ₐc[k] D}, IsDrinfeldDouble R iA iDual →
      Module.finrank k D = Module.finrank k A ^ 2 := by
  intro R iA iDual h
  have hd : Module.finrank k (Cop k (Hopf.Dual k A)) = Module.finrank k A :=
    (Dual.linearEquiv k A).finrank_eq.trans Subspace.dual_finrank_eq
  rw [← (LinearEquiv.ofBijective _ h.bijective).finrank_eq, Module.finrank_tensorProduct, hd, sq]

/-- Both morphisms of a double are injective. -/
theorem injective_inclusions : ∀ {R : D ⊗[k] D} {iA : A →ₐc[k] D}
    {iDual : Cop k (Hopf.Dual k A) →ₐc[k] D}, IsDrinfeldDouble R iA iDual →
      Function.Injective iA ∧ Function.Injective iDual := by
  intro R iA iDual h
  have hcA : (Coalgebra.counit (R := k) (A := A)) 1 = 1 := Bialgebra.counit_one
  have hcB : (Coalgebra.counit (R := k) (A := Cop k (Hopf.Dual k A))) 1 = 1 :=
    Bialgebra.counit_one
  constructor
  · intro a b e
    have := h.bijective.1 (a₁ := a ⊗ₜ[k] 1) (a₂ := b ⊗ₜ[k] 1) (by simpa using e)
    simpa [hcB] using congrArg (TensorProduct.rid k A ∘ Coalgebra.counit.lTensor A) this
  · intro a b e
    have := h.bijective.1 (a₁ := (1 : A) ⊗ₜ[k] a) (a₂ := (1 : A) ⊗ₜ[k] b) (by simpa using e)
    simpa [hcA] using congrArg (TensorProduct.lid k (Cop k (Hopf.Dual k A)) ∘
      Coalgebra.counit.rTensor (Cop k (Hopf.Dual k A))) this

/-- The dual enters a double with the reversed coproduct. -/
theorem comul_iDual : ∀ {R : D ⊗[k] D} {iA : A →ₐc[k] D}
    {iDual : Cop k (Hopf.Dual k A) →ₐc[k] D}, IsDrinfeldDouble R iA iDual →
      ∀ {ι : Type} (s : Finset ι) (f : Hopf.Dual k A) (f₁ f₂ : ι → Hopf.Dual k A),
        ∑ i ∈ s, f₁ i ⊗ₜ[k] f₂ i = Dual.comul k A f →
          Coalgebra.comul (R := k) (iDual f) = ∑ i ∈ s, iDual (f₂ i) ⊗ₜ[k] iDual (f₁ i) := by
  intro R iA iDual _ ι s f f₁ f₂ hf
  rw [← CoalgHomClass.map_comp_comul_apply (A := Cop k (Hopf.Dual k A)) iDual f]
  let J : Hopf.Dual k A →ₗ[k] D := (iDual : Cop k (Hopf.Dual k A) →ₗ[k] D)
  change TensorProduct.map J J
    (TensorProduct.comm k (Hopf.Dual k A) (Hopf.Dual k A) (Dual.comul k A f)) = _
  rw [← hf]
  simp only [map_sum, TensorProduct.comm_tmul, TensorProduct.map_tmul]
  rfl

/-- `R` is the sum over every basis and its dual basis. -/
theorem rMatrix_eq_sum : ∀ {R : D ⊗[k] D} {iA : A →ₐc[k] D}
    {iDual : Cop k (Hopf.Dual k A) →ₐc[k] D}, IsDrinfeldDouble R iA iDual →
      ∀ {ι : Type} [Fintype ι] (b : Module.Basis ι k A),
        R = ∑ i, iA (b i) ⊗ₜ[k] iDual ((Dual.linearEquiv k A).symm (b.coord i)) := by
  intro R iA iDual h ι _ b
  classical
  have hc : coevaluation k A 1 = ∑ i, b i ⊗ₜ[k] b.coord i := by
    apply (TensorProduct.comm k A (Module.Dual k A)).injective
    apply (dualTensorHomEquiv k A A).injective
    rw [coevaluation_apply_one]
    ext x
    simp only [map_sum, TensorProduct.comm_tmul, dualTensorHomEquiv, LinearEquiv.ofLinear_apply,
      LinearMap.sum_apply]
    simpa using (Module.Basis.sum_repr (Module.Basis.ofVectorSpace k A) x).trans
      (b.sum_repr x).symm
  rw [h.rMatrix_eq, hc]
  simp only [map_sum, TensorProduct.map_tmul]
  rfl

/-- The R-matrix of a double is invertible. -/
theorem isUnit_rMatrix : ∀ {R : D ⊗[k] D} {iA : A →ₐc[k] D}
    {iDual : Cop k (Hopf.Dual k A) →ₐc[k] D}, IsDrinfeldDouble R iA iDual → IsUnit R :=
  fun h => h.isUniversalRMatrix.isUnit

/-- Non-example: `A` itself is not a double of `A` when its dimension exceeds one. -/
theorem not_isDrinfeldDouble_self : 1 < Module.finrank k A →
    ∀ (R : A ⊗[k] A) (iA : A →ₐc[k] A) (iDual : Cop k (Hopf.Dual k A) →ₐc[k] A),
      ¬ IsDrinfeldDouble R iA iDual := fun hA R iA iDual h => by
  have := finrank_eq h
  nlinarith

/-- The commutation rule of a double: `∑ iA a₁ * iDual (f (a₂ ·)) = ∑ iDual (f (· a₁)) * iA a₂`. -/
theorem commutation_rule : ∀ {R : D ⊗[k] D} {iA : A →ₐc[k] D}
    {iDual : Cop k (Hopf.Dual k A) →ₐc[k] D}, IsDrinfeldDouble R iA iDual →
      ∀ {κ : Type} (s : Finset κ) (x : A) (a c : κ → A),
        ∑ j ∈ s, a j ⊗ₜ[k] c j = Coalgebra.comul x → ∀ f : Hopf.Dual k A,
          ∑ j ∈ s, iA (a j) * iDual (Hopf.translate k (c j) 1 f) =
            ∑ j ∈ s, iDual (Hopf.translate k 1 (a j) f) * iA (c j) := by
  intro R iA iDual h κ s x a c hs f
  classical
  obtain ⟨π, hπ⟩ := (iA : A →ₗ[k] D).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (injective_inclusions h).1)
  have hπ' : ∀ y, π (iA y) = y := fun y => LinearMap.congr_fun hπ y
  let L : D ⊗[k] D →ₗ[k] D :=
    (TensorProduct.lid k D).toLinearMap ∘ₗ (Dual.linearEquiv k A f ∘ₗ π).rTensor D
  have hL : ∀ y d, L (iA y ⊗ₜ[k] d) = f y • d := fun y d => by simp [L, hπ']
  have hcomul : Coalgebra.comul (R := k) (iA x) = ∑ j ∈ s, iA (a j) ⊗ₜ[k] iA (c j) := by
    rw [← CoalgHomClass.map_comp_comul_apply iA x, ← hs]
    simp
  set b := Module.finBasis k A
  have hR := rMatrix_eq_sum h b
  have hf : ∀ g : Hopf.Dual k A, ∑ i, g (b i) • (Dual.linearEquiv k A).symm (b.coord i) = g :=
    fun g => by
      apply (Dual.linearEquiv k A).injective
      refine b.ext fun j => ?_
      simp [Finsupp.single_apply]
  have key := congrArg L (h.isUniversalRMatrix.mul_comul (iA x))
  rw [hcomul] at key
  simp only [map_sum, TensorProduct.comm_tmul, hR, Finset.sum_mul, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, ← map_mul iA, hL] at key
  let J : Hopf.Dual k A →ₗ[k] D := (iDual : Cop k (Hopf.Dual k A) →ₗ[k] D)
  have hJ : ∀ g : Hopf.Dual k A, iDual g = J g := fun _ => rfl
  simp only [hJ] at key ⊢
  have e1 : ∀ j, ∑ i, f (b i * a j) • (J ((Dual.linearEquiv k A).symm (b.coord i)) * iA (c j))
      = J (Hopf.translate k 1 (a j) f) * iA (c j) := fun j => by
    conv_rhs => rw [← hf (Hopf.translate k 1 (a j) f)]
    simp [map_sum, Finset.sum_mul, map_smul]
  have e2 : ∀ j, ∑ i, f (c j * b i) • (iA (a j) * J ((Dual.linearEquiv k A).symm (b.coord i)))
      = iA (a j) * J (Hopf.translate k (c j) 1 f) := fun j => by
    conv_rhs => rw [← hf (Hopf.translate k (c j) 1 f)]
    simp [map_sum, Finset.mul_sum, map_smul]
  simp only [← e1, ← e2]
  convert key.symm using 1 <;> first | rfl | exact Finset.sum_comm

end General

end HopfAlgebra.IsDrinfeldDoubleSanity
