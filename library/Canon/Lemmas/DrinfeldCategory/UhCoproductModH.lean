import Canon.Lemmas.Hadic.Transport
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalIso
import Canon.Lemmas.DrinfeldCategory.BaseChange

/-!
# The coproduct of `U_h(𝔤)` modulo `h`

The group-like elements `K_i` of the Drinfeld–Jimbo algebra `U_h(𝔤)` are `1` modulo `h`, so that
modulo `h` the coproduct of `U_h(𝔤)` is the cocommutative one on the generators.  For an
isomorphism `ψ` of `U_h(𝔤)` onto `U(g)[[h]]` under which the generators `E_i`, `F_i` have the
constant terms `e_i`, `f_i`, the coproduct carried along `ψ` is therefore, modulo `h`, the
coproduct of `U(g)` on the elements of `g`.

## Main results

* `QuantumGroup.UhB.map_K_eq_one`, `QuantumGroup.UhB.map_K_inv_eq_one`: a ring homomorphism that
  kills the multiples of `h` sends `K_i` and its inverse to `1`.
* `QuantumGroup.UhB.coeff_zero_tensorSquare_comul_ι`: the constant term of the carried coproduct
  on `g`.
-/

open PowerSeries
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace QuantumGroup.UhB

open UniversalEnvelopingAlgebra Hadic

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- A ring homomorphism from `U_h(𝔤)` that kills the multiples of `h` sends `K_i` to `1`. -/
theorem map_K_eq_one {T : Type*} [Ring T] (f : UhB k C t →+* T)
    (hf : ∀ z, f ((X : k⟦X⟧) • z) = 0) (i : I) : f (K k C t i : UhB k C t) = 1 := by
  obtain ⟨y, hy⟩ := toModH_eq_iff.mp ((toModH_K (k := k) (C := C) (t := t) i).trans
    (map_one (toModH k C t)).symm)
  rw [sub_eq_iff_eq_add] at hy
  rw [hy, map_add, hf, zero_add, map_one]

/-- A ring homomorphism from `U_h(𝔤)` that kills the multiples of `h` sends `K_i⁻¹` to `1`. -/
theorem map_K_inv_eq_one {T : Type*} [Ring T] (f : UhB k C t →+* T)
    (hf : ∀ z, f ((X : k⟦X⟧) • z) = 0) (i : I) :
    f (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = 1 := by
  have h : f (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * f (K k C t i : UhB k C t) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rwa [map_K_eq_one C t f hf, mul_one] at h

variable {g : Type*} [LieRing g] [LieAlgebra k g]

omit [Algebra ℚ k] in
/-- The constant term of the series over the tensor square attached to an element of the
completed tensor square of `U(g)[[h]]` vanishes on the multiples of `h`. -/
theorem constantCoeff_tensorSquare_X_smul
    (z : completedTensor k (FormalSeries (UniversalEnvelopingAlgebra k g))
      (FormalSeries (UniversalEnvelopingAlgebra k g))) :
    constantCoeff (FormalSeries.toPowerSeries
      (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) ((X : k⟦X⟧) • z))) = 0 := by
  rw [map_smul, FormalSeries.toPowerSeries_smul, map_X,
    ← coeff_zero_eq_constantCoeff_apply, coeff_zero_X_mul]

omit [Algebra ℚ k] in
/-- The constant term of the series over the tensor square attached to `a ⊗̂ b` is the tensor
of the constant terms. -/
theorem constantCoeff_tensorSquare_tmul (a b : FormalSeries (UniversalEnvelopingAlgebra k g)) :
    constantCoeff (FormalSeries.toPowerSeries
      (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (tmul k a b))) =
      PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0
          (constantCoeff (FormalSeries.toPowerSeries a)) *
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1
          (constantCoeff (FormalSeries.toPowerSeries b)) := by
  rw [FormalSeries.toPowerSeries_tensorSquare_tmul, map_mul,
    ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_map, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
  rfl

variable [Finite I] {H : LieSubalgebra k g} (b : LieAlgebra.Basis I H)

/-- **The coproduct of `U_h(𝔤)` is the coproduct of `U(g)` modulo `h`.**  Let `ψ` be an
isomorphism of `U_h(𝔤)` onto `U(g)[[h]]` under which `E i` and `F i` have the constant terms
`e i` and `f i`, for Chevalley generators of `g`, and `Δ'` the coproduct of `U_h(𝔤)` carried
to `U(g)[[h]]` along `ψ`.  Then the constant term of `Δ'(x)`, for `x` in `g`, is
`x ⊗ 1 + 1 ⊗ x`. -/
theorem coeff_zero_tensorSquare_comul_ι
    (ψ : UhB k C t ≃ₐ[k⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra k g))
    (hψE : ∀ i, constantCoeff (FormalSeries.toPowerSeries (ψ (E k C t i))) = ι k (b.e i))
    (hψF : ∀ i, constantCoeff (FormalSeries.toPowerSeries (ψ (F k C t i))) = ι k (b.f i))
    (Δ' : FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
      completedTensor k (FormalSeries (UniversalEnvelopingAlgebra k g))
        (FormalSeries (UniversalEnvelopingAlgebra k g)))
    (hΔ' : ∀ u, completedTensorMap k ψ.toAlgHom ψ.toAlgHom (comul k C t u) = Δ' (ψ u))
    (x : g) :
    coeff 0 (FormalSeries.toPowerSeries
      (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Δ' (FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k x)))))) = diag k g 2 x := by
  -- the constant terms
  let c₀ : FormalSeries (UniversalEnvelopingAlgebra k g) →+* UniversalEnvelopingAlgebra k g :=
    (constantCoeff (R := UniversalEnvelopingAlgebra k g)).comp
      (FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).toRingHom
  let c₂ : completedTensor k (FormalSeries (UniversalEnvelopingAlgebra k g))
      (FormalSeries (UniversalEnvelopingAlgebra k g)) →+*
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g :=
    (constantCoeff (R := ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)).comp
      ((FormalSeries.toPowerSeries
        (S := ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)).toRingHom.comp
      (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) : _ →+* _))
  let κ : UniversalEnvelopingAlgebra k g →+* FormalSeries (UniversalEnvelopingAlgebra k g) :=
    (FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).symm.toRingHom.comp
      PowerSeries.C
  have hc₂X : ∀ z, c₂ ((X : k⟦X⟧) • z) = 0 := fun z => constantCoeff_tensorSquare_X_smul z
  have hc₂t : ∀ a b', c₂ (tmul k a b') =
      PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 (c₀ a) *
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 (c₀ b') :=
    fun a b' => constantCoeff_tensorSquare_tmul a b'
  -- a series is its constant term plus a multiple of `h`
  have hsplit : ∀ y : FormalSeries (UniversalEnvelopingAlgebra k g),
      y = κ (c₀ y) + (X : k⟦X⟧) • (FormalSeries.toPowerSeries.symm
        (PowerSeries.mk fun p => coeff (p + 1) (FormalSeries.toPowerSeries y))) := by
    intro y
    apply FormalSeries.toPowerSeries.injective
    rw [map_add, FormalSeries.toPowerSeries_smul, map_X, RingEquiv.apply_symm_apply, add_comm]
    exact PowerSeries.eq_X_mul_shift_add_const _
  have hstep : ∀ y, c₂ (Δ' y) = c₂ (Δ' (κ (c₀ y))) := by
    intro y
    conv_lhs => rw [hsplit y]
    rw [map_add, map_smul, map_add, hc₂X, add_zero]
  have hc₀X : ∀ z : UhB k C t, (c₀.comp (ψ : UhB k C t →+* _)) ((X : k⟦X⟧) • z) = 0 := by
    intro z
    change constantCoeff (FormalSeries.toPowerSeries (ψ ((X : k⟦X⟧) • z))) = 0
    rw [map_smul, FormalSeries.toPowerSeries_smul, map_X, ← coeff_zero_eq_constantCoeff_apply,
      coeff_zero_X_mul]
  have hK : ∀ i, c₀ (ψ (K k C t i : UhB k C t)) = 1 := fun i =>
    map_K_eq_one C t (c₀.comp (ψ : UhB k C t →+* _)) hc₀X i
  have hKinv : ∀ i, c₀ (ψ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) = 1 := fun i =>
    map_K_inv_eq_one C t (c₀.comp (ψ : UhB k C t →+* _)) hc₀X i
  -- the algebra map `u ↦` constant term of `Δ'(u)`
  let ρ : UniversalEnvelopingAlgebra k g →ₐ[k]
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g :=
    { c₂.comp ((Δ' : _ →+* _).comp κ) with
      commutes' := fun a => by
        have h1 : κ (algebraMap k (UniversalEnvelopingAlgebra k g) a) =
            algebraMap k⟦X⟧ (FormalSeries (UniversalEnvelopingAlgebra k g))
              (PowerSeries.C a) := by
          apply FormalSeries.toPowerSeries.injective
          rw [FormalSeries.algebraMap_apply, map_C]
          rfl
        change c₂ (Δ' (κ (algebraMap k (UniversalEnvelopingAlgebra k g) a))) = _
        rw [h1, AlgHom.commutes]
        change constantCoeff (FormalSeries.toPowerSeries
          (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
            (algebraMap k⟦X⟧ _ (PowerSeries.C a)))) = _
        rw [AlgHom.commutes, FormalSeries.algebraMap_apply, map_C,
          ← coeff_zero_eq_constantCoeff_apply, coeff_zero_C] }
  have hρ : ∀ u, ρ u = c₂ (Δ' (κ u)) := fun u => rfl
  -- the two Lie homomorphisms agree on the Chevalley generators
  have hE : ∀ i, ρ (ι k (b.e i)) = diag k g 2 (b.e i) := by
    intro i
    rw [hρ, ← hψE i]
    change c₂ (Δ' (κ (c₀ (ψ (E k C t i))))) = _
    rw [← hstep, ← hΔ', comul_E, map_add, map_add, completedTensorMap_tmul,
      completedTensorMap_tmul, hc₂t, hc₂t]
    change PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => _) 0
        (c₀ (ψ (E k C t i))) *
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => _) 1 (c₀ (ψ 1)) +
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => _) 0
        (c₀ (ψ (K k C t i : UhB k C t))) *
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => _) 1
          (c₀ (ψ (E k C t i))) = _
    rw [hK, map_one ψ, map_one c₀, map_one, map_one, mul_one, one_mul]
    change _ + _ = legSum k g 2 Finset.univ (b.e i)
    rw [legSum_apply, Fin.sum_univ_two, legι_apply, legι_apply]
    congr 2
    · exact hψE i
    · exact hψE i
  have hF : ∀ i, ρ (ι k (b.f i)) = diag k g 2 (b.f i) := by
    intro i
    rw [hρ, ← hψF i]
    change c₂ (Δ' (κ (c₀ (ψ (F k C t i))))) = _
    rw [← hstep, ← hΔ', comul_F, map_add, map_add, completedTensorMap_tmul,
      completedTensorMap_tmul, hc₂t, hc₂t]
    change PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => _) 0
        (c₀ (ψ (F k C t i))) *
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => _) 1
          (c₀ (ψ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))) +
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => _) 0 (c₀ (ψ 1)) *
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => _) 1
          (c₀ (ψ (F k C t i))) = _
    rw [hKinv, map_one ψ, map_one c₀, map_one, map_one, mul_one, one_mul]
    change _ + _ = legSum k g 2 Finset.univ (b.f i)
    rw [legSum_apply, Fin.sum_univ_two, legι_apply, legι_apply]
    congr 2
    · exact hψF i
    · exact hψF i
  -- hence on `g`
  have hall : ∀ y : g, ρ (ι k y) = diag k g 2 y := by
    intro y
    have hy : y ∈ LieSubalgebra.lieSpan k g (Set.range b.e ∪ Set.range b.f) := by
      rw [b.span_ef]
      exact LieSubalgebra.mem_top y
    induction hy using LieSubalgebra.lieSpan_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact hE i
      · exact hF i
    | zero => rw [map_zero, map_zero, map_zero]
    | add y z _ _ hy hz => rw [map_add, map_add, map_add, hy, hz]
    | smul a y _ hy => rw [map_smul, map_smul, map_smul, hy]
    | lie y z _ _ hy hz =>
      rw [LieHom.map_lie, LieHom.map_lie, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul,
        hy, hz]
  rw [coeff_zero_eq_constantCoeff_apply]
  exact hall x

end QuantumGroup.UhB
