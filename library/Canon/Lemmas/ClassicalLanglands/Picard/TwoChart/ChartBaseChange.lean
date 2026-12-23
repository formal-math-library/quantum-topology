import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.LocalChart

/-!
# Change of base for a module on a chart

Extension of scalars along a commutative square of rings carries a finite projective module on a
chart to a module on a chart.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

variable {R : Type u} [CommRing R] {B₀ B : Type u} [CommRing B₀] [CommRing B] [Algebra R B₀]
  [Algebra R B] {r : B₀ →ₐ[R] B} {v : Bˣ}
  {R' : Type u} [CommRing R'] {B₀' B' : Type u} [CommRing B₀'] [CommRing B'] [Algebra R' B₀']
  [Algebra R' B'] [Algebra B₀ B₀'] [Algebra B B']
  {r' : B₀' →ₐ[R'] B'} {v' : B'ˣ}
  {M₀ M : Type u} [AddCommGroup M₀] [AddCommGroup M] [Module B₀ M₀] [Module B M]
  [Module R M₀] [Module R M] {ι : M₀ →ₗ[R] M}

variable [SMulCommClass B₀ R' B₀'] [SMulCommClass B R' B']

/-- The extension of scalars of a chart restriction, as an additive map. -/
noncomputable def IsLocalChart.baseChangeAddMap
    (hcomm : ∀ a, r' (algebraMap B₀ B₀' a) = algebraMap B B' (r a)) (h : IsLocalChart r v ι) :
    B₀' ⊗[B₀] M₀ →+ B' ⊗[B] M :=
  TensorProduct.liftAddHom
    { toFun := fun c ↦
        { toFun := fun m ↦ r' c ⊗ₜ[B] ι m
          map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
          map_add' := fun m m' ↦ by rw [map_add, TensorProduct.tmul_add] }
      map_zero' := AddMonoidHom.ext fun m ↦ by simp
      map_add' := fun c c' ↦ AddMonoidHom.ext fun m ↦ by simp [TensorProduct.add_tmul] }
    fun a c m ↦ by
      change r' (a • c) ⊗ₜ[B] ι m = r' c ⊗ₜ[B] ι (a • m)
      rw [h.map_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def, map_mul,
        hcomm]

omit [SMulCommClass B₀ R' B₀'] [SMulCommClass B R' B'] in
theorem IsLocalChart.baseChangeAddMap_tmul
    (hcomm : ∀ a, r' (algebraMap B₀ B₀' a) = algebraMap B B' (r a)) (h : IsLocalChart r v ι)
    (c : B₀') (m : M₀) : h.baseChangeAddMap hcomm (c ⊗ₜ m) = r' c ⊗ₜ[B] ι m :=
  rfl

/-- The extension of scalars of a chart restriction. -/
noncomputable def IsLocalChart.baseChangeMap
    (hcomm : ∀ a, r' (algebraMap B₀ B₀' a) = algebraMap B B' (r a)) (h : IsLocalChart r v ι) :
    B₀' ⊗[B₀] M₀ →ₗ[R'] B' ⊗[B] M where
  __ := h.baseChangeAddMap hcomm
  map_smul' s z := by
    change h.baseChangeAddMap hcomm (s • z) = s • h.baseChangeAddMap hcomm z
    induction z using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, smul_add]
    | tmul c m =>
      rw [TensorProduct.smul_tmul', h.baseChangeAddMap_tmul hcomm, h.baseChangeAddMap_tmul hcomm,
        _root_.map_smul, TensorProduct.smul_tmul']

theorem IsLocalChart.baseChangeMap_tmul
    (hcomm : ∀ a, r' (algebraMap B₀ B₀' a) = algebraMap B B' (r a)) (h : IsLocalChart r v ι)
    (c : B₀') (m : M₀) : h.baseChangeMap hcomm (c ⊗ₜ m) = r' c ⊗ₜ[B] ι m :=
  rfl

theorem IsLocalChart.baseChangeMap_smul
    (hcomm : ∀ a, r' (algebraMap B₀ B₀' a) = algebraMap B B' (r a)) (h : IsLocalChart r v ι)
    (a : B₀') (z : B₀' ⊗[B₀] M₀) :
    h.baseChangeMap hcomm (a • z) = r' a • h.baseChangeMap hcomm z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, smul_add]
  | tmul c m =>
    rw [TensorProduct.smul_tmul', baseChangeMap_tmul, baseChangeMap_tmul, smul_eq_mul, map_mul,
      TensorProduct.smul_tmul', smul_eq_mul]

/-- Extension of scalars along a square preserves chart restrictions. -/
theorem IsLocalChart.baseChange [Module.Finite B₀ M₀] [Module.Projective B₀ M₀]
    (hcomm : ∀ a, r' (algebraMap B₀ B₀' a) = algebraMap B B' (r a)) (h : IsLocalChart r v ι)
    (hr' : Function.Injective r') (hv : (v' : B') = algebraMap B B' v)
    (hring : ∀ c : B', ∃ n : ℕ, (v' : B') ^ n * c ∈ r'.range) :
    IsLocalChart r' v' (h.baseChangeMap hcomm) where
  map_smul := h.baseChangeMap_smul hcomm
  injective := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective B₀ M₀
    choose ψ hψ using fun i ↦ h.exists_extend ((LinearMap.proj i).comp g)
    let Γ : Fin n → (B₀' ⊗[B₀] M₀ →ₗ[B₀] B₀') := fun i ↦
      (TensorProduct.rid B₀ B₀').toLinearMap.comp (((LinearMap.proj i).comp g).lTensor B₀')
    let Δ : Fin n → (B' ⊗[B] M →ₗ[B] B') := fun i ↦
      (TensorProduct.rid B B').toLinearMap.comp ((ψ i).lTensor B')
    have hΔ : ∀ i z, Δ i (h.baseChangeMap hcomm z) = r' (Γ i z) := fun i z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => simp [hz, hz']
      | tmul c m =>
        simp [Δ, Γ, h.baseChangeMap_tmul hcomm, hψ, Algebra.smul_def, hcomm]
    have hΓ : ∀ z, z = ∑ i, Γ i z ⊗ₜ[B₀] f (Pi.single i 1) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' =>
        simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
        rw [← hz, ← hz']
      | tmul c x =>
        conv_lhs => rw [← LinearMap.id_apply (R := B₀) x, ← hfg, LinearMap.comp_apply,
          pi_eq_sum_univ' (g x), map_sum, TensorProduct.tmul_sum]
        simp [Γ, TensorProduct.smul_tmul]
    have hzero : ∀ i, Γ i z = 0 := fun i ↦ hr' (by rw [← hΔ, hz, map_zero, map_zero])
    rw [hΓ z]
    simp [hzero]
  exists_pow z := by
    obtain ⟨t, ht⟩ := h.exists_preimage
    have ht' : r' (algebraMap B₀ B₀' t) = v' := by rw [hcomm, ht, hv]
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul c m =>
      obtain ⟨a, c', hc : r' c' = _⟩ := hring c
      obtain ⟨b, p, hp⟩ := h.exists_pow m
      refine ⟨a + b, c' ⊗ₜ p, ?_⟩
      rw [h.baseChangeMap_tmul hcomm, hc, hp, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', smul_eq_mul, Algebra.smul_def, map_pow, ← hv, pow_add]
      congr 1
      ring
    | add z z' hz hz' =>
      obtain ⟨a, p, hp⟩ := hz
      obtain ⟨b, q, hq⟩ := hz'
      refine ⟨a + b, algebraMap B₀ B₀' t ^ b • p + algebraMap B₀ B₀' t ^ a • q, ?_⟩
      rw [map_add, h.baseChangeMap_smul hcomm, h.baseChangeMap_smul hcomm, map_pow, map_pow, ht',
        hp, hq, smul_smul, smul_smul, smul_add, pow_add, mul_comm ((v' : B') ^ b)]
  exists_preimage := by
    obtain ⟨t, ht⟩ := h.exists_preimage
    exact ⟨algebraMap B₀ B₀' t, by rw [hcomm, ht, hv]⟩
  exists_pow_ring := hring

end ClassicalLanglands.Picard
