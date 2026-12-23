import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Trace

/-!
# Transitivity of traces

For étale algebras `A → B → C` the trace of `C` over `A` is the trace of `B` over `A` applied to the
trace of `C` over `B`, near zero (`IsTrace.eventually_trans`). So the comparison of the exceptional
inverse image with the tensor product respects composition (`IsTrace.compMap_tensorMap`).
-/

namespace ComplementaryLemmas.UpperShriek

open Filter TensorProduct

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
  [Algebra A C] [IsScalarTower A B C]

/-- Central tensors of `B` over `A` and of `C` over `B` give one of `C` over `A`. -/
theorem IsCentral.tower {ι κ : Type*} [Fintype ι] [Fintype κ] {y x : ι → B} {η ξ : κ → C}
    (h : IsCentral A y x) (h' : IsCentral B η ξ) :
    IsCentral A (fun i : κ × ι => y i.2 • η i.1) fun i : κ × ι => x i.2 • ξ i.1 := by
  have hmap (b : B) (u v : C) : ∑ i, (y i • b • u) ⊗ₜ[A] (x i • v) =
      ∑ i, (y i • u) ⊗ₜ[A] (x i • b • v) := by
    have key := congrArg (TensorProduct.map ((LinearMap.toSpanSingleton B C u).restrictScalars A)
      ((LinearMap.toSpanSingleton B C v).restrictScalars A)) (h b)
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.coe_restrictScalars,
      LinearMap.toSpanSingleton_apply] at key
    simpa only [← mul_smul, mul_comm b] using key
  let Φ : C ⊗[B] C →+ C ⊗[A] C := TensorProduct.liftAddHom
    { toFun := fun u =>
        { toFun := fun v => ∑ i, (y i • u) ⊗ₜ[A] (x i • v)
          map_zero' := by simp only [smul_zero, TensorProduct.tmul_zero, Finset.sum_const_zero]
          map_add' := fun v v' => by
            simp only [smul_add, TensorProduct.tmul_add, Finset.sum_add_distrib] }
      map_zero' := AddMonoidHom.ext fun v => by
        simp only [smul_zero, TensorProduct.zero_tmul, Finset.sum_const_zero, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk, AddMonoidHom.zero_apply]
      map_add' := fun u u' => AddMonoidHom.ext fun v => by
        simp only [smul_add, TensorProduct.add_tmul, Finset.sum_add_distrib, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk, AddMonoidHom.add_apply] }
    fun b u v => hmap b u v
  have hΦ (u v : C) : Φ (u ⊗ₜ v) = ∑ i, (y i • u) ⊗ₜ[A] (x i • v) := rfl
  intro c
  have := congrArg Φ (h' c)
  simp only [map_sum, hΦ] at this
  simp only [Fintype.sum_prod_type, mul_smul_comm]
  exact this

variable [Algebra.FiniteType A B] [Algebra.QuasiFinite A B] [Algebra.FiniteType B C]
  [Algebra.QuasiFinite B C] [Algebra.FiniteType A C] [Algebra.QuasiFinite A C]
  [Algebra.FormallyUnramified A B] [Algebra.FormallyUnramified B C]

/-- Transitivity of the trace. -/
theorem IsTrace.eventually_trans {J : Submodule A B} {L : Submodule B C} {K : Submodule A C}
    {τ : B → A} {σ : C → B} {τ' : C → A} (h : IsTrace J τ) (hσ : IsTrace L σ) (h' : IsTrace K τ') :
    ∀ᶠ c in nhdZero B C, ∀ᶠ b in nhdZero A B, τ' (b • c) = τ (b * σ c) := by
  obtain ⟨κ, _, η, ξ, hηξ, h1, hξ⟩ := exists_isCentral (A := B)
    (eventually_eventually_smul (B := B) h'.isConductor.eventually_mem)
  obtain ⟨ι, _, y, x, hyx, h1', hx⟩ := exists_isCentral (A := A) (eventually_all.2 hξ)
  have hPQ := hyx.tower hηξ
  -- the tensor of `C` over `A` has product one
  have hPQ1 : ∑ i : κ × ι, (y i.2 • η i.1) * (x i.2 • ξ i.1) = 1 := by
    have (j : κ) (i : ι) : (y i • η j) * (x i • ξ j) = (y i * x i) • (η j * ξ j) := by
      rw [smul_mul_smul_comm]
    simp only [Fintype.sum_prod_type, this, ← Finset.sum_smul, h1', one_smul, h1]
  have hQP1 : ∑ i : κ × ι, τ' (x i.2 • ξ i.1) • (y i.2 • η i.1) = 1 := by
    rw [h'.sum_smul hPQ.symm fun i => hx i.2 i.1, ← hPQ1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e1 : ∀ᶠ c in nhdZero B C, ∀ j, η j * c ∈ L := eventually_all.2 fun j =>
    (tendsto_mul_nhdZero (η j)).eventually hσ.isConductor.eventually_mem
  filter_upwards [e1] with c hc
  have e2 : ∀ᶠ b in nhdZero A B, ∀ i : κ × ι, y i.2 * σ (η i.1 * c) * b ∈ J :=
    eventually_all.2 fun i => (tendsto_mul_nhdZero _).eventually h.isConductor.eventually_mem
  filter_upwards [e2] with b hb
  have hb' (j : κ) (i : ι) : b * σ (c * η j) * y i ∈ J := by
    rw [show b * σ (c * η j) * y i = y i * σ (η j * c) * b by rw [mul_comm c]; ring]
    exact hb (j, i)
  -- `b c` as a combination of the small elements of `C`
  have h2 : ∑ i : κ × ι, τ (b * σ (c * η i.1) * y i.2) • x i.2 • ξ i.1 = b • c := by
    have h3 (j : κ) : ∑ i, τ (b * σ (c * η j) * y i) • x i • ξ j = b • σ (c * η j) • ξ j := by
      have := h.sum_smul (hyx.mul (b * σ (c * η j))) (hb' j)
      simp only [mul_assoc (b * σ (c * η j))] at this
      rw [← Finset.mul_sum, h1', mul_one] at this
      calc ∑ i, τ (b * σ (c * η j) * y i) • x i • ξ j
          = (∑ i, τ (b * σ (c * η j) * y i) • x i) • ξ j := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun i _ => (smul_assoc _ _ _).symm
        _ = b • σ (c * η j) • ξ j := by rw [this, mul_smul]
    have h4 := hσ.sum_smul (hηξ.mul c) fun j => by rw [mul_comm]; exact hc j
    simp only [mul_assoc c] at h4
    rw [← Finset.mul_sum, h1, mul_one] at h4
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun j _ => h3 j, ← Finset.smul_sum, h4]
  rw [← h2, h'.linearOn.map_sum _ _ fun i _ => K.smul_mem _ (hx i.2 i.1)]
  have h5 : b * σ c = ∑ i : κ × ι, τ' (x i.2 • ξ i.1) • (b * σ (c * η i.1) * y i.2) := by
    have h6 (i : κ × ι) : c * τ' (x i.2 • ξ i.1) • y i.2 • η i.1 =
        (τ' (x i.2 • ξ i.1) • y i.2) • (c * η i.1) := by
      rw [mul_smul_comm, mul_smul_comm, smul_assoc]
    have hcL (j : κ) : c * η j ∈ L := by rw [mul_comm]; exact hc j
    conv_lhs => rw [← mul_one c, ← hQP1, Finset.mul_sum, Finset.sum_congr rfl fun i _ => h6 i,
      hσ.linearOn.map_sum _ _ fun i _ => L.smul_mem _ (hcL i.1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hσ.linearOn.map_smul _ _ (hcL i.1), smul_eq_mul, smul_mul_assoc, mul_smul_comm]
    exact congrArg _ (by ring)
  rw [h5, h.linearOn.map_sum _ _ fun i _ => J.smul_mem _ (hb' i.1 i.2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h'.linearOn.map_smul _ _ (hx i.2 i.1), h.linearOn.map_smul _ _ (hb' i.1 i.2), smul_eq_mul,
    smul_eq_mul, mul_comm]

/-- The comparison with the tensor product respects composition. -/
theorem IsTrace.compMap_tensorMap {J : Submodule A B} {L : Submodule B C} {K : Submodule A C}
    {τ : B → A} {σ : C → B} {τ' : C → A} (h : IsTrace J τ) (hσ : IsTrace L σ) (h' : IsTrace K τ')
    {M : Type*} [AddCommGroup M] [Module A M] (c : C) (m : M) :
    compMap B (h'.tensorMap M (c ⊗ₜ m)) =
      shriekMap (h.tensorMap M) (hσ.tensorMap (B ⊗[A] M) (c ⊗ₜ ((1 : B) ⊗ₜ m))) := by
  rw [h'.tensorMap_tmul, hσ.tensorMap_tmul, compMap_germ (h'.smul_mem_nearlyLinear c m),
    shriekMap_germ _ (hσ.smul_mem_nearlyLinear c _)]
  refine germ_congr ?_
  filter_upwards [(tendsto_mul_nhdZero c).eventually (h.eventually_trans hσ h')] with x hx
  rw [TensorProduct.smul_tmul', h.tensorMap_tmul]
  refine germ_congr ?_
  filter_upwards [hx] with b hb
  rw [mul_smul_comm, hb, smul_eq_mul, mul_one, mul_comm]

end ComplementaryLemmas.UpperShriek
