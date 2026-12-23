/-
The small quantum group of `SL₂` by generators and relations.
-/
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.StatementNotions.SmallHopf.HomogeneousBasis
import Canon.Lemmas.StatementNotions.SmallHopf.RankOne
import Canon.Lemmas.StatementNotions.SmallHopf.Torus
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Bridge

/-!
# The small quantum group of `SL₂`

## Main results

* `Supplements.SmallHopf.finrank_eq`: the dimension is `ℓ ^ (2 N + n)` for `N` positive roots and
  rank `n` of the weight lattice.
* `Supplements.SmallHopf.exists_smallSlTwo_equiv`: for `SL₂` it is the small quantum group of
  `sl₂` presented by `E`, `F` and `K`.
-/

open QuantumGroup StatementNotions StatementNotions.SmallHopf
open scoped TensorProduct

noncomputable section

namespace Supplements.SmallHopf

section General

private theorem map_val_injective {A : Type*} [Ring A] [Algebra ℂ A] (S : Subalgebra ℂ A) :
    Function.Injective (TensorProduct.map S.val.toLinearMap S.val.toLinearMap) :=
  TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective Subtype.val_injective

private theorem apply_ofInjective_symm {A B : Type*} [Semiring A] [Algebra ℂ A] [Semiring B]
    [Algebra ℂ B] (f : A →ₐ[ℂ] B) (hf : Function.Injective f) (g : A → B)
    (h : ∀ z, g z = f z) (y : f.range) :
    g ((AlgEquiv.ofInjective f hf).symm y) = (y : B) :=
  (h _).trans (congrArg Subtype.val ((AlgEquiv.ofInjective f hf).apply_symm_apply y))

private theorem qBinomial_of_lt (v : ℂˣ) (n : ℕ) :
    ∀ k, n < k → QuantumGroup.qBinomial v n k = 0 := by
  induction n with
  | zero =>
    rintro (_ | k) h
    · omega
    · simp [QuantumGroup.qBinomial]
  | succ n ih =>
    rintro (_ | k) h
    · omega
    · simp [QuantumGroup.qBinomial, ih k (by omega), ih (k + 1) (by omega)]

private theorem qBinomial_diag (v : ℂˣ) (n : ℕ) : QuantumGroup.qBinomial v n n = 1 := by
  induction n with
  | zero => simp [QuantumGroup.qBinomial]
  | succ n ih => simp [QuantumGroup.qBinomial, ih, qBinomial_of_lt v n (n + 1) (by omega)]

private theorem qBinomial_succ_mul (v : ℂˣ) (n : ℕ) :
    QuantumGroup.qBinomial v (n + 1) n * ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) =
      ((v ^ (n + 1) : ℂˣ) : ℂ) - (((v ^ (n + 1))⁻¹ : ℂˣ) : ℂ) := by
  induction n with
  | zero => simp [QuantumGroup.qBinomial]
  | succ n ih =>
    have hv : (v : ℂ) ≠ 0 := v.ne_zero
    rw [QuantumGroup.qBinomial, qBinomial_diag, add_mul,
      mul_assoc _ (QuantumGroup.qBinomial _ _ _), ih]
    simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      Nat.cast_add, Nat.cast_one, zpow_add₀ hv, zpow_sub₀ hv, zpow_neg, zpow_natCast, zpow_one,
      inv_pow, pow_one, mul_one]
    field_simp
    ring

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The dimension of the small quantum group.** -/
theorem finrank_eq {w : List I} (hw : G.cartan.IsLongestWord w) :
    Module.finrank ℂ (SmallHopf G q) = orderOf q ^ (2 * w.length + Module.finrank ℤ Λ) := by
  obtain ⟨B, -⟩ := exists_basis (G := G) (q := q) hw
  rw [Module.finrank_eq_card_basis B]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

/-- The `E_i`, `F_i` and `K_μ` generate the small quantum group. -/
private theorem eq_top_of_generators {S : Subalgebra ℂ (SmallHopf G q)}
    (hE : ∀ i, E G q i ∈ S) (hF : ∀ i, F G q i ∈ S) (hK : ∀ μ : Λ →+ ℤ, K G q μ ∈ S) :
    S = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
    exacts [hE i, hF i, hK μ]
  | algebraMap r => exact S.algebraMap_mem r
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | mul x y _ _ hx hy => exact S.mul_mem hx hy

private theorem qBinomial_orderOf (i : I) {m : ℕ} (hm : orderOf q = m + 1 + 1) :
    QuantumGroup.qBinomial (q ^ G.cartan.d i) (m + 1 + 1) (m + 1) = 0 := by
  have h1 : (q ^ G.cartan.d i) ^ (m + 1 + 1) = 1 := by
    rw [← hm, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have h2 := pow_d_sub_ne_zero (G := G) (q := q) (i := i) (n := 1) fun h => by
    have h3 := Int.le_of_dvd one_pos h
    omega
  rw [zpow_one, zpow_neg, zpow_one] at h2
  refine (mul_eq_zero.1 ((qBinomial_succ_mul _ _).trans ?_)).resolve_right h2
  rw [h1, inv_one, sub_self]

private theorem E_pow_orderOf (i : I) : E G q i ^ orderOf q = 0 := by
  refine (map_pow (Ideal.Quotient.mk (kernel G q)) _ _).symm.trans ?_
  refine (congrArg (a₂ := 0) (Ideal.Quotient.mk (kernel G q)) ?_).trans (map_zero _)
  refine Subtype.ext ?_
  change RestrictedUq.E G.latticeDatum ℂ q i 1 ^ orderOf q = 0
  have h (n : ℕ) : ∃ c : ℂ, RestrictedUq.E G.latticeDatum ℂ q i 1 ^ (n + 1) =
      c • RestrictedUq.E G.latticeDatum ℂ q i (n + 1) := by
    induction n with
    | zero => exact ⟨1, by rw [zero_add, pow_one, one_smul]⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      rw [pow_succ, hc, smul_mul_assoc, RestrictedUq.E_mul_E, smul_smul]
      exact ⟨_, rfl⟩
  have h1 := (Fact.out : G.IsFrobeniusOrder q).one_lt
  obtain ⟨m, hm⟩ : ∃ m, orderOf q = m + 1 + 1 := ⟨orderOf q - 2, by omega⟩
  have h0 : RestrictedUq.E G.latticeDatum ℂ q i (m + 1) *
      RestrictedUq.E G.latticeDatum ℂ q i 1 = 0 := by
    rw [RestrictedUq.E_mul_E]
    refine smul_eq_zero_of_left ?_ _
    exact qBinomial_orderOf i hm
  obtain ⟨c, hc⟩ := h m
  rw [hm, pow_succ, hc, smul_mul_assoc, h0, smul_zero]

private theorem F_pow_orderOf (i : I) : F G q i ^ orderOf q = 0 := by
  refine (map_pow (Ideal.Quotient.mk (kernel G q)) _ _).symm.trans ?_
  refine (congrArg (a₂ := 0) (Ideal.Quotient.mk (kernel G q)) ?_).trans (map_zero _)
  refine Subtype.ext ?_
  change RestrictedUq.F G.latticeDatum ℂ q i 1 ^ orderOf q = 0
  have h (n : ℕ) : ∃ c : ℂ, RestrictedUq.F G.latticeDatum ℂ q i 1 ^ (n + 1) =
      c • RestrictedUq.F G.latticeDatum ℂ q i (n + 1) := by
    induction n with
    | zero => exact ⟨1, by rw [zero_add, pow_one, one_smul]⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      rw [pow_succ, hc, smul_mul_assoc, RestrictedUq.F_mul_F, smul_smul]
      exact ⟨_, rfl⟩
  have h1 := (Fact.out : G.IsFrobeniusOrder q).one_lt
  obtain ⟨m, hm⟩ : ∃ m, orderOf q = m + 1 + 1 := ⟨orderOf q - 2, by omega⟩
  have h0 : RestrictedUq.F G.latticeDatum ℂ q i (m + 1) *
      RestrictedUq.F G.latticeDatum ℂ q i 1 = 0 := by
    rw [RestrictedUq.F_mul_F]
    refine smul_eq_zero_of_left ?_ _
    exact qBinomial_orderOf i hm
  obtain ⟨c, hc⟩ := h m
  rw [hm, pow_succ, hc, smul_mul_assoc, h0, smul_zero]

/-- The coproduct of the small subalgebra is the restriction of the ambient one. -/
private theorem map_val_comul (x : G.smallSubalgebra q) :
    TensorProduct.map (G.smallSubalgebra q).val.toLinearMap (G.smallSubalgebra q).val.toLinearMap
      (Coalgebra.comul (R := ℂ) x) =
        Coalgebra.comul (R := ℂ) (x : RestrictedUq G.latticeDatum ℂ q) := by
  simp [CoalgebraStruct.comul, Subalgebra.comulOfFractionRing]
  refine Eq.trans (apply_ofInjective_symm _ _ _ ?_ _) ?_
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      first
        | (simp [Subalgebra.tensorVal]; done)
        | rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  · rfl

private theorem comul_E (i : I) : Coalgebra.comul (R := ℂ) (E G q i) =
    E G q i ⊗ₜ[ℂ] K G q (G.latticeDatum.root i) + 1 ⊗ₜ[ℂ] E G q i := by
  let x : G.smallSubalgebra q :=
    ⟨RestrictedUq.E G.latticeDatum ℂ q i 1, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))⟩
  let y : G.smallSubalgebra q :=
    ⟨RestrictedUq.K G.latticeDatum ℂ q (G.latticeDatum.root i),
      Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩
  have h : Coalgebra.comul (R := ℂ) x = x ⊗ₜ[ℂ] y + 1 ⊗ₜ[ℂ] x := by
    apply map_val_injective (G.smallSubalgebra q)
    refine (map_val_comul x).trans ((RestrictedUq.comul_E_one _ ℂ q i).trans ?_)
    rw [map_add]
    rfl
  refine (congrArg (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ (kernel G q))
    (Ideal.Quotient.mkₐ ℂ (kernel G q))) h).trans ?_
  rw [map_add]
  rfl

private theorem comul_F (i : I) : Coalgebra.comul (R := ℂ) (F G q i) =
    F G q i ⊗ₜ[ℂ] 1 + K G q (-G.latticeDatum.root i) ⊗ₜ[ℂ] F G q i := by
  let x : G.smallSubalgebra q :=
    ⟨RestrictedUq.F G.latticeDatum ℂ q i 1, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))⟩
  let y : G.smallSubalgebra q :=
    ⟨RestrictedUq.K G.latticeDatum ℂ q (-G.latticeDatum.root i),
      Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩
  have h : Coalgebra.comul (R := ℂ) x = x ⊗ₜ[ℂ] 1 + y ⊗ₜ[ℂ] x := by
    apply map_val_injective (G.smallSubalgebra q)
    refine (map_val_comul x).trans ((RestrictedUq.comul_F_one _ ℂ q i).trans ?_)
    rw [map_add]
    rfl
  refine (congrArg (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ (kernel G q))
    (Ideal.Quotient.mkₐ ℂ (kernel G q))) h).trans ?_
  rw [map_add]
  rfl

private theorem comul_K (μ : Λ →+ ℤ) : Coalgebra.comul (R := ℂ) (K G q μ) =
    K G q μ ⊗ₜ[ℂ] K G q μ := by
  let x : G.smallSubalgebra q :=
    ⟨RestrictedUq.K G.latticeDatum ℂ q μ, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩
  have h : Coalgebra.comul (R := ℂ) x = x ⊗ₜ[ℂ] x := by
    apply map_val_injective (G.smallSubalgebra q)
    exact (map_val_comul x).trans (RestrictedUq.comul_K _ ℂ q μ)
  exact (congrArg (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ (kernel G q))
    (Ideal.Quotient.mkₐ ℂ (kernel G q))) h).trans rfl

end General

section SlTwo

open ReductiveDatum (sl2)

variable {q : ℂˣ}

/-- The `K_μ` of `SL₂` are powers of that of the coroot. -/
private theorem K_eq_pow (μ : ℤ →+ ℤ) [Fact (sl2.IsFrobeniusOrder q)] :
    ∃ n : ℕ, K sl2 q μ = K sl2 q (AddMonoidHom.id ℤ) ^ n := by
  have hℓ : (orderOf q : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (Fact.out : sl2.IsFrobeniusOrder q).one_lt).ne'
  refine ⟨(μ 1 % orderOf q).toNat, ?_⟩
  have h : μ = (μ 1 % orderOf q).toNat • AddMonoidHom.id ℤ +
      orderOf q • ((μ 1 / orderOf q) • AddMonoidHom.id ℤ) := by
    refine AddMonoidHom.ext_int ?_
    simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, nsmul_eq_mul,
      smul_eq_mul, mul_one]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hℓ), Int.emod_add_mul_ediv]
  conv_lhs => rw [h, K_add, ← K_pow, ← K_pow, K_pow_orderOf, mul_one]

variable [hodd : Fact (Odd (orderOf q))] [hζ : Fact (IsPrimitiveRoot (q : ℂ) (orderOf q))]

/-- **For `SL₂` the small quantum group is that of `sl₂`**, presented by `E`, `F` and `K`, as a
bialgebra. -/
theorem exists_smallSlTwo_equiv (h1 : 1 < orderOf q) :
    ∃ e : SmallSlTwo q (orderOf q) ≃ₐc[ℂ] SmallHopf sl2 q,
      e (SmallSlTwo.E q _) = E sl2 q 0 ∧ e (SmallSlTwo.F q _) = F sl2 q 0 ∧
        e (SmallSlTwo.K q _) = K sl2 q (AddMonoidHom.id ℤ) := by
  have hG : Fact (sl2.IsFrobeniusOrder q) := ⟨⟨h1, hodd.1, fun i => Nat.coprime_one_right _⟩⟩
  have hroot : sl2.latticeDatum.root 0 = AddMonoidHom.id ℤ := one_smul ℤ _
  have hinv : K sl2 q (AddMonoidHom.id ℤ) ^ (orderOf q - 1) = K sl2 q (-AddMonoidHom.id ℤ) := by
    have h2 : K sl2 q (AddMonoidHom.id ℤ) ^ (orderOf q - 1) * K sl2 q (AddMonoidHom.id ℤ) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel h1.le, K_pow_orderOf]
    exact left_inv_eq_right_inv h2 (K_mul_K_neg _)
  have hd : sl2.cartan.d 0 = 1 := rfl
  have hq2 : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := by
    have h2 := pow_d_sub_ne_zero (G := sl2) (q := q) (i := 0) (n := 1) fun h => by
      have h3 := Int.le_of_dvd one_pos h
      omega
    rwa [zpow_one, zpow_neg, zpow_one, hd, pow_one, Units.val_inv_eq_inv_val] at h2
  let φ : SmallSlTwo q (orderOf q) →ₐ[ℂ] SmallHopf sl2 q :=
    SmallSlTwo.lift (E sl2 q 0) (F sl2 q 0) (K sl2 q (AddMonoidHom.id ℤ)) (K_pow_orderOf _)
      (E_pow_orderOf _) (F_pow_orderOf _) (K_mul_E _ _)
      ((K_mul_F _ _).trans (by
        congr 1
        change ((q ^ (-2 : ℤ) : ℂˣ) : ℂ) = _
        simp [zpow_neg, zpow_ofNat]))
      (by
        have h2 := smul_E_mul_F_sub (G := sl2) (q := q) 0
        rw [hroot, hd, pow_one, Units.val_inv_eq_inv_val] at h2
        rw [hinv, ← h2, smul_smul, inv_mul_cancel₀ hq2, one_smul])
  have hE : φ (SmallSlTwo.E q _) = E sl2 q 0 := SmallSlTwo.lift_E ..
  have hF : φ (SmallSlTwo.F q _) = F sl2 q 0 := SmallSlTwo.lift_F ..
  have hK : φ (SmallSlTwo.K q _) = K sl2 q (AddMonoidHom.id ℤ) := SmallSlTwo.lift_K ..
  have hsurj : Function.Surjective φ := by
    refine (AlgHom.range_eq_top φ).1
      (eq_top_of_generators (fun i => ?_) (fun i => ?_) fun μ => ?_)
    · exact ⟨_, Subsingleton.elim 0 i ▸ hE⟩
    · exact ⟨_, Subsingleton.elim 0 i ▸ hF⟩
    · obtain ⟨n, hn⟩ := K_eq_pow (q := q) μ
      exact ⟨SmallSlTwo.K q _ ^ n, (map_pow φ _ n).trans ((congrArg (· ^ n) hK).trans hn.symm)⟩
  have : Module.Finite ℂ (SmallSlTwo q (orderOf q)) := SmallSlTwo.module_finite ..
  have hbij : Function.Bijective φ := by
    refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap) ?_).2
      hsurj, hsurj⟩
    rw [SmallSlTwo.finrank_eq, finrank_eq (G := sl2) CartanDatum.isLongestWord_typeA_one,
      Module.finrank_self]
    rfl
  let ψ : SmallSlTwo q (orderOf q) →ₐc[ℂ] SmallHopf sl2 q := BialgHom.ofAlgHom φ
    (SmallSlTwo.algHom_ext _ _
      (by simp only [AlgHom.comp_apply, hE, Bialgebra.counitAlgHom_apply, counit_E,
        SmallSlTwo.counit_E])
      (by simp only [AlgHom.comp_apply, hF, Bialgebra.counitAlgHom_apply, counit_F,
        SmallSlTwo.counit_F])
      (by simp only [AlgHom.comp_apply, hK, Bialgebra.counitAlgHom_apply, counit_K,
        SmallSlTwo.counit_K]))
    (SmallSlTwo.algHom_ext _ _
      (by simp only [AlgHom.comp_apply, hE, hK, Bialgebra.comulAlgHom_apply, comul_E,
        hroot, SmallSlTwo.comul_E, map_add, Algebra.TensorProduct.map_tmul, map_one])
      (by simp only [AlgHom.comp_apply, hF, hK, Bialgebra.comulAlgHom_apply, comul_F,
        hroot, SmallSlTwo.comul_F, map_add, Algebra.TensorProduct.map_tmul, map_one, map_pow, hinv])
      (by simp only [AlgHom.comp_apply, hK, Bialgebra.comulAlgHom_apply, comul_K,
        SmallSlTwo.comul_K, Algebra.TensorProduct.map_tmul]))
  exact ⟨BialgEquiv.ofBijective ψ hbij, hE, hF, hK⟩

end SlTwo

end Supplements.SmallHopf
