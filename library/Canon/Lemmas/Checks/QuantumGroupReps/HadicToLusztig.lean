/-
The weight representations of the h-adic quantum group of a reductive group as representations of
Lusztig's integral form.
-/
import Canon.Lemmas.Checks.QuantumGroupReps.HadicAction
import Canon.Lemmas.QuantumGroup.RestrictedCartanPower
import Canon.Lemmas.QuantumGroup.SquareSwitch

/-!
# From the h-adic quantum group to Lusztig's integral form

For a connected reductive group `G`, a weight representation of the h-adic quantum group, given by
the Drinfeld–Jimbo generators, is an object of the category `Rep_q(G)` over `ℂ⟦ħ⟧` at
`q = exp ħ`, free of finite rank.

* `Checks.QuantumGroupReps.toLusztig M`: the object of `Rep_q(G)`.
-/

open PowerSeries TensorProduct QuantumGroup QuantumGroup.HadicWeightRep

noncomputable section

namespace Checks.QuantumGroupReps

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ))} [IsRootForm G B]
  [DecidableEq I] (M : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G))

/-- The action of Lusztig's integral form on a weight representation. -/
def action : RestrictedUq G.latticeDatum ℂ⟦X⟧ formalParameter →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M.M :=
  (existsUnique_action M).choose

/-- The element `E_i^(1)` acts as `E i`. -/
theorem action_E (i : I) : action M (RestrictedUq.E _ _ _ i 1) = M.E i :=
  (existsUnique_action M).choose_spec.1.1 i

/-- The element `F_i^(1)` acts as `F i`. -/
theorem action_F (i : I) : action M (RestrictedUq.F _ _ _ i 1) = M.F i :=
  (existsUnique_action M).choose_spec.1.2.1 i

/-- The element `K_μ` acts as `exp (ħ μ)`. -/
theorem action_K (μ : Λ →+ ℤ) :
    action M (RestrictedUq.K _ _ _ μ) = torus M ((Int.castAddHom ℂ).comp μ) :=
  (existsUnique_action M).choose_spec.1.2.2 μ

omit [DecidableEq I] in
/-- The powers of `q_i` are series `q ^ c`. -/
theorem formalParameter_pow_zpow (i : I) (n : ℤ) :
    (formalParameter ^ G.cartan.d i) ^ n = hadicPow ((G.cartan.d i * n : ℤ) : ℂ) := by
  rw [hadicPow_intCast, zpow_mul, zpow_natCast]

omit [DecidableEq I] in
/-- The quantum factorials at `q_i` are invertible. -/
theorem isUnit_qFactorial (i : I) (n : ℕ) :
    IsUnit (qFactorial (formalParameter ^ G.cartan.d i) n) := by
  rw [isUnit_iff_constantCoeff, ← zpow_one (formalParameter ^ G.cartan.d i),
    formalParameter_pow_zpow]
  exact (constantCoeff_qFactorial_hadicPow_ne_zero _ n).isUnit

/-- The quantum factorial of `n` times the action of `E_i^(n)` is the power `E i ^ n`. -/
theorem smul_action_E (i : I) (n : ℕ) :
    qFactorial (formalParameter ^ G.cartan.d i) n • action M (RestrictedUq.E _ _ _ i n) =
      M.E i ^ n := by
  rw [← action_E, ← map_pow, RestrictedUq.E_one_pow, map_smul]

/-- The quantum factorial of `n` times the action of `F_i^(n)` is the power `F i ^ n`. -/
theorem smul_action_F (i : I) (n : ℕ) :
    qFactorial (formalParameter ^ G.cartan.d i) n • action M (RestrictedUq.F _ _ _ i n) =
      M.F i ^ n := by
  rw [← action_F, ← map_pow, RestrictedUq.F_one_pow, map_smul]

/-- The element `K_μ` multiplies a vector of weight `x` by `q ^ μ x`. -/
theorem action_K_apply (μ : Λ →+ ℤ) (x : Λ) (v : M.M) (hv : v ∈ weightSpace M.H (weightForm x)) :
    action M (RestrictedUq.K _ _ _ μ) v = ((formalParameter ^ μ x : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) • v := by
  rw [action_K, torus_apply _ hv, ← hadicPow_intCast]
  rfl

/-- The binomial elements act on the weight spaces by Gaussian binomial coefficients. -/
theorem action_kBinomial_apply (i : I) (c : ℤ) (t : ℕ) (x : Λ) (v : M.M)
    (hv : v ∈ weightSpace M.H (weightForm x)) :
    action M (RestrictedUq.kBinomial _ _ _ i c t) v =
      qBinomialInt (formalParameter ^ G.cartan.d i) (G.coroot i x + c) t • v := by
  have hK : ∀ n : ℤ, action M (RestrictedUq.K _ _ _ (n • G.latticeDatum.root i)) v =
      (((formalParameter ^ G.cartan.d i) ^ (n * G.coroot i x) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) • v := fun n => by
    rw [action_K_apply M _ x v hv, ← zpow_natCast, ← zpow_mul]
    congr 3
    change n * (G.cartan.d i * G.coroot i x) = _
    ring
  have hK1 := hK 1
  have hK2 := hK (-1)
  rw [one_smul, one_mul] at hK1
  rw [neg_smul, one_smul, neg_one_mul] at hK2
  induction t with
  | zero => rw [RestrictedUq.kBinomial_zero, map_one, qBinomialInt_zero_right, one_smul,
      Module.End.one_apply]
  | succ t ih =>
    have hne : (((formalParameter ^ G.cartan.d i) ^ ((t : ℤ) + 1) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) -
        (((formalParameter ^ G.cartan.d i) ^ (-((t : ℤ) + 1)) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) ≠ 0 := fun h => by
      have h1 := Units.ext (sub_eq_zero.mp h)
      rw [formalParameter_pow_zpow, formalParameter_pow_zpow] at h1
      have h2 := Int.cast_injective (hadicPow_injective h1)
      have h3 := G.cartan.d_pos i
      have h4 : (0 : ℤ) < G.cartan.d i * ((t : ℤ) + 1) := by positivity
      linarith
    refine smul_right_injective M.M hne ?_
    have h := congrArg (fun a => action M a v)
      (RestrictedUq.sub_inv_smul_kBinomial_succ G.latticeDatum ℂ⟦X⟧ formalParameter i c t)
    simp only [map_smul, map_mul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      Module.End.mul_apply, hK1, hK2, ih, smul_smul, ← sub_smul] at h
    refine h.trans (Eq.trans (congrArg (· • v) ?_) (smul_smul _ _ v).symm)
    have e1 := sub_inv_mul_qInt (formalParameter ^ G.cartan.d i) ((t : ℤ) + 1)
    have e2 := sub_inv_mul_qInt (formalParameter ^ G.cartan.d i) (G.coroot i x + c - t)
    have e3 := qInt_mul_qBinomialInt_succ (formalParameter ^ G.cartan.d i) (G.coroot i x + c) t
    have e4 := val_zpow_mul_val_zpow (formalParameter ^ G.cartan.d i)
      (show c - (t : ℤ) + G.coroot i x = G.coroot i x + c - t by ring)
    have e5 := val_zpow_mul_val_zpow (formalParameter ^ G.cartan.d i)
      (show -(c - (t : ℤ)) + -G.coroot i x = -(G.coroot i x + c - t) by ring)
    rw [← e1, e4, e5, ← e2, mul_assoc, mul_assoc, e3]

/-- **A weight representation of the h-adic quantum group as an object of `Rep_q(G)`.** -/
def toLusztig : LusztigRep G ℂ⟦X⟧ formalParameter where
  V := M.M
  ρ := action M
  weight x := weightSpace M.H (weightForm x)
  iSupIndep_weight := (iSupIndep_weightSpace M.H).comp weightForm_injective
  iSup_weight := by
    refine le_antisymm le_top (M.iSup_weightSpace.symm.le.trans (iSup_le fun l => ?_))
    by_cases hl : weightSpace M.H l = ⊥
    · rw [hl]
      exact bot_le
    · obtain ⟨x, rfl⟩ := M.mem_of_weightSpace_ne_bot l hl
      exact le_iSup (fun x => weightSpace M.H (weightForm x)) x
  K_apply := action_K_apply M
  kBinomial_apply := action_kBinomial_apply M
  E_mem i r x v hv := by
    refine ((weightSpace M.H _).smul_mem_iff_of_isUnit (isUnit_qFactorial (G := G) i r)).mp ?_
    rw [← LinearMap.smul_apply, smul_action_E, map_add, map_nsmul]
    exact pow_E_mem_weightSpace M i hv r
  F_mem i r x v hv := by
    refine ((weightSpace M.H _).smul_mem_iff_of_isUnit (isUnit_qFactorial (G := G) i r)).mp ?_
    rw [← LinearMap.smul_apply, smul_action_F, map_sub, map_nsmul]
    exact pow_F_mem_weightSpace M i hv r
  finite_E i v := by
    obtain ⟨n, hn⟩ := exists_pow_E_eq_zero M i
    refine (Set.finite_lt_nat n).subset fun r hr => ?_
    by_contra h
    refine hr ((isUnit_qFactorial (G := G) i r).smul_eq_zero.mp ?_)
    rw [← LinearMap.smul_apply, smul_action_E, pow_eq_zero_of_le (not_lt.mp h) hn,
      LinearMap.zero_apply]
  finite_F i v := by
    obtain ⟨n, hn⟩ := exists_pow_F_eq_zero M i
    refine (Set.finite_lt_nat n).subset fun r hr => ?_
    by_contra h
    refine hr ((isUnit_qFactorial (G := G) i r).smul_eq_zero.mp ?_)
    rw [← LinearMap.smul_apply, smul_action_F, pow_eq_zero_of_le (not_lt.mp h) hn,
      LinearMap.zero_apply]

end Checks.QuantumGroupReps

end
