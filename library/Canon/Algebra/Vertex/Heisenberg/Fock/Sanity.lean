import Canon.Algebra.Lie.Loop.CentralExtension
import Canon.Algebra.Vertex.Heisenberg.Fock

set_option maxSynthPendingDepth 3

open VertexOperator TensorProduct LieModule.Cohomology LieAlgebra LieAlgebra.FockModule

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace VertexOperator.Sanity

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- `∂_z^{(0)} A = A`. -/
theorem hasseDeriv_zero (B : VertexOperator R V) : VertexOperator.hasseDeriv 0 B = B := by
  ext v k
  change (LaurentSeries.hasseDeriv R 0 ((HahnModule.of R).symm (B v))).coeff k = _
  rw [LaurentSeries.hasseDeriv_zero]
  rfl

/-- Test of (2.2-8): `Y(F_i[[-1]]|0⟩, z) = F_i(z)`, mode by mode. -/
theorem IsPBWStateField.ncoeff_Y {vac : V} {F : ι → VertexOperator R V}
    {Y : V →ₗ[R] VertexOperator R V} (hY : IsPBWStateField vac F Y) (i : ι) (n : ℤ) :
    (Y (((F i)[[-1]]) vac))[[n]] = (F i)[[n]] := by
  have h := hY.2 i 0 vac
  rw [Nat.cast_zero, neg_zero, zero_sub, hasseDeriv_zero] at h
  rw [h]
  ext v
  simp only [VertexOperator.normalOrder, VertexOperator.normalOrderTerm]
  simp
  rw [finsum_eq_single _ (-n - 1) (fun k hk => by
    simp [hY.1, show k - (-n - 1) - 1 ≠ -1 by omega])]
  simp only [hY.1, show -n - 1 - (-n - 1) - 1 = -1 by ring, if_true, mul_one, one_mul, ite_self]
  rw [show -(-n - 1) - 1 = n by ring]

/-- Degenerate case: with no generating fields, (2.2-8) is exactly `Y(|0⟩, z) = Id`. -/
theorem isPBWStateField_empty (vac : V) (F : Empty → VertexOperator R V)
    (Y : V →ₗ[R] VertexOperator R V) :
    IsPBWStateField vac F Y ↔ ∀ n : ℤ, (Y vac)[[n]] = if n = -1 then 1 else 0 :=
  ⟨fun h => h.1, fun h => ⟨h, fun i => i.elim⟩⟩

/-- Degenerate case: on a nonzero `V`, `Y = 0` is not a PBW state field (`Y(|0⟩, z) ≠ Id`). -/
theorem not_isPBWStateField_zero [Nontrivial V] (vac : V) (F : ι → VertexOperator R V) :
    ¬ IsPBWStateField vac F 0 := by
  rintro ⟨h, -⟩
  simpa using h (-1)

end VertexOperator.Sanity

namespace LieAlgebra.FockModule.Sanity

section General

variable {R h : Type*} [CommRing R] [LieRing h] [LieAlgebra R h]
  (c : twoCocycle R (loopAlgebra R ℤ h) (TrivialLieModule R (loopAlgebra R ℤ h) R))
  (χ χ' : Module.Dual R h)

/-- `x |χ⟩` is the class of `ι x`. -/
theorem act_highestWeight (x : ofTwoCocycle c) :
    act c χ x (highestWeight c χ) = Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι R x) := by
  change UniversalEnvelopingAlgebra.ι R x • (Submodule.Quotient.mk 1 : FockModule c χ) = _
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-- `b_{a,n}|χ⟩ = 0` for `n > 0`. -/
theorem act_mode_pos_highestWeight (a : h) (n : ℤ) (hn : 0 < n) :
    act c χ (mode c a n) (highestWeight c χ) = 0 := by
  rw [act_highestWeight, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl (Or.inl ⟨a, n, hn, rfl⟩))

/-- `b_{a,0}|χ⟩ = χ(a)|χ⟩`. -/
theorem act_mode_zero_highestWeight (a : h) :
    act c χ (mode c a 0) (highestWeight c χ) = χ a • highestWeight c χ := by
  rw [act_highestWeight, ← sub_eq_zero, highestWeight, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, ← Algebra.algebraMap_eq_smul_one]
  exact Submodule.subset_span (Or.inl (Or.inr ⟨a, rfl⟩))

/-- `𝟏|χ⟩ = |χ⟩`. -/
theorem act_central_highestWeight :
    act c χ (central c) (highestWeight c χ) = highestWeight c χ := by
  rw [act_highestWeight, highestWeight, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr rfl)

/-- Degenerate case `γ = 0`: the identity is a translation operator `π_χ → π_χ`. -/
theorem translation_refl_nonempty : Nonempty (Translation c χ χ) :=
  ⟨⟨LinearMap.id, rfl, fun _ _ _ => rfl⟩⟩

/-- `b_{s a, n} = s b_{a,n}`. -/
theorem act_mode_smul (s : R) (a : h) (n : ℤ) (v : FockModule c χ) :
    act c χ (mode c (s • a) n) v = s • act c χ (mode c a n) v := by
  have e : mode c (s • a) n = s • mode c a n := by
    simp only [mode, tmul_smul, ← of_smul, Prod.smul_mk, smul_zero]
  rw [e]
  change UniversalEnvelopingAlgebra.ι R (s • mode c a n) • v =
    s • (UniversalEnvelopingAlgebra.ι R (mode c a n) • v)
  rw [map_smul, smul_assoc]

/-- Reuse agreement: `FockModule.central c` is `LieAlgebra.ofTwoCocycle.central c`
(Canon.Algebra.Lie.Loop.CentralExtension, node rt-def-level). -/
theorem central_eq_ofTwoCocycle_central : central c = ofTwoCocycle.central c :=
  rfl

/-- `(s x)· = s (x·)` on `π_χ`. -/
theorem act_smul_apply (s : R) (x : ofTwoCocycle c) (v : FockModule c χ) :
    act c χ (s • x) v = s • act c χ x v := by
  change UniversalEnvelopingAlgebra.ι R (s • x) • v = s • (UniversalEnvelopingAlgebra.ι R x • v)
  rw [map_smul, smul_assoc]

/-- `0 ∈ ĥ` acts by `0`. -/
theorem act_zero_apply (v : FockModule c χ) : act c χ 0 v = 0 := by
  change UniversalEnvelopingAlgebra.ι R (0 : ofTwoCocycle c) • v = 0
  rw [map_zero, zero_smul]

/-- `x (y v) = [x, y] v + y (x v)` on `π_χ`. -/
theorem act_act (x y : ofTwoCocycle c) (v : FockModule c χ) :
    act c χ x (act c χ y v) = act c χ ⁅x, y⁆ v + act c χ y (act c χ x v) := by
  change UniversalEnvelopingAlgebra.ι R x • UniversalEnvelopingAlgebra.ι R y • v =
    UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ • v +
      UniversalEnvelopingAlgebra.ι R y • UniversalEnvelopingAlgebra.ι R x • v
  rw [LieHom.map_lie, Ring.lie_def, sub_smul, mul_smul, mul_smul, sub_add_cancel]

/-- If `x|χ⟩ = 0` and `[x, y] = s 𝟏`, then `x y|χ⟩ = s|χ⟩`. -/
theorem act_act_highestWeight_of_lie (x y : ofTwoCocycle c) (s : R)
    (hx : act c χ x (highestWeight c χ) = 0) (hxy : ⁅x, y⁆ = s • central c) :
    act c χ x (act c χ y (highestWeight c χ)) = s • highestWeight c χ := by
  rw [act_act, hx, map_zero, add_zero, hxy, act_smul_apply, act_central_highestWeight]

variable [Algebra ℚ R]

/-- Reuse agreement with `FockShift.vertexOperator` (Canon.Algebra.Vertex.FieldTheory.VertexAlgebra,
node rt-con-vertex-operator): a `FockShift` with modes `b_{γ,n}` on `π_0` and shift `T` has the
vertex operator `vertexOperator c χ' γ T hfin`. -/
theorem fockShift_vertexOperator_eq (γ : h) (T : Translation c 0 χ')
    (hfin : ∀ v, ∃ N : ℕ, ∀ q, N ≤ q → annihilationCoeff c 0 γ q v = 0)
    (F : FockShift R (FockModule c 0) (FockModule c χ'))
    (hmode : F.mode = fun n => act c 0 (mode c γ n)) (hshift : F.shift = T.toLinearMap) :
    F.vertexOperator = vertexOperator c χ' γ T hfin := by
  obtain ⟨mode', norm, lie_mode, mode_zero, shift, modeQ, _, _, fin⟩ := F
  dsimp only at hmode hshift
  subst hmode hshift
  rfl

/-- The `w^0` coefficient of an exponential series is `1`. -/
theorem expSeriesCoeff_zero {M : Type*} [AddCommGroup M] [Module R M]
    (f : ℕ → Module.End R M) : Module.End.expSeriesCoeff f 0 = 1 := by
  simp [Module.End.expSeriesCoeff]

/-- The `w^1` coefficient of `exp(∑ f_n wⁿ)` is `f_1`. -/
theorem expSeriesCoeff_one {M : Type*} [AddCommGroup M] [Module R M]
    (f : ℕ → Module.End R M) : Module.End.expSeriesCoeff f 1 = f 1 := by
  simp [Module.End.expSeriesCoeff, Finset.sum_range_succ, PowerSeries.coeff_mk]

/-- If every `f_n`, `n ≥ 1`, kills `v`, the higher coefficients of `exp(∑ f_n wⁿ)` kill `v`. -/
theorem expSeriesCoeff_apply_eq_zero {M : Type*} [AddCommGroup M] [Module R M]
    (f : ℕ → Module.End R M) (v : M) (hv : ∀ n, 1 ≤ n → f n v = 0) (q : ℕ) (hq : q ≠ 0) :
    Module.End.expSeriesCoeff f q v = 0 := by
  have key : ∀ k p : ℕ,
      PowerSeries.coeff p ((PowerSeries.mk fun n => if n = 0 then 0 else f n) ^ (k + 1)) v = 0 := by
    intro k p
    rw [pow_succ, PowerSeries.coeff_mul, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Module.End.mul_apply, PowerSeries.coeff_mk]
    split_ifs with hx
    · rw [LinearMap.zero_apply, map_zero]
    · rw [hv _ (by omega), map_zero]
  simp only [Module.End.expSeriesCoeff, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases k with _ | k
  · rw [pow_zero, PowerSeries.coeff_one, if_neg hq, LinearMap.zero_apply, smul_zero]
  · rw [key, smul_zero]

/-- `exp(-∑_{n>0} b_{γ,n} z^{-n}/n)|0⟩ = |0⟩`, coefficientwise. -/
theorem annihilation_coeff_highestWeight (γ : h)
    (hfin : ∀ v, ∃ N : ℕ, ∀ q, N ≤ q → annihilationCoeff c 0 γ q v = 0) (m : ℤ) :
    (annihilation c γ hfin (highestWeight c 0)).coeff m =
      if m = 0 then highestWeight c 0 else 0 := by
  simp only [annihilation, LinearMap.coe_mk, AddHom.coe_mk, HahnSeries.coeff_ofSuppBddBelow]
  by_cases hm : m = 0
  · subst hm
    simp [annihilationCoeff, expSeriesCoeff_zero]
  · rw [if_neg hm]
    split_ifs with h1
    · refine expSeriesCoeff_apply_eq_zero _ _ (fun n hn => ?_) _ (by omega)
      rw [LinearMap.smul_apply, act_mode_pos_highestWeight c 0 γ n (by omega), smul_zero]
    · rfl

/-- The `zⁿ` coefficient of `V_γ(z)|0⟩` is `T` of the `wⁿ` coefficient of
`exp(∑_{m>0} b_{γ,-m} wᵐ/m)` on `|0⟩`. -/
theorem vertexOperator_coeff_highestWeight (γ : h) (T : Translation c 0 χ')
    (hfin : ∀ v, ∃ N : ℕ, ∀ q, N ≤ q → annihilationCoeff c 0 γ q v = 0) (n : ℕ) :
    ((HahnModule.of R).symm (vertexOperator c χ' γ T hfin (highestWeight c 0))).coeff n =
      T.toLinearMap (Module.End.expSeriesCoeff
        (fun m => algebraMap ℚ R (m : ℚ)⁻¹ • act c 0 (mode c γ (-m))) n (highestWeight c 0)) := by
  change ∑ᶠ k : ℕ, (T.toLinearMap ∘ₗ Module.End.expSeriesCoeff
      (fun m => algebraMap ℚ R (m : ℚ)⁻¹ • act c 0 (mode c γ (-m))) k)
      ((annihilation c γ hfin (highestWeight c 0)).coeff ((n : ℤ) - k)) = _
  simp only [annihilation_coeff_highestWeight]
  rw [finsum_eq_single _ n (fun k hk => by
    rw [if_neg (by omega), map_zero])]
  simp

/-- `V_γ(z)|0⟩ = |χ'⟩ + O(z)`: the constant term is `T|0⟩ = |χ'⟩`. -/
theorem vertexOperator_coeff_zero_highestWeight (γ : h) (T : Translation c 0 χ')
    (hfin : ∀ v, ∃ N : ℕ, ∀ q, N ≤ q → annihilationCoeff c 0 γ q v = 0) :
    ((HahnModule.of R).symm (vertexOperator c χ' γ T hfin (highestWeight c 0))).coeff 0 =
      highestWeight c χ' := by
  have := vertexOperator_coeff_highestWeight c χ' γ T hfin 0
  rw [Nat.cast_zero] at this
  rw [this, expSeriesCoeff_zero, Module.End.one_apply, T.map_highestWeight]

/-- The `z¹` coefficient of `V_γ(z)|0⟩` is `b_{γ,-1}|χ'⟩` (sign of the creation exponent). -/
theorem vertexOperator_coeff_one_highestWeight (γ : h) (T : Translation c 0 χ')
    (hfin : ∀ v, ∃ N : ℕ, ∀ q, N ≤ q → annihilationCoeff c 0 γ q v = 0) :
    ((HahnModule.of R).symm (vertexOperator c χ' γ T hfin (highestWeight c 0))).coeff 1 =
      act c χ' (mode c γ (-1)) (highestWeight c χ') := by
  have := vertexOperator_coeff_highestWeight c χ' γ T hfin 1
  rw [Nat.cast_one] at this
  rw [this, expSeriesCoeff_one, Nat.cast_one, inv_one, map_one, one_smul, Nat.cast_one,
    ← LinearMap.comp_apply, T.comp_act_mode γ (-1) (by norm_num), LinearMap.comp_apply,
    T.map_highestWeight]

/-- If `f_n v = 0` for `n ≥ 2` and every `f_n`, `n ≥ 1`, kills `f_1 v`, the coefficients of
`w^q`, `q ≥ 2`, of `exp(∑ f_n wⁿ)` kill `v`. -/
theorem expSeriesCoeff_apply_eq_zero_two {M : Type*} [AddCommGroup M] [Module R M]
    (f : ℕ → Module.End R M) (v : M) (hv : ∀ n, 2 ≤ n → f n v = 0)
    (hw : ∀ n, 1 ≤ n → f n (f 1 v) = 0) (q : ℕ) (hq : 2 ≤ q) :
    Module.End.expSeriesCoeff f q v = 0 := by
  have hF : ∀ (b : ℕ) (w : M),
      PowerSeries.coeff b (PowerSeries.mk fun n => if n = 0 then 0 else f n) w =
        if b = 0 then 0 else f b w := fun b w => by
    rw [PowerSeries.coeff_mk]
    split_ifs <;> rfl
  have key : ∀ (j p : ℕ) (w : M), (∀ n, 1 ≤ n → f n w = 0) →
      PowerSeries.coeff p ((PowerSeries.mk fun n => if n = 0 then 0 else f n) ^ (j + 1)) w = 0 := by
    intro j p w hw'
    rw [pow_succ, PowerSeries.coeff_mul, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Module.End.mul_apply, hF]
    split_ifs with hx
    · rw [map_zero]
    · rw [hw' _ (by omega), map_zero]
  simp only [Module.End.expSeriesCoeff, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases k with _ | _ | k
  · rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega), LinearMap.zero_apply, smul_zero]
  · rw [zero_add, pow_one, hF, if_neg (by omega), hv _ hq, smul_zero]
  · rw [pow_succ, PowerSeries.coeff_mul, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
    intro x _
    rw [Module.End.mul_apply, hF]
    split_ifs with hx
    · rw [map_zero]
    · rcases Nat.lt_or_ge x.2 2 with h2 | h2
      · obtain h1 : x.2 = 1 := by omega
        rw [h1]
        exact key k _ _ hw
      · rw [hv _ h2, map_zero]

/-- The coefficients of `exp(-∑_{n>0} b_{γ,n} z^{-n}/n) v`. -/
theorem annihilation_coeff (γ : h)
    (hfin : ∀ v, ∃ N : ℕ, ∀ q, N ≤ q → annihilationCoeff c 0 γ q v = 0) (v : FockModule c 0)
    (m : ℤ) :
    (annihilation c γ hfin v).coeff m = if m ≤ 0 then annihilationCoeff c 0 γ (-m).toNat v else 0 :=
  rfl

/-- The `zⁿ` coefficient of `V_γ(z) v` as a sum over the creation exponential. -/
theorem vertexOperator_coeff_apply (γ : h) (T : Translation c 0 χ')
    (hfin : ∀ v, ∃ N : ℕ, ∀ q, N ≤ q → annihilationCoeff c 0 γ q v = 0) (v : FockModule c 0)
    (n : ℤ) :
    ((HahnModule.of R).symm (vertexOperator c χ' γ T hfin v)).coeff n =
      ∑ᶠ k : ℕ, (T.toLinearMap ∘ₗ Module.End.expSeriesCoeff
        (fun m => algebraMap ℚ R (m : ℚ)⁻¹ • act c 0 (mode c γ (-m))) k)
        ((annihilation c γ hfin v).coeff (n - k)) :=
  rfl

end General

section NegTwo

variable {R : Type*} [CommRing R] [IsAddTorsionFree R]

/-- `[b_1, b_{-1}] = 2(k+2) 𝟏` at the level-`(k+2)` cocycle. -/
theorem levelCocycle_lie_mode_one (k : R) :
    ⁅mode (levelCocycle k) (1 : R) 1, mode (levelCocycle k) 1 (-1)⁆ =
      (2 * (k + 2)) • central (levelCocycle k) := by
  rw [bracket_ofTwoCocycle]
  simp only [mode, central, Equiv.symm_apply_apply]
  rw [← of_smul]
  refine congrArg (ofProd _) (Prod.ext ?_ ?_)
  · rw [Prod.smul_fst, smul_zero]
    rw [LieAlgebra.ExtendScalars.bracket_tmul, Ring.lie_def, mul_comm, sub_self, tmul_zero]
  · simp only [lie_zero, add_zero, sub_zero, Prod.smul_snd]
    change (TrivialLieModule.equiv R (loopAlgebra R ℤ R) R).symm
      (LoopAlgebra.residuePairing R ℤ R (-(2 * (k + 2)) • LinearMap.mul R R)
        (AddMonoidAlgebra.single 1 1 ⊗ₜ 1) (AddMonoidAlgebra.single (-1) 1 ⊗ₜ 1)) = _
    rw [← map_smul, smul_eq_mul, mul_one]
    congr 1
    rw [LoopAlgebra.residuePairing_apply_apply, LoopAlgebra.toFinsupp_single_tmul,
      LoopAlgebra.toFinsupp_single_tmul, Finsupp.sum_single_index (by simp)]
    simp

variable [Algebra ℚ R] (k : R) [Invertible (k + 2)] (χ' : Module.Dual R R) (hχ' : χ' 1 = -2)
  (T : Translation (levelCocycle k) 0 χ')
  (hfin : ∀ v, ∃ N : ℕ, ∀ q, N ≤ q →
    annihilationCoeff (levelCocycle k) 0 (-⅟(k + 2) • (1 : R)) q v = 0)

/-- (7.2-8): `V_{-2}(z)|0⟩ = |-2⟩ - (k+2)⁻¹ b_{-1}|-2⟩ z + O(z²)`. -/
theorem vertexOperatorNegTwo_coeff_one_highestWeight :
    ((HahnModule.of R).symm
      (vertexOperatorNegTwo k χ' hχ' T hfin (highestWeight (levelCocycle k) 0))).coeff 1 =
      -⅟(k + 2) • act (levelCocycle k) χ' (mode (levelCocycle k) 1 (-1))
        (highestWeight (levelCocycle k) χ') := by
  rw [vertexOperatorNegTwo, vertexOperator_coeff_one_highestWeight, act_mode_smul]

/-- (7.2-6) at `n = 1` on `|0⟩`: `b_1` applied to the `z¹` coefficient of `V_{-2}(z)|0⟩` is
`-2|-2⟩` (`[b_1, V_{-2}(z)] = -2 z V_{-2}(z)`, `b_1|0⟩ = 0`). -/
theorem vertexOperatorNegTwo_lie_one :
    act (levelCocycle k) χ' (mode (levelCocycle k) 1 1) (((HahnModule.of R).symm
      (vertexOperatorNegTwo k χ' hχ' T hfin (highestWeight (levelCocycle k) 0))).coeff 1) =
      (-2 : R) • highestWeight (levelCocycle k) χ' := by
  rw [vertexOperatorNegTwo_coeff_one_highestWeight, map_smul,
    act_act_highestWeight_of_lie _ _ _ _ _
      (act_mode_pos_highestWeight _ _ _ 1 one_pos) (levelCocycle_lie_mode_one k),
    smul_smul, neg_mul, mul_left_comm, invOf_mul_self, mul_one]

end NegTwo

section Rational

/-- The loop algebra of the abelian Lie algebra `ℚ` is abelian. -/
theorem loop_lie_eq_zero (x y : loopAlgebra ℚ ℤ ℚ) : ⁅x, y⁆ = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rw [zero_lie]
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => rw [lie_zero]
    | tmul b w =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, Ring.lie_def, mul_comm u w, sub_self, tmul_zero]
    | add y y' hy hy' => rw [lie_add, hy, hy', add_zero]
  | add x x' hx hx' => rw [add_lie, hx, hx', add_zero]

/-- The zero cocycle: level `0`. -/
abbrev c₀ : twoCocycle ℚ (loopAlgebra ℚ ℤ ℚ) (TrivialLieModule ℚ (loopAlgebra ℚ ℤ ℚ) ℚ) := 0

/-- The character `(x, η) ↦ x₀ + η` of the level-`0` Heisenberg algebra of `ℚ`. -/
def character : ofTwoCocycle c₀ →ₗ⁅ℚ⁆ ℚ where
  toFun x := LoopAlgebra.toFinsupp ℚ ℤ ℚ ((ofProd c₀).symm x).1 0 +
    TrivialLieModule.equiv ℚ (loopAlgebra ℚ ℤ ℚ) ℚ ((ofProd c₀).symm x).2
  map_add' x y := by
    simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, Finsupp.add_apply]
    ring
  map_smul' r x := by
    simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, Finsupp.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring
  map_lie' {x y} := by
    rw [bracket_ofTwoCocycle, Ring.lie_def, mul_comm, sub_self]
    simp [loop_lie_eq_zero, c₀, trivial_lie_zero]

/-- Non-degeneracy: at level `0`, `|χ⟩ ≠ 0` in `π_χ` for `h = ℚ`, `χ = id`. -/
theorem highestWeight_ne_zero : highestWeight c₀ (LinearMap.id : Module.Dual ℚ ℚ) ≠ 0 := by
  intro h0
  rw [highestWeight, Submodule.Quotient.mk_eq_zero] at h0
  have hle : Submodule.span _ (relations c₀ (LinearMap.id : Module.Dual ℚ ℚ)) ≤
      RingHom.ker (UniversalEnvelopingAlgebra.lift ℚ character) := by
    rw [Submodule.span_le]
    rintro x ((⟨a, n, hn, rfl⟩ | ⟨a, rfl⟩) | rfl)
    · refine (RingHom.mem_ker).2 ?_
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      change LoopAlgebra.toFinsupp ℚ ℤ ℚ (AddMonoidAlgebra.single n 1 ⊗ₜ a) 0 +
        TrivialLieModule.equiv ℚ (loopAlgebra ℚ ℤ ℚ) ℚ 0 = 0
      rw [LoopAlgebra.toFinsupp_single_tmul, Finsupp.single_apply, if_neg hn.ne', map_zero,
        add_zero]
    · refine (RingHom.mem_ker).2 ?_
      rw [map_sub, UniversalEnvelopingAlgebra.lift_ι_apply, AlgHom.commutes]
      change LoopAlgebra.toFinsupp ℚ ℤ ℚ (AddMonoidAlgebra.single 0 1 ⊗ₜ a) 0 +
        TrivialLieModule.equiv ℚ (loopAlgebra ℚ ℤ ℚ) ℚ 0 - algebraMap ℚ ℚ (LinearMap.id a) = 0
      rw [LoopAlgebra.toFinsupp_single_tmul, Finsupp.single_eq_same, map_zero, add_zero,
        LinearMap.id_apply, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    · simp [RingHom.mem_ker, character, central]
  have h1 := hle h0
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

/-- Non-instance: the zero map is not a translation operator (it must send `|χ⟩` to `|χ⟩`). -/
theorem translation_toLinearMap_ne_zero
    (T : Translation c₀ (LinearMap.id : Module.Dual ℚ ℚ) LinearMap.id) : T.toLinearMap ≠ 0 := by
  intro h0
  apply highestWeight_ne_zero
  rw [← T.map_highestWeight, h0, LinearMap.zero_apply]

/-- The level-one cocycle `c(tᵐ x, tⁿ y) = m xy δ_{m+n,0}` on `ℚ[t, t⁻¹]`. -/
abbrev c₁ : twoCocycle ℚ (loopAlgebra ℚ ℤ ℚ) (TrivialLieModule ℚ (loopAlgebra ℚ ℤ ℚ) ℚ) :=
  LoopAlgebra.twoCocycleOfBilinear ℚ ℤ ℚ (-LinearMap.mul ℚ ℚ)
    (fun x y z => by
      rw [Ring.lie_def, Ring.lie_def, mul_comm x y, sub_self, mul_comm x z, sub_self, map_zero,
        LinearMap.zero_apply, map_zero, neg_zero])
    (LinearMap.BilinForm.isSymm_def.mpr fun u v => by
      simp only [LinearMap.neg_apply, LinearMap.mul_apply', mul_comm])

/-- Level: `[b_1, b_{-1}] = 𝟏`, so `b_1 b_{-1}|χ⟩ = |χ⟩` at level one. -/
theorem level_one (χ : Module.Dual ℚ ℚ) :
    act c₁ χ (mode c₁ 1 1) (act c₁ χ (mode c₁ 1 (-1)) (highestWeight c₁ χ)) =
      highestWeight c₁ χ := by
  have hbr : ⁅mode c₁ (1 : ℚ) 1, mode c₁ 1 (-1)⁆ = central c₁ := by
    rw [bracket_ofTwoCocycle]
    simp only [mode, central, Equiv.symm_apply_apply]
    refine congrArg (ofProd c₁) (Prod.ext (loop_lie_eq_zero _ _) ?_)
    simp only [lie_zero, add_zero, sub_zero]
    change (TrivialLieModule.equiv ℚ (loopAlgebra ℚ ℤ ℚ) ℚ).symm
      (LoopAlgebra.residuePairing ℚ ℤ ℚ (-LinearMap.mul ℚ ℚ) (AddMonoidAlgebra.single 1 1 ⊗ₜ 1)
        (AddMonoidAlgebra.single (-1) 1 ⊗ₜ 1)) =
      (TrivialLieModule.equiv ℚ (loopAlgebra ℚ ℤ ℚ) ℚ).symm 1
    congr 1
    rw [LoopAlgebra.residuePairing_apply_apply, LoopAlgebra.toFinsupp_single_tmul,
      LoopAlgebra.toFinsupp_single_tmul, Finsupp.sum_single_index] <;> simp
  rw [act_highestWeight]
  change UniversalEnvelopingAlgebra.ι ℚ (mode c₁ 1 1) •
    (Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι ℚ (mode c₁ 1 (-1))) : FockModule c₁ χ) =
      Submodule.Quotient.mk 1
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  have e : UniversalEnvelopingAlgebra.ι ℚ (mode c₁ 1 1) *
      UniversalEnvelopingAlgebra.ι ℚ (mode c₁ 1 (-1)) - 1 =
      UniversalEnvelopingAlgebra.ι ℚ (mode c₁ 1 (-1)) *
          UniversalEnvelopingAlgebra.ι ℚ (mode c₁ 1 1) +
        (UniversalEnvelopingAlgebra.ι ℚ (central c₁) - 1) := by
    rw [← hbr, LieHom.map_lie, Ring.lie_def]
    abel
  rw [e]
  refine Submodule.add_mem _ ?_ (Submodule.subset_span (Or.inr rfl))
  rw [← smul_eq_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl ⟨1, 1, one_pos, rfl⟩)))

/-- `[b_m, b_n] = m δ_{m+n,0} 𝟏` at level one. -/
theorem lie_mode_mode_c₁ (m n : ℤ) :
    ⁅mode c₁ (1 : ℚ) m, mode c₁ 1 n⁆ = (if m + n = 0 then (m : ℚ) else 0) • central c₁ := by
  rw [bracket_ofTwoCocycle]
  simp only [mode, central, Equiv.symm_apply_apply]
  rw [← of_smul]
  refine congrArg (ofProd c₁) (Prod.ext ?_ ?_)
  · rw [loop_lie_eq_zero, Prod.smul_fst, smul_zero]
  · simp only [lie_zero, add_zero, sub_zero, Prod.smul_snd]
    change (TrivialLieModule.equiv ℚ (loopAlgebra ℚ ℤ ℚ) ℚ).symm
      (LoopAlgebra.residuePairing ℚ ℤ ℚ (-LinearMap.mul ℚ ℚ) (AddMonoidAlgebra.single m 1 ⊗ₜ 1)
        (AddMonoidAlgebra.single n 1 ⊗ₜ 1)) = _
    rw [← map_smul, smul_eq_mul, mul_one]
    congr 1
    rw [LoopAlgebra.residuePairing_apply_apply, LoopAlgebra.toFinsupp_single_tmul,
      LoopAlgebra.toFinsupp_single_tmul, Finsupp.sum_single_index (by simp),
      Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · simp only [LinearMap.neg_apply, LinearMap.mul_apply', mul_one, smul_neg, zsmul_eq_mul]
      have : (n : ℚ) = -m := by exact_mod_cast (show n = -m by omega)
      rw [this]
      ring
    · omega
    · omega
    · simp

/-- At level one, `b_n b_{-1}|0⟩ = δ_{n,1}|0⟩` for `n > 0`. -/
theorem act_mode_act_mode_neg_one_c₁ (n : ℤ) (hn : 0 < n) :
    act c₁ 0 (mode c₁ 1 n) (act c₁ 0 (mode c₁ 1 (-1)) (highestWeight c₁ 0)) =
      (if n = 1 then 1 else 0 : ℚ) • highestWeight c₁ 0 := by
  rw [act_act_highestWeight_of_lie c₁ 0 _ _ _ (act_mode_pos_highestWeight c₁ 0 1 n hn)
    (lie_mode_mode_c₁ n (-1))]
  by_cases h : n = 1
  · subst h
    simp
  · rw [if_neg (by omega), if_neg h]

/-- Kills M11 (sign of the annihilation exponent): at level one on `h = ℚ`, `γ = 1`, the `z⁻¹`
coefficient of `V_1(z) b_{-1}|0⟩` is `-|χ'⟩` (only `-b_1 b_{-1}|0⟩ = -|0⟩` contributes). -/
theorem vertexOperator_coeff_neg_one_mode_neg_one (χ' : Module.Dual ℚ ℚ)
    (T : Translation c₁ 0 χ')
    (hfin : ∀ v, ∃ N : ℕ, ∀ q, N ≤ q → annihilationCoeff c₁ 0 (1 : ℚ) q v = 0) :
    ((HahnModule.of ℚ).symm (vertexOperator c₁ χ' (1 : ℚ) T hfin
      (act c₁ 0 (mode c₁ 1 (-1)) (highestWeight c₁ 0)))).coeff (-1) =
      -highestWeight c₁ χ' := by
  have hf : ∀ (n : ℕ) (w : FockModule c₁ 0),
      (-algebraMap ℚ ℚ (n : ℚ)⁻¹ • act c₁ 0 (mode c₁ (1 : ℚ) n)) w =
        -(n : ℚ)⁻¹ • act c₁ 0 (mode c₁ 1 n) w := fun n w => rfl
  have hA : ∀ q, 2 ≤ q →
      annihilationCoeff c₁ 0 (1 : ℚ) q (act c₁ 0 (mode c₁ 1 (-1)) (highestWeight c₁ 0)) = 0 :=
    fun q hq => expSeriesCoeff_apply_eq_zero_two _ _
      (fun n hn => by
        rw [hf, act_mode_act_mode_neg_one_c₁ _ (by omega), if_neg (by omega), zero_smul,
          smul_zero])
      (fun n hn => by
        rw [hf, hf, act_mode_act_mode_neg_one_c₁ _ (by omega), map_smul, map_smul,
          act_mode_pos_highestWeight c₁ 0 1 _ (by omega), smul_zero, smul_zero, smul_zero])
      q hq
  have hA1 : annihilationCoeff c₁ 0 (1 : ℚ) 1
      (act c₁ 0 (mode c₁ 1 (-1)) (highestWeight c₁ 0)) = -highestWeight c₁ 0 := by
    rw [annihilationCoeff, expSeriesCoeff_one, hf]
    simp only [Nat.cast_one]
    rw [act_mode_act_mode_neg_one_c₁ _ one_pos]
    simp
  rw [vertexOperator_coeff_apply, finsum_eq_single _ 0 (fun k hk => by
    rw [annihilation_coeff, if_pos (by omega), hA _ (by omega), map_zero])]
  rw [annihilation_coeff, if_pos (by omega), Nat.cast_zero, sub_zero,
    show (-(-1 : ℤ)).toNat = 1 from rfl, hA1, LinearMap.comp_apply, expSeriesCoeff_zero,
    Module.End.one_apply, map_neg, T.map_highestWeight]

end Rational

section Degenerate

/-- The loop algebra of the zero Lie algebra `PUnit` is zero. -/
theorem loopPUnit_eq_zero (x : loopAlgebra ℚ ℤ PUnit.{1}) : x = 0 :=
  (LoopAlgebra.toFinsupp ℚ ℤ PUnit.{1}).injective (Subsingleton.elim _ _)

/-- The zero cocycle on the loop algebra of `h = 0`: `ĥ = ℚ𝟏`. -/
abbrev cP :
    twoCocycle ℚ (loopAlgebra ℚ ℤ PUnit.{1}) (TrivialLieModule ℚ (loopAlgebra ℚ ℤ PUnit.{1}) ℚ) :=
  0

/-- The character `(x, η) ↦ η` of `ĥ = ℚ𝟏` (`h = 0`). -/
def characterP : ofTwoCocycle cP →ₗ⁅ℚ⁆ ℚ where
  toFun x := TrivialLieModule.equiv ℚ (loopAlgebra ℚ ℤ PUnit.{1}) ℚ ((ofProd cP).symm x).2
  map_add' x y := by simp only [of_symm_add, Prod.snd_add, map_add]
  map_smul' r x := by simp only [of_symm_smul, Prod.smul_snd, map_smul, RingHom.id_apply]
  map_lie' {x y} := by
    rw [bracket_ofTwoCocycle, Ring.lie_def, mul_comm, sub_self]
    simp [cP, trivial_lie_zero]

/-- Every element of `ĥ = ℚ𝟏` is a multiple of `𝟏`. -/
theorem eq_smul_centralP (x : ofTwoCocycle cP) : x = characterP x • central cP := by
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (ofProd cP).surjective x
  rw [loopPUnit_eq_zero x₁, central, ← of_smul]
  congr 1
  ext
  · simp
  · simp only [Prod.smul_snd]
    rw [← map_smul, smul_eq_mul, mul_one]
    simp [characterP]

/-- The counit `U(ĥ) → ℚ`, `𝟏 ↦ 1`. -/
abbrev counitP : UniversalEnvelopingAlgebra ℚ (ofTwoCocycle cP) →ₐ[ℚ] ℚ :=
  UniversalEnvelopingAlgebra.lift ℚ characterP

/-- The relations of `|0⟩` lie in the kernel of the counit. -/
theorem span_relationsP_le :
    (Submodule.span (UniversalEnvelopingAlgebra ℚ (ofTwoCocycle cP)) (relations cP 0)) ≤
      RingHom.ker counitP := by
  rw [Submodule.span_le]
  rintro x ((⟨a, n, hn, rfl⟩ | ⟨a, rfl⟩) | rfl)
  · simp [RingHom.mem_ker, characterP, mode]
  · simp [RingHom.mem_ker, characterP, mode]
  · simp [RingHom.mem_ker, characterP, central]

/-- Every `u ∈ U(ĥ)` is congruent to the scalar `ε(u)` modulo the relations of `|0⟩`. -/
theorem sub_algebraMap_counitP_mem (u : UniversalEnvelopingAlgebra ℚ (ofTwoCocycle cP)) :
    u - algebraMap ℚ _ (counitP u) ∈
      Submodule.span (UniversalEnvelopingAlgebra ℚ (ofTwoCocycle cP)) (relations cP 0) := by
  have hs : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℚ (ofTwoCocycle cP)) :=
    RingCon.mkₐ_surjective _
  obtain ⟨t, rfl⟩ := hs u
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact zero_mem _
  | ι x =>
    have hι : UniversalEnvelopingAlgebra.mkAlgHom ℚ (ofTwoCocycle cP) (TensorAlgebra.ι ℚ x) =
        UniversalEnvelopingAlgebra.ι ℚ x := rfl
    rw [hι, UniversalEnvelopingAlgebra.lift_ι_apply]
    have e : UniversalEnvelopingAlgebra.ι ℚ x - algebraMap ℚ _ (characterP x) =
        characterP x • (UniversalEnvelopingAlgebra.ι ℚ (central cP) - 1) := by
      nth_rw 1 [eq_smul_centralP x]
      rw [map_smul, smul_sub, Algebra.algebraMap_eq_smul_one]
    rw [e]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (Or.inr rfl))
  | mul a b ha hb =>
    set A := UniversalEnvelopingAlgebra.mkAlgHom ℚ (ofTwoCocycle cP) a
    set B := UniversalEnvelopingAlgebra.mkAlgHom ℚ (ofTwoCocycle cP) b
    have e : A * B - algebraMap ℚ _ (counitP (A * B)) =
        A • (B - algebraMap ℚ _ (counitP B)) + counitP B • (A - algebraMap ℚ _ (counitP A)) := by
      rw [map_mul counitP, map_mul (algebraMap ℚ _), smul_eq_mul, mul_sub, smul_sub,
        Algebra.smul_def, Algebra.smul_def, Algebra.commutes (counitP B) A,
        Algebra.commutes (counitP B) (algebraMap ℚ _ (counitP A))]
      abel
    rw [map_mul (UniversalEnvelopingAlgebra.mkAlgHom ℚ (ofTwoCocycle cP)), e]
    exact add_mem (Submodule.smul_mem _ A hb) (Submodule.smul_of_tower_mem _ _ ha)
  | add a b ha hb =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact add_mem ha hb

/-- The counit on `π_0`: `π_0 → ℚ`, `[u] ↦ ε(u)`. -/
def counitV : FockModule cP 0 →ₗ[ℚ] ℚ :=
  (Submodule.liftQ ((Submodule.span (UniversalEnvelopingAlgebra ℚ (ofTwoCocycle cP))
      (relations cP 0)).restrictScalars ℚ) counitP.toLinearMap
      (fun _ hx => span_relationsP_le hx)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℚ _).symm.toLinearMap

theorem counitV_mk (u : UniversalEnvelopingAlgebra ℚ (ofTwoCocycle cP)) :
    counitV (Submodule.Quotient.mk u) = counitP u :=
  rfl

/-- `π_0 = ℚ|0⟩` for `h = 0`: every `w` is `ε(w)|0⟩`. -/
theorem eq_counitV_smul (w : FockModule cP 0) : w = counitV w • highestWeight cP 0 := by
  induction w using Submodule.Quotient.induction_on with
  | H u =>
    rw [counitV_mk, highestWeight, ← Submodule.Quotient.mk_smul, ← Algebra.algebraMap_eq_smul_one,
      Submodule.Quotient.eq]
    exact sub_algebraMap_counitP_mem u

theorem counitV_highestWeight : counitV (highestWeight cP 0) = 1 := by
  rw [highestWeight, counitV_mk, map_one]

section Scalar

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem idFieldV_bddBelow (x : V) :
    BddBelow (Function.support fun k : ℤ => (if k = 0 then 1 else 0 : Module.End ℚ V) x) := by
  refine ⟨0, fun k hk => ?_⟩
  by_contra h
  exact hk (by simp [show k ≠ 0 by omega])

/-- The identity field on `V`: `id_n = δ_{n,-1}`. -/
def idFieldV : VertexOperator ℚ V :=
  VertexOperator.of_coeff (fun k => if k = 0 then 1 else 0) idFieldV_bddBelow

theorem idFieldV_ncoeff (n : ℤ) : (idFieldV : VertexOperator ℚ V)[[n]] =
    if n = -1 then 1 else 0 := by
  rw [idFieldV, ncoeff_of_coeff]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

theorem smulRight_idFieldV_ncoeff (ε : V →ₗ[ℚ] ℚ) (v : V) (n : ℤ) :
    (LinearMap.smulRight ε idFieldV v)[[n]] =
      if n = -1 then ε v • (1 : Module.End ℚ V) else 0 := by
  rw [LinearMap.smulRight_apply, map_smul, Pi.smul_apply, idFieldV_ncoeff]
  split_ifs
  · rfl
  · rw [smul_zero]

theorem lie_smul_one_smul_one (r s : ℚ) :
    ⁅(r • 1 : Module.End ℚ V), (s • 1 : Module.End ℚ V)⁆ = 0 := by
  rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm r s, sub_self]

/-- A `ℚ`-module spanned by `vac` with a functional `ε`, `ε(vac) = 1`, is the unit vertex algebra:
`T = 0`, `Y(v, z) = ε(v) · id`. -/
def scalarVertexAlgebra (vac : V) (ε : V →ₗ[ℚ] ℚ) (hvac : ε vac = 1)
    (hspan : ∀ w, w = ε w • vac) : VertexAlgebra ℚ V where
  vacuum := vac
  translation := 0
  Y := LinearMap.smulRight ε idFieldV
  Y_vacuum n := by rw [smulRight_idFieldV_ncoeff, hvac, one_smul]
  ncoeff_vacuum a n hn := by
    rw [smulRight_idFieldV_ncoeff, if_neg (by omega), LinearMap.zero_apply]
  ncoeff_neg_one_vacuum a := by
    rw [smulRight_idFieldV_ncoeff, if_pos rfl, LinearMap.smul_apply, Module.End.one_apply,
      ← hspan]
  translation_vacuum := rfl
  lie_translation a n := by
    rw [zero_lie]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [neg_zero, zero_smul]
    · rw [smulRight_idFieldV_ncoeff, if_neg (by omega), smul_zero]
  locality a b := ⟨0, fun m n => by
    rw [Finset.sum_range_one, smulRight_idFieldV_ncoeff, smulRight_idFieldV_ncoeff]
    split_ifs
    · rw [lie_smul_one_smul_one, smul_zero]
    · rw [lie_zero, smul_zero]
    · rw [zero_lie, smul_zero]
    · rw [zero_lie, smul_zero]⟩

theorem hasseDeriv_zero_field (k : ℕ) :
    VertexOperator.hasseDeriv k (0 : VertexOperator ℚ V) = 0 := by
  ext w j
  simp [VertexOperator.hasseDeriv]

theorem normalOrder_zero_left (B : VertexOperator ℚ V) : VertexOperator.normalOrder 0 B = 0 := by
  ext v k
  simp only [VertexOperator.normalOrder, VertexOperator.normalOrderTerm]
  simp

end Scalar

/-- The vertex algebra `π_0 = ℚ|0⟩` for `h = 0`: `T = 0`, `Y(v, z) = ε(v) · id`. -/
def vertexAlgebraP : VertexAlgebra ℚ (FockModule cP 0) :=
  scalarVertexAlgebra (highestWeight cP 0) counitV counitV_highestWeight eq_counitV_smul

/-- `b_{a,n} = 0` in `ĥ` for `h = 0`. -/
theorem modeP_eq_zero (a : PUnit.{1}) (n : ℤ) : mode cP a n = 0 := by
  rw [mode, loopPUnit_eq_zero (AddMonoidAlgebra.single n 1 ⊗ₜ a), Prod.mk_zero_zero]
  exact of_zero cP

/-- For `h = 0` every graded piece of `π_0 = ℚ|0⟩` off degree `0` vanishes. -/
theorem eq_zero_of_mem_degreeP {ι : Type*} (e : ι → PUnit.{1}) (Δ : ι → ℤ) {d : ℤ} (hd : d ≠ 0)
    {A : FockModule cP 0} (hA : A ∈ degree cP e Δ d) : A = 0 := by
  have hle : degree cP e Δ d ≤ ⊥ := by
    rw [degree, Submodule.span_le]
    rintro v ⟨l, hl, rfl⟩
    cases l with
    | nil => exact absurd hl.symm (by simpa using hd)
    | cons p l =>
      rw [SetLike.mem_coe, Submodule.mem_bot, monomial, List.map_cons, List.prod_cons,
        Module.End.mul_apply, modeP_eq_zero, act_zero_apply]
  exact (Submodule.mem_bot ℚ).1 (hle hA)

/-- For `h = 0`, `Y(A, z) = ε(A) · id` has weight `deg A`. -/
theorem vertexAlgebraP_ncoeff_Y_mem_degree {ι : Type*} (e : ι → PUnit.{1}) (Δ : ι → ℤ)
    (d m n : ℤ) (A v : FockModule cP 0) (hA : A ∈ degree cP e Δ d)
    (hv : v ∈ degree cP e Δ m) :
    ((vertexAlgebraP.Y A)[[n]]) v ∈ degree cP e Δ (m + d - n - 1) := by
  have hY : vertexAlgebraP.Y A = LinearMap.smulRight counitV idFieldV A := rfl
  rw [hY, smulRight_idFieldV_ncoeff]
  split_ifs with hn
  · subst hn
    by_cases hd : d = 0
    · subst hd
      rw [LinearMap.smul_apply, Module.End.one_apply, show m + 0 - -1 - 1 = m by ring]
      exact Submodule.smul_mem _ _ hv
    · rw [eq_zero_of_mem_degreeP e Δ hd hA, map_zero, zero_smul, LinearMap.zero_apply]
      exact zero_mem _
  · rw [LinearMap.zero_apply]
    exact zero_mem _

/-- Degenerate `h = 0` (`PUnit`, one generator of weight `1`): the Heisenberg vertex algebra is
`π_0 = ℚ|0⟩`, the unit vertex algebra, with the zero current, concentrated in degree `0`. -/
def hvaPUnit : HeisenbergVertexAlgebra cP (fun _ : PUnit.{1} => PUnit.unit) (fun _ => 1) where
  toVertexAlgebra := vertexAlgebraP
  current _ := 0
  ncoeff_current a n := by
    rw [modeP_eq_zero, map_zero, Pi.zero_apply]
    refine LinearMap.ext fun v => ?_
    change (0 : Module.End ℚ (FockModule cP 0)) v =
      UniversalEnvelopingAlgebra.ι ℚ (0 : ofTwoCocycle cP) • v
    rw [map_zero, zero_smul, LinearMap.zero_apply]
  vacuum_eq := rfl
  isPBWStateField := ⟨vertexAlgebraP.Y_vacuum, fun i k v => by
    rw [hasseDeriv_zero_field, normalOrder_zero_left, map_zero, Pi.zero_apply,
      LinearMap.zero_apply, map_zero]⟩
  ncoeff_Y_mem_degree := vertexAlgebraP_ncoeff_Y_mem_degree _ _

/-- Degenerate case: the translation operator of `hvaPUnit` is `0`. -/
theorem hvaPUnit_translation : hvaPUnit.translation = 0 :=
  rfl

/-- Degenerate case: `Y(v, z) = ε(v) · id` on `π_0 = ℚ|0⟩` (`h = 0`), mode by mode. -/
theorem hvaPUnit_ncoeff_Y (v : FockModule cP 0) (n : ℤ) :
    (hvaPUnit.Y v)[[n]] = if n = -1 then counitV v • (1 : Module.End ℚ (FockModule cP 0)) else 0 :=
  smulRight_idFieldV_ncoeff counitV v n

/-- Degenerate case: `Y(v, z) = ε(v) Y(|0⟩, z)`, since `v = ε(v)|0⟩` (`eq_counitV_smul`). -/
theorem hvaPUnit_Y_eq_counitV_smul (v : FockModule cP 0) :
    hvaPUnit.Y v = counitV v • hvaPUnit.Y (highestWeight cP 0) := by
  conv_lhs => rw [eq_counitV_smul v]
  rw [map_smul]

end Degenerate

section Heisenberg

variable {R h : Type*} [CommRing R] [LieRing h] [LieAlgebra R h]
  {c : twoCocycle R (loopAlgebra R ℤ h) (TrivialLieModule R (loopAlgebra R ℤ h) R)}
  {ι : Type*} {e : ι → h} {Δ : ι → ℤ}

/-- `|0⟩` has degree `0`. -/
theorem highestWeight_mem_degree_zero : highestWeight c 0 ∈ degree c e Δ 0 :=
  Submodule.subset_span ⟨[], rfl, by simp [monomial]⟩

/-- `b_{e i,-1}|0⟩` has degree `Δ(i)`. -/
theorem act_mode_neg_one_mem_degree (i : ι) :
    act c 0 (mode c (e i) (-1)) (highestWeight c 0) ∈ degree c e Δ (Δ i) :=
  Submodule.subset_span ⟨[(i, -1)], by simp, by simp [monomial]⟩

/-- `b_{e i,n}` has degree `Δ(i) - n - 1`: it maps degree `m` to degree `m + Δ(i) - n - 1`. -/
theorem act_mode_mem_degree (i : ι) (n m : ℤ) {v : FockModule c 0} (hv : v ∈ degree c e Δ m) :
    act c 0 (mode c (e i) n) v ∈ degree c e Δ (m + Δ i - n - 1) := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l, hl, rfl⟩ := hw
    refine Submodule.subset_span ⟨(i, n) :: l, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, hl]
      ring
    · rw [monomial, monomial, List.map_cons, List.prod_cons, Module.End.mul_apply]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- `Y(b_{a,-1}|0⟩, z) = b_a(z)`, i.e. its modes are the `b_{a,n}`. -/
theorem HeisenbergVertexAlgebra.ncoeff_Y_mode_neg_one (A : HeisenbergVertexAlgebra c e Δ) (a : h)
    (n : ℤ) : (A.Y (act c 0 (mode c a (-1)) (highestWeight c 0)))[[n]] = act c 0 (mode c a n) := by
  have := VertexOperator.Sanity.IsPBWStateField.ncoeff_Y A.isPBWStateField a n
  rwa [A.ncoeff_current, A.ncoeff_current, A.vacuum_eq] at this

/-- `T b_{a,-1}|0⟩ = b_{a,-2}|0⟩`. -/
theorem HeisenbergVertexAlgebra.translation_mode_neg_one (A : HeisenbergVertexAlgebra c e Δ)
    (a : h) : A.translation (act c 0 (mode c a (-1)) (highestWeight c 0)) =
      act c 0 (mode c a (-2)) (highestWeight c 0) := by
  have h := LinearMap.congr_fun
    (A.lie_translation (act c 0 (mode c a (-1)) (highestWeight c 0)) (-1)) (highestWeight c 0)
  rw [HeisenbergVertexAlgebra.ncoeff_Y_mode_neg_one, HeisenbergVertexAlgebra.ncoeff_Y_mode_neg_one]
    at h
  have h0 : A.translation (highestWeight c 0) = 0 := by
    rw [← A.vacuum_eq]
    exact A.translation_vacuum
  simpa [Ring.lie_def, h0, show (-1 : ℤ) - 1 = -2 by norm_num] using h

end Heisenberg

end LieAlgebra.FockModule.Sanity

