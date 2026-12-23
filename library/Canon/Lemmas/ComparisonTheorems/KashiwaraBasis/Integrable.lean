/-
Finite-dimensional integrable representations of Kashiwara's quantum group of `sl₂`.
-/
import Canon.Hopf.FDRep.Dual
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.ModuleCoeff
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.WeylCoeff
import Canon.QuantumGroup.OqSL2.KashiwaraModule
import Canon.QuantumGroup.QuantumSlTwo.UpperGlobalBasis
import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# Integrable representations of the quantum group of `sl₂`

A representation of the quantum group of `sl₂` that is the sum of its weight spaces is integrable if
every vector lies in a finite-dimensional subspace that `e` and `f` map to itself. In particular a
finite-dimensional representation is integrable if and only if it is spanned by weight vectors. The
trivial representation, the tensor product of two finite-dimensional integrable representations and
the dual of one are integrable.
-/

noncomputable section

open CategoryTheory MonoidalCategory QuantumGroup QuantumSlTwo

open scoped TensorProduct

namespace ComparisonTheorems.KashiwaraBasis

namespace kashiwaraSlTwo

/-- `t⁻¹ t = 1`. -/
theorem tinv_mul_t : tinv * t = 1 := Kinv_mul_K (genericParameter ℚ)

/-- `t` is group-like. -/
theorem isGroupLikeElem_t : IsGroupLikeElem (RatFunc ℚ) t where
  counit_eq_one := counitAlgHom_K (genericParameter ℚ)
  comul_eq_tmul_self := comulHom_K (genericParameter ℚ)

/-- `S t = t⁻¹`. -/
theorem antipode_t : HopfAlgebra.antipode (RatFunc ℚ) t = tinv :=
  congrArg MulOpposite.unop (antipodeHom_K (genericParameter ℚ))

end kashiwaraSlTwo

open kashiwaraSlTwo

/-- If every vector of a family of subspaces that span the space is killed by some power of an
endomorphism, then so is every vector. -/
theorem exists_pow_apply_of_iSup_eq_top {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    {S : Module.End k V} {p : ι → Submodule k V} (hp : ⨆ i, p i = ⊤)
    (h : ∀ i, ∀ w ∈ p i, ∃ n : ℕ, (S ^ n) w = 0) (w : V) : ∃ n : ℕ, (S ^ n) w = 0 := by
  have h1 : ⊤ ≤ S.maxGenEigenspace 0 := hp.ge.trans (iSup_le fun i w hw => by simpa using h i w hw)
  simpa using h1 (Submodule.mem_top (x := w))

section Representation

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  (ρ : kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) V)

/-- The sum of the weight spaces of a representation of `U` is the span of the weight vectors. -/
theorem iSup_eigenspace_eq_span :
    ⨆ m : ℤ, Module.End.eigenspace (ρ t) ((RatFunc.X : RatFunc ℚ) ^ m) =
      Submodule.span (RatFunc ℚ) {w | ∃ m : ℤ, ρ t w = (RatFunc.X : RatFunc ℚ) ^ m • w} := by
  rw [Submodule.iSup_eq_span]
  exact congrArg _ (Set.ext fun w => by simp)

/-- The powers of the indeterminate of `ℚ(v)` are distinct. -/
theorem zpow_X_injective : Function.Injective fun m : ℤ => (RatFunc.X : RatFunc ℚ) ^ m := by
  intro m n h
  refine sub_eq_zero.1 (genericParameter_rat_zpow_eq_one _ (Units.ext ?_))
  rw [Units.val_zpow_eq_zpow_val, zpow_sub₀ (genericParameter ℚ).ne_zero]
  exact (congrArg (· / (RatFunc.X : RatFunc ℚ) ^ n) h).trans
    (div_self (zpow_ne_zero n RatFunc.X_ne_zero))

/-- The elements `eⁿ` and `fⁿ` raise and lower the weight of a vector by `2 n`. -/
theorem t_pow_apply {w : V} {m : ℤ} (h : ρ t w = (RatFunc.X : RatFunc ℚ) ^ m • w) (n : ℕ) :
    ρ t ((ρ e ^ n) w) = (RatFunc.X : RatFunc ℚ) ^ (m + 2 * (n : ℤ)) • (ρ e ^ n) w ∧
      ρ t ((ρ f ^ n) w) = (RatFunc.X : RatFunc ℚ) ^ (m + -2 * (n : ℤ)) • (ρ f ^ n) w := by
  let σ : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) V :=
    ρ.comp ofAlgebra.toAlgHom
  have hσ : σ (K (genericParameter ℚ)) w = ((genericParameter ℚ ^ m : (RatFunc ℚ)ˣ) :
      RatFunc ℚ) • w := by
    rw [Units.val_zpow_eq_zpow_val]
    exact h
  have hE := K_apply_E_pow_apply σ hσ n
  have hF := K_apply_F_pow_apply σ hσ n
  rw [map_pow, Units.val_zpow_eq_zpow_val] at hE hF
  exact ⟨hE, hF⟩

/-- On a vector of weight `m` the element `t⁻¹` acts as `v⁻ᵐ`. -/
theorem tinv_apply {w : V} {m : ℤ} (h : ρ t w = (RatFunc.X : RatFunc ℚ) ^ m • w) :
    ρ tinv w = (RatFunc.X : RatFunc ℚ) ^ (-m) • w := by
  have h1 : ρ tinv (ρ t w) = w := by
    rw [← Module.End.mul_apply, ← map_mul, tinv_mul_t, map_one, Module.End.one_apply]
  rw [h, map_smul] at h1
  rw [zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero m RatFunc.X_ne_zero), h1]

/-- If `w` lies in a finite-dimensional subspace that an endomorphism `S` maps to itself and the
vectors `Sⁿ w` have distinct weights, then one of them is zero. -/
theorem exists_pow_apply_eq_zero {S : Module.End (RatFunc ℚ) V} {w : V} {m ε : ℤ} (hε : ε ≠ 0)
    (h : ∀ n : ℕ, ρ t ((S ^ n) w) = (RatFunc.X : RatFunc ℚ) ^ (m + ε * (n : ℤ)) • (S ^ n) w)
    {N : Submodule (RatFunc ℚ) V} [FiniteDimensional (RatFunc ℚ) N] (hw : w ∈ N)
    (hS : ∀ y ∈ N, S y ∈ N) : ∃ n : ℕ, (S ^ n) w = 0 := by
  by_contra! h0
  have hN (n : ℕ) : (S ^ n) w ∈ N := by
    induction n with
    | zero => exact hw
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hS _ ih
  have hl := Module.End.eigenvectors_linearIndependent' (ρ t)
    (fun n : ℕ => (RatFunc.X : RatFunc ℚ) ^ (m + ε * (n : ℤ)))
    (fun a b hab => by simpa [hε] using zpow_X_injective hab) (fun n => (S ^ n) w)
    fun n => ⟨Module.End.mem_eigenspace_iff.2 (h n), h0 n⟩
  exact Module.Finite.not_linearIndependent_of_infinite (fun n : ℕ => (⟨(S ^ n) w, hN n⟩ : N))
    (LinearIndependent.of_comp N.subtype hl)

/-- A representation of `U` is integrable if it is the sum of its weight spaces and every vector
lies in a finite-dimensional subspace that `e` and `f` map to itself. -/
theorem isIntegrable_of_forall_exists
    (h : ⨆ m : ℤ, Module.End.eigenspace (ρ t) ((RatFunc.X : RatFunc ℚ) ^ m) = ⊤)
    (hN : ∀ w : V, ∃ N : Submodule (RatFunc ℚ) V, FiniteDimensional (RatFunc ℚ) N ∧ w ∈ N ∧
      ∀ y ∈ N, ρ e y ∈ N ∧ ρ f y ∈ N) : IsIntegrable ρ := by
  refine ⟨h, exists_pow_apply_of_iSup_eq_top h fun m w hw => ?_,
    exists_pow_apply_of_iSup_eq_top h fun m w hw => ?_⟩ <;>
    obtain ⟨N, _, hwN, hN⟩ := hN w <;> have ht := t_pow_apply ρ (Module.End.mem_eigenspace_iff.1 hw)
  · exact exists_pow_apply_eq_zero ρ two_ne_zero (fun n => (ht n).1) hwN fun y hy => (hN y hy).1
  · exact exists_pow_apply_eq_zero ρ (neg_ne_zero.2 two_ne_zero) (fun n => (ht n).2) hwN
      fun y hy => (hN y hy).2

/-- A representation of `U` is integrable if it is the sum of the images of integrable
representations under maps that commute with the actions. -/
theorem isIntegrable_of_iSup_range_eq_top {ι W : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module (RatFunc ℚ) (V i)] [AddCommGroup W]
    [Module (RatFunc ℚ) W] {ρ : ∀ i, kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (V i)}
    {σ : kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) W} (φ : ∀ i, V i →ₗ[RatFunc ℚ] W)
    (hφ : ∀ i x w, φ i (ρ i x w) = σ x (φ i w)) (h : ∀ i, IsIntegrable (ρ i))
    (htop : ⨆ i, LinearMap.range (φ i) = ⊤) : IsIntegrable σ := by
  have key (x : kashiwaraSlTwo) (hx : ∀ i, ∀ w : V i, ∃ n : ℕ, (ρ i x ^ n) w = 0) :
      ∀ w, ∃ n : ℕ, (σ x ^ n) w = 0 := by
    refine exists_pow_apply_of_iSup_eq_top htop ?_
    rintro i _ ⟨w, rfl⟩
    obtain ⟨n, hn⟩ := hx i w
    exact ⟨n, by rw [← map_pow, ← hφ, map_pow, hn, map_zero]⟩
  refine ⟨eq_top_iff.2 (htop.ge.trans (iSup_le fun i => ?_)),
    key e fun i => (h i).exists_e_pow_apply, key f fun i => (h i).exists_f_pow_apply⟩
  rw [LinearMap.range_eq_map, ← (h i).iSup_eigenspace, Submodule.map_iSup]
  refine iSup_mono fun m => Submodule.map_le_iff_le_comap.2 fun w hw => ?_
  refine Module.End.mem_eigenspace_iff.2 ?_
  rw [← hφ, Module.End.mem_eigenspace_iff.1 hw, map_smul]

variable {ρ} in
/-- A representation of `U` that is isomorphic to an integrable one is integrable. -/
theorem IsIntegrable.conj {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]
    (h : IsIntegrable ρ) (φ : V ≃ₗ[RatFunc ℚ] W) :
    IsIntegrable ((φ.conjAlgEquiv (RatFunc ℚ)).toAlgHom.comp ρ) :=
  isIntegrable_of_iSup_range_eq_top (ι := Unit) (fun _ => φ.toLinearMap)
    (fun _ x w => congrArg φ (congrArg (ρ x) (φ.symm_apply_apply w).symm)) (fun _ => h)
    (iSup_const.trans φ.range)

end Representation

variable {M : Hopf.FDRep (RatFunc ℚ) kashiwaraSlTwo}

/-- A finite-dimensional representation of `U` is integrable if and only if it is spanned by weight
vectors. -/
theorem isIntegrable_iff : IsIntegrable M.ρ ↔
    Submodule.span (RatFunc ℚ)
      {w : M.V | ∃ m : ℤ, M.ρ t w = (RatFunc.X : RatFunc ℚ) ^ m • w} = ⊤ := by
  rw [← iSup_eigenspace_eq_span]
  exact ⟨IsIntegrable.iSup_eigenspace, fun h => isIntegrable_of_forall_exists M.ρ h fun _ =>
    ⟨⊤, inferInstance, trivial, fun _ _ => ⟨trivial, trivial⟩⟩⟩

/-- The simple module `V(n)` of highest weight `n`, on the space `ℚ(v)^(n+1)`, is integrable: its
standard basis consists of weight vectors. -/
theorem isIntegrable_simpleRep (n : ℕ) :
    IsIntegrable ((Matrix.toLinAlgEquiv' (R := RatFunc ℚ) (n := Fin n.succ)).toAlgHom.comp
      ((simpleRep n).comp ofAlgebra.symm.toAlgHom)) := by
  refine (isIntegrable_iff (M := { V := Fin n.succ → RatFunc ℚ, ρ := _ })).2 (eq_top_iff.2
    ((Pi.basisFun (RatFunc ℚ) (Fin n.succ)).span_eq.ge.trans (Submodule.span_mono ?_)))
  rintro _ ⟨i, rfl⟩
  exact Pi.basisFun_apply (RatFunc ℚ) (Fin n.succ) i ▸
    ⟨(n : ℤ) - 2 * ((i : ℕ) : ℤ), (congrArg (fun A : Matrix (Fin n.succ) (Fin n.succ) (RatFunc ℚ) =>
      A.mulVec (Pi.single i 1)) (weylRep_K (genericParameter ℚ) n
        genericParameter_sub_inv_ne_zero)).trans (K_mulVec_single (genericParameter ℚ) n i)⟩

/-- A finite-dimensional integrable representation of `U` has a finite basis of weight vectors. -/
theorem IsIntegrable.exists_basis (h : IsIntegrable M.ρ) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι (RatFunc ℚ) M.V) (m : ι → ℤ),
      ∀ i, M.ρ t (b i) = (RatFunc.X : RatFunc ℚ) ^ m i • b i := by
  have h' := (isIntegrable_iff.1 h).ge
  choose m hm using fun i => Module.Basis.ofSpan_subset h' ⟨i, rfl⟩
  have := Module.Finite.finite_basis (Module.Basis.ofSpan h')
  exact ⟨_, Fintype.ofFinite _, Module.Basis.ofSpan h', m, hm⟩

/-- The trivial representation is integrable. -/
theorem isIntegrable_unit : IsIntegrable (𝟙_ (Hopf.FDRep (RatFunc ℚ) kashiwaraSlTwo)).ρ := by
  refine isIntegrable_iff.2 (eq_top_iff.2 fun w _ => Submodule.subset_span ⟨0, ?_⟩)
  rw [zpow_zero, one_smul]
  refine (Hopf.trivialRep_apply (R := RatFunc ℚ) t w).trans ?_
  rw [isGroupLikeElem_t.counit_eq_one, one_mul]

/-- The tensor product of two finite-dimensional integrable representations is integrable. -/
theorem isIntegrable_tensor {N : Hopf.FDRep (RatFunc ℚ) kashiwaraSlTwo} (hM : IsIntegrable M.ρ)
    (hN : IsIntegrable N.ρ) : IsIntegrable (M ⊗ N).ρ := by
  have h := Submodule.map₂_span_span (RatFunc ℚ) (TensorProduct.mk (RatFunc ℚ) M.V N.V)
    {w | ∃ m : ℤ, M.ρ t w = (RatFunc.X : RatFunc ℚ) ^ m • w}
    {w | ∃ m : ℤ, N.ρ t w = (RatFunc.X : RatFunc ℚ) ^ m • w}
  rw [isIntegrable_iff.1 hM, isIntegrable_iff.1 hN, TensorProduct.map₂_mk_top_top_eq_top] at h
  refine isIntegrable_iff.2 (eq_top_iff.2 (h.le.trans (Submodule.span_le.2 ?_)))
  rintro _ ⟨x, ⟨m, hx⟩, y, ⟨n, hy⟩, rfl⟩
  refine Submodule.subset_span ⟨m + n, ?_⟩
  refine (LinearMap.congr_fun (Hopf.tensorRep_of_isGroupLikeElem M.ρ N.ρ isGroupLikeElem_t)
    (x ⊗ₜ y)).trans ?_
  rw [TensorProduct.map_tmul, hx, hy, TensorProduct.smul_tmul_smul,
    zpow_add₀ RatFunc.X_ne_zero]
  rfl

/-- The dual of a finite-dimensional integrable representation is integrable: the dual basis of a
basis of weight vectors consists of weight vectors of the opposite weights. -/
theorem isIntegrable_dual (hM : IsIntegrable M.ρ) : IsIntegrable (Mᘁ).ρ := by
  classical
  obtain ⟨ι, _, b, m, hm⟩ := hM.exists_basis
  refine isIntegrable_iff.2 (eq_top_iff.2 (b.dualBasis.span_eq.ge.trans (Submodule.span_le.2 ?_)))
  rintro _ ⟨i, rfl⟩
  refine Submodule.subset_span ⟨-m i, b.ext fun j => ?_⟩
  refine (congrArg (fun x => b.dualBasis i (M.ρ x (b j))) antipode_t).trans ?_
  rw [tinv_apply M.ρ (hm j), map_smul]
  change _ = (RatFunc.X : RatFunc ℚ) ^ (-m i) • b.dualBasis i (b j)
  rw [Module.Basis.dualBasis_apply_self]
  by_cases hij : j = i
  · rw [hij]
  · rw [if_neg hij, smul_zero, smul_zero]

end ComparisonTheorems.KashiwaraBasis

end
