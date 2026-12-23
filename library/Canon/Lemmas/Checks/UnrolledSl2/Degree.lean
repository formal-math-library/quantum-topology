/-
The degree of a weight module of the unrolled quantum group is the scalar by which `K ^ r` acts.
-/
import Canon.Lemmas.QuantumGroup.UnrolledDecomposition

/-!
# The degree of a weight module through `K ^ r`

At `q = exp (π i / r)` the element `K ^ r` is central in the unrolled quantum group.  On a vector
of weight `μ` of a weight module it acts by `exp (π i μ)`, a number that depends on the class of `μ`
in `ℂ / 2ℤ` only and determines it.  So a weight module is homogeneous of degree `g` exactly when
`K ^ r` acts on it by the scalar `exp (π i g)`, and the eigenspaces of `K ^ r` are the homogeneous
parts of a module, whose direct sum the module is.

## Main results

* `Checks.UnrolledSl2.hasDegree_iff_K_pow`: the degree through the scalar of `K ^ r`.
* `Checks.UnrolledSl2.isInternal_eigenspace_K_pow`, `Checks.UnrolledSl2.hasDegree_eigenspace_K_pow`:
  a weight module is the direct sum of the eigenspaces of `K ^ r`, which are submodules, each
  homogeneous of its own degree.
-/

open QuantumGroup QuantumGroup.UnrolledSl2

namespace Checks.UnrolledSl2

variable {r : ℕ} [NeZero r]

/-- On a vector of weight `μ` the element `K ^ r` acts by `exp (π i μ)`. -/
theorem K_pow_apply (V : WeightModuleB r) {μ : ℂ} {v : V.obj.V} (hv : V.obj.ρ H v = μ • v) :
    V.obj.ρ (K ^ r) v = Complex.exp (Real.pi * Complex.I * μ) • v := by
  have hpow : ∀ n : ℕ, V.obj.ρ (K ^ n) v = CGP.qPow r μ ^ n • v := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul, V.K_apply hv,
        smul_smul, pow_succ]
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [hpow, CGP.qPow, ← Complex.exp_nat_mul]
  congr 2
  field_simp

/-- The classes of `μ` and `α` in `ℂ / 2ℤ` are equal exactly when `exp (π i μ) = exp (π i α)`. -/
theorem mk_eq_mk_iff_exp (μ α : ℂ) :
    (QuotientAddGroup.mk μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = QuotientAddGroup.mk α ↔
      Complex.exp (Real.pi * Complex.I * μ) = Complex.exp (Real.pi * Complex.I * α) := by
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  rw [QuotientAddGroup.eq, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    rw [zsmul_eq_mul] at hn
    refine ⟨-n, ?_⟩
    push_cast
    linear_combination (Real.pi : ℂ) * Complex.I * hn
  · rintro ⟨n, hn⟩
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    have h2 : (Real.pi : ℂ) * Complex.I * (-μ + α + 2 * n) = 0 := by linear_combination -hn
    linear_combination -(mul_eq_zero.mp h2).resolve_left hpi

/-- **The degree of a weight module is read from `K ^ r`.**  A weight module is homogeneous of the
degree given by the class of `α` exactly when `K ^ r` acts by the scalar `exp (π i α)`. -/
theorem hasDegree_iff_K_pow (V : WeightModuleB r) (α : ℂ) :
    WeightModuleB.hasDegree r (QuotientAddGroup.mk α) V ↔
      ∀ v : V.obj.V, V.obj.ρ (K ^ r) v = Complex.exp (Real.pi * Complex.I * α) • v := by
  obtain ⟨ι, _, b, wt, hb⟩ :=
    Module.End.exists_basis_of_iSup_eigenspace (V.obj.ρ H) V.iSup_eigenspace
  constructor
  · intro h v
    refine LinearMap.congr_fun (b.ext (f₁ := V.obj.ρ (K ^ r))
      (f₂ := Complex.exp (Real.pi * Complex.I * α) • LinearMap.id) fun i => ?_) v
    rw [K_pow_apply V (hb i), LinearMap.smul_apply, LinearMap.id_apply,
      (mk_eq_mk_iff_exp _ _).mp (h (wt i) (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (hb i), b.ne_zero i⟩))]
  · intro h μ hμ
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    have h1 := K_pow_apply V (Module.End.mem_eigenspace_iff.mp hv)
    rw [h v] at h1
    exact (mk_eq_mk_iff_exp _ _).mpr (smul_left_injective ℂ hv0 h1).symm

/-- At `q = exp (π i / r)` the element `K ^ r` is central. -/
theorem K_pow_comm (x : UnrolledSl2 ℂ (rootQ r)) : Commute (K ^ r) x := by
  have h2r : rootQ r ^ (2 * r) = 1 := by
    have h := (rootQ_zpow_two_mul_eq_one_iff (NeZero.ne r) r).mpr (dvd_refl _)
    exact_mod_cast h
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute
    (adjoin_generators_eq_top (k := ℂ) (q := rootQ r) ▸ Algebra.mem_top (x := x)) ?_
  rintro a (rfl | rfl | rfl | rfl | rfl)
  · have h := qcomm_pow_left (rootQ r) (K_mul_E (k := ℂ) (q := rootQ r)) r
    rwa [← Units.val_pow_eq_pow_val, h2r, Units.val_one, one_smul] at h
  · have hF : (K * F : UnrolledSl2 ℂ (rootQ r)) = (((rootQ r)⁻¹ : ℂˣ) : ℂ) ^ 2 • (F * K) := by
      rw [K_mul_F, Units.val_inv_eq_inv_val]
    have h := qcomm_pow_left (rootQ r)⁻¹ hF r
    rwa [← Units.val_pow_eq_pow_val, inv_pow, h2r, inv_one, Units.val_one, one_smul] at h
  · exact (Commute.refl K).pow_left r
  · exact Commute.pow_left (K_mul_Kinv.trans Kinv_mul_K.symm) r
  · exact Commute.pow_left H_mul_K.symm r

/-- The eigenspaces of `K ^ r` in a weight module are stable under the unrolled quantum group. -/
theorem isStable_eigenspace_K_pow (V : WeightModuleB r) (z : ℂ) :
    V.obj.IsStable ((V.obj.ρ (K ^ r)).eigenspace z) := fun a v hv => by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  rw [← Module.End.mul_apply, ← map_mul, (K_pow_comm a).eq, map_mul, Module.End.mul_apply, hv,
    map_smul]

open Classical in
/-- A weight module is the direct sum of the eigenspaces of `K ^ r`. -/
theorem isInternal_eigenspace_K_pow (V : WeightModuleB r) :
    DirectSum.IsInternal fun z : ℂ => (V.obj.ρ (K ^ r)).eigenspace z := by
  obtain ⟨ι, _, b, wt, hb⟩ :=
    Module.End.exists_basis_of_iSup_eigenspace (V.obj.ρ H) V.iSup_eigenspace
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  exact ⟨Module.End.eigenspaces_iSupIndep _, Module.End.iSup_eigenspace_eq_top_of_basis _ b
    (fun i => Complex.exp (Real.pi * Complex.I * wt i)) fun i => K_pow_apply V (hb i)⟩

/-- The eigenspace of `K ^ r` for the eigenvalue `exp (π i α)` is a weight module, homogeneous of
the degree given by the class of `α`. -/
theorem hasDegree_eigenspace_K_pow (V : WeightModuleB r) (α : ℂ) :
    WeightModuleB.hasDegree r (QuotientAddGroup.mk α)
      ⟨V.obj.sub _ (isStable_eigenspace_K_pow V (Complex.exp (Real.pi * Complex.I * α))),
        V.isWeightModule_sub _ (isStable_eigenspace_K_pow V _)⟩ :=
  (hasDegree_iff_K_pow _ α).mpr fun v => Subtype.ext (Module.End.mem_eigenspace_iff.mp v.2)

end Checks.UnrolledSl2
