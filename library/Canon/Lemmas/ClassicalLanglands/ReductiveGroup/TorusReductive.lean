import Canon.Lemmas.ClassicalLanglands.NilpotentCone.WeylAction
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Split tori are reductive

Right translation by a point `h` of a diagonalisable group multiplies each character by its value at
`h`, so it is locally unipotent only for the unit: the unipotent radical of a split torus is
trivial.

## Main result

* `HopfAlgebra.isReductive_addMonoidAlgebra`
-/

noncomputable section

open HopfPoint TensorProduct

namespace HopfAlgebra

/-- A point of a diagonalisable group by which right translation is locally unipotent is the
unit. -/
theorem eq_counit_of_forall_exists_pow {k K X : Type*} [Field k] [Field K] [Algebra k K]
    [AddCommGroup X] (h : K ⊗[k] AddMonoidAlgebra k X →ₐ[K] K)
    (hu : ∀ b, ∃ n : ℕ, (((translate h).toLinearMap - 1) ^ n) b = 0) :
    h = Bialgebra.counitAlgHom K (K ⊗[k] AddMonoidAlgebra k X) := by
  let e (x : X) : K ⊗[k] AddMonoidAlgebra k X := 1 ⊗ₜ AddMonoidAlgebra.single x 1
  have hε (x : X) : Bialgebra.counitAlgHom K _ (e x) = 1 := by
    rw [counit_one_tmul, AddMonoidAlgebra.counit_single]
    simp
  have ht (x : X) : translate h (e x) = h (e x) • e x := by
    rw [translate_one_tmul, AddMonoidAlgebra.comul_single]
    simp [e, TensorProduct.smul_tmul']
  have h1 (x : X) : h (e x) = 1 := by
    have hpow (n : ℕ) : (((translate h).toLinearMap - 1) ^ n) (e x) = (h (e x) - 1) ^ n • e x := by
      induction n with
      | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply,
          AlgHom.toLinearMap_apply, ht, pow_succ, mul_smul, sub_smul, one_smul,
          Module.End.one_apply]
    obtain ⟨n, hn⟩ := hu (e x)
    have h2 := congrArg (Bialgebra.counitAlgHom K _) ((hpow n).symm.trans hn)
    rw [map_smul, hε, map_zero, smul_eq_mul, mul_one] at h2
    exact sub_eq_zero.1 (IsNilpotent.eq_zero ⟨n, h2⟩)
  refine baseChange_algHom_ext fun a ↦ DFunLike.congr_fun (AddMonoidAlgebra.algHom_ext
    (φ₁ := (h.restrictScalars k).comp Algebra.TensorProduct.includeRight)
    (φ₂ := ((Bialgebra.counitAlgHom K (K ⊗[k] AddMonoidAlgebra k X)).restrictScalars k).comp
      Algebra.TensorProduct.includeRight) (fun x ↦ (h1 x).trans (hε x).symm)
      (Subsingleton.elim _ _)) a

/-- **A split torus is reductive.** -/
theorem isReductive_addMonoidAlgebra (k X : Type*) [Field k] [CharZero k] [IsAlgClosed k]
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] :
    IsReductive k (AddMonoidAlgebra k X) := by
  have := finiteType_addMonoidAlgebra k X
  refine ⟨smooth_of_charZero, ⟨⟨isHopfIdeal_ker_counit _ _, smooth_quotient_ker_counit _ _,
    connectedSpace_quotient_ker_counit _ _, fun R _ _ g h hh ↦ ?_⟩, fun h hh ↦ ?_⟩,
    fun J hJ ↦ ?_⟩
  · rw [(forall_mem_ker_counit_iff h).1 hh, mul_one, mul_inv_cancel]
    exact (forall_mem_ker_counit_iff 1).2 rfl
  · rw [eq_counitAlgHom_of_forall_mem_ker hh]
    refine fun b ↦ ⟨1, ?_⟩
    rw [pow_one]
    exact sub_eq_zero.2 (DFunLike.congr_fun translate_counit b)
  · have := hJ.1.smooth
    have : Algebra.FiniteType (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] AddMonoidAlgebra k X) :=
      Algebra.FiniteType.baseChange _
    exact ker_counit_le_of_forall_eq_counit hJ.1.isHopfIdeal fun h hh =>
      eq_counit_of_forall_exists_pow h (hJ.2 h hh)

end HopfAlgebra
