import Canon.ClassicalLanglands.BorelTorus
import Canon.Lemmas.Hopf.GeometricPoints
import Canon.Lemmas.Hopf.SubgroupPoints
import Canon.Lemmas.Hopf.UnipotentPoints
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Smooth.StandardSmooth

/-!
# The multiplicative group with its Borel subgroup and maximal torus

The multiplicative group is its own Borel subgroup and its own maximal torus, and the unipotent
radical is trivial: its only unipotent point is the unit.
-/

noncomputable section

open AddMonoidAlgebra HopfPoint HopfAlgebra.IsOppositeBorelPair WithConv

namespace ClassicalLanglands.MultiplicativeGroup

variable (k : Type) [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
theorem isSmoothConnected_bot : IsSmoothConnected k (⊥ : Ideal (AddMonoidAlgebra k ℤ)) := by
  have : Algebra.Smooth k (AddMonoidAlgebra k ℤ) :=
    inferInstanceAs (Algebra.Smooth k (LaurentPolynomial k))
  exact ⟨isHopfIdeal_bot k, smooth_quotient_bot k _, connectedSpace_quotient_bot _⟩

omit [IsAlgClosed k] in
/-- A unipotent point of the multiplicative group is the unit. -/
theorem eq_counit_of_isUnipotentPoint {h : AddMonoidAlgebra k ℤ →ₐ[k] k}
    (hh : HopfAlgebra.IsUnipotentPoint k h) : h = Bialgebra.counitAlgHom k _ := by
  refine AlgHom.ext fun c => ?_
  suffices ∀ n : ℤ, h (single n 1) = Bialgebra.counitAlgHom k (AddMonoidAlgebra k ℤ) (single n 1) by
    induction c using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single n a =>
      rw [show (single n a : AddMonoidAlgebra k ℤ) = a • single n 1 by rw [smul_single, smul_eq_mul, mul_one], map_smul, map_smul, this]
  intro n
  obtain ⟨m, hm⟩ := hh (single n 1)
  have key : ∀ j : ℕ, (((HopfAlgebra.rightTranslation k h).toLinearMap - 1) ^ j) (single n 1) =
      (h (single n 1) - 1) ^ j • single n 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
        show (HopfAlgebra.rightTranslation k h).toLinearMap (single n 1) =
            h (single n 1) • (single n 1 : AddMonoidAlgebra k ℤ) by
          simp [HopfAlgebra.rightTranslation],
        ← one_smul k (single n 1 : AddMonoidAlgebra k ℤ), smul_smul, ← sub_smul, map_smul, ih,
        smul_smul, mul_one, pow_succ, mul_comm, one_smul]
  rw [key, smul_eq_zero] at hm
  rcases hm with hm | hm
  · rw [sub_eq_zero.mp (pow_eq_zero_iff'.mp hm).1, Bialgebra.counitAlgHom_apply, counit_single,
      CommSemiring.counit_apply]
  · exact absurd hm (single_ne_zero.2 one_ne_zero)

/-- The multiplicative group, its own Borel subgroup and maximal torus. -/
def borelTorus : HopfAlgebra.BorelTorus k (AddMonoidAlgebra k ℤ) ℤ where
  borel := ⊥
  torus := BialgHom.id k _
  radical := RingHom.ker (Bialgebra.counitAlgHom k (AddMonoidAlgebra k ℤ))
  torus_surjective := Function.surjective_id
  borel_le_ker_torus := bot_le
  isBorel := ⟨⟨isSmoothConnected_bot k, isSolvable_closure_of_isCocomm _⟩, fun _ _ _ => bot_le⟩
  isMaximalTorus := by
    suffices Minimal (IsTorus k) (⊥ : Ideal (AddMonoidAlgebra k ℤ)) by
      convert this
      exact (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
    have := isHopfIdeal_bot k (A := AddMonoidAlgebra k ℤ)
    exact ⟨⟨isSmoothConnected_bot k, this, span_isGroupLikeElem_of_span _
      (s := Set.range fun n : ℤ => (single n 1 : AddMonoidAlgebra k ℤ))
      (eq_top_iff.2 fun c hc => by
        clear hc
        induction c using AddMonoidAlgebra.induction_linear with
        | zero => exact zero_mem _
        | add x y hx hy => exact add_mem hx hy
        | single n a =>
          rw [show (single n a : AddMonoidAlgebra k ℤ) = a • single n 1 by rw [smul_single, smul_eq_mul, mul_one]]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)) (by
        rintro _ ⟨n, rfl⟩
        exact AddMonoidAlgebra.isGroupLikeElem_single_one n)⟩, fun _ _ _ => bot_le⟩
  isUnipotentRadical := by
    refine ⟨⟨bot_le, ⟨isHopfIdeal_ker_counit k _, smooth_quotient_ker_counit k _,
      connectedSpace_quotient_ker_counit k _⟩, fun R _ _ g h _ hh => ?_, fun h hh => ?_⟩, ?_⟩
    · have h1 := (forall_mem_ker_counit_iff h).1 hh
      rw [h1, mul_one, mul_inv_cancel]
      exact (forall_mem_ker_counit_iff 1).2 rfl
    · have h1 : h = Bialgebra.counitAlgHom k _ := by
        refine AlgHom.ext fun c => ?_
        have := hh (c - algebraMap k _ (Bialgebra.counitAlgHom k _ c)) (by simp [RingHom.mem_ker])
        rw [map_sub, AlgHom.commutes, sub_eq_zero] at this
        exact this
      intro b
      refine ⟨1, ?_⟩
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
      | single n c =>
        rw [pow_one, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, h1,
          AlgHom.toLinearMap_apply, HopfAlgebra.rightTranslation, AlgHom.comp_apply,
          AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_single, CommSemiring.comul_apply,
          TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Bialgebra.counitAlgHom_apply,
          lsingle_apply, lsingle_apply, counit_single, CommSemiring.counit_apply]
        simp only [AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_tmul, AlgHom.id_apply,
          smul_single, smul_eq_mul, mul_one]
    · rintro I ⟨-, hI, -, hu⟩ c hc
      have := hI.2.1
      exact mem_of_forall_algHom_eq_zero fun h hh => by
        rw [eq_counit_of_isUnipotentPoint k (hu h hh)]
        exact hc

end ClassicalLanglands.MultiplicativeGroup
