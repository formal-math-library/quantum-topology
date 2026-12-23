import Canon.Algebra.Vertex.FieldTheory.Basic

/-!
# Actions of affine Lie algebras

Endomorphisms `J a n` with the commutation relations of the affine Lie algebra of `g` are an action
of it in which the central element is the identity.
-/

open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.AffineAction

open LieAlgebra

variable {R g M : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] [AddCommGroup M] [Module R M]

/-- The action of the loop algebra by the modes. -/
def loopAction (J : g →ₗ[R] ℤ → Module.End R M) : loopAlgebra R ℤ g →ₗ[R] Module.End R M :=
  Finsupp.lsum R (fun n => LinearMap.proj n ∘ₗ J) ∘ₗ (LoopAlgebra.toFinsupp R ℤ g).toLinearMap

theorem loopAction_single_tmul (J : g →ₗ[R] ℤ → Module.End R M) (n : ℤ) (a : g) :
    loopAction J (AddMonoidAlgebra.single n 1 ⊗ₜ[R] a) = J a n := by
  rw [loopAction, LinearMap.comp_apply, LinearEquiv.coe_coe, LoopAlgebra.toFinsupp_single_tmul,
    Finsupp.lsum_single]
  rfl

theorem residuePairing_single (κ : LinearMap.BilinForm R g) (a b : g) (m n : ℤ) :
    LoopAlgebra.residuePairing R ℤ g κ (AddMonoidAlgebra.single m 1 ⊗ₜ[R] a)
      (AddMonoidAlgebra.single n 1 ⊗ₜ[R] b) = if m + n = 0 then (n : R) * κ a b else 0 := by
  rw [LoopAlgebra.residuePairing_apply_apply]
  simp only [LoopAlgebra.toFinsupp_single_tmul]
  rw [Finsupp.sum_single_index (by simp)]
  split_ifs with h
  · obtain rfl : m = -n := by omega
    simp
  · rw [Finsupp.single_eq_of_ne (by omega)]
    simp

theorem loop_induction {P : loopAlgebra R ℤ g → Prop} (h0 : P 0)
    (hadd : ∀ u v, P u → P v → P (u + v))
    (hs : ∀ n a, P (AddMonoidAlgebra.single n 1 ⊗ₜ[R] a)) (u : loopAlgebra R ℤ g) : P u := by
  obtain ⟨f, rfl⟩ := (LoopAlgebra.toFinsupp R ℤ g).symm.surjective u
  induction f using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add f f' hf hf' => rw [map_add]; exact hadd _ _ hf hf'
  | single n a => rw [LoopAlgebra.toFinsupp_symm_single]; exact hs n a

theorem exists_lieHom [IsAddTorsionFree R] {κ : LinearMap.BilinForm R g} {hκ : κ.lieInvariant g}
    {hs : κ.IsSymm} (J : g →ₗ[R] ℤ → Module.End R M) (hJ : ∀ a b m n, ⁅J a m, J b n⁆ =
      J ⁅a, b⁆ (m + n) + if m + n = 0 then ((m : R) * κ a b) • (1 : Module.End R M) else 0) :
    ∃ ρ : AffineKacMoody R g κ hκ hs →ₗ⁅R⁆ Module.End R M,
      (∀ a n, ρ (AffineKacMoody.mode R g κ hκ hs a n) = J a n) ∧
        ρ (AffineKacMoody.center R g κ hκ hs) = 1 := by
  have key : ∀ u v : loopAlgebra R ℤ g, loopAction J ⁅u, v⁆ +
      LoopAlgebra.residuePairing R ℤ g (-κ) u v • (1 : Module.End R M) =
        ⁅loopAction J u, loopAction J v⁆ := fun u v => by
    have h0 (w : loopAlgebra R ℤ g) : ⁅(0 : loopAlgebra R ℤ g), w⁆ = 0 := zero_lie w
    have h0' (w : loopAlgebra R ℤ g) : ⁅w, (0 : loopAlgebra R ℤ g)⁆ = 0 := lie_zero w
    have hadd (w w' w'' : loopAlgebra R ℤ g) : ⁅w + w', w''⁆ = ⁅w, w''⁆ + ⁅w', w''⁆ :=
      add_lie w w' w''
    have hadd' (w w' w'' : loopAlgebra R ℤ g) : ⁅w, w' + w''⁆ = ⁅w, w'⁆ + ⁅w, w''⁆ :=
      lie_add w w' w''
    induction u using loop_induction with
    | h0 => rw [h0, map_zero, map_zero, LinearMap.zero_apply, zero_smul, zero_lie, add_zero]
    | hadd u u' hu hu' =>
      rw [hadd, map_add, map_add, map_add, LinearMap.add_apply, add_smul, add_lie, ← hu, ← hu']
      abel
    | hs n a =>
    induction v using loop_induction with
    | h0 => rw [h0', map_zero, map_zero, zero_smul, lie_zero, add_zero]
    | hadd v v' hv hv' =>
      rw [hadd', map_add, map_add, map_add, add_smul, lie_add, ← hv, ← hv']
      abel
    | hs m b =>
    rw [ExtendScalars.bracket_tmul, AddMonoidAlgebra.single_mul_single, mul_one,
      loopAction_single_tmul, loopAction_single_tmul, loopAction_single_tmul,
      residuePairing_single, hJ]
    congr 1
    split_ifs with h
    · obtain rfl : m = -n := by omega
      simp
    · rw [zero_smul]
  refine ⟨{ toFun := fun x => loopAction J ((ofProd _).symm x).1 +
      TrivialLieModule.equiv R (loopAlgebra R ℤ g) R ((ofProd _).symm x).2 • 1
            map_add' := fun x y => ?_
            map_smul' := fun r x => ?_
            map_lie' := fun {x y} => ?_ }, fun a n => ?_, ?_⟩
  · rw [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, map_add, add_smul]
    abel
  · rw [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, RingHom.id_apply, smul_add,
      smul_assoc]
  · simp only [bracket_ofTwoCocycle, Equiv.symm_apply_apply, trivial_lie_zero, add_zero, sub_zero]
    have hone (A B : Module.End R M) (c d : R) : ⁅A + c • 1, B + d • 1⁆ = ⁅A, B⁆ := by
      simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        smul_add, smul_smul, mul_comm c d]
      abel
    rw [hone]
    exact key _ _
  · change loopAction J (AddMonoidAlgebra.single n 1 ⊗ₜ[R] a) +
      TrivialLieModule.equiv R (loopAlgebra R ℤ g) R 0 • 1 = J a n
    rw [loopAction_single_tmul, map_zero, zero_smul, add_zero]
  · change loopAction J 0 + TrivialLieModule.equiv R (loopAlgebra R ℤ g) R
      ((TrivialLieModule.equiv R (loopAlgebra R ℤ g) R).symm 1) • 1 = 1
    rw [map_zero, zero_add, LinearEquiv.apply_symm_apply, one_smul]

end ComplementaryLemmas.AffineAction
