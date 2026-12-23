import Canon.Lemmas.ComplementaryLemmas.Dieudonne.Primitives
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra

/-!
# The additive group as a connected Hopf algebra

The polynomial ring `κ[x]` with `x` primitive is a connected commutative Hopf algebra, and `x` is a
nonzero primitive element.
-/

noncomputable section

universe u

namespace ComplementaryLemmas.Dieudonne

open Coalgebra TensorProduct CommCocommBialgCat WithConv

variable (κ : Type u) [Field κ]

section Connected

open Polynomial

variable {κ} {L : Type*} [Field L] [Algebra κ L]

/-- The value at `x = a` of a function on the additive group over `L`. -/
def additiveEval {A : Type*} [CommRing A] [Algebra κ A] [Algebra L A] [IsScalarTower κ L A]
    (a : A) : L ⊗[κ] SymmetricAlgebra κ κ →ₐ[L] A :=
  Algebra.TensorProduct.lift (Algebra.ofId L A)
    (SymmetricAlgebra.lift (LinearMap.toSpanSingleton κ A a)) fun _ _ => Commute.all _ _

theorem additiveEval_tmul_ι {A : Type*} [CommRing A] [Algebra κ A] [Algebra L A]
    [IsScalarTower κ L A] (a : A) :
    additiveEval (L := L) a (1 ⊗ₜ SymmetricAlgebra.ι κ κ 1) = a := by
  simp [additiveEval]

theorem additive_algHom_ext {A : Type*} [CommRing A] [Algebra κ A] [Algebra L A]
    [IsScalarTower κ L A] {f g : L ⊗[κ] SymmetricAlgebra κ κ →ₐ[L] A}
    (h : f (1 ⊗ₜ SymmetricAlgebra.ι κ κ 1) = g (1 ⊗ₜ SymmetricAlgebra.ι κ κ 1)) : f = g := by
  refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (SymmetricAlgebra.algHom_ext ?_)
  exact LinearMap.ext_ring h

/-- Over an algebraically closed field the only grouplike function on the additive group is `1`:
as a polynomial it has no zero. -/
theorem eq_one_of_isGroupLikeElem_additive [IsAlgClosed L] {g : L ⊗[κ] SymmetricAlgebra κ κ}
    (hg : IsGroupLikeElem L g) : g = 1 := by
  let P : L[X] := additiveEval X g
  have hP (a : L) : P.eval a = additiveEval a g := by
    have : (aeval a).comp (additiveEval (κ := κ) X) = additiveEval (L := L) a :=
      additive_algHom_ext (by simp [additiveEval_tmul_ι])
    exact congrArg (fun f : L ⊗[κ] SymmetricAlgebra κ κ →ₐ[L] L => f g) this
  have h0 : P.eval 0 = 1 := by
    have : additiveEval 0 = Bialgebra.counitAlgHom L (L ⊗[κ] SymmetricAlgebra κ κ) :=
      additive_algHom_ext (by simp [additiveEval_tmul_ι])
    rw [hP, this]
    exact hg.counit_eq_one
  have hneg (a : L) : P.eval a * P.eval (-a) = 1 := by
    have : (Algebra.TensorProduct.lift (additiveEval a) (additiveEval (-a))
        fun _ _ => Commute.all _ _).comp (Bialgebra.comulAlgHom L (L ⊗[κ] SymmetricAlgebra κ κ)) =
        additiveEval 0 := additive_algHom_ext (by
      rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, TensorProduct.comul_tmul,
        CommSemiring.comul_apply, SymmetricAlgebra.comul_ι, tmul_add, map_add,
        AlgebraTensorModule.tensorTensorTensorComm_tmul,
        AlgebraTensorModule.tensorTensorTensorComm_tmul, map_add, Algebra.TensorProduct.lift_tmul,
        Algebra.TensorProduct.lift_tmul, additiveEval_tmul_ι, additiveEval_tmul_ι,
        additiveEval_tmul_ι]
      simp [← Algebra.TensorProduct.one_def])
    have h := congrArg (fun f : L ⊗[κ] SymmetricAlgebra κ κ →ₐ[L] L => f g) this
    rw [← h0, hP, hP, hP, ← h]
    simp [hg.comul_eq_tmul_self]
  have hC : P = 1 := by
    by_cases hd : P.degree = 0
    · rw [eq_C_of_degree_eq_zero hd] at h0 ⊢
      rw [eval_C] at h0
      rw [h0, C_1]
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hd
      have := hneg a
      rw [IsRoot.def.1 ha, zero_mul] at this
      exact absurd this zero_ne_one
  have hinv : (aeval (1 ⊗ₜ SymmetricAlgebra.ι κ κ 1 : L ⊗[κ] SymmetricAlgebra κ κ)).comp
      (additiveEval (κ := κ) X) = AlgHom.id L _ :=
    additive_algHom_ext (by simp [additiveEval_tmul_ι])
  have h := congrArg (fun f : L ⊗[κ] SymmetricAlgebra κ κ →ₐ[L] L ⊗[κ] SymmetricAlgebra κ κ => f g)
    hinv
  refine h.symm.trans ?_
  change aeval _ P = 1
  rw [hC, map_one]

theorem isConnected_additive : Bialgebra.IsConnected κ (SymmetricAlgebra κ κ) :=
  fun _ hx => eq_one_of_isGroupLikeElem_additive hx

end Connected

/-- The inverse `x ↦ -x` of the additive group, as a map of bialgebras. -/
def additiveInv : SymmetricAlgebra κ κ →ₐc[κ] SymmetricAlgebra κ κ :=
  BialgHom.ofAlgHom (SymmetricAlgebra.lift (-SymmetricAlgebra.ι κ κ))
    (by ext; simp [SymmetricAlgebra.algebraMapInv_ι])
    (by ext; simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg, add_comm])

theorem additiveInv_ι (x : κ) :
    additiveInv κ (SymmetricAlgebra.ι κ κ x) = -SymmetricAlgebra.ι κ κ x :=
  SymmetricAlgebra.lift_ι_apply _ x

theorem id_mul_additiveInv :
    toConv (LinearMap.id : SymmetricAlgebra κ κ →ₗ[κ] SymmetricAlgebra κ κ) *
      toConv (additiveInv κ : SymmetricAlgebra κ κ →ₗ[κ] SymmetricAlgebra κ κ) = 1 := by
  have h : toConv (AlgHom.id κ (SymmetricAlgebra κ κ)) *
      toConv (additiveInv κ : SymmetricAlgebra κ κ →ₐ[κ] SymmetricAlgebra κ κ) = 1 := by
    refine WithConv.ext (SymmetricAlgebra.algHom_ext (LinearMap.ext fun x => ?_))
    refine (AlgHom.convMul_apply _ _ _).trans ?_
    rw [SymmetricAlgebra.comul_ι, map_add, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul]
    refine Eq.trans ?_ (congrArg (algebraMap κ _) (SymmetricAlgebra.counit_ι κ κ x)).symm
    simp [additiveInv_ι]
  exact congrArg (fun φ : WithConv (SymmetricAlgebra κ κ →ₐ[κ] SymmetricAlgebra κ κ) =>
    toConv φ.ofConv.toLinearMap) h

/-- The additive group: `κ[x]` with `x` primitive, as a connected Hopf algebra. -/
def additiveHopf : ConnectedHopfCat.{u, u} κ :=
  ⟨⟨⟨CommBialgCat.of κ (SymmetricAlgebra κ κ),
      inferInstanceAs (Coalgebra.IsCocomm κ (SymmetricAlgebra κ κ))⟩, fun C f => by
    refine ⟨(additiveInv κ).toCoalgHom.comp f, ?_⟩
    have h := LinearMap.convMul_comp_coalgHom_distrib
      (toConv (LinearMap.id : SymmetricAlgebra κ κ →ₗ[κ] SymmetricAlgebra κ κ))
      (toConv (additiveInv κ : SymmetricAlgebra κ κ →ₗ[κ] SymmetricAlgebra κ κ)) f
    rw [id_mul_additiveInv] at h
    refine (congrArg toConv h).symm.trans (WithConv.ext (LinearMap.ext fun x => ?_))
    exact congrArg (algebraMap κ _) (CoalgHomClass.counit_comp_apply f x)⟩,
    isConnected_additive⟩

/-- The primitive element `x` of the additive group. -/
def additiveX : Bialgebra.primitives κ (additiveHopf κ).obj.obj.obj :=
  ⟨SymmetricAlgebra.ι κ κ 1, mem_primitives.2 (SymmetricAlgebra.comul_ι κ κ 1)⟩

theorem additiveX_ne_zero : additiveX κ ≠ 0 := fun h => by
  have h1 := congrArg (SymmetricAlgebra.lift (LinearMap.id : κ →ₗ[κ] κ)) (congrArg Subtype.val h)
  exact one_ne_zero ((SymmetricAlgebra.lift_ι_apply _ (1 : κ)).symm.trans (h1.trans (map_zero _)))

end ComplementaryLemmas.Dieudonne
