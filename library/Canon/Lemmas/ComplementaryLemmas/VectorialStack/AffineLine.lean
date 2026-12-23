/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.VectorialStack.Points

/-!
# The affine line and its classifying stack as vectorial stacks

Over an ordinary algebra `R` the points of the vectorial stack of the ground field in degree minus
one are the nerve of the additive group of `R`, and those of the ground field in degree zero are the
elements of `R`.
-/

universe u v

open CategoryTheory Limits Simplicial Opposite HomologicalComplex AlgebraicTopology MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas

/-- The action groupoid of a map from zero is discrete. -/
def nerveDiscreteIso {R : Type v} [Ring R] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Subsingleton M] (d : M →ₗ[R] N) :
    nerve (ActionGroupoid d) ≅ (Functor.const _).obj N :=
  have hd (a : M) : d a = 0 := (congrArg d (Subsingleton.elim a 0)).trans (map_zero d)
  (nerveModuleIso d).symm ≪≫ NatIso.ofComponents (fun Δ => Equiv.toIso
    { toFun (s : simplices d (Fin (Δ.unop.len + 1))) := s.1.1 0
      invFun x := ⟨(fun _ => x, 0), fun _ _ _ => Subsingleton.elim _ _, fun i j => by simp⟩
      left_inv s := Subtype.ext (Prod.ext
        (funext fun i => by
          change s.1.1 0 = s.1.1 i
          rw [s.2.2 0 i, hd, add_zero])
        (Subsingleton.elim _ _)) }) fun θ => ConcreteCategory.hom_ext _ _ fun s => by
      change s.1.1 (θ.unop.toOrderHom 0) = s.1.1 0
      rw [s.2.2 0 _, hd, add_zero]

variable {k : Type u} [Field k] (R : CommAlgCat.{u} k)

/-- The simplicial module of an algebra. -/
abbrev constantModule : SimplicialObject (ModuleCat.{u} k) :=
  (SimplicialObject.const _).obj R ⋙ forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
    forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)

instance (n : ℕ) : IsIso ((constantModule R).δ (n := n) 1) :=
  inferInstanceAs (IsIso ((forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
    forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)).map (𝟙 R)))

/-- The simplicial set of a complex tensored with an algebra. -/
abbrev algebraPoints (V : CochainComplex (ModuleCat.{u} k) ℤ) : SSet.{u} :=
  (spaceOf k).obj (V ⊗ chainsUp (constantModule R))

/-- **Points over an ordinary algebra**: for a complex `V` that begins in degree minus one, the
nerve of the action groupoid of `V⁻¹ ⊗ R → ker (V⁰ ⊗ R → V¹ ⊗ R)`. -/
def algebraPointsIso (V : CochainComplex (ModuleCat.{u} k) ℤ) (hV : ∀ i < -1, IsZero (V.X i)) :
    algebraPoints R V ≅ nerve (ActionGroupoid (tensorToKernel V (ModuleCat.of k R))) :=
  tensorNerveIso V hV (M := constantModule R) inferInstance

theorem subsingleton_tensor {V : ModuleCat.{u} k} (hV : IsZero V) : Subsingleton (V ⊗[k] R) :=
  ModuleCat.subsingleton_of_isZero ((tensorRight (ModuleCat.of k R)).map_isZero hV)

/-- A module in one degree, tensored with an algebra. -/
def singleTensorEquiv (i : ℤ) :
    ((single (ModuleCat.{u} k) (ComplexShape.up ℤ) i).obj (ModuleCat.of k k)).X i ⊗[k] R ≃ₗ[k] R :=
  (singleObjXSelf (ComplexShape.up ℤ) i (ModuleCat.of k k)).toLinearEquiv.rTensor R ≪≫ₗ
    TensorProduct.lid k R

/-- **The classifying stack of the additive group**: the points of the ground field in degree minus
one are the nerve of the additive group of `R`. -/
def negOnePointsIso :
    algebraPoints R ((single (ModuleCat.{u} k) (ComplexShape.up ℤ) (-1)).obj (ModuleCat.of k k)) ≅
      nerve (SingleObj (Multiplicative R)) :=
  let V := (single (ModuleCat.{u} k) (ComplexShape.up ℤ) (-1)).obj (ModuleCat.of k k)
  have : Subsingleton (V.X 0 ⊗[k] R) :=
    subsingleton_tensor R (isZero_single_obj_X _ _ _ _ (by simp))
  algebraPointsIso R V (fun i hi => isZero_single_obj_X _ _ _ _ (by omega)) ≪≫
    nerveActionIso (d' := (0 : R →ₗ[k] LinearMap.ker (LinearMap.rTensor R (V.d 0 1).hom)))
      (singleTensorEquiv R (-1)) (LinearEquiv.refl _ _) (fun _ => Subsingleton.elim _ _) ≪≫
    nerveGroupIso _

/-- **The affine line**: the points of the ground field in degree zero are the elements of `R`. -/
def zeroPointsIso :
    algebraPoints R ((single (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).obj (ModuleCat.of k k)) ≅
      (Functor.const _).obj (R : Type u) :=
  let V := (single (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).obj (ModuleCat.of k k)
  have : Subsingleton (V.X (-1) ⊗[k] R) :=
    subsingleton_tensor R (isZero_single_obj_X _ _ _ _ (by simp))
  have : Subsingleton (V.X 1 ⊗[k] R) :=
    subsingleton_tensor R (isZero_single_obj_X _ _ _ _ (by simp))
  algebraPointsIso R V (fun i hi => isZero_single_obj_X _ _ _ _ (by omega)) ≪≫
    nerveDiscreteIso _ ≪≫ (Functor.const _).mapIso (Equiv.toIso
      (LinearEquiv.ofTop _ (eq_top_iff.2 fun _ _ => Subsingleton.elim _ _) ≪≫ₗ
        singleTensorEquiv R 0).toEquiv)

end ComplementaryLemmas
