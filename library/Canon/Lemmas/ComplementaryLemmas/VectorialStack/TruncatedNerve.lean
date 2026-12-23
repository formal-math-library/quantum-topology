/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.DoldKanGroupoid
import Mathlib.Algebra.Homology.Embedding.TruncLE
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The simplicial set of a complex that begins in degree minus one

The part in degrees `≤ 0` of a cochain complex `K` that begins in degree minus one has two terms. By
the Dold-Kan correspondence its simplicial set is the nerve of the action groupoid of the
differential from `K⁻¹` to the cycles of degree zero.
-/

universe u v

open CategoryTheory Limits Simplicial Opposite HomologicalComplex

noncomputable section

namespace ComplementaryLemmas

section Groupoid

variable {R : Type v} [Ring R] {M N M' N' : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M]
  [Module R N] [AddCommGroup M'] [AddCommGroup N'] [Module R M'] [Module R N']
  {d : M →ₗ[R] N} {d' : M' →ₗ[R] N'}

/-- A map of linear maps acts on the diagrams in their action groupoids. -/
def mapSimplices (f : M →ₗ[R] M') (g : N →ₗ[R] N') (h : ∀ a, g (d a) = d' (f a)) (ι : Type)
    (s : simplices d ι) : simplices d' ι :=
  ⟨(fun i => g (s.1.1 i), fun i j => f (s.1.2 i j)),
    fun i j l => by simp [← s.2.1 i j l], fun i j => by simp [s.2.2 i j, h]⟩

/-- Isomorphic linear maps have isomorphic action groupoids. -/
def nerveActionIso (f : M ≃ₗ[R] M') (g : N ≃ₗ[R] N') (h : ∀ a, g (d a) = d' (f a)) :
    nerve (ActionGroupoid d) ≅ nerve (ActionGroupoid d') :=
  have h' (a : M') : g.symm (d' a) = d (f.symm a) := by
    rw [LinearEquiv.symm_apply_eq, h, f.apply_symm_apply]
  (nerveModuleIso d).symm ≪≫ NatIso.ofComponents (fun Δ => Equiv.toIso
    { toFun := mapSimplices f.toLinearMap g.toLinearMap h (Fin (Δ.unop.len + 1))
      invFun := mapSimplices f.symm.toLinearMap g.symm.toLinearMap h' (Fin (Δ.unop.len + 1))
      left_inv s := Subtype.ext (by simp [mapSimplices])
      right_inv s := Subtype.ext (by simp [mapSimplices]) }) (fun _ => rfl) ≪≫ nerveModuleIso d'

end Groupoid

/-- The simplicial set of a complex in natural degrees. -/
abbrev simplicialSetOf (k : Type u) [CommRing k] : ChainComplex (ModuleCat.{u} k) ℕ ⥤ SSet.{u} :=
  Abelian.DoldKan.Γ ⋙
    (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (forget (ModuleCat.{u} k))

/-- The simplicial set of a cochain complex in all degrees: that of its part in degrees `≤ 0`. -/
abbrev spaceOf (k : Type u) [CommRing k] : CochainComplex (ModuleCat.{u} k) ℤ ⥤ SSet.{u} :=
  ComplexShape.embeddingDownNat.truncLE'Functor (ModuleCat.{u} k) ⋙ simplicialSetOf k

variable {k : Type u} [CommRing k] (K : CochainComplex (ModuleCat.{u} k) ℤ)

/-- The differential from degree minus one, with values in the cycles of degree zero. -/
def toKernel : K.X (-1) →ₗ[k] LinearMap.ker (K.d 0 1).hom :=
  (K.d (-1) 0).hom.codRestrict _ fun x =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.d_comp_d (-1) 0 1)) x

theorem not_boundaryLE_succ (n : ℕ) : ¬ ComplexShape.embeddingDownNat.BoundaryLE (n + 1) :=
  ComplexShape.embeddingDownNat.not_boundaryLE_prev (j := n) rfl

theorem boundaryLE_zero : ComplexShape.embeddingDownNat.BoundaryLE 0 :=
  ⟨by simp, fun l hl => by
    change -((0 : ℕ) : ℤ) + 1 = -(l : ℤ) at hl
    omega⟩

/-- The cycles of degree zero. -/
def cyclesZeroIso : (K.truncLE' ComplexShape.embeddingDownNat).X 0 ≅
    ModuleCat.of k (LinearMap.ker (K.d 0 1).hom) :=
  K.truncLE'XIsoCycles _ rfl boundaryLE_zero ≪≫
    K.cyclesIsoSc' (-1) 0 1 (by simp) (by simp) ≪≫ (K.sc' (-1) 0 1).moduleCatCyclesIso

/-- The term of degree minus one. -/
def negOneIso : (K.truncLE' ComplexShape.embeddingDownNat).X 1 ≅ K.X (-1) :=
  K.truncLE'XIso _ rfl (not_boundaryLE_succ 0)

theorem truncLE'_d_cyclesZeroIso :
    (K.truncLE' ComplexShape.embeddingDownNat).d 1 0 ≫ (cyclesZeroIso K).hom =
      (negOneIso K).hom ≫ ModuleCat.ofHom (toKernel K) := by
  rw [K.truncLE'_d_eq_toCycles _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl) rfl rfl
    boundaryLE_zero]
  simp only [cyclesZeroIso, negOneIso, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (_ ≫ ·) ((K.toCycles_cyclesIsoSc'_hom_assoc (-1) 0 1 (by simp) (by simp) _).trans
    (K.sc' (-1) 0 1).toCycles_moduleCatCyclesIso_hom)

/-- **The simplicial set of a complex that begins in degree minus one.** -/
def truncNerveIso (hK : ∀ i < -1, IsZero (K.X i)) :
    (spaceOf k).obj K ≅ nerve (ActionGroupoid (toKernel K)) :=
  lengthOneNerveIso (fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (hK (-(m + 2 : ℕ)) (by omega)).of_iso
      (K.truncLE'XIso _ rfl (not_boundaryLE_succ (m + 1)))) ≪≫
    nerveActionIso (negOneIso K).toLinearEquiv (cyclesZeroIso K).toLinearEquiv fun a =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (truncLE'_d_cyclesZeroIso K)) a

end ComplementaryLemmas
