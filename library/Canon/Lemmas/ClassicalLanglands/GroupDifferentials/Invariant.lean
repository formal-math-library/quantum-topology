import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.SquareZero
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The differentials of a group scheme are constant

Let `G` be a group scheme over `k`, `Spec B` and `Spec B₀` two of its affine opens, and let the
identity section lie in the second through `ε : B₀ → k`. Translation identifies the derivations of
`B` into a `B`-module `M` with those of `B₀` into `M` through `ε`, naturally in `M`. So `Ω[B⁄k]` is
the constant module `B ⊗[B₀] Ω[B₀⁄k]` of cotangent vectors at the identity.

## Main results

* `AlgebraicGeometry.groupDerivationEquiv`: the bijection on derivations.
* `AlgebraicGeometry.groupDerivationEquiv_map`: its naturality.
* `AlgebraicGeometry.nonempty_kaehlerDifferential_equiv_of_grpObj`: the differentials.
-/

noncomputable section

open CategoryTheory Opposite CartesianMonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry

variable {k A B B₀ M : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [CommRing B₀] [Algebra k B₀] [Algebra B A] [IsScalarTower k B A] [Algebra B₀ A]
  [IsScalarTower k B₀ A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
  [Module k M] [IsScalarTower k A M] [Module B M] [IsScalarTower B A M] [Module B₀ M]
  [IsScalarTower B₀ A M] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- Translation moves the lifts of one point to those of another. -/
def sqZeroLiftTranslate (p p' : (algSpec (.of k)).obj (op (CommAlgCat.of k A)) ⟶ G) :
    SqZeroLift A M p ≃ SqZeroLift A M p' where
  toFun q := ⟨(sqZeroProj k A M ≫ (p' * p⁻¹)) * q.1, by
    rw [MonObj.comp_mul, sqZeroIncl_proj_assoc, q.2, inv_mul_cancel_right]⟩
  invFun q := ⟨(sqZeroProj k A M ≫ (p * p'⁻¹)) * q.1, by
    rw [MonObj.comp_mul, sqZeroIncl_proj_assoc, q.2, inv_mul_cancel_right]⟩
  left_inv q := Subtype.ext <| by
    dsimp only
    rw [← _root_.mul_assoc, ← MonObj.comp_mul]
    simp [_root_.mul_assoc]
  right_inv q := Subtype.ext <| by
    dsimp only
    rw [← _root_.mul_assoc, ← MonObj.comp_mul]
    simp [_root_.mul_assoc]

variable (j : (algSpec (.of k)).obj (op (CommAlgCat.of k B)) ⟶ G) [IsOpenImmersion j.left]
  (j₀ : (algSpec (.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]

variable (A M) in
/-- Derivations of one chart into `M` are those of another chart, by translation. -/
def groupDerivationEquiv : Derivation k B M ≃ Derivation k B₀ M :=
  ((sqZeroLiftEquiv (A := A) j).trans
    (sqZeroLiftTranslate (chartPoint A B j) (chartPoint A B₀ j₀))).trans
      (sqZeroLiftEquiv (A := A) j₀).symm

/-- Translation of derivations is natural in the module. -/
theorem groupDerivationEquiv_map {N : Type u} [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N]
    [IsCentralScalar A N] [Module k N] [IsScalarTower k A N] [Module B N] [IsScalarTower B A N]
    [Module B₀ N] [IsScalarTower B₀ A N] [IsScalarTower k B M] [IsScalarTower k B N]
    [IsScalarTower k B₀ M] [IsScalarTower k B₀ N] (f : M →ₗ[A] N) (d : Derivation k B M) :
    groupDerivationEquiv A N j j₀ ((f.restrictScalars B).compDer d) =
      (f.restrictScalars B₀).compDer (groupDerivationEquiv A M j j₀ d) := by
  apply (sqZeroLiftEquiv (A := A) j₀).injective
  refine Subtype.ext ?_
  rw [sqZeroLiftEquiv_map]
  simp only [groupDerivationEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, sqZeroLiftTranslate,
    Equiv.coe_fn_mk, MonObj.comp_mul, sqZeroMap_proj_assoc, sqZeroLiftEquiv_map]

end AlgebraicGeometry

namespace AlgebraicGeometry

variable {k A B B₀ : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [CommRing B₀] [Algebra k B₀] [Algebra B A] [IsScalarTower k B A] [Algebra B₀ A]
  [IsScalarTower k B₀ A] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The module of differentials of any chart of a group scheme, pulled back to `A`, is that of
any other chart. With `A = B` and the second chart around the identity section, this says that
`Ω[B⁄k]` is constant. -/
theorem nonempty_kaehlerDifferential_equiv_of_grpObj
    (j : (algSpec (.of k)).obj (op (CommAlgCat.of k B)) ⟶ G) [IsOpenImmersion j.left]
    (j₀ : (algSpec (.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left] :
    Nonempty (A ⊗[B] Ω[B⁄k] ≃ₗ[A] A ⊗[B₀] Ω[B₀⁄k]) := by
  -- derivations through `A` are linear maps out of the pulled back differentials
  let T := A ⊗[B] Ω[B⁄k]
  let T₀ := A ⊗[B₀] Ω[B₀⁄k]
  let D : Derivation k B T := (TensorProduct.mk B A Ω[B⁄k] 1).compDer (KaehlerDifferential.D k B)
  let D₀ : Derivation k B₀ T₀ :=
    (TensorProduct.mk B₀ A Ω[B₀⁄k] 1).compDer (KaehlerDifferential.D k B₀)
  let d₀ : Derivation k B₀ T := groupDerivationEquiv A T j j₀ D
  let d : Derivation k B T₀ := (groupDerivationEquiv A T₀ j j₀).symm D₀
  let f : T₀ →ₗ[A] T := d₀.liftKaehlerDifferential.liftBaseChange A
  let g : T →ₗ[A] T₀ := d.liftKaehlerDifferential.liftBaseChange A
  have hf : (f.restrictScalars B₀).compDer D₀ = d₀ := Derivation.ext fun b => by
    change f (1 ⊗ₜ[B₀] KaehlerDifferential.D k B₀ b) = d₀ b
    exact (LinearMap.liftBaseChange_tmul A _ _ _).trans
      ((one_smul A _).trans (Derivation.liftKaehlerDifferential_comp_D _ _))
  have hg : (g.restrictScalars B).compDer D = d := Derivation.ext fun b => by
    change g (1 ⊗ₜ[B] KaehlerDifferential.D k B b) = d b
    exact (LinearMap.liftBaseChange_tmul A _ _ _).trans
      ((one_smul A _).trans (Derivation.liftKaehlerDifferential_comp_D _ _))
  have hgf : ((g.comp f).restrictScalars B₀).compDer D₀ = D₀ := by
    have h := groupDerivationEquiv_map j j₀ g D
    rw [hg, Equiv.apply_symm_apply, show groupDerivationEquiv A T j j₀ D = d₀ from rfl, ← hf] at h
    exact Derivation.ext fun b => (DFunLike.congr_fun h b).symm
  have hfg : ((f.comp g).restrictScalars B).compDer D = D := by
    apply (groupDerivationEquiv A T j j₀).injective
    rw [show (((f.comp g).restrictScalars B).compDer D) = (f.restrictScalars B).compDer d by
        rw [← hg]; rfl, groupDerivationEquiv_map, Equiv.apply_symm_apply, hf]
  refine ⟨LinearEquiv.ofLinearMap g f ?_ ?_⟩
  · apply (LinearMap.liftBaseChangeEquiv A).symm.injective
    exact Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun b => by
      have h : g (f (1 ⊗ₜ[B₀] KaehlerDifferential.D k B₀ b)) =
          1 ⊗ₜ[B₀] KaehlerDifferential.D k B₀ b := DFunLike.congr_fun hgf b
      simpa using h)
  · apply (LinearMap.liftBaseChangeEquiv A).symm.injective
    exact Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun b => by
      have h : f (g (1 ⊗ₜ[B] KaehlerDifferential.D k B b)) =
          1 ⊗ₜ[B] KaehlerDifferential.D k B b := DFunLike.congr_fun hfg b
      simpa using h)

end AlgebraicGeometry

end
