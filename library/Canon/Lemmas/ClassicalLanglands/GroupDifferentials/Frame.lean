import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.Commute
import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.Invariant
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Invariant derivations form a frame of a group scheme

Let `G` be a group scheme over a field `k`, `Spec B₀` an affine open through which the identity
factors by `ε : B₀ → k`, and `b` a basis of the cotangent space `k ⊗[B₀] Ω[B₀⁄k]`. The invariant
derivations of the dual tangent vectors form a frame of the derivations on every affine open
`Spec B`: they are the coordinates of a basis of `Ω[B⁄k]`.

## Main results

* `AlgebraicGeometry.invariantDerivation_sum_bijective`: derivations into a module are the
  combinations of invariant ones with coefficients in the module.
* `AlgebraicGeometry.exists_invariant_basis`: the differentials are free, with the invariant
  derivations as coordinates.
-/

noncomputable section

open CategoryTheory Opposite CartesianMonoidalCategory MonObj TrivSqZeroExt TensorProduct

universe u

namespace AlgebraicGeometry

/-- Sums of derivations are computed pointwise. -/
theorem derivation_sum_apply {R A N I : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup N] [Module A N] [Module R N] (s : Finset I) (d : I → Derivation R A N) (a : A) :
    (∑ i ∈ s, d i) a = ∑ i ∈ s, d i a := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

variable {k B₀ : Type u} [Field k] [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k] {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))

/-- A coordinate of the cotangent space as a derivation at the point. -/
def cotangentCoord (i : Fin n) : Derivation k B₀ k :=
  (((b.coord i).restrictScalars B₀).comp (TensorProduct.mk B₀ k Ω[B₀⁄k] 1)).compDer
    (KaehlerDifferential.D k B₀)

/-- Derivations at the point with values in a vector space are families of vectors. -/
theorem cotangentCoord_sum_bijective (M : Type u) [AddCommGroup M] [Module k M] [Module B₀ M]
    [IsScalarTower B₀ k M] [IsScalarTower k B₀ M] :
    Function.Bijective fun m : Fin n → M =>
      ∑ i, ((LinearMap.toSpanSingleton k M (m i)).restrictScalars B₀).compDer
        (cotangentCoord b i) := by
  let e : (Fin n → M) ≃ Derivation k B₀ M :=
    (((b.constr k).toEquiv).trans (LinearMap.liftBaseChangeEquiv k).symm.toEquiv).trans
      (KaehlerDifferential.linearMapEquivDerivation k B₀).toEquiv
  convert e.bijective using 1
  funext m
  ext c
  rw [derivation_sum_apply]
  exact (Module.Basis.constr_apply_fintype k b m _).symm

variable {B : Type u} [CommRing B] [Algebra k B] [Algebra B₀ B] [IsScalarTower k B₀ B]
  [IsScalarTower B₀ k B] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)) ⟶ G) [IsOpenImmersion j.left]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1)

/-- The tangent vector of a derivation at the identity. -/
def tangentOfDerivation (δ : Derivation k B₀ k) : TangentVector k G :=
  ⟨(sqZeroLiftEquiv (A := k) j₀ δ).1, (sqZeroLiftEquiv (A := k) j₀ δ).2.trans h₀⟩

omit [IsOpenImmersion j₀.left] in
include h₀ in
/-- Through the constant map, the point of the chart at the identity is the identity. -/
theorem chartPoint_eq_one : chartPoint B B₀ j₀ = 1 := by
  rw [chartPoint, show IsScalarTower.toAlgHom k B₀ B =
      (Algebra.ofId k B).comp (IsScalarTower.toAlgHom k B₀ k) from
    AlgHom.ext fun c => IsScalarTower.algebraMap_apply B₀ k B c,
    CommAlgCat.ofHom_comp, op_comp, Functor.map_comp, Category.assoc]
  rw [show (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k B₀ k)).op ≫ j₀ = 1 from h₀, MonObj.comp_one]

/-- Translation to the identity turns an invariant derivation into the constant one. -/
theorem groupDerivationEquiv_invariantDerivation (δ : Derivation k B₀ k) :
    groupDerivationEquiv B B j j₀ (invariantDerivation j (tangentOfDerivation j₀ h₀ δ)) =
      ((Algebra.linearMap k B).restrictScalars B₀).compDer δ := by
  apply (sqZeroLiftEquiv (A := B) j₀).injective
  refine Subtype.ext ?_
  rw [groupDerivationEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    invariantDerivation, Equiv.apply_symm_apply]
  change (sqZeroProj k B B ≫ (chartPoint B B₀ j₀ * (chartPoint B B j)⁻¹)) *
    ((sqZeroProj k B B ≫ chartPoint B B j) * _) = _
  conv_lhs => rw [chartPoint_eq_one j₀ h₀, _root_.one_mul]
  rw [ ← _root_.mul_assoc, ← MonObj.comp_mul,
    inv_mul_cancel, MonObj.comp_one, _root_.one_mul, tangentPoint, tangentOfDerivation,
    sqZeroLiftEquiv_apply, sqZeroLiftEquiv_apply, ← Category.assoc, ← Functor.map_comp,
    ← op_comp, ← CommAlgCat.ofHom_comp]
  congr 4
  exact AlgHom.ext fun c => TrivSqZeroExt.ext
    (by simp [dualNumberMap, derivationLift, ← IsScalarTower.algebraMap_apply])
    (by simp [dualNumberMap, derivationLift])

/-- Derivations of a chart with values in a module are the combinations of invariant derivations
with coefficients in the module. -/
theorem invariantDerivation_sum_bijective (M : Type u) [AddCommGroup M] [Module B M]
    [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module k M] [IsScalarTower k B M] :
    Function.Bijective fun m : Fin n → M => ∑ i, (LinearMap.toSpanSingleton B M (m i)).compDer
      (invariantDerivation j (tangentOfDerivation j₀ h₀ (cotangentCoord b i))) := by
  let : Module B₀ M := Module.compHom M (algebraMap B₀ B)
  have : IsScalarTower B₀ B M := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower B₀ k M := .of_algebraMap_smul fun c m => by
    rw [← algebraMap_smul B (algebraMap B₀ k c), ← IsScalarTower.algebraMap_apply]
    rfl
  have : IsScalarTower k B₀ M := .of_algebraMap_smul fun r m => by
    change algebraMap B₀ B (algebraMap k B₀ r) • m = r • m
    rw [← IsScalarTower.algebraMap_apply, algebraMap_smul]
  let d := fun i => invariantDerivation j (tangentOfDerivation j₀ h₀ (cotangentCoord b i))
  let D : Derivation k B (Fin n → B) := ∑ i, (LinearMap.single B (fun _ => B) i).compDer (d i)
  let E := groupDerivationEquiv B M j j₀
  have hD : ∀ i, (LinearMap.proj i : (Fin n → B) →ₗ[B] B).compDer D = d i := fun i =>
    Derivation.ext fun c => by
      change D c i = d i c
      simp [D, derivation_sum_apply, Finset.sum_apply, Pi.single_apply]
  have hED : ∀ c i, groupDerivationEquiv B (Fin n → B) j j₀ D c i =
      algebraMap k B (cotangentCoord b i c) := fun c i => by
    have h := groupDerivationEquiv_map j j₀ (LinearMap.proj i : (Fin n → B) →ₗ[B] B) D
    rw [show (((LinearMap.proj i : (Fin n → B) →ₗ[B] B).restrictScalars B).compDer D) = d i
      from hD i,
      groupDerivationEquiv_invariantDerivation] at h
    exact (DFunLike.congr_fun h c).symm
  have hcomp : (fun m : Fin n → M => E (∑ i, (LinearMap.toSpanSingleton B M (m i)).compDer (d i))) =
      fun m => ∑ i, ((LinearMap.toSpanSingleton k M (m i)).restrictScalars B₀).compDer
        (cotangentCoord b i) := by
    funext m
    let f : (Fin n → B) →ₗ[B] M := Fintype.linearCombination B m
    have hf : (∑ i, (LinearMap.toSpanSingleton B M (m i)).compDer (d i)) = f.compDer D :=
      Derivation.ext fun c => by
        change _ = f (D c)
        simp only [f, Fintype.linearCombination_apply, ← hD]
        rw [derivation_sum_apply]
        rfl
    rw [hf]
    refine Derivation.ext fun c => ?_
    rw [show E (f.compDer D) = (f.restrictScalars B₀).compDer
      (groupDerivationEquiv B (Fin n → B) j j₀ D) from groupDerivationEquiv_map j j₀ f D]
    rw [derivation_sum_apply]
    change f (groupDerivationEquiv B (Fin n → B) j j₀ D c) = _
    simp only [f, Fintype.linearCombination_apply, hED, algebraMap_smul]
    rfl
  have hb := cotangentCoord_sum_bijective b M
  rw [← hcomp] at hb
  exact E.bijective.of_comp_iff' _ |>.1 hb

include h₀ in
/-- The differentials of a chart are free, with the invariant derivations as coordinates. -/
theorem exists_invariant_basis :
    ∃ w : Module.Basis (Fin n) B Ω[B⁄k], ∀ i c, w.repr (KaehlerDifferential.D k B c) i =
      invariantDerivation j (tangentOfDerivation j₀ h₀ (cotangentCoord b i)) c := by
  let d := fun i => invariantDerivation j (tangentOfDerivation j₀ h₀ (cotangentCoord b i))
  let W := Ω[B⁄k]
  let : Module Bᵐᵒᵖ W := Module.compHom W (RingEquiv.toOpposite B).symm.toRingHom
  have : IsCentralScalar B W := ⟨fun _ _ => rfl⟩
  obtain ⟨ω, hω⟩ := (invariantDerivation_sum_bijective b j j₀ h₀ W).2 (KaehlerDifferential.D k B)
  let D : Derivation k B (Fin n → B) := ∑ i, (LinearMap.single B (fun _ => B) i).compDer (d i)
  let f : W →ₗ[B] Fin n → B := D.liftKaehlerDifferential
  let g : (Fin n → B) →ₗ[B] W := Fintype.linearCombination B ω
  have hfD : ∀ c i, f (KaehlerDifferential.D k B c) i = d i c := fun c i => by
    change D.liftKaehlerDifferential (KaehlerDifferential.D k B c) i = _
    rw [Derivation.liftKaehlerDifferential_comp_D]
    simp [D, derivation_sum_apply]
  have hgf : g.comp f = LinearMap.id := by
    refine Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun c => ?_)
    change g (f (KaehlerDifferential.D k B c)) = KaehlerDifferential.D k B c
    conv_rhs => rw [← DFunLike.congr_fun hω c]
    rw [derivation_sum_apply]
    simp only [g, Fintype.linearCombination_apply, hfD]
    rfl
  have hinj := (invariantDerivation_sum_bijective b j j₀ h₀ (Fin n → B)).1
  have hfg : f.comp g = LinearMap.id := by
    have h : (fun i => f (ω i)) = fun i => Pi.single i 1 := hinj <| Derivation.ext fun c => by
      simp only [derivation_sum_apply]
      funext l
      have h' := congrArg (fun w => f w l) (DFunLike.congr_fun hω c)
      simp only [derivation_sum_apply, map_sum, Finset.sum_apply] at h'
      simpa [hfD, Finset.sum_apply, Pi.single_apply, d] using h'
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    simpa [g, Fintype.linearCombination_apply, Pi.single_apply] using congrFun h i
  exact ⟨Module.Basis.ofEquivFun (LinearEquiv.ofLinearMap f g hfg hgf), fun i c => hfD c i⟩

end AlgebraicGeometry

end
