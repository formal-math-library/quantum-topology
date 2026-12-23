/-
The pairing and the copairing on the value of a two-dimensional theory on the circle.
-/
import Canon.Lemmas.Bordism.CircleLaws
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Bordism.StateSumCircle
import Canon.Lemmas.Frobenius.Examples
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The pairing and the copairing on the circle

A two-dimensional topological quantum field theory `Z` sends the sphere with two incoming circles,
the pair of pants closed by a disc, to the pairing `a ⊗ b ↦ ε (a b)` on `Z(S¹)`, and the sphere
with two outgoing circles, a disc followed by the reversed pair of pants, to the element
`Δ (η 1)` of `Z(S¹) ⊗ Z(S¹)`.  The two are inverse to each other.

## Main results

* `BordismB.TQFT.hom_map_mk_pants_comp_mk_cap`, `BordismB.TQFT.hom_map_mk_disc_comp_mk_copants`:
  the values of the theory on the two spheres.
* `BordismB.TQFT.lid_rTensor_tmul_circleComul_circleUnit`: the copairing law
  `(ε μ ⊗ id) (a ⊗ Δ (η 1)) = a`.
* `BordismB.TQFT.sum_circleCounit_circleMul_mul_repr`: the same law in the coordinates of a basis.
* `BordismB.TQFT.hom_map_mk_cap_tensorHom_mk_cap`,
  `BordismB.TQFT.hom_map_mk_disc_tensorHom_mk_disc`,
  `BordismB.TQFT.hom_map_mk_pants_comp_handle_comp_mk_cap`: the values on two discs and on the
  surface of genus one with two incoming circles, which differ from those on the spheres.
* `BordismB.TQFT.exists_basis_weighted`: the theory of the algebra of functions on a finite set
  with a weighted sum as counit, in the basis of the indicator functions.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe u

namespace BordismB

namespace TQFT

section Laws

variable {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))

/-- A theory sends the pair of pants closed by a disc, the sphere with two incoming circles, to
the pairing `ε ∘ μ` on its value on the circle. -/
theorem hom_map_mk_pants_comp_mk_cap :
    (μ Z.toFunctor circle circle ≫ Z.map (Hom.mk pants ≫ Hom.mk cap) ≫ η Z.toFunctor).hom =
      Z.circleCounit ∘ₗ Z.circleMul := by
  unfold circleCounit circleMul
  rw [Functor.map_comp]
  rfl

/-- A theory sends the disc followed by the reversed pair of pants, the sphere with two outgoing
circles, to the element `Δ (η 1)` of the tensor square of its value on the circle. -/
theorem hom_map_mk_disc_comp_mk_copants :
    (ε Z.toFunctor ≫ Z.map (Hom.mk disc ≫ Hom.mk copants) ≫ δ Z.toFunctor circle circle).hom =
      Z.circleComul ∘ₗ Z.circleUnit := by
  unfold circleComul circleUnit
  rw [Functor.map_comp]
  rfl

/-- The pairing `ε (a b)` on the circle is symmetric. -/
theorem circleCounit_circleMul_comm (x y : Z.obj circle) :
    Z.circleCounit (Z.circleMul (x ⊗ₜ y)) = Z.circleCounit (Z.circleMul (y ⊗ₜ x)) :=
  congrArg Z.circleCounit (LinearMap.congr_fun Z.circleMul_comp_comm (y ⊗ₜ x))

/-- The coproduct on the circle is cocommutative. -/
theorem comm_comp_circleComul :
    (TensorProduct.comm k (Z.obj circle) (Z.obj circle)).toLinearMap ∘ₗ Z.circleComul =
      Z.circleComul :=
  Z.toFunctor.inducedComul_comm (Hom.mk copants) mk_copants_comp_braiding_hom

/-- The copairing law on the circle: contracting `a ⊗ Δ (η 1)` with the pairing `ε ∘ μ` in the
first two factors gives back `a`. -/
theorem lid_rTensor_tmul_circleComul_circleUnit (a : Z.obj circle) :
    TensorProduct.lid k (Z.obj circle) ((Z.circleCounit ∘ₗ Z.circleMul).rTensor (Z.obj circle)
      ((TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle)).symm
        (a ⊗ₜ Z.circleComul (Z.circleUnit 1)))) = a := by
  have h1 := LinearMap.congr_fun Z.circleComul_comp_circleMul_eq_rTensor (a ⊗ₜ Z.circleUnit 1)
  have h2 := LinearMap.congr_fun Z.circleMul_comp_lTensor_circleUnit (a ⊗ₜ (1 : k))
  have h3 := LinearMap.congr_fun Z.rTensor_circleCounit_comp_circleComul a
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, one_smul] at h1 h2 h3
  rw [h2] at h1
  rw [LinearMap.rTensor_comp, LinearMap.comp_apply, ← h1, h3]
  simp

/-- The copairing law on the circle in the coordinates of a basis `φ`: the matrix of the pairing
`ε (a b)` times the matrix of the coordinates of `Δ (η 1)` is the identity.  More generally,
for every `a`, the sum of `ε (a φ_l) c^{lj}` over `l` is the `j`-th coordinate of `a`. -/
theorem sum_circleCounit_circleMul_mul_repr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Module.Basis ι k (Z.obj circle)) (a : Z.obj circle) (j : ι) :
    ∑ l, Z.circleCounit (Z.circleMul (a ⊗ₜ φ l)) *
        (φ.tensorProduct φ).repr (Z.circleComul (Z.circleUnit 1)) (l, j) = φ.repr a j := by
  have h := Z.lid_rTensor_tmul_circleComul_circleUnit a
  have hc := (φ.tensorProduct φ).sum_repr (Z.circleComul (Z.circleUnit 1))
  rw [Fintype.sum_prod_type] at hc
  rw [← hc] at h
  simp only [Module.Basis.tensorProduct_apply, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
    map_sum, map_smul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
    LinearMap.comp_apply, TensorProduct.lid_tmul] at h
  have h' := congrArg (fun v => φ.repr v j) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [mul_comm]

/-- A theory sends two discs, each closing one incoming circle, to the product of the counits. -/
theorem hom_map_mk_cap_tensorHom_mk_cap (x y : Z.obj circle) :
    (μ Z.toFunctor circle circle ≫
        Z.map ((Hom.mk cap ⊗ₘ Hom.mk cap) ≫ (λ_ (𝟙_ (ClosedOrientedManifold 1))).hom) ≫
          η Z.toFunctor).hom (x ⊗ₜ y) = Z.circleCounit x * Z.circleCounit y := by
  have key : (μ Z.toFunctor (𝟙_ (ClosedOrientedManifold 1)) (𝟙_ (ClosedOrientedManifold 1)) ≫
      Z.map (λ_ (𝟙_ (ClosedOrientedManifold 1))).hom) ≫ η Z.toFunctor =
      (η Z.toFunctor ⊗ₘ η Z.toFunctor) ≫ (λ_ (𝟙_ (ModuleCat.{u} k))).hom := by
    have hl := Functor.LaxMonoidal.left_unitality Z.toFunctor (𝟙_ (ClosedOrientedManifold 1))
    have h1 : μ Z.toFunctor (𝟙_ (ClosedOrientedManifold 1)) (𝟙_ (ClosedOrientedManifold 1)) ≫
        Z.map (λ_ (𝟙_ (ClosedOrientedManifold 1))).hom =
        η Z.toFunctor ▷ Z.obj (𝟙_ (ClosedOrientedManifold 1)) ≫
          (λ_ (Z.obj (𝟙_ (ClosedOrientedManifold 1)))).hom := by
      rw [hl, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, Functor.Monoidal.η_ε,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
    rw [h1, Category.assoc, ← leftUnitor_naturality, ← Category.assoc, ← tensorHom_def]
  have e : μ Z.toFunctor circle circle ≫
      Z.map ((Hom.mk cap ⊗ₘ Hom.mk cap) ≫ (λ_ (𝟙_ (ClosedOrientedManifold 1))).hom) ≫
        η Z.toFunctor =
      ((Z.map (Hom.mk cap) ≫ η Z.toFunctor) ⊗ₘ (Z.map (Hom.mk cap) ≫ η Z.toFunctor)) ≫
        (λ_ (𝟙_ (ModuleCat.{u} k))).hom := by
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural,
      Category.assoc, Category.assoc, ← tensorHom_comp_tensorHom, Category.assoc]
    exact congrArg (fun f => (Z.map (Hom.mk cap) ⊗ₘ Z.map (Hom.mk cap)) ≫ f)
      ((Category.assoc _ _ _).symm.trans key)
  rw [e]
  rfl

/-- A theory sends two discs, each bounding one outgoing circle, to the tensor square of the
unit. -/
theorem hom_map_mk_disc_tensorHom_mk_disc :
    (ε Z.toFunctor ≫
        Z.map ((λ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (Hom.mk disc ⊗ₘ Hom.mk disc)) ≫
          δ Z.toFunctor circle circle).hom 1 = Z.circleUnit 1 ⊗ₜ[k] Z.circleUnit 1 := by
  have key : ε Z.toFunctor ≫ Z.map (λ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫
      δ Z.toFunctor (𝟙_ (ClosedOrientedManifold 1)) (𝟙_ (ClosedOrientedManifold 1)) =
      (λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫ (ε Z.toFunctor ⊗ₘ ε Z.toFunctor) := by
    have hl := Functor.OplaxMonoidal.left_unitality Z.toFunctor (𝟙_ (ClosedOrientedManifold 1))
    have h1 : Z.map (λ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫
        δ Z.toFunctor (𝟙_ (ClosedOrientedManifold 1)) (𝟙_ (ClosedOrientedManifold 1)) =
        (λ_ (Z.obj (𝟙_ (ClosedOrientedManifold 1)))).inv ≫
          ε Z.toFunctor ▷ Z.obj (𝟙_ (ClosedOrientedManifold 1)) := by
      rw [hl, Category.assoc, Category.assoc, ← MonoidalCategory.comp_whiskerRight,
        Functor.Monoidal.η_ε, MonoidalCategory.id_whiskerRight, Category.comp_id]
    rw [h1, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc, ← tensorHom_def']
  have e : ε Z.toFunctor ≫
      Z.map ((λ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (Hom.mk disc ⊗ₘ Hom.mk disc)) ≫
        δ Z.toFunctor circle circle =
      (λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫
        ((ε Z.toFunctor ≫ Z.map (Hom.mk disc)) ⊗ₘ (ε Z.toFunctor ≫ Z.map (Hom.mk disc))) := by
    rw [Functor.map_comp, Category.assoc, ← Functor.OplaxMonoidal.δ_natural,
      ← tensorHom_comp_tensorHom, ← Category.assoc (λ_ _).inv, ← key]
    simp only [Category.assoc]
  rw [e]
  rfl

/-- A theory sends the surface of genus one with two incoming circles, the pair of pants followed
by a handle and closed by a disc, to the pairing `a ⊗ b ↦ ε (μ (Δ (a b)))`. -/
theorem hom_map_mk_pants_comp_handle_comp_mk_cap :
    (μ Z.toFunctor circle circle ≫
        Z.map (Hom.mk pants ≫ Hom.mk copants ≫ Hom.mk pants ≫ Hom.mk cap) ≫
          η Z.toFunctor).hom =
      Z.circleCounit ∘ₗ Z.circleMul ∘ₗ Z.circleComul ∘ₗ Z.circleMul := by
  have e : μ Z.toFunctor circle circle ≫
      Z.map (Hom.mk pants ≫ Hom.mk copants ≫ Hom.mk pants ≫ Hom.mk cap) ≫ η Z.toFunctor =
      (μ Z.toFunctor circle circle ≫ Z.map (Hom.mk pants)) ≫
        (Z.map (Hom.mk copants) ≫ δ Z.toFunctor circle circle) ≫
          (μ Z.toFunctor circle circle ≫ Z.map (Hom.mk pants)) ≫
            (Z.map (Hom.mk cap) ≫ η Z.toFunctor) := by
    simp only [Functor.map_comp, Category.assoc, Functor.Monoidal.δ_μ_assoc]
  rw [e]
  rfl

end Laws

section Examples

/-- Every commutative Frobenius algebra `A` is the value on the circle of a two-dimensional
theory, its state sum theory: there are a theory `Z` and a linear isomorphism from `Z(S¹)` onto
`A` which carries the product, the unit, the counit and the coproduct that `Z` induces to those
of `A`. -/
theorem exists_linearEquiv_of_frobeniusAlgebra (k : Type u) [CommRing k] (A : Type u) [CommRing A]
    [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (e : Z.obj circle ≃ₗ[k] A),
      (∀ x y, e (Z.circleMul (x ⊗ₜ y)) = e x * e y) ∧ e (Z.circleUnit 1) = 1 ∧
      (∀ x, Z.circleCounit x = Coalgebra.counit (e x)) ∧
      ∀ x, TensorProduct.map e.toLinearMap e.toLinearMap (Z.circleComul x) =
        Coalgebra.comul (e x) :=
  ⟨stateSumTQFT genusData k A, stateSumCircleEquiv k A,
    fun x y => LinearMap.congr_fun (stateSumCircleEquiv_comp_stateSumMap_pants genusData k A)
      (x ⊗ₜ y),
    (LinearMap.congr_fun (stateSumCircleEquiv_comp_stateSumMap_disc genusData k A) 1).trans
      (map_one (algebraMap k A)),
    stateSumTQFT_circleCounit_apply genusData k A,
    stateSumTQFT_circleComul_apply genusData k A⟩

/-- Over every commutative ring `k`, for every family `θ` of units indexed by a finite set `ι`,
there is a two-dimensional theory `Z` with a basis `φ` of `Z(S¹)` indexed by `ι`, the theory of
the algebra of functions on `ι` with its indicator functions, in which the `φ i` are orthogonal
idempotents with sum the unit, the counit of `φ i` is `θ i`, and the coproduct of `φ i` is
`θ i⁻¹ • (φ i ⊗ φ i)`. -/
theorem exists_basis_weighted (k : Type u) [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ : ι → kˣ) :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (φ : Module.Basis ι k (Z.obj circle)),
      (∀ i j, Z.circleMul (φ i ⊗ₜ φ j) = if i = j then φ i else 0) ∧
      Z.circleUnit 1 = ∑ i, φ i ∧
      (∀ i, Z.circleCounit (φ i) = θ i) ∧
      ∀ i, Z.circleComul (φ i) = (↑(θ i)⁻¹ : k) • (φ i ⊗ₜ[k] φ i) := by
  let _ := Frobenius.weightedCoalgebra k θ
  have : FrobeniusAlgebra k (ι → k) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  obtain ⟨Z, e, hmul, hunit, hcounit, hcomul⟩ := exists_linearEquiv_of_frobeniusAlgebra k (ι → k)
  have hφ : ∀ i, (Pi.basisFun k ι).map e.symm i = e.symm (Pi.single i 1) := fun i => by
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
  refine ⟨Z, (Pi.basisFun k ι).map e.symm, fun i j => ?_, ?_, fun i => ?_, fun i => ?_⟩
  · rw [hφ, hφ]
    refine e.injective ?_
    rw [hmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, LinearEquiv.apply_symm_apply, ← Pi.single_mul, one_mul]
    · rw [if_neg hij, map_zero]
      funext l
      by_cases hl : l = i
      · rw [Pi.mul_apply, hl, Pi.single_eq_of_ne hij, mul_zero, Pi.zero_apply]
      · rw [Pi.mul_apply, Pi.single_eq_of_ne hl, zero_mul, Pi.zero_apply]
  · refine e.injective ?_
    rw [hunit, map_sum]
    simp only [hφ, LinearEquiv.apply_symm_apply]
    exact (Finset.univ_sum_single (1 : ι → k)).symm
  · rw [hφ, hcounit, LinearEquiv.apply_symm_apply]
    refine (Frobenius.weightedForm_apply k θ _).trans ?_
    simp [Pi.single_apply]
  · rw [hφ]
    refine (TensorProduct.congr e e).injective ?_
    have h := hcomul (e.symm (Pi.single i 1))
    rw [LinearEquiv.apply_symm_apply] at h
    refine h.trans ((Frobenius.weightedCoalgebra_comul_single k θ i).trans ?_)
    rw [map_smul, TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply]

end Examples

end TQFT

end BordismB
