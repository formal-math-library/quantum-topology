/-
The algebra of a finite volume as the tensor product of the algebras of its sites.
-/
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.RingTheory.PiTensorProduct

/-!
# Volumes as tensor products

The space of a finite volume is the tensor product of the spaces of its sites, and its algebra is
the tensor product of the algebras of operators on them.  Under these identifications the inclusion
of a volume in a larger one tensors with the identity of the other sites.

* `Checks.Quantum.siteTensor`, `Checks.Quantum.inner_siteTensor`: the tensor product of the spaces
  of the sites.
* `Checks.Quantum.siteTensorAlgebra`: the tensor product of their algebras, with the tensor products
  of operators (`siteTensorAlgebra_tprod`), their action (`siteTensorAlgebra_tprod_apply`) and their
  adjoints (`star_siteTensorAlgebra_tprod`).
* `Checks.Quantum.includeOp_siteTensorAlgebra`, `Checks.Quantum.eq_includeOp`: the inclusion is
  `A ↦ A ⊗ 1`, and only it.
-/

open scoped TensorProduct InnerProductSpace
open Quantum.Lattice PiTensorProduct

namespace Checks.Quantum

section Space

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {Λ : Finset V}

variable (d Λ) in
/-- The tensor product of the spaces of the sites of a volume is the space of its configurations:
the tensor product of basis vectors goes to their configuration. -/
noncomputable def siteTensor :
    (⨂[ℂ] x : Λ, EuclideanSpace ℂ (Fin (d x))) ≃ₗ[ℂ] EuclideanSpace ℂ (∀ x : Λ, Fin (d x)) :=
  (Basis.piTensorProduct fun x : Λ => (EuclideanSpace.basisFun (Fin (d x)) ℂ).toBasis).equiv
    (EuclideanSpace.basisFun (∀ x : Λ, Fin (d x)) ℂ).toBasis (Equiv.refl _)

/-- The coordinate of a tensor product of vectors at a configuration is the product of theirs. -/
theorem siteTensor_tprod (v : ∀ x : Λ, EuclideanSpace ℂ (Fin (d x))) (a : ∀ x : Λ, Fin (d x)) :
    siteTensor d Λ (tprod ℂ v) a = ∏ x, v x (a x) := by
  have h : (EuclideanSpace.basisFun (∀ x : Λ, Fin (d x)) ℂ).toBasis.repr
      (siteTensor d Λ (tprod ℂ v)) = (Basis.piTensorProduct fun x : Λ =>
        (EuclideanSpace.basisFun (Fin (d x)) ℂ).toBasis).repr (tprod ℂ v) := by
    rw [siteTensor, Module.Basis.equiv, LinearEquiv.trans_apply, Equiv.refl_symm,
      Module.Basis.reindex_refl, LinearEquiv.apply_symm_apply]
  simpa using DFunLike.congr_fun h a

/-- The inner product of tensor products of vectors is the product of the inner products. -/
theorem inner_siteTensor (v w : ∀ x : Λ, EuclideanSpace ℂ (Fin (d x))) :
    ⟪siteTensor d Λ (tprod ℂ v), siteTensor d Λ (tprod ℂ w)⟫_ℂ = ∏ x, ⟪v x, w x⟫_ℂ := by
  simp only [PiLp.inner_apply, siteTensor_tprod, RCLike.inner_apply, Fintype.prod_sum, map_prod,
    Finset.prod_mul_distrib]

end Space

section Algebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {X Λ : Finset V}

/-- The operators on the space of one site. -/
abbrev SiteOp (d : V → ℕ) (x : V) : Type :=
  EuclideanSpace ℂ (Fin (d x)) →L[ℂ] EuclideanSpace ℂ (Fin (d x))

variable (d Λ) in
/-- The product of operators of the sites as a multilinear map. -/
noncomputable def productMap : MultilinearMap ℂ (fun x : Λ => SiteOp d x) (VolumeOp d Λ) :=
  LinearMap.compMultilinearMap
    (Matrix.toEuclideanCLM (n := ∀ x : Λ, Fin (d x)) (𝕜 := ℂ)).toAlgEquiv.toLinearMap
    (MultilinearMap.pi fun a => MultilinearMap.pi fun b =>
      (MultilinearMap.mkPiAlgebra ℂ Λ ℂ).compLinearMap fun x =>
        (Matrix.entryLinearMap ℂ ℂ (a x) (b x)).comp
          (Matrix.toEuclideanCLM (n := Fin (d x)) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearMap)

/-- Its values are the product operators. -/
theorem productMap_apply (u : ∀ x : Λ, SiteOp d x) :
    productMap d Λ u = productOp fun x => (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (u x) := rfl

/-- A product of operators of the sites acts on a tensor product of vectors site by site. -/
theorem productMap_siteTensor (u : ∀ x : Λ, SiteOp d x)
    (v : ∀ x : Λ, EuclideanSpace ℂ (Fin (d x))) : productMap d Λ u (siteTensor d Λ (tprod ℂ v)) =
      siteTensor d Λ (tprod ℂ fun x => u x (v x)) := by
  ext a
  have hu : ∀ (x : Λ) (w : EuclideanSpace ℂ (Fin (d x))) (i : Fin (d x)),
      u x w i = ∑ j, (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (u x) i j * w j := fun x w i => by
    conv_lhs => rw [← (Matrix.toEuclideanCLM (n := Fin (d x)) (𝕜 := ℂ)).apply_symm_apply (u x)]
    rw [Matrix.ofLp_toEuclideanCLM]
    rfl
  rw [siteTensor_tprod, productMap_apply, productOp, Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, siteTensor_tprod, hu, Fintype.prod_sum,
    Finset.prod_mul_distrib]

variable (d Λ) in
/-- The product of operators of the sites as a homomorphism from the tensor product. -/
noncomputable def productHom : (⨂[ℂ] x : Λ, SiteOp d x) →ₐ[ℂ] VolumeOp d Λ :=
  liftAlgHom (productMap d Λ)
    (by simp only [productMap_apply, Pi.one_apply, map_one, productOp_one])
    (fun u v => by simp only [productMap_apply, Pi.mul_apply, map_mul, productOp_mul])

/-- The homomorphism takes a tensor product of operators to their product. -/
theorem productHom_tprod (u : ∀ x : Λ, SiteOp d x) :
    productHom d Λ (tprod ℂ u) = productOp fun x => (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (u x) :=
  lift.tprod u

/-- The homomorphism is bijective. -/
theorem bijective_productHom : Function.Bijective (productHom d Λ) := by
  have hs : Function.Surjective (productHom d Λ).toLinearMap := fun a => by
    have h : a ∈ LinearMap.range (productHom d Λ).toLinearMap := by
      rw [eq_sum_opMatrix_smul_matrixUnit a]
      refine Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
      refine ⟨tprod ℂ fun x =>
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single (u x) (v x) (1 : ℂ)), ?_⟩
      refine (productHom_tprod _).trans (opMatrix_injective (Matrix.ext fun p q => ?_))
      rw [opMatrix_matrixUnit, opMatrix_productOp]
      simp only [StarAlgEquiv.symm_apply_apply, Matrix.single, Matrix.of_apply,
        Fintype.prod_ite_zero, Finset.prod_const_one, funext_iff, forall_and]
    exact h
  have hfin : Module.finrank ℂ (⨂[ℂ] x : Λ, SiteOp d x) = Module.finrank ℂ (VolumeOp d Λ) := by
    rw [Module.finrank_eq_card_basis (Basis.piTensorProduct fun x : Λ =>
      (Matrix.stdBasis ℂ (Fin (d x)) (Fin (d x))).map
        (Matrix.toEuclideanCLM (n := Fin (d x)) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv),
      LinearEquiv.finrank_eq LinearMap.toContinuousLinearMap.symm, Module.finrank_linearMap,
      finrank_euclideanSpace, Fintype.card_pi, Fintype.card_pi]
    simp only [Fintype.card_prod, Fintype.card_fin, Finset.prod_mul_distrib]
  have hi : Function.Injective (productHom d Λ).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℂ)
      (V := ⨂[ℂ] x : Λ, SiteOp d x) (V₂ := VolumeOp d Λ) hfin
      (f := (productHom d Λ).toLinearMap)).2 hs
  exact ⟨hi, hs⟩

variable (d Λ) in
/-- **The algebra of a volume** is the tensor product of the algebras of operators of its sites. -/
noncomputable def siteTensorAlgebra : (⨂[ℂ] x : Λ, SiteOp d x) ≃ₐ[ℂ] VolumeOp d Λ :=
  AlgEquiv.ofBijective (productHom d Λ) bijective_productHom

/-- **The tensor product of operators**: `productOp` is the tensor product of its factors. -/
theorem siteTensorAlgebra_tprod (u : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    siteTensorAlgebra d Λ (tprod ℂ fun x => Matrix.toEuclideanCLM (𝕜 := ℂ) (u x)) =
      productOp u := by
  refine (productHom_tprod _).trans ?_
  simp only [StarAlgEquiv.symm_apply_apply]

/-- A tensor product of operators acts on a tensor product of vectors site by site. -/
theorem siteTensorAlgebra_tprod_apply (u : ∀ x : Λ, SiteOp d x)
    (v : ∀ x : Λ, EuclideanSpace ℂ (Fin (d x))) :
    siteTensorAlgebra d Λ (tprod ℂ u) (siteTensor d Λ (tprod ℂ v)) =
      siteTensor d Λ (tprod ℂ fun x => u x (v x)) := by
  rw [← productMap_siteTensor]
  exact congrArg (fun O : VolumeOp d Λ => O _) (productHom_tprod u)

/-- The adjoint of a tensor product of operators is that of their adjoints. -/
theorem star_siteTensorAlgebra_tprod (u : ∀ x : Λ, SiteOp d x) :
    star (siteTensorAlgebra d Λ (tprod ℂ u)) =
      siteTensorAlgebra d Λ (tprod ℂ fun x => star (u x)) := by
  refine (congrArg star (productHom_tprod u)).trans (.trans ?_ (productHom_tprod _).symm)
  rw [star_productOp]
  exact congrArg productOp (funext fun x =>
    ((Matrix.toEuclideanCLM (n := Fin (d x)) (𝕜 := ℂ)).symm.map_star' (u x)).symm)

/-- **The inclusion of volumes is `A ↦ A ⊗ 1`**: a tensor product over the smaller volume is
continued by the identity at the other sites. -/
theorem includeOp_siteTensorAlgebra (h : X ⊆ Λ) (u : ∀ x : X, SiteOp d x) :
    includeOp h (siteTensorAlgebra d X (tprod ℂ u)) = siteTensorAlgebra d Λ
      (tprod ℂ fun x : Λ => if hx : (x : V) ∈ X then u ⟨x, hx⟩ else 1) := by
  refine (congrArg (includeOp h) (productHom_tprod u)).trans (.trans ?_ (productHom_tprod _).symm)
  rw [productOp_eq_mul h Finset.sdiff_subset Finset.disjoint_sdiff (Finset.union_sdiff_of_subset h)]
  have h1 : ∀ x : ↥(Λ \ X), (Matrix.toEuclideanCLM (n := Fin (d x)) (𝕜 := ℂ)).symm
      (if hx : (x : V) ∈ X then u ⟨x, hx⟩ else 1) = 1 := fun x => by
    rw [dif_neg (Finset.mem_sdiff.1 x.2).2, map_one]
  have h2 : ∀ x : X, (if hx : (x : V) ∈ X then u ⟨x, hx⟩ else 1) = u x := fun x => dif_pos x.2
  simp only [h1, h2]
  rw [productOp_one, ← includeHom_apply Finset.sdiff_subset, map_one, mul_one]

/-- Only the inclusion does so. -/
theorem eq_includeOp (h : X ⊆ Λ) (f : VolumeOp d X →ₗ[ℂ] VolumeOp d Λ)
    (hf : ∀ u : ∀ x : X, SiteOp d x, f (siteTensorAlgebra d X (tprod ℂ u)) =
      siteTensorAlgebra d Λ (tprod ℂ fun x : Λ => if hx : (x : V) ∈ X then u ⟨x, hx⟩ else 1))
    (a : VolumeOp d X) : f a = includeOp h a := by
  obtain ⟨t, rfl⟩ := (siteTensorAlgebra d X).surjective a
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    rw [map_smul, map_smul, hf, ← includeHom_apply, map_smul, includeHom_apply,
      includeOp_siteTensorAlgebra]
  | add x y hx hy => rw [map_add, map_add, hx, hy, ← includeHom_apply, ← includeHom_apply,
      ← includeHom_apply, map_add]

end Algebra

end Checks.Quantum
