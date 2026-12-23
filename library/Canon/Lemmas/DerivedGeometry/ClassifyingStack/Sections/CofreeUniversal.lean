import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.CofreeTwist
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# A cofree complex at the universal points

Let `ε : M → W` make the complex of comodules `M` cofree on `W`.  Over an algebra `R` the map that
extends scalars along `R → R ⊗ H` and acts by the inverse of the universal point, followed by `ε`,
is a bijection of the extension of `M` to `R` with that of `W` to `R ⊗ H`.

## Main results

* `DerivedGeometry.DGModule.quasiIsomorphisms_of_bijective_map`;
* `DerivedGeometry.ComoduleComplex.quasiIsomorphisms_of_cofreeHom_universal`.
-/

universe u v

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

/-- A bijective map of dg modules is a quasi-isomorphism. -/
theorem DGModule.quasiIsomorphisms_of_bijective_map {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}
    {M N : DGModule A} {f : M ⟶ N} (hf : Function.Bijective f.toLinearMap) :
    DGModule.quasiIsomorphisms A f := by
  have key : ∀ (n : ℤ) x, f.toLinearMap (M.component n x) = N.component n (f.toLinearMap x) := by
    intro n x
    induction x using DGModule.induction_on (M := M) with
    | h₀ => simp
    | hadd y z hy hz => simp only [map_add, hy, hz]
    | hmem m y hy =>
      rcases eq_or_ne m n with rfl | h
      · rw [component_of_mem hy, component_of_mem (f.map_mem hy)]
      · rw [component_of_mem_ne hy h, component_of_mem_ne (f.map_mem hy) h, map_zero]
  refine DGModule.quasiIsomorphisms_of_bijective hf fun n y hy => ?_
  obtain ⟨x, rfl⟩ := hf.2 y
  exact ⟨M.component n x, M.component_mem n x, (key n x).trans (component_of_mem hy)⟩

namespace ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The antipode of a commutative Hopf algebra as a linear equivalence. -/
def antipodeEquiv (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] :
    H ≃ₗ[k] H :=
  LinearEquiv.ofInvolutive (HopfAlgebra.antipodeAlgHom k H).toLinearMap fun x =>
    congrArg (fun f : WithConv (H →ₐ[k] H) => f.ofConv x)
      (inv_inv (WithConv.toConv (AlgHom.id k H)))

@[simp]
theorem antipodeEquiv_apply (x : H) :
    antipodeEquiv k H x = HopfAlgebra.antipodeAlgHom k H x :=
  rfl

/-- The inverse of the universal point over `R ⊗ H`. -/
def universalInv (R : CommAlgCat.{u} k) : H →ₐ[k] CommAlgCat.of k (R ⊗[k] H) :=
  Algebra.TensorProduct.includeRight.comp (HopfAlgebra.antipodeAlgHom k H)

variable {M W : ComoduleComplex k H} {R : CommAlgCat.{u} k}
  (ε : M.toComod.carrier →ₗ[k] W.toComod.carrier)
  (hε : ∀ {n : ℤ} {x : M.toComod.carrier}, x ∈ M.deg n → ε x ∈ W.deg n)
  (hd : ∀ x, ε (M.diff x) = W.diff (ε x))

variable (W) in
/-- Evaluation at the inverse of the universal point, by coordinates. -/
theorem evalTensor_universalInv (r : R) (t : W.toComod.carrier ⊗[k] H) :
    (r ⊗ₜ[k] (1 : H) : CommAlgCat.of k (R ⊗[k] H)) • W.evalTensor (universalInv R) t =
      TensorProduct.finsuppRight k k R H (Σ n, W.IndexIn n) (r ⊗ₜ[k]
        TensorProduct.finsuppScalarLeft k H (Σ n, W.IndexIn n)
          (TensorProduct.congr W.toModel (antipodeEquiv k H) t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' =>
    simp only [map_add, smul_add, TensorProduct.tmul_add, ht, ht']
  | tmul w h =>
    refine Finsupp.ext fun i => ?_
    rw [evalTensor_tmul, TensorProduct.congr_tmul]
    simp only [TensorProduct.finsuppRight_apply_tmul_apply,
      TensorProduct.finsuppScalarLeft_apply_tmul_apply, Finsupp.smul_apply, smul_eq_mul,
      antipodeEquiv_apply, TensorProduct.tmul_smul]
    change (r ⊗ₜ[k] (1 : H)) * (((1 : R) ⊗ₜ[k] HopfAlgebra.antipodeAlgHom k H h) *
      algebraMap k (R ⊗[k] H) (W.toModel w i)) = _
    rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_comm,
      ← Algebra.smul_def]

/-- **A cofree complex at a universal point**: extension along `R → R ⊗ H`, the action of the
inverse of the universal point and `ε` give a quasi-isomorphism. -/
theorem quasiIsomorphisms_of_cofreeHom_universal
    (hbij : Function.Bijective (ε.rTensor H ∘ₗ M.toComod.coact))
    (T : M.extension R ⟶ (W.extension (CommAlgCat.of k (R ⊗[k] H))).restrictScalars
      (CommDGAlgCat.ofAlgebraMap (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft :
        R ⟶ CommAlgCat.of k (R ⊗[k] H)).hom).hom)
    (hT : ∀ x, T.toLinearMap (M.toExtension R x) =
      W.evalTensor (universalInv R) (ε.rTensor H (M.toComod.coact x))) :
    DGModule.quasiIsomorphisms _ T := by
  refine DGModule.quasiIsomorphisms_of_bijective_map ?_
  let L : ((Σ n, M.IndexIn n) →₀ k) ≃ₗ[k] ((Σ n, W.IndexIn n) →₀ H) :=
    M.toModel.symm ≪≫ₗ LinearEquiv.ofBijective _ hbij ≪≫ₗ
      TensorProduct.congr W.toModel (antipodeEquiv k H) ≪≫ₗ
      TensorProduct.finsuppScalarLeft k H (Σ n, W.IndexIn n)
  let Θ : ((Σ n, M.IndexIn n) →₀ R) ≃ₗ[k] ((Σ n, W.IndexIn n) →₀ R ⊗[k] H) :=
    (TensorProduct.finsuppScalarRight k k R (Σ n, M.IndexIn n)).symm ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl k R) L ≪≫ₗ
      TensorProduct.finsuppRight k k R H (Σ n, W.IndexIn n)
  let T₀ : ((Σ n, M.IndexIn n) →₀ R) →+ ((Σ n, W.IndexIn n) →₀ R ⊗[k] H) :=
    T.toLinearMap.toAddMonoidHom
  suffices h : ∀ z, T₀ z = Θ z from (funext h : ⇑T₀ = ⇑Θ) ▸ Θ.bijective
  intro z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | single i r =>
    have hx : M.toModel.symm (Finsupp.single i 1) = M.adaptedBasis i :=
      M.toModel.injective ((M.toModel.apply_symm_apply _).trans
        (M.adaptedBasis.repr_self i).symm)
    have e : (Finsupp.single i r : (Σ n, M.IndexIn n) →₀ R) =
        r • M.toExtension R (M.adaptedBasis i) := by
      rw [toExtension_adaptedBasis]
      exact ((Finsupp.smul_single r i 1).trans (congrArg _ (mul_one r))).symm
    have hΘ : Θ (Finsupp.single i r) = TensorProduct.finsuppRight k k R H (Σ n, W.IndexIn n)
        (r ⊗ₜ[k] L (Finsupp.single i 1)) := by
      simp [Θ]
    rw [hΘ]
    have hL : L (Finsupp.single i 1) = TensorProduct.finsuppScalarLeft k H (Σ n, W.IndexIn n)
        (TensorProduct.congr W.toModel (antipodeEquiv k H)
          (ε.rTensor H (M.toComod.coact (M.adaptedBasis i)))) := by
      simp [L, hx]
    rw [hL, ← evalTensor_universalInv]
    refine (congrArg T₀ e).trans ((map_smul_of_hom T r _).trans ?_)
    exact congrArg (fun y : (Σ n, W.IndexIn n) →₀ R ⊗[k] H => (r ⊗ₜ[k] (1 : H)) • y) (hT _)

end ComoduleComplex

end DerivedGeometry
