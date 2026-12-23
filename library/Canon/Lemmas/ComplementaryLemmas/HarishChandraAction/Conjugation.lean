import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.HarishChandraAction
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Conjugation on the first infinitesimal neighbourhood of the unit

Let `H = Spec A` be an affine group scheme and `H⁽¹⁾` the first infinitesimal neighbourhood of its
unit. For points `h₁` of `H⁽¹⁾` and `h` of `H` with values in an algebra, whose values commute, the
conjugate `h⁻¹ h₁ h` is again a point of `H⁽¹⁾`. So for a weak action of `H` and a family `Y` over
`H⁽¹⁾` the conjugated action of the functions on `H⁽¹⁾` on `act*(Y)` exists, and it is unique.
-/

open CategoryTheory TensorProduct WithConv

namespace ComplementaryLemmas

section

variable {k A E : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A] [Ring E] [Algebra k E]

/-- The homomorphism `σ ∘ S` is the inverse of `σ` for the convolution. -/
theorem toConv_comp_antipode_mul (σ : A →ₐ[k] E) :
    toConv (σ.comp (HopfAlgebra.antipodeAlgHom k A)).toLinearMap * toConv σ.toLinearMap = 1 := by
  have h := LinearMap.algHom_comp_convMul_distrib σ (toConv (HopfAlgebra.antipode k (A := A)))
    (toConv LinearMap.id)
  rw [LinearMap.antipode_mul_id] at h
  refine (WithConv.ofConv_injective h).symm.trans ?_
  ext r
  simp

variable (k A) in
/-- The conjugation `(h₁, h) ↦ h⁻¹ h₁ h` of a group scheme. -/
noncomputable def conjAlgHom : A →ₐ[k] A ⊗[k] A :=
  ((toConv Algebra.TensorProduct.includeRight)⁻¹ * toConv Algebra.TensorProduct.includeLeft *
    toConv Algebra.TensorProduct.includeRight : WithConv (A →ₐ[k] A ⊗[k] A)).ofConv

theorem toConv_includeRight_mul :
    toConv Algebra.TensorProduct.includeRight * toConv (conjAlgHom k A) =
      (toConv Algebra.TensorProduct.includeLeft * toConv Algebra.TensorProduct.includeRight :
        WithConv (A →ₐ[k] A ⊗[k] A)) :=
  (congrArg (toConv Algebra.TensorProduct.includeRight * ·) (mul_assoc _ _ _)).trans
    (mul_inv_cancel_left (G := WithConv (A →ₐ[k] A ⊗[k] A)) _ _)

/-- A conjugate of the unit is the unit. -/
theorem conjAlgHom_mem {r : A} (hr : r ∈ RingHom.ker (Bialgebra.counitAlgHom k A)) :
    conjAlgHom k A r ∈ (RingHom.ker (Bialgebra.counitAlgHom k A)).map
      (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) := by
  have hs : Function.Surjective (Bialgebra.counitAlgHom k A) := fun c ↦
    ⟨algebraMap k A c, by simp⟩
  let f := Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A) (AlgHom.id k A)
  have hf : f.comp (conjAlgHom k A) = (1 : WithConv (A →ₐ[k] k ⊗[k] A)).ofConv := by
    have h1 : toConv (f.comp Algebra.TensorProduct.includeLeft) = 1 := by
      apply WithConv.ofConv_injective
      ext r
      exact (Algebra.TensorProduct.algebraMap_apply (A := k) (B := A) (S := k) _).symm
    have h2 : (toConv Algebra.TensorProduct.includeRight)⁻¹ *
        toConv Algebra.TensorProduct.includeRight = (1 : WithConv (A →ₐ[k] A ⊗[k] A)) :=
      inv_mul_cancel (G := WithConv (A →ₐ[k] A ⊗[k] A)) _
    rw [conjAlgHom, AlgHom.comp_convMul_distrib, AlgHom.comp_convMul_distrib, toConv_ofConv, h1,
      mul_one, ← AlgHom.comp_convMul_distrib, h2]
    ext r
    exact f.commutes _
  rw [← Algebra.TensorProduct.rTensor_ker (C := A) (Bialgebra.counitAlgHom k A) hs, RingHom.mem_ker]
  refine (DFunLike.congr_fun hf r).trans ?_
  refine (AlgHom.convOne_apply r).trans ?_
  rw [show Coalgebra.counit r = (0 : k) from hr, map_zero]

/-- The conjugate of a point of the first neighbourhood by a point of `H`, if the values of the two
commute, is a point of the first neighbourhood. -/
theorem exists_conj (φ : NbhdFunctions k A →ₐ[k] E) (σ : A →ₐ[k] E)
    (hc : ∀ r s, Commute (φ r) (σ s)) : ∃! ψ : NbhdFunctions k A →ₐ[k] E,
      toConv (φ.comp (Ideal.Quotient.mkₐ k _)).toLinearMap * toConv σ.toLinearMap =
        toConv σ.toLinearMap * toConv (ψ.comp (Ideal.Quotient.mkₐ k _)).toLinearMap := by
  let Φ : A ⊗[k] A →ₐ[k] E := Algebra.TensorProduct.lift (φ.comp (Ideal.Quotient.mkₐ k _)) σ
    fun r s ↦ hc _ _
  have hΦ : ∀ r ∈ RingHom.ker (Bialgebra.counitAlgHom k A) ^ 2, Φ (conjAlgHom k A r) = 0 := by
    intro r hr
    have h0 : (RingHom.ker (Bialgebra.counitAlgHom k A)).map (conjAlgHom k A) ≤
        (RingHom.ker (Bialgebra.counitAlgHom k A)).map
          (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) :=
      Ideal.map_le_iff_le_comap.2 fun x hx ↦ conjAlgHom_mem hx
    have h1 : conjAlgHom k A r ∈ (RingHom.ker (Bialgebra.counitAlgHom k A) ^ 2).map
        (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) := by
      rw [Ideal.map_pow]
      refine Ideal.pow_right_mono h0 2 ?_
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem (conjAlgHom k A) hr
    refine (Ideal.map_le_iff_le_comap (K := RingHom.ker Φ)).2 (fun x hx ↦ ?_) h1
    rw [Ideal.mem_comap, RingHom.mem_ker]
    refine (Algebra.TensorProduct.lift_tmul ..).trans ?_
    rw [map_one, mul_one, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
  let ψ : NbhdFunctions k A →ₐ[k] E := Ideal.Quotient.liftₐ _ (Φ.comp (conjAlgHom k A)) hΦ
  have hψ : ψ.comp (Ideal.Quotient.mkₐ k _) = Φ.comp (conjAlgHom k A) := by
    ext r
    rfl
  have hmul : toConv (φ.comp (Ideal.Quotient.mkₐ k _)).toLinearMap * toConv σ.toLinearMap =
      toConv σ.toLinearMap * toConv (ψ.comp (Ideal.Quotient.mkₐ k _)).toLinearMap := by
    have h (f g : A →ₐ[k] A ⊗[k] A) :
        toConv (Φ.toLinearMap ∘ₗ (toConv f * toConv g).ofConv.toLinearMap) =
          toConv (Φ.comp f).toLinearMap * toConv (Φ.comp g).toLinearMap :=
      congrArg toConv (LinearMap.algHom_comp_convMul_distrib Φ (toConv f.toLinearMap)
        (toConv g.toLinearMap))
    have hL : Φ.comp Algebra.TensorProduct.includeLeft = φ.comp (Ideal.Quotient.mkₐ k _) :=
      Algebra.TensorProduct.lift_comp_includeLeft ..
    have hR : Φ.comp Algebra.TensorProduct.includeRight = σ :=
      Algebra.TensorProduct.lift_comp_includeRight _ _ fun _ _ ↦ hc _ _
    have h1 := h Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight
    rw [← toConv_includeRight_mul, h, hL, hR] at h1
    rw [hψ, h1]
  refine ⟨ψ, hmul, fun ψ' h' ↦ ?_⟩
  have h1 := congrArg (toConv (σ.comp (HopfAlgebra.antipodeAlgHom k A)).toLinearMap * ·)
    (h'.symm.trans hmul)
  simp only [← mul_assoc, toConv_comp_antipode_mul, one_mul] at h1
  exact Ideal.Quotient.algHom_ext k (AlgHom.toLinearMap_injective (WithConv.toConv_injective h1))

end

namespace WeakCategoryAction

variable {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]
  {C : Type*} [Category C] [Preadditive C] [Linear k C] (w : WeakCategoryAction k A C)

/-- For a family `Y` over the first neighbourhood of the unit there is exactly one conjugated action
of the functions on that neighbourhood on `act*(Y)`. -/
theorem existsUnique_conj {Y : C} (χ : NbhdFunctions k A →ₐ[k] End Y) :
    ∃! χ' : NbhdFunctions k A →ₐ[k] End (w.obj Y),
      toConv (((mapEndAlgHom w.toFunctor Y).comp χ).comp (Ideal.Quotient.mkₐ k _)).toLinearMap *
          toConv (w.smul Y).toLinearMap =
        toConv (w.smul Y).toLinearMap * toConv (χ'.comp (Ideal.Quotient.mkₐ k _)).toLinearMap :=
  exists_conj ((mapEndAlgHom w.toFunctor Y).comp χ) (w.smul Y) fun r s ↦ w.smul_natural (χ r) s

end WeakCategoryAction

end ComplementaryLemmas
