/-
Trivialised torsors do not see more than the powers of a parameter.
-/
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.ParameterChange
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.OrderLattice

/-!
# Trivialised torsors along a change of parameter

Let `φ : S → S'` carry a parameter over `R` to a parameter over `R`.  Inverse image is bijective
from torsors on `Spec S` trivialised off the parameter to those on `Spec S'`, for an affine group
with a matrix model.  A parameter stays one after a change of base.

## Main results

* `Algebra.IsParameter.one_tmul`: base change of a parameter.
* `HopfAlgebra.MatrixModel.pullback_bijective_of_isParameter`: the bijection.
-/

noncomputable section

universe u

open scoped TensorProduct

namespace Algebra.IsParameter

/-- A parameter is regular in a localisation at it. -/
theorem faithfulSMul_away {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {f : S}
    (hf : IsParameter R f) (K : Type*) [CommRing K] [Algebra S K] [IsLocalization.Away f K] :
    FaithfulSMul S K := by
  refine (faithfulSMul_iff_algebraMap_injective S K).2
    (IsLocalization.injective K (M := Submonoid.powers f) (Submonoid.powers_le.2 ?_))
  exact mem_nonZeroDivisors_iff.2 ⟨hf.regular, fun s hs ↦ hf.regular s (by rwa [mul_comm])⟩

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {t : A}
  (R : Type*) [CommRing R] [Algebra k R]

/-- **A parameter stays a parameter after a change of base.** -/
theorem one_tmul (hf : IsParameter k t) : IsParameter R ((1 : R) ⊗ₜ[k] t) := by
  have hdiv : ∀ s, LinearMap.lTensor R hf.divided (((1 : R) ⊗ₜ[k] t) * s) = s := fun s ↦ by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul r a => simp [hf.divided_mul]
    | add a b ha hb => rw [mul_add, map_add, ha, hb]
  refine ⟨fun s hs ↦ by rw [← hdiv s, hs, map_zero], ?_, ?_⟩
  · intro r r' h
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
    have hone : hf.constant 1 = 1 := by
      obtain ⟨q, hq⟩ := hf.exists_eq_constant_add 1
      refine hf.bijective.1 (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨-q, ?_⟩))
      rw [(algebraMap k A).map_one]
      linear_combination hq
    have hz : ∀ q : R ⊗[k] A, _root_.TensorProduct.rid k R
        (LinearMap.lTensor R hf.constant (q * ((1 : R) ⊗ₜ[k] t))) = 0 := fun q ↦ by
      induction q using TensorProduct.induction_on with
      | zero => simp
      | tmul b a => simp [mul_comm a t, hf.constant_mul]
      | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_zero]
    have h1 := hz q
    rw [hq, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
      ← _root_.TensorProduct.sub_tmul] at h1
    simpa [hone, sub_eq_zero] using h1
  · intro y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction s using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul r a =>
      obtain ⟨q, hq⟩ := hf.exists_eq_constant_add a
      refine ⟨hf.constant a • r, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2
        ⟨-(r ⊗ₜ[k] q), ?_⟩)⟩
      have hra : r ⊗ₜ[k] a = (hf.constant a • r) ⊗ₜ[k] (1 : A) + r ⊗ₜ[k] (t * q) := by
        conv_lhs => rw [hq]
        rw [_root_.TensorProduct.tmul_add, Algebra.algebraMap_eq_smul_one,
          _root_.TensorProduct.smul_tmul]
      rw [hra, Algebra.TensorProduct.algebraMap_apply]
      simp [mul_comm q t]
    | add a b ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨r', hr'⟩ := hb
      exact ⟨r + r', by rw [map_add, map_add, hr, hr']⟩

end Algebra.IsParameter

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.TrivialisedTorsor

namespace HopfAlgebra.MatrixModel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  (M : MatrixModel k H) {R : Type*} [CommRing R]
  {S S' : Type u} [CommRing S] [Algebra k S] [Algebra R S] [CommRing S'] [Algebra k S']
  [Algebra R S'] {K K' : Type u} [CommRing K] [Algebra k K] [Algebra S K] [IsScalarTower k S K]
  [CommRing K'] [Algebra k K'] [Algebra S' K'] [IsScalarTower k S' K']
  {f : S} [IsLocalization.Away f K] (φ : S →ₐ[k] S') [IsLocalization.Away (φ f) K']
  (ψ : K →ₐ[k] K')
  (w : algHomEquivSpec ψ ≫ algHomEquivSpec (IsScalarTower.toAlgHom k S K) =
    algHomEquivSpec (IsScalarTower.toAlgHom k S' K') ≫ algHomEquivSpec φ)

include M in
/-- **Trivialised torsors do not see more than the powers of a parameter.** -/
theorem pullback_bijective_of_isParameter (hf : Algebra.IsParameter R f)
    (hf' : Algebra.IsParameter R (φ f))
    (hR : ∀ r, φ (algebraMap R S r) = algebraMap R S' r) :
    Function.Bijective fun c : Class ((Spec (.of H)).asOver (Spec (.of k)))
        (algHomEquivSpec (IsScalarTower.toAlgHom k S K)) =>
      c.pullback (algHomEquivSpec φ) (algHomEquivSpec ψ) w := by
  have := hf.faithfulSMul_away K
  have := hf'.faithfulSMul_away K'
  let _ : Algebra S S' := φ.toRingHom.toAlgebra
  have : IsScalarTower R S S' := .of_algebraMap_eq fun r ↦ (hR r).symm
  let _ : Algebra R K := ((algebraMap S K).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S K := .of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra R K' := ((algebraMap S' K').comp (algebraMap R S')).toAlgebra
  have : IsScalarTower R S' K' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsLocalization.Away (algebraMap S S' f) K' :=
    inferInstanceAs (IsLocalization.Away (φ f) K')
  have hψ : ∀ s, ψ (algebraMap S K s) = algebraMap S' K' (algebraMap S S' s) := by
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp] at w
    exact DFunLike.congr_fun (algHomEquivSpec.injective w)
  have hf'' : Algebra.IsParameter R (algebraMap S S' f) := hf'
  refine ⟨fun c₁ c₂ h ↦ ?_, fun c' ↦ ?_⟩
  · have h' := congrArg M.classLattice h
    rw [M.classLattice_pullback, M.classLattice_pullback] at h'
    have he := Algebra.IsParameter.eq_of_mapLattice_eq hf hf'' hψ
      (M.isFrameLattice_classLattice c₁) (M.isFrameLattice_classLattice c₂) h'
    exact (M.existsUnique_classLattice_eq (M.isFrameLattice_classLattice c₂)
      (M.isAdmissible_classLattice c₂)).unique he rfl
  · obtain ⟨Λ, hΛ, he⟩ := Algebra.IsParameter.exists_mapLattice_eq hf hf'' hψ
      (M.isFrameLattice_classLattice c')
    have hadm := Algebra.IsParameter.isAdmissible_of_mapLattice hf hf'' hψ M.isIntegral
      M.isComatrix hΛ (he ▸ M.isAdmissible_classLattice c')
    obtain ⟨c, hc, -⟩ := M.existsUnique_classLattice_eq hΛ hadm
    refine ⟨c, (M.existsUnique_classLattice_eq (M.isFrameLattice_classLattice c')
      (M.isAdmissible_classLattice c')).unique ?_ rfl⟩
    rw [M.classLattice_pullback, hc, he]

end HopfAlgebra.MatrixModel

end
