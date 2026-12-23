/-
Tests for the handle element of a two-dimensional topological quantum field theory.
-/
import Canon.Bordism.TwoDim.HandleElement
import Canon.Frobenius.Handle
import Canon.Lemmas.Bordism.Classification
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Bordism.StateSumCircle
import Canon.Lemmas.Frobenius.Diagonal
import Canon.Lemmas.Frobenius.Examples
import Canon.Lemmas.Frobenius.Handle

/-!
# Tests for `BordismB.TQFT.handleElement`

* In terms of the Frobenius algebra `A = Z(S¹)`, with product `μ`, unit `η` and coproduct `Δ`
  induced by `Z`, the handle element is `μ (Δ (η 1))` (`handleElement_eq`); it is the handle
  element `FrobeniusAlgebra.handleElement` of the Frobenius algebra `Z(S¹)`
  (`circleAlgebraEquiv_handleElement`), and every identification of `Z(S¹)` with a Frobenius
  algebra carries it to the handle element of that algebra (`map_handleElement_of_isHom`).
* Morphisms of theories preserve it (`app_circle_handleElement`).
* The value of `Z` on the closed torus is the counit of the handle element
  (`circleCounit_handleElement`), and over a field it is the dimension of `Z(S¹)`
  (`circleCounit_handleElement_eq_finrank`).
* Examples: every commutative Frobenius algebra is the value on the circle of a theory whose
  handle element is the handle element of the algebra (`exists_tqft_handleElement`).  Over the
  complex numbers: for the dual numbers it is `2 ε`, it is not zero, it squares to zero and it
  is not the unit (`exists_tqft_dualNumber`); for the functions on a finite set with weights
  `θᵢ` it is the function `i ↦ θᵢ⁻¹` (`exists_tqft_diagonal`), which is the unit for the
  weights `1` (`exists_tqft_handleElement_eq_unit`).
-/

namespace BordismB.TQFT.HandleElementSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe u

variable {k : Type u} [CommRing k]

/-! ### The handle element and the Frobenius algebra of the circle -/

/-- The handle element is `μ (Δ (η 1))`, for the product `μ`, the coproduct `Δ` and the unit
`η` which the theory induces on its value on the circle. -/
theorem handleElement_eq (Z : TQFT 1 (ModuleCat.{u} k)) :
    handleElement Z = Z.circleMul (Z.circleComul (Z.circleUnit 1)) := by
  have h : ε Z.toFunctor ≫ Z.map handleBordism =
      (ε Z.toFunctor ≫ Z.map (Hom.mk disc)) ≫
        (Z.map (Hom.mk copants) ≫ δ Z.toFunctor circle circle) ≫
          (μ Z.toFunctor circle circle ≫ Z.map (Hom.mk pants)) := by
    simp only [handleBordism, Functor.map_comp, Category.assoc, Functor.Monoidal.δ_μ_assoc]
  change (ε Z.toFunctor ≫ Z.map handleBordism).hom 1 = _
  rw [h]
  rfl

/-- A homomorphism of Frobenius algebras, given by linear structure maps, carries
`μ (Δ (η 1))` to `μ' (Δ' (η' 1))`. -/
theorem map_mul_comul_unit_of_isHom {A B : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {μ : A ⊗[k] A →ₗ[k] A} {η : k →ₗ[k] A}
    {Δ : A →ₗ[k] A ⊗[k] A} {ε : A →ₗ[k] k} {μ' : B ⊗[k] B →ₗ[k] B} {η' : k →ₗ[k] B}
    {Δ' : B →ₗ[k] B ⊗[k] B} {ε' : B →ₗ[k] k} {ψ : A →ₗ[k] B}
    (h : FrobeniusAlgebra.IsHom μ η Δ ε μ' η' Δ' ε' ψ) :
    ψ (μ (Δ (η 1))) = μ' (Δ' (η' 1)) := by
  have h1 := LinearMap.congr_fun h.map_mul (Δ (η 1))
  have h2 := LinearMap.congr_fun h.map_comul (η 1)
  have h3 := LinearMap.congr_fun h.map_unit 1
  simp only [LinearMap.comp_apply] at h1 h2 h3
  rw [h1, ← h2, h3]

/-- Every identification of `Z(S¹)` with a Frobenius algebra `A`, compatible with the four
structure maps, carries the handle element of `Z` to the handle element of `A`. -/
theorem map_handleElement_of_isHom (Z : TQFT 1 (ModuleCat.{u} k)) {A : Type*} [Ring A]
    [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A] (φ : Z.obj circle →ₗ[k] A)
    (h : FrobeniusAlgebra.IsHom Z.circleMul Z.circleUnit Z.circleComul Z.circleCounit
      (LinearMap.mul' k A) (Algebra.linearMap k A) Coalgebra.comul Coalgebra.counit φ) :
    φ (handleElement Z) = FrobeniusAlgebra.handleElement k A := by
  rw [handleElement_eq, map_mul_comul_unit_of_isHom h, FrobeniusAlgebra.handleElement,
    Algebra.linearMap_apply, map_one]

/-- The handle element of `Z` is the handle element of the commutative Frobenius algebra
`Z(S¹)`. -/
theorem circleAlgebraEquiv_handleElement (Z : TQFT 1 (ModuleCat.{u} k)) :
    circleAlgebraEquiv Z (handleElement Z) = FrobeniusAlgebra.handleElement k (circleAlgebra Z) :=
  map_handleElement_of_isHom Z (circleAlgebraEquiv Z).toLinearMap (isHom_circleAlgebraEquiv Z)

/-- A morphism of theories carries the handle element to the handle element. -/
theorem app_circle_handleElement {F G : TQFT 1 (ModuleCat.{u} k)} (η : F ⟶ G) :
    (η.hom.hom.app circle).hom (handleElement F) = handleElement G := by
  rw [handleElement_eq, handleElement_eq]
  exact map_mul_comul_unit_of_isHom (isHom_app_circle F G η)

/-! ### The closed torus -/

/-- The counit of the handle element is the value of the theory on the closed torus: the torus
with one boundary circle closed by the reversed disc, read as a linear map `k → k` and applied
to `1`. -/
theorem circleCounit_handleElement (Z : TQFT 1 (ModuleCat.{u} k)) :
    Z.circleCounit (handleElement Z) =
      (ε Z.toFunctor ≫ Z.map (handleBordism ≫ Hom.mk cap) ≫ η Z.toFunctor).hom 1 := by
  have h : ε Z.toFunctor ≫ Z.map (handleBordism ≫ Hom.mk cap) ≫ η Z.toFunctor =
      (ε Z.toFunctor ≫ Z.map handleBordism) ≫ (Z.map (Hom.mk cap) ≫ η Z.toFunctor) := by
    simp only [Functor.map_comp, Category.assoc]
  rw [h]
  rfl

/-- Over a field, the counit of the handle element, the value of the theory on the closed
torus, is the dimension of the value on the circle. -/
theorem circleCounit_handleElement_eq_finrank {K : Type u} [Field K]
    (Z : TQFT 1 (ModuleCat.{u} K)) :
    Z.circleCounit (handleElement Z) = (Module.finrank K (Z.obj circle) : K) := by
  have h1 := circleAlgebraEquiv_handleElement Z
  have h2 := FrobeniusAlgebra.counit_mul'_comul_one_eq_finrank (R := K) (A := circleAlgebra Z)
  have h3 : Z.circleCounit (handleElement Z) =
      (Coalgebra.counit (circleAlgebraEquiv Z (handleElement Z)) : K) := rfl
  rw [h3, h1, FrobeniusAlgebra.handleElement, h2, (circleAlgebraEquiv Z).finrank_eq]

/-! ### Examples -/

/-- Every commutative Frobenius algebra `A` is the value on the circle of a two-dimensional
theory whose handle element is the handle element of `A`. -/
theorem exists_tqft_handleElement (A : Type u) [CommRing A] [Algebra k A] [Coalgebra k A]
    [FrobeniusAlgebra k A] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (φ : Z.obj circle ≃ₗ[k] A),
      FrobeniusAlgebra.IsHom Z.circleMul Z.circleUnit Z.circleComul Z.circleCounit
        (LinearMap.mul' k A) (Algebra.linearMap k A) Coalgebra.comul Coalgebra.counit
        φ.toLinearMap ∧
      φ (handleElement Z) = FrobeniusAlgebra.handleElement k A := by
  obtain ⟨φ, hφ⟩ := exists_isHom_stateSumTQFT genusData k A
  exact ⟨stateSumTQFT genusData k A, φ, hφ, map_handleElement_of_isHom _ φ.toLinearMap hφ⟩

/-- The dual numbers over the complex numbers, with the coefficient of `ε` as counit, are the
value on the circle of a two-dimensional theory whose handle element is `2 ε`: it is not zero,
its square is zero, and it is not the unit. -/
theorem exists_tqft_dualNumber :
    ∃ (Z : TQFT 1 (ModuleCat.{0} ℂ)) (φ : Z.obj circle ≃ₗ[ℂ] DualNumber ℂ),
      (∀ a b, φ (Z.circleMul (a ⊗ₜ b)) = φ a * φ b) ∧ (∀ a, Z.circleCounit a = (φ a).snd) ∧
      φ (handleElement Z) = 2 • (DualNumber.eps : DualNumber ℂ) ∧ handleElement Z ≠ 0 ∧
      Z.circleMul (handleElement Z ⊗ₜ handleElement Z) = 0 ∧
      handleElement Z ≠ Z.circleUnit 1 := by
  let _ := Frobenius.dualNumberCoalgebra ℂ
  have : FrobeniusAlgebra ℂ (DualNumber ℂ) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  obtain ⟨Z, φ, hφ, h⟩ := exists_tqft_handleElement (k := ℂ) (DualNumber ℂ)
  have h' : φ (handleElement Z) = 2 • (DualNumber.eps : DualNumber ℂ) :=
    h.trans (Frobenius.mul'_comul_one_dualNumber ℂ)
  have hmul : ∀ a b, φ (Z.circleMul (a ⊗ₜ b)) = φ a * φ b := fun a b =>
    LinearMap.congr_fun hφ.map_mul (a ⊗ₜ b)
  refine ⟨Z, φ, hmul, fun a => (LinearMap.congr_fun hφ.map_counit a).symm, h', ?_, ?_, ?_⟩
  · intro h0
    rw [h0, map_zero] at h'
    have h1 := congrArg TrivSqZeroExt.snd h'
    rw [two_smul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_zero, DualNumber.snd_eps] at h1
    norm_num at h1
  · apply φ.injective
    rw [hmul, h', map_zero, smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]
  · intro h1
    have h2 : φ (Z.circleUnit 1) = 1 := by
      have h3 := LinearMap.congr_fun hφ.map_unit 1
      simpa using h3
    rw [h1, h2] at h'
    have h4 := congrArg TrivSqZeroExt.fst h'
    rw [two_smul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, DualNumber.fst_eps] at h4
    norm_num at h4

/-- The semisimple case over the complex numbers: the algebra of functions on a finite set, with
the counit `a ↦ ∑ θᵢ aᵢ` for invertible weights `θᵢ`, is the value on the circle of a
two-dimensional theory whose handle element is the function `i ↦ θᵢ⁻¹`. -/
theorem exists_tqft_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (θ : ι → ℂˣ) :
    ∃ (Z : TQFT 1 (ModuleCat.{0} ℂ)) (φ : Z.obj circle ≃ₗ[ℂ] (ι → ℂ)),
      (∀ a b, φ (Z.circleMul (a ⊗ₜ b)) = φ a * φ b) ∧
      (∀ a, Z.circleCounit a = ∑ i, (θ i : ℂ) * φ a i) ∧
      φ (Z.circleUnit 1) = 1 ∧
      φ (handleElement Z) = fun i => (((θ i)⁻¹ : ℂˣ) : ℂ) := by
  let _ := Frobenius.Diagonal.coalgebra θ
  have := Frobenius.Diagonal.frobeniusAlgebra θ
  obtain ⟨Z, φ, hφ, h⟩ := exists_tqft_handleElement (k := ℂ) (ι → ℂ)
  refine ⟨Z, φ, fun a b => LinearMap.congr_fun hφ.map_mul (a ⊗ₜ b), fun a => ?_, ?_,
    h.trans (Frobenius.Diagonal.mul'_comul_one θ)⟩
  · rw [← LinearMap.congr_fun hφ.map_counit a]
    exact Frobenius.Diagonal.counit_apply θ (φ a)
  · have h3 := LinearMap.congr_fun hφ.map_unit 1
    simpa using h3

/-- There is a two-dimensional theory over the complex numbers, with a two-dimensional value on
the circle, whose handle element is the unit of the algebra of the circle. -/
theorem exists_tqft_handleElement_eq_unit :
    ∃ Z : TQFT 1 (ModuleCat.{0} ℂ), Module.finrank ℂ (Z.obj circle) = 2 ∧
      handleElement Z = Z.circleUnit 1 := by
  obtain ⟨Z, φ, -, -, h1, h⟩ := exists_tqft_diagonal (ι := Fin 2) fun _ => 1
  refine ⟨Z, ?_, φ.injective ?_⟩
  · rw [φ.finrank_eq]
    simp
  · rw [h, h1]
    ext i
    simp

end BordismB.TQFT.HandleElementSanity
