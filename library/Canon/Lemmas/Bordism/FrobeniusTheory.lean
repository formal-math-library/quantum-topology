/-
Two-dimensional theories with a prescribed commutative algebra and trace on the circle.
-/
import Canon.Lemmas.Bordism.CircleAlgebraIso
import Canon.Lemmas.Frobenius.OfTrace

/-!
# The two-dimensional theory of an algebra with a non-degenerate trace

Let `R` be a commutative ring and `A` a commutative `R`-algebra with a linear form `Tr`.  A
two-dimensional theory `Z` with values in `R`-modules *has the algebra `(A, Tr)` on the circle*
when there is a linear isomorphism `φ : Z(S¹) ≃ A` which carries the product of the pair of
pants to the multiplication of `A`, the vector of the disc to `1` and the form of the reversed
disc to `Tr`.

## Main results

* `BordismB.TQFT.exists_linearEquiv_of_bijective`: such a theory exists when `A` is finitely
  generated projective and `a ↦ Tr (a * ·)` is a bijection onto the dual: the state sum theory.
* `BordismB.TQFT.nonempty_iso_of_circle_linearEquiv`: over a commutative ring, two theories are
  isomorphic as soon as a linear isomorphism between their values on the circle preserves the
  unit, the product and the counit.
* `BordismB.TQFT.nonempty_iso_of_linearEquiv_algebra`: two theories with the algebra `(A, Tr)`
  on the circle are isomorphic.
* `BordismB.TQFT.exists_linearEquiv_algebra_of_iso`: a theory isomorphic to one with the algebra
  `(A, Tr)` on the circle has it too.
* `BordismB.TQFT.exists_algEquiv_of_iso`: if two isomorphic theories have the algebras
  `(A, Tr)` and `(A', Tr')` on the circle, an isomorphism of algebras `A ≃ A'` carries `Tr` to
  `Tr'`.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

namespace BordismB

namespace TQFT

variable {R : Type u} [CommRing R]

/-- Two theories with values in the modules over a commutative ring are isomorphic as soon as
there is a linear isomorphism between their values on the circle which preserves the unit, the
product and the counit. -/
theorem nonempty_iso_of_circle_linearEquiv {F G : TQFT 1 (ModuleCat.{u} R)}
    (ψ : F.obj circle ≃ₗ[R] G.obj circle) (hunit : ψ (F.circleUnit 1) = G.circleUnit 1)
    (hmul : ∀ x y, ψ (F.circleMul (x ⊗ₜ y)) = G.circleMul (ψ x ⊗ₜ ψ y))
    (hcounit : ∀ x, G.circleCounit (ψ x) = F.circleCounit x) : Nonempty (F ≅ G) := by
  have hh := isHom_of_linearEquiv ψ hunit hmul hcounit
  obtain ⟨η, -⟩ := exists_hom_of_compatible fun W => compatible_of_generated hh (generated W)
  have := IsGroupoid.all_isIso η
  exact ⟨asIso η⟩

variable {A : Type u} [CommRing A] [Algebra R A] {Tr : A →ₗ[R] R}

/-- A finitely generated projective commutative algebra `A` with a linear form `Tr` such that
`a ↦ Tr (a * ·)` is a bijection onto the dual is the value on the circle of a two-dimensional
theory: the product of the pair of pants is the multiplication of `A`, the vector of the disc
is `1` and the form of the reversed disc is `Tr`. -/
theorem exists_linearEquiv_of_bijective [Module.Finite R A] [Module.Projective R A]
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) :
    ∃ (Z : TQFT 1 (ModuleCat.{u} R)) (φ : Z.obj circle ≃ₗ[R] A),
      (∀ x y, φ (Z.circleMul (x ⊗ₜ y)) = φ x * φ y) ∧ φ (Z.circleUnit 1) = 1 ∧
        ∀ x, Z.circleCounit x = Tr (φ x) := by
  obtain ⟨c, hc, hF⟩ := FrobeniusAlgebra.exists_coalgebra_of_bijective Tr hTr
  let _ := c
  have _ := hF
  obtain ⟨φ, hφ⟩ := exists_isHom_stateSumTQFT genusData R A
  refine ⟨stateSumTQFT genusData R A, φ, fun x y => ?_, ?_, fun x => ?_⟩
  · exact LinearMap.congr_fun hφ.map_mul (x ⊗ₜ y)
  · exact (LinearMap.congr_fun hφ.map_unit 1).trans (map_one (algebraMap R A))
  · rw [← hc]
    exact (LinearMap.congr_fun hφ.map_counit x).symm

/-- Two theories whose values on the circle are identified with the same algebra `A`, so that
the products become the multiplication of `A`, the vectors of the disc become `1` and the forms
of the reversed disc become the same form `Tr`, are isomorphic. -/
theorem nonempty_iso_of_linearEquiv_algebra {Z Z' : TQFT 1 (ModuleCat.{u} R)}
    (φ : Z.obj circle ≃ₗ[R] A) (hmul : ∀ x y, φ (Z.circleMul (x ⊗ₜ y)) = φ x * φ y)
    (hunit : φ (Z.circleUnit 1) = 1) (hcounit : ∀ x, Z.circleCounit x = Tr (φ x))
    (φ' : Z'.obj circle ≃ₗ[R] A) (hmul' : ∀ x y, φ' (Z'.circleMul (x ⊗ₜ y)) = φ' x * φ' y)
    (hunit' : φ' (Z'.circleUnit 1) = 1) (hcounit' : ∀ x, Z'.circleCounit x = Tr (φ' x)) :
    Nonempty (Z ≅ Z') := by
  refine nonempty_iso_of_circle_linearEquiv (φ.trans φ'.symm) ?_ (fun x y => ?_) (fun x => ?_)
  · rw [LinearEquiv.trans_apply, hunit, LinearEquiv.symm_apply_eq, hunit']
  · rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, hmul, hmul']
    simp
  · rw [hcounit', hcounit]
    simp

/-- A theory isomorphic to one whose value on the circle is identified with the algebra `A` and
the form `Tr` has its value on the circle identified with them too. -/
theorem exists_linearEquiv_algebra_of_iso {Z Z' : TQFT 1 (ModuleCat.{u} R)} (i : Z ≅ Z')
    (φ' : Z'.obj circle ≃ₗ[R] A) (hmul' : ∀ x y, φ' (Z'.circleMul (x ⊗ₜ y)) = φ' x * φ' y)
    (hunit' : φ' (Z'.circleUnit 1) = 1) (hcounit' : ∀ x, Z'.circleCounit x = Tr (φ' x)) :
    ∃ φ : Z.obj circle ≃ₗ[R] A, (∀ x y, φ (Z.circleMul (x ⊗ₜ y)) = φ x * φ y) ∧
      φ (Z.circleUnit 1) = 1 ∧ ∀ x, Z.circleCounit x = Tr (φ x) := by
  obtain ⟨ψ, hu, hm, hc⟩ := exists_linearEquiv_of_iso i
  refine ⟨ψ.trans φ', fun x y => ?_, ?_, fun x => ?_⟩
  · rw [LinearEquiv.trans_apply, hm, hmul']
    rfl
  · rw [LinearEquiv.trans_apply, hu, hunit']
  · rw [← hc, hcounit']
    rfl

/-- If two isomorphic theories have their values on the circle identified with the algebras
`A` and `A'` and the forms `Tr` and `Tr'`, then an isomorphism of algebras `A ≃ A'` carries
`Tr` to `Tr'`. -/
theorem exists_algEquiv_of_iso {A' : Type u} [CommRing A'] [Algebra R A'] {Tr' : A' →ₗ[R] R}
    {Z Z' : TQFT 1 (ModuleCat.{u} R)} (i : Z ≅ Z')
    (φ : Z.obj circle ≃ₗ[R] A) (hmul : ∀ x y, φ (Z.circleMul (x ⊗ₜ y)) = φ x * φ y)
    (hunit : φ (Z.circleUnit 1) = 1) (hcounit : ∀ x, Z.circleCounit x = Tr (φ x))
    (φ' : Z'.obj circle ≃ₗ[R] A') (hmul' : ∀ x y, φ' (Z'.circleMul (x ⊗ₜ y)) = φ' x * φ' y)
    (hunit' : φ' (Z'.circleUnit 1) = 1) (hcounit' : ∀ x, Z'.circleCounit x = Tr' (φ' x)) :
    ∃ e : A ≃ₐ[R] A', ∀ a, Tr' (e a) = Tr a := by
  obtain ⟨ψ, hu, hm, hc⟩ := exists_linearEquiv_of_iso i
  let l : A ≃ₗ[R] A' := (φ.symm.trans ψ).trans φ'
  have hl : ∀ a, l a = φ' (ψ (φ.symm a)) := fun a => rfl
  have h1 : l 1 = 1 := by
    rw [hl, ← hunit, φ.symm_apply_apply, hu, hunit']
  have h2 : ∀ a b, l (a * b) = l a * l b := fun a b => by
    have h := hmul (φ.symm a) (φ.symm b)
    rw [φ.apply_symm_apply, φ.apply_symm_apply] at h
    rw [hl, hl, hl, ← h, φ.symm_apply_apply, hm, hmul']
  refine ⟨AlgEquiv.ofLinearEquiv l h1 h2, fun a => ?_⟩
  change Tr' (l a) = Tr a
  rw [hl, ← hcounit', hc, hcounit, φ.apply_symm_apply]

end TQFT

end BordismB
