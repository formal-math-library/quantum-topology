import Canon.Lemmas.ClassicalLanglands.DeRhamCohomology.AffineCurve
import Canon.Lemmas.LanglandsStatement.RankOne.GmCoordinates
import Canon.Lemmas.LanglandsStatement.Semipurity.AutomorphismTransport
import Canon.Lemmas.SatakeTheory.DModuleFoundations.OperatorSheaf

/-!
# Extensions of the functions on the line and on the punctured line

Over a field of characteristic zero every polynomial is a derivative, so on the affine line the
functions have no higher extensions by themselves as D-modules. A Laurent polynomial is a derivative
exactly when its residue is zero, so on the punctured line the extensions of degree one have
dimension one. In both cases only the constants are horizontal.

## Main results

* `ClassicalLanglands.finrank_ext_zero_line`, `ClassicalLanglands.subsingleton_ext_line`: the affine
  line.
* `ClassicalLanglands.finrank_ext_zero_puncturedLine`,
  `ClassicalLanglands.finrank_ext_one_puncturedLine`,
  `ClassicalLanglands.subsingleton_ext_puncturedLine`: the punctured line.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian DerivedGeometry Polynomial
  LaurentPolynomial
open DifferentialOperatorSheafTests (specOver)

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable (k : Type u) [Field k]

/-- The spectrum of a smooth algebra is smooth. -/
theorem smooth_specOver (A : Type u) [CommRing A] [Algebra k A] [Algebra.Smooth k A] :
    Smooth (specOver k A).hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k A)))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom, RingHom.smooth_algebraMap]
  infer_instance

/-- The affine line is smooth. -/
instance smooth_line : Smooth (specOver k k[X]).hom :=
  have : Algebra.Smooth k k[X] := {}
  smooth_specOver k k[X]

/-- The punctured line is smooth. -/
instance smooth_puncturedLine : Smooth (specOver k k[T;T⁻¹]).hom :=
  have := CoordinateSystem.smooth_laurent k
  smooth_specOver k k[T;T⁻¹]

variable {k}

/-- The derivation of a transported coordinate is the transported derivation. -/
theorem transportCoordinates_deriv {A B ι : Type*} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] (c : CoordinateSystem k A ι) (σ : A ≃ₐ[k] B) (i : ι) (a : A) :
    (Semipurity.transportCoordinates c σ).deriv i (σ a) = σ (c.deriv i a) := by
  let : Algebra A B := σ.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun r => (σ.commutes r).symm
  have : IsLocalization (⊥ : Submonoid A) A := IsLocalization.self bot_le
  have : IsLocalization (⊥ : Submonoid A) B := IsLocalization.isLocalization_of_algEquiv _
    (AlgEquiv.ofBijective (Algebra.ofId A B) σ.bijective)
  exact c.deriv_localization ⊥ B i a

/-- The derivation of the coordinate of the line is the derivative. -/
theorem polynomialLine_deriv (f : k[X]) :
    (CoordinateSystem.polynomialLine k).deriv 0 f = Polynomial.derivative f := by
  have h : (CoordinateSystem.polynomialLine k).deriv 0 = derivative' :=
    (CoordinateSystem.polynomialLine k).derivation_ext fun j => by
      rw [CoordinateSystem.deriv_coord, if_pos (Subsingleton.elim 0 j)]
      exact derivative_X.symm
  exact Derivation.congr_fun h f

section Spectrum

variable [CharZero k] {A : Type u} [CommRing A] [Algebra k A] (c : CoordinateSystem k A (Fin 1))
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf (specOver k A)))]

include c

/-- If only the constants are horizontal, the extensions of degree zero have dimension one. -/
theorem finrank_ext_zero_of_coordinate [Nontrivial A]
    (hc : ∀ f, c.deriv 0 f = 0 → ∃ r, algebraMap k A r = f) :
    Module.finrank k (Ext.{w} (structureModule (specOver k A)) (structureModule (specOver k A)) 0) =
      1 := by
  let σ := functionsOnSpec k A
  obtain ⟨ε, hε, h⟩ := exists_ext_zero_to_functions.{w}
    (isAffineOpen_top (Spec (CommRingCat.of A))) (Semipurity.transportCoordinates c σ)
  obtain ⟨x, hx⟩ := (h 1).2 (Derivation.map_one_eq_zero _)
  refine finrank_eq_one x (fun h0 => ?_) fun y => ?_
  · rw [h0, map_zero, ← map_one σ, ← map_zero σ] at hx
    exact zero_ne_one (σ.injective hx)
  · obtain ⟨a, ha⟩ := σ.surjective (ε y)
    have hy := (h (ε y)).1 ⟨y, rfl⟩
    rw [← ha, transportCoordinates_deriv, ← map_zero σ] at hy
    obtain ⟨r, rfl⟩ := hc a (σ.injective hy)
    exact ⟨r, hε (by rw [map_smul, hx, ← ha, σ.commutes, Algebra.algebraMap_eq_smul_one])⟩

/-- **Extensions of degree one over a spectrum with a coordinate** are the algebra modulo the
derivatives. -/
theorem exists_algebra_to_ext_one :
    ∃ δ : A →ₗ[k] Ext.{w} (structureModule (specOver k A)) (structureModule (specOver k A)) 1,
      Function.Surjective δ ∧ ∀ f, δ f = 0 ↔ ∃ g, c.deriv 0 g = f := by
  let σ := functionsOnSpec k A
  obtain ⟨δ, hδ, h⟩ := exists_functions_to_ext_one.{w}
    (isAffineOpen_top (Spec (CommRingCat.of A))) (Semipurity.transportCoordinates c σ)
  refine ⟨δ ∘ₗ σ.toLinearMap, hδ.comp σ.surjective, fun f => (h _).trans
    (σ.surjective.exists.trans (exists_congr fun g => ?_))⟩
  rw [transportCoordinates_deriv]
  exact σ.injective.eq_iff

/-- There are none above degree one. -/
theorem subsingleton_ext_specOver (m : ℕ) : Subsingleton
    (Ext.{w} (structureModule (specOver k A)) (structureModule (specOver k A)) (m + 2)) :=
  subsingleton_ext_of_coordinate (isAffineOpen_top (Spec (CommRingCat.of A)))
    (Semipurity.transportCoordinates c (functionsOnSpec k A)) m

end Spectrum

variable [CharZero k]

/-- Every polynomial is a derivative. -/
theorem surjective_derivative : Function.Surjective (Polynomial.derivative (R := k)) := fun f => by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨⟨p', rfl⟩, ⟨q', rfl⟩⟩ := And.intro hp hq
    exact ⟨p' + q', map_add _ _ _⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [derivative_monomial, Nat.add_sub_cancel, Nat.cast_succ,
      div_mul_cancel₀ a (Nat.cast_add_one_ne_zero n)]

section Line

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf (specOver k k[X])))]

/-- On the affine line only the constants are horizontal. -/
theorem finrank_ext_zero_line :
    Module.finrank k (Ext.{w} (structureModule (specOver k k[X]))
      (structureModule (specOver k k[X])) 0) = 1 :=
  finrank_ext_zero_of_coordinate (CoordinateSystem.polynomialLine k) fun f hf =>
    ⟨f.coeff 0, (eq_C_of_derivative_eq_zero ((polynomialLine_deriv f).symm.trans hf)).symm⟩

/-- **On the affine line the functions have no higher extensions by themselves.** -/
theorem subsingleton_ext_line : ∀ m : ℕ, Subsingleton (Ext.{w} (structureModule (specOver k k[X]))
    (structureModule (specOver k k[X])) (m + 1))
  | 0 => by
    obtain ⟨δ, hδ, h⟩ := exists_algebra_to_ext_one.{w} (CoordinateSystem.polynomialLine k)
    refine subsingleton_of_forall_eq 0 (hδ.forall.2 fun f => (h f).2 ?_)
    simpa only [polynomialLine_deriv] using surjective_derivative f
  | m + 1 => subsingleton_ext_specOver (CoordinateSystem.polynomialLine k) m

end Line

section PuncturedLine

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf (specOver k k[T;T⁻¹])))]

/-- On the punctured line only the constants are horizontal. -/
theorem finrank_ext_zero_puncturedLine :
    Module.finrank k (Ext.{w} (structureModule (specOver k k[T;T⁻¹]))
      (structureModule (specOver k k[T;T⁻¹])) 0) = 1 := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  refine finrank_ext_zero_of_coordinate (CoordinateSystem.laurent k) fun f hf =>
    ⟨constantCoeff k f, ?_⟩
  rw [CoordinateSystem.laurent_deriv] at hf
  have h := LinearMap.congr_fun (logDerivInv_comp k) f
  have h0 : logDeriv k f = 0 := by
    rw [logDeriv, LinearMap.comp_apply, hf, map_zero]
  rw [LinearMap.add_apply, LinearMap.comp_apply, h0, map_zero, zero_add] at h
  exact h

/-- **On the punctured line the extensions of degree one have dimension one**, by the residue. -/
theorem finrank_ext_one_puncturedLine :
    Module.finrank k (Ext.{w} (structureModule (specOver k k[T;T⁻¹]))
      (structureModule (specOver k k[T;T⁻¹])) 1) = 1 := by
  obtain ⟨δ, hδ, h⟩ := exists_algebra_to_ext_one.{w} (CoordinateSystem.laurent k)
  obtain ⟨b, hb, hker⟩ := LaurentPolynomial.exists_residue (k := k)
  have hδb : LinearMap.ker δ = LinearMap.ker b := by
    rw [hker]
    ext f
    simp only [LinearMap.mem_ker, LinearMap.mem_range, h, CoordinateSystem.laurent_deriv]
  exact (((δ.quotKerEquivOfSurjective hδ).symm.trans (Submodule.quotEquivOfEq _ _ hδb)).trans
    (b.quotKerEquivOfSurjective hb)).finrank_eq.trans (Module.finrank_self k)

/-- **On the punctured line there are no extensions above degree one.** -/
theorem subsingleton_ext_puncturedLine (m : ℕ) :
    Subsingleton (Ext.{w} (structureModule (specOver k k[T;T⁻¹]))
      (structureModule (specOver k k[T;T⁻¹])) (m + 2)) :=
  subsingleton_ext_specOver (CoordinateSystem.laurent k) m

end PuncturedLine

end ClassicalLanglands

end
