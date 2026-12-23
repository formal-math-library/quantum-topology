import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.BoxExtend
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Bundle

/-!
# Coordinates on products of affine opens

A function `t` on an affine open `U` of `X` makes the functions and the sections on `U × V` modules
over the polynomials with coefficients the functions on `V`. If `Γ(X, U)` is a domain finite over
`k[t]`, `t` transcendental, those functions are finite free, and so are sections of bundles finite
projective.

## Main statements

* `AlgebraicGeometry.DetCohomology.free_box`: functions on `U × V` are free over those on `V`.
* `AlgebraicGeometry.DetCohomology.exists_basis_box`.
* `AlgebraicGeometry.DetCohomology.finite_projective_polyModule`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands.CurveBridge Polynomial
open scoped TensorProduct

namespace AlgebraicGeometry.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {E : (Total f S).Modules} {U : X.Opens}

/-- A function on `U` as a function on `U × V`. -/
def coordFun (t : Γ(X, U)) (V : S.left.Opens) : Γ(Total f S, box f S U V) :=
  (pullback.fst f S.hom).appLE U (box f S U V) (box_le_preimage_fst U V) t

/-- The functions on `U × V` as an algebra over those on `V`. -/
@[reducible]
def boxAlgebra (U : X.Opens) (V : S.left.Opens) :
    Algebra Γ(S.left, V) Γ(Total f S, box f S U V) :=
  ((pullback.snd f S.hom).appLE V (box f S U V) (box_le_preimage U V)).hom.toAlgebra

/-- Polynomials over the functions on `V` as functions on `U × V`, `X` going to `t`. -/
def chartHom (t : Γ(X, U)) (V : S.left.Opens) :
    Polynomial Γ(S.left, V) →+* Γ(Total f S, box f S U V) :=
  eval₂RingHom ((pullback.snd f S.hom).appLE V (box f S U V) (box_le_preimage U V)).hom
    (coordFun t V)

theorem chartHom_C (t : Γ(X, U)) (V : S.left.Opens) (r : Γ(S.left, V)) :
    chartHom (f := f) t V (C r) =
      (pullback.snd f S.hom).appLE V (box f S U V) (box_le_preimage U V) r :=
  eval₂_C _ _

theorem chartHom_X (t : Γ(X, U)) (V : S.left.Opens) :
    chartHom (f := f) (S := S) t V Polynomial.X = coordFun t V :=
  eval₂_X _ _

/-- Sections over `U × V` as a module over polynomials, `X` acting as `t`. -/
@[reducible]
def polyModule (t : Γ(X, U)) (V : S.left.Opens) :
    Module (Polynomial Γ(S.left, V)) Γ(E, box f S U V) :=
  Module.compHom _ (chartHom (f := f) t V)

theorem polyModule_isScalarTower (t : Γ(X, U)) (V : S.left.Opens) :
    letI := polyModule (E := E) t V
    IsScalarTower Γ(S.left, V) (Polynomial Γ(S.left, V)) Γ(E, box f S U V) := by
  let := polyModule (E := E) t V
  refine .of_algebraMap_smul fun r m => ?_
  change chartHom (f := f) t V (C r) • m = _
  rw [chartHom_C]
  rfl

variable {V : S.left.Opens}

/-- The functions on the product of two affine opens are free over those on the second. -/
theorem free_box (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    letI := boxAlgebra (f := f) U V
    Module.Free Γ(S.left, V) Γ(Total f S, box f S U V) := by
  let := boxAlgebra (f := f) U V
  let := (constants f U).toAlgebra
  let := (constants S.hom V).toAlgebra
  let : Algebra Γ(X, U) Γ(Total f S, box f S U V) :=
    ((pullback.fst f S.hom).appLE U (box f S U V) (box_le_preimage_fst U V)).hom.toAlgebra
  let : Algebra k Γ(Total f S, box f S U V) :=
    ((algebraMap Γ(S.left, V) Γ(Total f S, box f S U V)).comp (constants S.hom V)).toAlgebra
  have hp := isPushout_box_constants (f := f) hU hV
  have : IsScalarTower k Γ(S.left, V) Γ(Total f S, box f S U V) := .of_algebraMap_eq' rfl
  have : IsScalarTower k Γ(X, U) Γ(Total f S, box f S U V) :=
    .of_algebraMap_eq fun c => (ConcreteCategory.congr_hom hp.w c).symm
  have : Algebra.IsPushout k Γ(S.left, V) Γ(X, U) Γ(Total f S, box f S U V) :=
    CommRingCat.isPushout_iff_isPushout.1 hp.flip
  exact Module.Free.of_equiv (Algebra.IsPushout.equiv k Γ(S.left, V) Γ(X, U)
    Γ(Total f S, box f S U V)).toLinearEquiv

/-- The functions on `U × V` are finite free over the polynomials in the coordinate. -/
theorem exists_basis_box [IsIntegral X] [Nonempty U] (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    {t : Γ(X, U)}
    (hfin : letI := (constants f U).toAlgebra
      (aeval t : k[X] →ₐ[k] Γ(X, U)).toRingHom.Finite)
    (ht : letI := (constants f U).toAlgebra
      Transcendental k t) :
    letI := (chartHom (f := f) t V).toAlgebra
    ∃ n, Nonempty (Module.Basis (Fin n) (Polynomial Γ(S.left, V))
      Γ(Total f S, box f S U V)) := by
  let alg := (chartHom (f := f) t V).toAlgebra
  let := boxAlgebra (f := f) U V
  let := (constants f U).toAlgebra
  let := (constants S.hom V).toAlgebra
  let : Algebra Γ(X, U) Γ(Total f S, box f S U V) :=
    ((pullback.fst f S.hom).appLE U (box f S U V) (box_le_preimage_fst U V)).hom.toAlgebra
  let : Algebra k Γ(Total f S, box f S U V) :=
    ((algebraMap Γ(S.left, V) Γ(Total f S, box f S U V)).comp (constants S.hom V)).toAlgebra
  have hp := isPushout_box_constants (f := f) hU hV
  have : IsScalarTower k Γ(S.left, V) Γ(Total f S, box f S U V) := .of_algebraMap_eq' rfl
  have : IsScalarTower k Γ(X, U) Γ(Total f S, box f S U V) :=
    .of_algebraMap_eq fun c => (ConcreteCategory.congr_hom hp.w c).symm
  have : Algebra.IsPushout k Γ(S.left, V) Γ(X, U) Γ(Total f S, box f S U V) :=
    CommRingCat.isPushout_iff_isPushout.1 hp.flip
  let e := Algebra.IsPushout.equiv k Γ(S.left, V) Γ(X, U) Γ(Total f S, box f S U V)
  obtain ⟨n, ⟨b⟩⟩ :=
    ClassicalLanglands.Picard.exists_basis_aeval_tensor hfin ht Γ(S.left, V)
  let := (aeval (R := Γ(S.left, V)) ((1 : Γ(S.left, V)) ⊗ₜ[k] t)).toRingHom.toAlgebra
  have het : e (1 ⊗ₜ t) = coordFun t V := by
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
    rfl
  let el : Γ(S.left, V) ⊗[k] Γ(X, U) ≃ₗ[Polynomial Γ(S.left, V)]
      Γ(Total f S, box f S U V) :=
    { e.toAddEquiv with
      map_smul' := fun p x => by
        change e (aeval ((1 : Γ(S.left, V)) ⊗ₜ[k] t) p * x) = chartHom t V p * e x
        rw [map_mul, ← aeval_algHom_apply, het]
        rfl }
  exact ⟨n, ⟨b.map el⟩⟩

/-- Sections over `U × V` that are finite projective over the functions are finite projective
over the polynomials in the coordinate. -/
theorem finite_projective_polyModule [IsIntegral X] [Nonempty U] (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) {t : Γ(X, U)}
    (hfin : letI := (constants f U).toAlgebra
      (aeval t : k[X] →ₐ[k] Γ(X, U)).toRingHom.Finite)
    (ht : letI := (constants f U).toAlgebra
      Transcendental k t)
    [Module.Finite Γ(Total f S, box f S U V) Γ(E, box f S U V)]
    [Module.Projective Γ(Total f S, box f S U V) Γ(E, box f S U V)] :
    letI := polyModule (E := E) t V
    Module.Finite (Polynomial Γ(S.left, V)) Γ(E, box f S U V) ∧
      Module.Projective (Polynomial Γ(S.left, V)) Γ(E, box f S U V) := by
  let := polyModule (E := E) t V
  let alg := (chartHom (f := f) t V).toAlgebra
  obtain ⟨n, ⟨b⟩⟩ := exists_basis_box (f := f) hU hV hfin ht
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have : IsScalarTower (Polynomial Γ(S.left, V)) Γ(Total f S, box f S U V)
      Γ(E, box f S U V) := by
    refine .of_algebraMap_smul fun x m => ?_
    change chartHom (f := f) t V x • m = _
    rfl
  exact ⟨Module.Finite.trans Γ(Total f S, box f S U V) _,
    ClassicalLanglands.Picard.projective_trans (B := Γ(Total f S, box f S U V))⟩

end AlgebraicGeometry.DetCohomology
