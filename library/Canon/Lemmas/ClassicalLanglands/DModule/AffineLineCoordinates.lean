import Canon.Lemmas.ClassicalLanglands.DModule.FunctionsCyclic
import Canon.Lemmas.DerivedGeometry.AffineDerivationOperator
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# The coordinate of the affine line and cyclic presentations of functions

The affine line has its coordinate, and on a non-empty affine open with coordinates the functions
are neither the free module of rank one over the operators, if there is a coordinate, nor killed
by a coordinate, if the open is integral.

## Main results

* `ClassicalLanglands.affineLineCoordinate`
* `ClassicalLanglands.not_nonempty_operators_equiv_functions`
* `ClassicalLanglands.not_nonempty_quotient_coordinate_equiv_functions`
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry

attribute [local instance] sectionsAlgebra operatorsRing

/-- The affine line over `k`. -/
abbrev affineLineOver (k : Type u) [Field k] : Over (Spec (CommRingCat.of k)) :=
  DifferentialOperatorSheafTests.specOver k (MvPolynomial (Fin 1) k)

/-- The coordinate of the affine line. -/
def affineLineCoordinate (k : Type u) [Field k] :
    CoordinateSystem k Γ((affineLineOver k).left, ⊤) (Fin 1) :=
  let e : MvPolynomial (Fin 1) k ≃+* Γ((affineLineOver k).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) k))).symm.commRingCatIsoToRingEquiv
  letI : Algebra (MvPolynomial (Fin 1) k) Γ((affineLineOver k).left, ⊤) := e.toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin 1) k) Γ((affineLineOver k).left, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun c => DifferentialOperatorSheafTests.germ_injective
      fun x => DifferentialOperatorSheafTests.germ_algebraMap c x
  haveI : IsLocalization (⊥ : Submonoid (MvPolynomial (Fin 1) k))
      Γ((affineLineOver k).left, ⊤) :=
    haveI := IsLocalization.self (R := MvPolynomial (Fin 1) k) (M := ⊥) bot_le
    IsLocalization.isLocalization_of_algEquiv ⊥ (AlgEquiv.ofBijective
      (Algebra.ofId (MvPolynomial (Fin 1) k) Γ((affineLineOver k).left, ⊤)) e.bijective)
  CoordinateSystem.localization
    ⟨MvPolynomial.X, KaehlerDifferential.mvPolynomialBasis k (Fin 1), fun i => by simp⟩ ⊥ _

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {V : X.left.Opens}

/-- The functions of a frame act on functions by multiplication. -/
theorem evalOperators_differentialFrameOn_coeff (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (a b : Γ(X.left, V)) :
    (evalOperators X hV.isCompact ((differentialFrameOn X hV c).coeff a)).1 b = a * b := by
  have h : evalOperators X hV.isCompact ((differentialFrameOn X hV c).coeff a) =
      c.differentialFrame.coeff a :=
    (AlgEquiv.ofBijective _ (evalOperators_bijective X hV c)).apply_symm_apply _
  rw [h]
  rfl

/-- The value of a linear map on an operator is the operator applied to its value at `1`. -/
theorem apply_eq_evalOperators (hV : IsAffineOpen V)
    (f : differentialOperatorsOn X V →ₗ[differentialOperatorsOn X V]
      dSections (structureModule X) V) (P : differentialOperatorsOn X V) :
    (show Γ(X.left, V) from f P) =
      (evalOperators X hV.isCompact P).1 (show Γ(X.left, V) from f 1) :=
  (congrArg f (mul_one P)).symm.trans (f.map_smul P 1)

/-- The derivations of a frame act on functions as derivations. -/
theorem evalOperators_differentialFrameOn_op (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (i : Fin n) (b : Γ(X.left, V)) :
    (evalOperators X hV.isCompact ((differentialFrameOn X hV c).op i)).1 b = c.deriv i b := by
  have h : evalOperators X hV.isCompact ((differentialFrameOn X hV c).op i) = c.derivOperator i :=
    (AlgEquiv.ofBijective _ (evalOperators_bijective X hV c)).apply_symm_apply _
  rw [h]
  rfl

/-- With a coordinate, functions are not free of rank one over the operators. -/
theorem not_nonempty_operators_equiv_functions [Nontrivial Γ(X.left, V)] (hV : IsAffineOpen V)
    {n : ℕ} (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (i : Fin n) :
    ¬ Nonempty (differentialOperatorsOn X V ≃ₗ[differentialOperatorsOn X V]
      dSections (structureModule X) V) := by
  rintro ⟨e⟩
  let Φ := differentialFrameOn X hV c
  let g : Γ(X.left, V) := e 1
  let P := Φ.coeff g * Φ.op i - Φ.coeff (c.deriv i g)
  have hz : (evalOperators X hV.isCompact P).1 g = 0 := by
    rw [map_sub, map_mul, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, LinearMap.sub_apply,
      Module.End.mul_apply, evalOperators_differentialFrameOn_op,
      evalOperators_differentialFrameOn_coeff, evalOperators_differentialFrameOn_coeff]
    ring
  have hP : P = 0 := e.injective
    (((apply_eq_evalOperators hV e.toLinearMap P).trans hz).trans (map_zero e).symm)
  simp only [P] at hP
  rw [← Φ.nf_X, ← Φ.nf_C_mul, ← Φ.nf_C, ← map_sub, AddEquiv.map_eq_zero_iff] at hP
  have hg : g = 0 := by
    simpa [(Finsupp.single_ne_zero.2 one_ne_zero).symm] using
      congrArg (MvPolynomial.coeff (Finsupp.single i 1)) hP
  have h1 : (1 : differentialOperatorsOn X V) = 0 := e.map_eq_zero_iff.1 hg
  exact one_ne_zero (Φ.coeff_injective (show Φ.coeff 1 = Φ.coeff 0 by rw [map_one, map_zero, h1]))

/-- On an integral open functions are not killed by a coordinate. -/
theorem not_nonempty_quotient_coordinate_equiv_functions [IsDomain Γ(X.left, V)]
    (hV : IsAffineOpen V) {n : ℕ} (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (i : Fin n)
    (I : Submodule (differentialOperatorsOn X V) (differentialOperatorsOn X V))
    (hI : (differentialFrameOn X hV c).coeff (c.coord i) ∈ I) :
    ¬ Nonempty ((differentialOperatorsOn X V ⧸ I) ≃ₗ[differentialOperatorsOn X V]
      dSections (structureModule X) V) := by
  rintro ⟨e⟩
  let f : differentialOperatorsOn X V →ₗ[differentialOperatorsOn X V]
      dSections (structureModule X) V := e.toLinearMap.comp I.mkQ
  have hf : Function.Surjective f := e.surjective.comp I.mkQ_surjective
  let g : Γ(X.left, V) := f 1
  have h0 : c.coord i * g = 0 :=
    ((evalOperators_differentialFrameOn_coeff hV c _ g).symm.trans
      (apply_eq_evalOperators hV f _).symm).trans
      ((congrArg e ((Submodule.Quotient.mk_eq_zero I).2 hI)).trans (map_zero e))
  have hne : c.coord i ≠ 0 := fun h => c.basis.ne_zero i (by rw [c.basis_apply, h, map_zero])
  have hg : g = 0 := (mul_eq_zero.1 h0).resolve_left hne
  obtain ⟨P, hP⟩ := hf (show dSections (structureModule X) V from (1 : Γ(X.left, V)))
  have h1 : (1 : Γ(X.left, V)) = (evalOperators X hV.isCompact P).1 g :=
    hP.symm.trans (apply_eq_evalOperators hV f P)
  rw [hg, map_zero] at h1
  exact one_ne_zero h1

end ClassicalLanglands

end
