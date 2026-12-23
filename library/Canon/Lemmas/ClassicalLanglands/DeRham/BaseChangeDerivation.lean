import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Mathlib.RingTheory.Kaehler.TensorProduct

/-!
# Coordinates and derivations under extension of the ground ring

Let `B = K ⊗_k A`. Coordinates of `A` over `k` are coordinates of `B` over `K`, and every
derivation of `A` over `k` extends in exactly one way to a derivation of `B` over `K`, the
coordinate derivations to the coordinate derivations.

## Main results

* `DerivedGeometry.CoordinateSystem.baseChange`: the coordinates of `B`.
* `DerivedGeometry.CoordinateSystem.extendDerivation`: the extension of derivations.
-/

noncomputable section

namespace DerivedGeometry.CoordinateSystem

open KaehlerDifferential TensorProduct

variable {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A] (c : CoordinateSystem k A ι)
  (K B : Type*) [CommRing K] [CommRing B] [Algebra k K] [Algebra K B] [Algebra k B] [Algebra A B]
  [IsScalarTower k K B] [IsScalarTower k A B] [Algebra.IsPushout k K A B]

/-- Coordinates of `A` over `k` are coordinates of `K ⊗_k A` over `K`. -/
def baseChange : CoordinateSystem K B ι where
  coord i := algebraMap A B (c.coord i)
  basis := (c.basis.baseChange B).map (tensorKaehlerEquiv k K A B)
  basis_apply i := by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, c.basis_apply,
      tensorKaehlerEquiv_tmul_D, one_smul]

@[simp]
theorem baseChange_coord (i : ι) : (c.baseChange K B).coord i = algebraMap A B (c.coord i) :=
  rfl

variable {K B}

include c in
/-- A derivation of `B` over `K` is determined by its restriction to `A`. -/
theorem eq_of_forall_algebraMap {D E : Derivation K B B}
    (h : ∀ a, D (algebraMap A B a) = E (algebraMap A B a)) : D = E :=
  (c.baseChange K B).derivation_ext fun i => h (c.coord i)

omit [Algebra.IsPushout k K A B] in
/-- A derivation of `B` over `K` restricted to `A`. -/
theorem algebraMap_eq_of_coord {D : Derivation K B B} {d : Derivation k A A}
    (h : ∀ i, D (algebraMap A B (c.coord i)) = algebraMap A B (d (c.coord i))) (a : A) :
    D (algebraMap A B a) = algebraMap A B (d a) :=
  Derivation.congr_fun
    (c.derivation_ext (M := B) (d := (D.restrictScalars k).compAlgebraMap A)
      (e := (Algebra.linearMap A B).compDer d) h) a

variable [Fintype ι] (K B)

/-- The extension of derivations of `A` over `k` to `K ⊗_k A` over `K`. -/
def extendDerivation : Derivation k A A →ₗ[A] Derivation K B B where
  toFun d := ∑ i, algebraMap A B (d (c.coord i)) • (c.baseChange K B).deriv i
  map_add' d e := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Derivation.add_apply, map_add, add_smul]
  map_smul' a d := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, mul_smul]
    exact algebraMap_smul B a _

variable {K B}

/-- The extension extends. -/
@[simp]
theorem extendDerivation_algebraMap (d : Derivation k A A) (a : A) :
    c.extendDerivation K B d (algebraMap A B a) = algebraMap A B (d a) := by
  classical
  refine c.algebraMap_eq_of_coord (fun j => ?_) a
  change Derivation.coeFnAddMonoidHom
    (∑ i, algebraMap A B (d (c.coord i)) • (c.baseChange K B).deriv i)
      ((c.baseChange K B).coord j) = _
  simp [Derivation.coeFnAddMonoidHom, -baseChange_coord, Algebra.smul_def]

/-- The coordinate derivations extend to the coordinate derivations. -/
@[simp]
theorem extendDerivation_deriv (i : ι) :
    c.extendDerivation K B (c.deriv i) = (c.baseChange K B).deriv i := by
  classical
  refine (c.baseChange K B).derivation_ext fun j => ?_
  rw [deriv_coord, baseChange_coord, extendDerivation_algebraMap, deriv_coord]
  simp [apply_ite (algebraMap A B)]

/-- The extension respects brackets. -/
theorem extendDerivation_lie (d e : Derivation k A A) :
    c.extendDerivation K B ⁅d, e⁆ = ⁅c.extendDerivation K B d, c.extendDerivation K B e⁆ :=
  c.eq_of_forall_algebraMap (K := K) fun a => by
    simp [Derivation.commutator_apply, map_sub]

end DerivedGeometry.CoordinateSystem

end
