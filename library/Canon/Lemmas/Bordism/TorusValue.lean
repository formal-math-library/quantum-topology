/-
The value of a two-dimensional theory on the torus.
-/
import Canon.Lemmas.Bordism.CirclePairing
import Canon.Lemmas.Bordism.TorusSum

/-!
# The value of a two-dimensional theory on the torus

A two-dimensional theory with values in vector spaces takes the torus to the multiplication by
the dimension of its space of the circle: the torus is the disc, a handle and a disc, and the
trace `ε μ Δ η` of the pairing and the copairing is the dimension.

## Main results

* `BordismB.TQFT.circleCounit_circleMul_circleComul_circleUnit`: `ε μ Δ η = dim Z(S¹)`.
* `BordismB.TQFT.hom_map_mk_torusBordism`: the value on the torus.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe u

namespace BordismB.TQFT

open CircleWitness

variable {k : Type u} [Field k] (Z : TQFT 1 (ModuleCat.{u} k)) [Module.Finite k (Z.obj circle)]

/-- The trace of the pairing and the copairing of the circle is the dimension of its space. -/
theorem circleCounit_circleMul_circleComul_circleUnit :
    Z.circleCounit (Z.circleMul (Z.circleComul (Z.circleUnit 1))) =
      (Module.finrank k (Z.obj circle) : k) := by
  classical
  let φ := Module.finBasis k (Z.obj circle)
  have hc := (φ.tensorProduct φ).sum_repr (Z.circleComul (Z.circleUnit 1))
  rw [← hc, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [map_sum, map_smul, Module.Basis.tensorProduct_apply, smul_eq_mul]
  have h : ∀ j, ∑ l, (φ.tensorProduct φ).repr (Z.circleComul (Z.circleUnit 1)) (l, j) *
      Z.circleCounit (Z.circleMul (φ l ⊗ₜ φ j)) = 1 := by
    intro j
    have h1 := Z.sum_circleCounit_circleMul_mul_repr φ (φ j) j
    rw [Module.Basis.repr_self, Finsupp.single_eq_same] at h1
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h1
    rw [Z.circleCounit_circleMul_comm (φ l), mul_comm]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- A theory with values in vector spaces takes the torus to the multiplication by the dimension
of its space of the circle. -/
theorem hom_map_mk_torusBordism (v : Z.obj (ClosedOrientedManifold.empty 1)) :
    (Z.map (Hom.mk torusBordism :
      ClosedOrientedManifold.empty 1 ⟶ ClosedOrientedManifold.empty 1)).hom v =
      (Module.finrank k (Z.obj circle) : k) • v := by
  have e : ε Z.toFunctor ≫ Z.map (closedSurface 1) ≫ η Z.toFunctor =
      (ε Z.toFunctor ≫ Z.map (Hom.mk disc)) ≫
        (Z.map (Hom.mk copants) ≫ δ Z.toFunctor circle circle) ≫
          (μ Z.toFunctor circle circle ≫ Z.map (Hom.mk pants)) ≫
            (Z.map (Hom.mk cap) ≫ η Z.toFunctor) := by
    simp only [closedSurface, handlePow, handle, Category.id_comp, Functor.map_comp,
      Category.assoc, Functor.Monoidal.δ_μ_assoc]
  have h : (η Z.toFunctor).hom ((Z.map (closedSurface 1)).hom ((ε Z.toFunctor).hom (1 : k))) =
      (Module.finrank k (Z.obj circle) : k) :=
    (congrArg (fun f => f.hom (1 : k)) e).trans Z.circleCounit_circleMul_circleComul_circleUnit
  have := Z.isIso_ε
  obtain ⟨c, rfl⟩ := (asIso (ε Z.toFunctor)).toLinearEquiv.surjective v
  rw [show (Hom.mk torusBordism : ClosedOrientedManifold.empty 1 ⟶ ClosedOrientedManifold.empty 1)
    = closedSurface 1 from mk_torusBordism]
  have h2 : (ε Z.toFunctor).hom ((η Z.toFunctor).hom
      ((Z.map (closedSurface 1)).hom ((ε Z.toFunctor).hom (1 : k)))) =
      (Z.map (closedSurface 1)).hom ((ε Z.toFunctor).hom (1 : k)) :=
    congrArg (fun f => f.hom ((Z.map (closedSurface 1)).hom ((ε Z.toFunctor).hom (1 : k))))
      (Functor.Monoidal.η_ε Z.toFunctor)
  rw [h] at h2
  show (Z.map (closedSurface 1)).hom ((ε Z.toFunctor).hom c) = _ • (ε Z.toFunctor).hom c
  have hc : (c : k) = c • (1 : k) := (mul_one c).symm
  rw [hc, map_smul, map_smul, ← h2, smul_comm]
  congr 1
  refine Eq.trans ?_ (map_smul (ε Z.toFunctor).hom _ (1 : k))
  exact congrArg _ (mul_one _).symm

end BordismB.TQFT
