import Canon.DerivedGeometry.BarCosimplicialAlgebra
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Checks of the bar cosimplicial algebra

The algebra corepresents the nerve of the monoid of points: its points in degree `n` are tuples
of points, the outer faces drop an end point, the inner face is comultiplication, and the
degeneracy is the counit.  The order of multiplication is checked in a symmetric group, and the
multiplicative group gives a non-constant example.
-/

namespace DerivedGeometry.BarCosimplicialAlgebraSanity

universe u

open CategoryTheory Simplicial WithConv DerivedGeometry

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- The points of the term in degree `n` are the `n`-tuples of points of `H`. -/
theorem points_bijective (n : ℕ) (R : Type u) [CommRing R] [Algebra k R] :
    Function.Bijective fun (f : tensorPower k H n →ₐ[k] R) (i : Fin n) =>
      f.comp (tensorPowerPoint k H i).ofConv := by
  refine ⟨fun f g h => PiTensorProduct.algHom_ext fun i => congrFun h i, fun g => ?_⟩
  refine ⟨tensorPowerLift fun i => toConv (g i), funext fun i => ?_⟩
  exact tensorPowerLift_comp_single _ i

/-- On the points with values in an algebra the cosimplicial structure is the nerve. -/
theorem points_barMap {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) {R : Type u} [CommRing R]
    [Algebra k R] (g : Fin n → WithConv (H →ₐ[k] R)) :
    (tensorPowerLift g).comp (barMap k H φ) = tensorPowerLift (nervePullback φ g) := by
  refine PiTensorProduct.algHom_ext fun i => ?_
  rw [AlgHom.comp_assoc, barMap, tensorPowerLift_comp_single, tensorPowerLift_comp_single]
  have h : ∀ j, mapPoints (tensorPowerLift g) (tensorPowerPoint k H j) = g j := fun j => by
    apply WithConv.ext
    exact tensorPowerLift_comp_single _ j
  have h' := map_intervalProd (mapPoints (tensorPowerLift g)) (tensorPowerPoint k H)
    (φ i.castSucc) (φ i.succ)
  simp only [h] at h'
  exact congrArg ofConv h'

/-- The inner face from degree one to degree two is the product of the two points. -/
theorem innerFace :
    (barMap k H (SimplexCategory.δ (1 : Fin 3)).toOrderHom).comp
        (tensorPowerPoint k H (0 : Fin 1)).ofConv =
      (tensorPowerPoint k H (0 : Fin 2) * tensorPowerPoint k H 1).ofConv := by
  rw [barMap]
  refine (tensorPowerLift_comp_single _ (0 : Fin 1)).trans (congrArg ofConv ?_)
  change intervalProd (tensorPowerPoint k H) 0 2 = _
  rw [← intervalProd_mul (tensorPowerPoint k H) (b := 1) (by norm_num) (by norm_num)]
  exact congrArg₂ _ (intervalProd_succ_self _ (0 : Fin 2)) (intervalProd_succ_self _ (1 : Fin 2))

/-- The outer faces from degree one to degree two are the two tensor factors. -/
theorem outerFaces :
    (barMap k H (SimplexCategory.δ (0 : Fin 3)).toOrderHom).comp
        (tensorPowerPoint k H (0 : Fin 1)).ofConv = (tensorPowerPoint k H (1 : Fin 2)).ofConv ∧
      (barMap k H (SimplexCategory.δ (2 : Fin 3)).toOrderHom).comp
        (tensorPowerPoint k H (0 : Fin 1)).ofConv = (tensorPowerPoint k H (0 : Fin 2)).ofConv := by
  constructor <;>
    refine (tensorPowerLift_comp_single _ (0 : Fin 1)).trans (congrArg ofConv ?_)
  · exact intervalProd_succ_self (tensorPowerPoint k H) (1 : Fin 2)
  · exact intervalProd_succ_self (tensorPowerPoint k H) (0 : Fin 2)

/-- The degeneracy from degree one to degree zero is the counit followed by the structure map. -/
theorem degeneracy :
    (barMap k H (SimplexCategory.σ (0 : Fin 1)).toOrderHom).comp
        (tensorPowerPoint k H (0 : Fin 1)).ofConv =
      (Algebra.ofId k (tensorPower k H 0)).comp (Bialgebra.counitAlgHom k H) := by
  rw [barMap]
  refine (tensorPowerLift_comp_single _ (0 : Fin 1)).trans ?_
  change (intervalProd (tensorPowerPoint k H) 0 0).ofConv = _
  rw [intervalProd_self]
  rfl

/-- In the symmetric group on three letters the inner face multiplies in the order of the
tuple, and the reversed product is another permutation. -/
theorem inner_face_order :
    nervePullback (SimplexCategory.δ (1 : Fin 3)).toOrderHom
        ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2] 0 = Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      nervePullback (SimplexCategory.δ (1 : Fin 3)).toOrderHom
        ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2] 0 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
  decide

/-- The functor takes the tensor powers as its values and the nerve maps as its maps. -/
theorem functor_values {m n : SimplexCategory} (φ : m ⟶ n) (x : tensorPower k H m.len) :
    ((barCosimplicialAlgebra k H).map φ).hom x = barMap k H φ.toOrderHom x :=
  rfl

/-- A real example: for the multiplicative group over the rationals, the two outer faces out
of degree one differ, so the cosimplicial algebra is not constant. -/
theorem multiplicativeGroup_not_constant :
    barMap ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) (SimplexCategory.δ (0 : Fin 3)).toOrderHom ≠
      barMap ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) (SimplexCategory.δ (2 : Fin 3)).toOrderHom := by
  intro h
  let G := MonoidAlgebra ℚ (Multiplicative ℤ)
  let two : G →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ (Multiplicative ℤ)
    ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)))
  let one : G →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ (Multiplicative ℤ) 1
  have h' := congrArg
    (fun f => ((tensorPowerLift (k := ℚ) ![toConv two, toConv one]).comp f).comp
      (tensorPowerPoint ℚ G (0 : Fin 1)).ofConv
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1)) h
  rw [AlgHom.comp_assoc, AlgHom.comp_assoc, outerFaces.1, outerFaces.2] at h'
  change ((tensorPowerLift (k := ℚ) ![toConv two, toConv one]).comp
      (PiTensorProduct.singleAlgHom (1 : Fin 2))) _ =
    ((tensorPowerLift (k := ℚ) ![toConv two, toConv one]).comp
      (PiTensorProduct.singleAlgHom (0 : Fin 2))) _ at h'
  rw [tensorPowerLift_comp_single, tensorPowerLift_comp_single] at h'
  have h₂ : two (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1) = 2 :=
    (MonoidAlgebra.lift_single _ _ _).trans (by simp)
  have h₁ : one (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1) = 1 :=
    (MonoidAlgebra.lift_single _ _ _).trans (by simp)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, WithConv.ofConv_toConv] at h'
  exact absurd (h₁.symm.trans (h'.trans h₂)) (by norm_num)

/-- The map induced by a bialgebra map acts on each point by composition with it. -/
theorem map_on_points {H' : Type u} [CommRing H'] [Bialgebra k H'] (f : H →ₐc[k] H') (n : ℕ)
    (i : Fin n) :
    (tensorPowerMap f n).comp (tensorPowerPoint k H i).ofConv =
      (tensorPowerPoint k H' i).ofConv.comp (f : H →ₐ[k] H') :=
  tensorPowerLift_comp_single _ i

end DerivedGeometry.BarCosimplicialAlgebraSanity
