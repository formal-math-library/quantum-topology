/-
Composition and products of affine Hamiltonian schemes.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Composition
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Transport
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.ReductiveProduct

/-!
# The interchange law for affine Hamiltonian schemes

## Main results

* `HamiltonianAlgebra.IsCompositeThrough.external`: a product of composites is a composite of the
  products.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv FurtherTheorems.MooreTachikawa

namespace HamiltonianAlgebra

open FurtherTheorems.MooreTachikawa.Correspondence (prodPoints prodLie middlePoints middleLie
  surjective_points surjective_lie)

variable {G H K G' H' K' : ComplexAlgebraicGroup} {reduced : Prop}

/-- A product of composites is a composite of the products. -/
theorem IsCompositeThrough.external {X : Between G H} {Y : Between H K} {Z : Between G K}
    {X' : Between G' H'} {Y' : Between H' K'} {Z' : Between G' K'}
    (h : IsCompositeThrough reduced X Y Z) (h' : IsCompositeThrough reduced X' Y' Z')
    (hH : IsReductive ℂ H.functions) (hH' : IsReductive ℂ H'.functions)
    (hX' : X'.IsMorphism reduced) (hY' : Y'.IsMorphism reduced) :
    IsCompositeThrough reduced (X.external X') (Y.external Y') (Z.external Z') := by
  have := hX'.finiteType
  have := hY'.finiteType
  have : Algebra.FiniteType ℂ (X'.carrier ⊗[ℂ] Y'.carrier) :=
    .trans (S := X'.carrier) inferInstance inferInstance
  rw [isCompositeThrough_iff hH] at h
  rw [isCompositeThrough_iff hH'] at h'
  rw [isCompositeThrough_iff (isReductive_tensorProduct hH hH')]
  have h₁ := (h.prod h' ⟨1, rfl⟩ ⟨1, rfl⟩).relabel (external_toMoment Z Z')
  rw [← MomentAlgebra.fibreIdeal_momentIdeal_tensor (n := middleLie G H K)
    (n' := middleLie G' H' K') (fun _ ↦ this) ⟨0, rfl⟩ ⟨0, rfl⟩] at h₁
  refine (((MomentAlgebra.tensor_tensor_comm X.toMoment Y.toMoment X'.toMoment
    Y'.toMoment).trans ((external_toMoment X X').tensor (external_toMoment Y Y'))).isQuotient_iff
      reduced).1 ?_
  convert h₁ using 1
  · rw [middlePoints, middlePoints, middlePoints, ← Set.range_prodMap,
      ← surjective_points.range_comp, ← Set.range_comp]
    refine congrArg Set.range (funext fun h ↦ ?_)
    simp [prodPoints]
  · rw [middleLie, middleLie, middleLie, ← Set.range_prodMap,
      ← surjective_lie.range_comp, ← Set.range_comp]
    refine congrArg _ (congrArg _ (congrArg Set.range (funext fun h ↦ ?_)))
    simp [prodLie]
  · funext s
    simp [prodPoints]
  · funext s
    simp [prodLie]

end HamiltonianAlgebra
