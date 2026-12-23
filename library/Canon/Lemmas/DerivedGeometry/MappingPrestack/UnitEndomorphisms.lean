import Canon.DerivedGeometry.DG.Comparison
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnitMaps

/-!
# The endomorphisms of the unit are the points of the affine line

For a semifree algebra `R`, the maps from the unit to itself over the identity of `R` are the
maps from `k[x]` to `R`: both are the degree-zero cycles of `R ⊗ Ω(Δ^•)`.  Hence a point of the
affine line over `Spec R` is a map from the unit of the modules over `R` to itself.

## Main definitions

* `DerivedGeometry.pointsLineIsoUnitMaps R`: the isomorphism.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- A map from `k[x]` to the cycles of `R ⊗ Ω(Δ^•)` gives the cycle of the unit that is the image of
`x`. -/
def pointsLineToCycles :
    pointsSpace R.1 ⟨1⟩ ⟶ moduleCycles (SemifreeModule.unit R.1.obj) where
  app n := ↾fun (g : MvPolynomial (Fin 1) k →ₐ[k] (cycleAlgebra R.1).obj n) =>
    (⟨Finsupp.single PUnit.unit (g (MvPolynomial.X 0)).1,
      fun i => by
        cases i
        have h : (g (MvPolynomial.X 0)).1 ∈ ((tensorForms R.1).obj n).obj.deg ((0 : ℤ) - 0) := by
          rw [sub_zero]
          exact (g (MvPolynomial.X 0)).2.1
        exact (congrArg (· ∈ ((tensorForms R.1).obj n).obj.deg ((0 : ℤ) - 0))
          Finsupp.single_eq_same).mpr h,
      Finsupp.ext fun i => by
        cases i
        refine (UnitMaps.extendD_apply_of_eq_zero
          (fun _ => Finsupp.mapRange_zero (hf := map_zero _)) _ _).trans ?_
        exact (congrArg _ Finsupp.single_eq_same).trans (g (MvPolynomial.X 0)).2.2⟩ :
      (moduleCycles (SemifreeModule.unit R.1.obj)).obj n)
  naturality n n' f := by
    refine ConcreteCategory.hom_ext _ _ fun g => Subtype.ext ?_
    exact (Finsupp.mapRange_single (hf := map_zero ((tensorForms R.1).map f).hom.toAlgHom)).symm

/-- The two spaces agree in each degree. -/
theorem bijective_pointsLineToCycles (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((pointsLineToCycles R).app n) := by
  refine ⟨fun g g' h => MvPolynomial.algHom_ext fun i => Subtype.ext ?_, fun c => ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Finsupp.single_injective PUnit.unit (congrArg Subtype.val h)
  · let z : (cycleAlgebra R.1).obj n := (⟨UnitMaps.coeff c.1,
      UnitMaps.coeff_mem c.2.1, (UnitMaps.coeff_d c.1).symm.trans
        ((congrArg UnitMaps.coeff c.2.2).trans (map_zero _))⟩ :
          CommDGAlgCat.zeroCycles ((tensorForms R.1).obj n))
    refine ⟨MvPolynomial.aeval (R := k) (S₁ := (cycleAlgebra R.1).obj n) (fun _ : Fin 1 => z),
      Subtype.ext (Finsupp.ext fun i => ?_)⟩
    cases i
    refine Finsupp.single_eq_same.trans ?_
    exact congrArg Subtype.val (MvPolynomial.aeval_X
      (S₁ := (cycleAlgebra R.1).obj n) (fun _ : Fin 1 => z) 0)

/-- **The points of the affine line are the endomorphisms of the unit.** -/
def pointsLineIsoUnitMaps :
    pointsSpace R.1 ⟨1⟩ ≅ (unitMaps (SemifreeModule.unit R.1.obj) : SSet.{u}) :=
  haveI : IsIso (pointsLineToCycles R) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    exact bijective_pointsLineToCycles R n
  asIso (pointsLineToCycles R) ≪≫ moduleCyclesIso _

end DerivedGeometry
