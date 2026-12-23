import Canon.DerivedGeometry.SingularityFunctional

/-!
# Points of the singularities with values in a ring

The space of singularities of an affine dg scheme is the spectrum of the symmetric algebra of the
classes of degree two.  Its points with values in a ring, over a point of the base, are the
semilinear functionals on these classes.

See more: Arinkin–Gaitsgory, Section 2.3.

## Main definitions and results

* `DerivedGeometry.DG.singularityFunctionalsEquiv`
* `DerivedGeometry.DG.functionalPoint_eq_comap`
-/

noncomputable section

universe u

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)] {K : Type u}
  [CommRing K] (ev : CommDGAlgCat.zeroHomology R →+* K)

/-- **Points of the singularities.**  The functionals on the classes of degree two at the point `ev`
are the points with values in `K` over `ev` of the spectrum of the singularity ring. -/
def singularityFunctionalsEquiv : singularityFunctionals ev ≃
    {φ : SingularityRing R →+* K //
      φ.comp (algebraMap (CommDGAlgCat.zeroHomology R) (SingularityRing R)) = ev} :=
  letI : Algebra (CommDGAlgCat.zeroHomology R) K := ev.toAlgebra
  { toFun A := ⟨(SymmetricAlgebra.lift
      ({ toFun := A.1
         map_add' := map_add A.1
         map_smul' := A.2 } : DegreeTwoClass R →ₗ[CommDGAlgCat.zeroHomology R] K)).toRingHom,
      RingHom.ext fun r => AlgHom.commutes _ r⟩
    invFun φ := ⟨φ.1.toAddMonoidHom.comp (SymmetricAlgebra.ι _ _).toAddMonoidHom, fun r ξ => by
      change φ.1 (SymmetricAlgebra.ι _ _ (r • ξ)) = ev r * φ.1 (SymmetricAlgebra.ι _ _ ξ)
      rw [map_smul, Algebra.smul_def, map_mul]
      exact congrArg (· * _) (RingHom.congr_fun φ.2 r)⟩
    left_inv A := Subtype.ext (AddMonoidHom.ext fun ξ => SymmetricAlgebra.lift_ι_apply _ ξ)
    right_inv φ := by
      let ψ : SingularityRing R →ₐ[CommDGAlgCat.zeroHomology R] K :=
        { φ.1 with commutes' := RingHom.congr_fun φ.2 }
      refine Subtype.ext (congrArg AlgHom.toRingHom (a₂ := ψ) ?_)
      exact SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => SymmetricAlgebra.lift_ι_apply _ ξ) }

/-- The point of a functional takes a class of degree two to its value. -/
theorem singularityFunctionalsEquiv_apply_ι (A : singularityFunctionals ev) (ξ : DegreeTwoClass R) :
    (singularityFunctionalsEquiv ev A).1 (SymmetricAlgebra.ι _ _ ξ) = A.1 ξ :=
  letI : Algebra (CommDGAlgCat.zeroHomology R) K := ev.toAlgebra
  SymmetricAlgebra.lift_ι_apply _ ξ

/-- The point of the singularities of a functional with values in a domain `K` is the image of the
generic point of `Spec K`. -/
theorem functionalPoint_eq_comap [IsDomain K] (A : singularityFunctionals ev) :
    functionalPoint ev A = PrimeSpectrum.comap (singularityFunctionalsEquiv ev A).1 ⊥ :=
  PrimeSpectrum.ext rfl

end DerivedGeometry.DG
