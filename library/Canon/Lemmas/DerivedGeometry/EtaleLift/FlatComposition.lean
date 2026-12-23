import Canon.Lemmas.DerivedGeometry.EtaleLift.QuotientHomology

/-!
# Composition of flat maps and adjoining variables

A composite of flat maps of commutative dg algebras is flat, and adjoining variables of degree
zero is flat, with `H₀(A[x]) = H₀(A)[x]`.

## Main results

* `CommDGAlgCat.IsFlatMap.comp`: composition.
* `CommDGAlgCat.isFlatMap_toAdjoinVariables`, `CommDGAlgCat.variablesPresentation_bijective`:
  variables.
-/

universe u

open CategoryTheory

/-- A composite of base changes along composable ring maps is a base change. -/
theorem LinearMap.IsSemilinearBaseChange.comp {R S T M N O : Type*} [CommRing R] [CommRing S]
    [CommRing T] {φ : R →+* S} {ψ : S →+* T} {χ : R →+* T} [RingHomCompTriple φ ψ χ]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [AddCommGroup O] [Module T O]
    {f : M →ₛₗ[φ] N} {g : N →ₛₗ[ψ] O} (hf : f.IsSemilinearBaseChange) (hg : g.IsSemilinearBaseChange) :
    (g.comp f : M →ₛₗ[χ] O).IsSemilinearBaseChange := by
  obtain rfl : ψ.comp φ = χ := RingHomCompTriple.comp_eq
  unfold LinearMap.IsSemilinearBaseChange at hf hg ⊢
  let _ := φ.toAlgebra
  let _ := ψ.toAlgebra
  let _ := (ψ.comp φ).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Module R N := Module.compHom N φ
  let _ : Module S O := Module.compHom O ψ
  let _ : Module R O := Module.compHom O (ψ.comp φ)
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower S T O := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R T O := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R S O := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f' : M →ₗ[R] N :=
    { toFun := f, map_add' := map_add f, map_smul' := fun a x => f.map_smulₛₗ a x }
  let g' : N →ₗ[S] O :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x }
  let h' : M →ₗ[R] O :=
    { toFun := g.comp f, map_add' := map_add (g.comp f),
      map_smul' := fun a x => (g.comp f).map_smulₛₗ a x }
  have h : IsBaseChange T ((g'.restrictScalars R).comp f') :=
    IsBaseChange.comp (S := S) (T := T) (f := f') hf (g := g') hg
  show IsBaseChange T h'
  rwa [show h' = (g'.restrictScalars R).comp f' from LinearMap.ext fun _ => rfl]

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B C : CommDGAlgCat.{u} k}

/-- The maps on `H₀` compose. -/
theorem homologyZeroMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    homologyZeroMap (f ≫ g) = (homologyZeroMap g).comp (homologyZeroMap f) := by
  refine RingHom.ext fun c => ?_
  obtain ⟨c, rfl⟩ := zeroCycleClass_surjective c
  rfl

/-- **A composite of flat maps is flat.** -/
theorem IsFlatMap.comp {f : A ⟶ B} {g : B ⟶ C} (hf : IsFlatMap f) (hg : IsFlatMap g) :
    IsFlatMap (f ≫ g) := by
  refine ⟨homologyZeroMap_comp f g ▸ RingHom.Flat.comp hf.1 hg.1, fun q => ?_⟩
  have : RingHomCompTriple (homologyZeroMap f) (homologyZeroMap g) (homologyZeroMap (f ≫ g)) :=
    ⟨(homologyZeroMap_comp f g).symm⟩
  rw [show homologyModuleMap (f ≫ g) q = (homologyModuleMap g q).comp (homologyModuleMap f q) from
    LinearMap.ext fun x => by obtain ⟨x, rfl⟩ := toHomologyModule_surjective q x; rfl]
  exact (hf.2 q).comp (hg.2 q)

variable (A) (σ : Type)

/-- The identity of `A[x]` is the quotient by no polynomials. -/
theorem isHomologyQuotient_variables :
    IsHomologyQuotient (𝟙 (adjoinVariables A σ))
      ((⊥ : Ideal (MvPolynomial σ (zeroCycles A))).map (polynomialCycle A σ)) := by
  rw [Ideal.map_bot]
  exact isHomologyQuotient_id

/-- The homology in degree zero of `A[x]` is the polynomial ring over that of `A`. -/
theorem variablesPresentation_bijective :
    Function.Bijective (polynomialPresentation (𝟙 (adjoinVariables A σ))) :=
  ⟨(RingHom.injective_iff_ker_eq_bot _).2 (by
      rw [ker_polynomialPresentation (isHomologyQuotient_variables A σ), Ideal.map_bot]),
    polynomialPresentation_surjective (isHomologyQuotient_variables A σ)⟩

/-- **Adjoining variables is flat.** -/
theorem isFlatMap_toAdjoinVariables : IsFlatMap (toAdjoinVariables A σ) := by
  have h := isHomologyBaseChange_of_isHomologyQuotient (isHomologyQuotient_variables A σ)
  rw [Category.comp_id] at h
  refine ⟨?_, h⟩
  rw [show homologyZeroMap (toAdjoinVariables A σ) =
      (polynomialPresentation (𝟙 (adjoinVariables A σ))).comp MvPolynomial.C from
    RingHom.ext fun c => by
      obtain ⟨c, rfl⟩ := zeroCycleClass_surjective c
      exact (MvPolynomial.eval₂Hom_C _ _ _).symm]
  exact (RingHom.Flat.comp (RingHom.flat_algebraMap_iff.2 inferInstance)
    (RingHom.Flat.of_bijective (variablesPresentation_bijective A σ)))

end CommDGAlgCat
