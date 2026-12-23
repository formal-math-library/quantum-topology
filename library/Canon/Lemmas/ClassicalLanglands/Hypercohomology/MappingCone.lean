import Canon.ClassicalLanglands.Hypercohomology
import Canon.Lemmas.Algebra.Homology.DerivedFunctorConeSequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Hypercohomology of a mapping cone

Hypercohomology has a long exact sequence for every mapping cone. For the de Rham complex of a
connection on a curve, which is a shift of the cone of `E ⟶ E ⊗ Ω`, its top term is the cokernel
of the map on first cohomology, so its dual is the kernel of the transposed map.

## Main results

* `ClassicalLanglands.exists_exact_hypercohomology_mappingCone`: the long exact sequence.
* `ClassicalLanglands.exists_cone_equiv_cokernel`: the top term as a cokernel.
* `ClassicalLanglands.exists_dual_cone_equiv_ker`: its dual as a kernel.
-/

noncomputable section

open CategoryTheory Limits

universe u

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X : TopCat.{u}}
  {K L : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X)} (φ : K ⟶ L)

/-- The long exact sequence of hypercohomology of a mapping cone. -/
theorem exists_exact_hypercohomology_mappingCone (n m : ℤ) (h : n + 1 = m) :
    ∃ (δ : (hypercohomology k X n).obj (Functor.plusCone φ) ⟶ (hypercohomology k X m).obj K)
      (w₁ : (hypercohomology k X n).map φ ≫
        (hypercohomology k X n).map (Functor.plusConeInr φ) = 0)
      (w₂ : (hypercohomology k X n).map (Functor.plusConeInr φ) ≫ δ = 0)
      (w₃ : δ ≫ (hypercohomology k X m).map φ = 0),
      (ShortComplex.mk _ _ w₁).Exact ∧ (ShortComplex.mk _ _ w₂).Exact ∧
        (ShortComplex.mk _ _ w₃).Exact :=
  letI := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) X)
  letI := HasDerivedCategory.standard (ModuleCat.{u} k)
  (globalSections k X).exists_exact_derived_mappingCone φ n m h

/-- Where the next map of the sequence is injective, the hypercohomology of the cone is the
cokernel of the map induced by the morphism. -/
theorem exists_cone_equiv_cokernel (n m : ℤ) (h : n + 1 = m)
    [Mono ((hypercohomology k X m).map φ)] :
    ∃ e : ((hypercohomology k X n).obj L ⧸
        LinearMap.range ((hypercohomology k X n).map φ).hom) ≃ₗ[k]
        (hypercohomology k X n).obj (Functor.plusCone φ),
      ∀ x, e (Submodule.Quotient.mk x) =
        (hypercohomology k X n).map (Functor.plusConeInr φ) x := by
  obtain ⟨δ, w₁, w₂, w₃, h₁, h₂, -⟩ := exists_exact_hypercohomology_mappingCone φ n m h
  have hδ : δ = 0 := zero_of_comp_mono _ w₃
  have hsurj : Function.Surjective
      ((hypercohomology k X n).map (Functor.plusConeInr φ)).hom := fun y => by
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1 h₂ y (by simp [hδ])
    exact ⟨x, hx⟩
  have hker : LinearMap.range ((hypercohomology k X n).map φ).hom =
      LinearMap.ker ((hypercohomology k X n).map (Functor.plusConeInr φ)).hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 h₁
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective _ hsurj),
    fun x => rfl⟩

/-- Dually, the dual of the hypercohomology of the cone is the kernel of the transposed map. -/
theorem exists_dual_cone_equiv_ker (n m : ℤ) (h : n + 1 = m)
    [Mono ((hypercohomology k X m).map φ)] :
    ∃ e : Module.Dual k ((hypercohomology k X n).obj (Functor.plusCone φ)) ≃ₗ[k]
        LinearMap.ker ((hypercohomology k X n).map φ).hom.dualMap,
      ∀ ξ x, (e ξ).1 x = ξ ((hypercohomology k X n).map (Functor.plusConeInr φ) x) := by
  obtain ⟨e, he⟩ := exists_cone_equiv_cokernel φ n m h
  let f := ((hypercohomology k X n).map φ).hom
  refine ⟨(e.dualMap.trans (LinearMap.range f).dualQuotEquivDualAnnihilator).trans
    (LinearEquiv.ofEq _ _ (LinearMap.ker_dualMap_eq_dualAnnihilator_range f).symm),
    fun ξ x => ?_⟩
  exact congrArg ξ (he x)

end ClassicalLanglands
