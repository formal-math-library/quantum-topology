import Canon.Lemmas.AdditionalLemmas.GlobalSections.ModuleHomotopies
import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleForgetConservative
import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleRestrictionCartesian
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.FurtherNotions.WeaklyAffine.TrivialAlgebra

/-!
# Modules on which an algebra acts through a trivial algebra

Along a map from a commutative algebra `A` to a trivial algebra every object is an `A`-module.

## Main results

* `AdditionalLemmas.exists_modules_throughTrivial`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace AdditionalLemmas

variable {C : SymmetricMonoidalInfinityCategory.{u}} {A T : (commutativeAlgebras C.proj) _⦋0⦌}

/-- **Along a map to a trivial algebra every object is a module**, and so are families. -/
theorem exists_modules_throughTrivial (ε : Edge A T)
    (hT : IsCoCartesianEdge C.proj ((algebraSection C.proj T).app _ (NFin.fold 0).edge))
    {K : SSet.{u}} (g : K ⟶ (underlying C.proj : SSet.{u})) :
    ∃ Φ : K ⟶ (underlying (commutativeModulesOver.proj C.proj A) : SSet.{u}),
      Φ ≫ moduleForget C.proj A = g ∧ ∀ k : K _⦋0⦌,
        ∃ (M : (underlying (commutativeModulesOver.proj C.proj A) : SSet.{u}) _⦋0⦌)
          (N : (underlying (commutativeModulesOver.proj C.proj T) : SSet.{u}) _⦋0⦌)
          (e : Edge M (Φ.app _ k)) (ν : Edge (X := commutativeModules C.proj) M.1.1 N.1.1),
          IsInvertibleEdge e ∧ (commutativeModules.toAlgebras C.proj).app _ ν.edge = ε.edge ∧
            (commutativeModules.toFinPointed C.proj).app _ ν.edge = NFin.{u}.σ 0 (NFin.pt 1) ∧
            IsInvertibleEdge (ν.map (commutativeModules.forget C.proj)) := by
  have := C.isSymmetricMonoidal
  have := FurtherNotions.trivialFibrations_moduleForget hT (initial.to K) (.infer_property _)
  have sq : CommSq (initial.to _) (initial.to K) (moduleForget C.proj T) g := ⟨initial.hom_ext _ _⟩
  obtain ⟨R, hR⟩ := commutativeModules.exists_keepsUnderlying ε
  obtain ⟨h, ha, hp, h₀, h₁, hi⟩ := id hR
  let γ : K ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u}) :=
    Subcomplex.lift (sq.lift ▷ Δ[1] ≫ h ≫ commutativeModules.forget C.proj)
      (range_le_fibre _ _ _ (by
        rw [Category.assoc, Category.assoc, forget_comp_proj, hp, comp_const]))
  have hγ : ι₀ ≫ γ = (sq.lift ≫ R) ≫ moduleForget C.proj A := by
    refine (cancel_mono (underlying C.proj).ι).1 ?_
    change ι₀ ≫ sq.lift ▷ Δ[1] ≫ h ≫ commutativeModules.forget C.proj = _
    rw [ι₀_comp_assoc, reassoc_of% h₀]
    rfl
  have hγ' : ι₁ ≫ γ = g := by
    refine (cancel_mono (underlying C.proj).ι).1 ?_
    change ι₁ ≫ sq.lift ▷ Δ[1] ≫ h ≫ commutativeModules.forget C.proj = _
    rw [ι₁_comp_assoc, reassoc_of% h₁]
    exact congrArg (· ≫ (underlying C.proj).ι) sq.fac_right
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have hγi : IsInvertibleTransformation γ := fun k =>
    Straightening.isInvertibleEdge_fibre C.isSymmetricMonoidal.1 _
      (isCoCartesianEdge_component_of_isInvertibleTransformation C.isSymmetricMonoidal.1
        (IsInvertibleTransformation.restrict hi sq.lift) k)
  obtain ⟨l, hl, hl'⟩ := exists_lift_homotopy_moduleForget C.isSymmetricMonoidal.1
    (sq.lift ≫ R) γ hγ hγi
  refine ⟨ι₁ ≫ l, ?_, fun k => ?_⟩
  · rw [Category.assoc, hl', hγ']
  · obtain ⟨ν, hν⟩ := hR.isModuleRestriction.exists_edge (sq.lift.app _ k)
    refine ⟨_, _, Edge.mk (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ l))
      (by rw [δ_one_component, hl]; rfl) (δ_zero_component _ _), ν,
        FurtherTheory.isConservative_moduleForget A _ ?_, hν⟩
    have e : (moduleForget C.proj A).app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ l)) =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ γ) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hl']
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) e.symm (hγi k)

end AdditionalLemmas
