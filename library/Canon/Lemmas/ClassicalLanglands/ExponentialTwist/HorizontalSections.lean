import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionEnd
import Canon.Lemmas.ClassicalLanglands.Differential.Exponential
import Canon.Lemmas.SatakeTheory.ModuleNotions.ExponentialModule

/-!
# Horizontal sections of the exponential module

The exponential of a function on an irreducible variety is not algebraic unless the function is
constant: the exponential module has no horizontal section but zero, and there is no map to it from
the functions.

## Main results

* `SatakeTheory.eq_zero_of_horizontal_exponential`
* `SatakeTheory.eq_zero_of_hom_exponentialModule`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry Opposite TopologicalSpace

namespace SatakeTheory

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [IrreducibleSpace X.left] {f : Γ(X.left, ⊤)}

/-- **The exponential of a function that is not constant** has no horizontal section but zero. -/
theorem eq_zero_of_horizontal_exponential (hf : f ∉ Set.range (algebraMap k Γ(X.left, ⊤)))
    {n : Γ(X.left, ⊤)} (hn : IsHorizontalSection (exponentialModule f) n) : n = 0 := by
  have := isIntegral_of_smooth (X := X)
  obtain ⟨x⟩ : Nonempty X.left := inferInstance
  obtain ⟨U, hxU, hU, m, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X x
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hinj : Function.Injective (restrictSections X (le_top : U ≤ ⊤)) :=
    map_injective_of_isIntegral X.left (homOfLE (le_top : U ≤ ⊤))
  by_contra h0
  let s := restrictSections X (le_top : U ≤ ⊤) n
  let g := restrictSections X (le_top : U ≤ ⊤) f
  have h1 (i : Fin m) : c.deriv i s + c.deriv i g * s = 0 := by
    have hv := isVectorField_coordinateField hU c i
    have h2 := (operatorSMul_exponentialModule f hv s).symm.trans (hn U ⟨_, hv⟩)
    replace h2 : (coordinateField hU c i).1 ⟨U, le_rfl⟩ s + (coordinateField hU c i).1 ⟨U, le_rfl⟩
      g * s = 0 := h2
    rwa [coordinateField_apply, coordinateField_apply] at h2
  have h3 : KaehlerDifferential.D k Γ(X.left, U) s = s • KaehlerDifferential.D k _ (-g) := by
    refine c.basis.repr.injective (Finsupp.ext fun i => ?_)
    rw [map_smul, Finsupp.smul_apply, ← c.deriv_apply, ← c.deriv_apply, map_neg, smul_eq_mul,
      mul_neg, mul_comm, ← neg_eq_iff_eq_neg.2 (add_eq_zero_iff_eq_neg.1 (h1 i)), neg_neg]
  obtain ⟨a, ha⟩ := KaehlerDifferential.exists_algebraMap_eq_of_D_eq_smul_D
    ((map_ne_zero_iff _ hinj).2 h0) h3
  refine hf ⟨-a, hinj ?_⟩
  rw [map_neg, map_neg]
  exact neg_eq_iff_eq_neg.2 (((restrictSections X (le_top : U ≤ ⊤)).commutes a).trans ha)

/-- There is no map from the functions to the exponential of a function that is not constant. -/
theorem eq_zero_of_hom_exponentialModule (hf : f ∉ Set.range (algebraMap k Γ(X.left, ⊤)))
    (φ : structureModule X ⟶ exponentialModule f) : φ = 0 := by
  have h0 := eq_zero_of_horizontal_exponential hf (isHorizontalSection_app_one (DModuleMap.ofHom φ))
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
      (LinearMap.ext fun (b : Γ(X.left, U.unop)) => ?_))
  refine (app_structureModule (DModuleMap.ofHom φ) U.unop b).trans ?_
  refine (congrArg (fun n => functionSMul (exponentialModule f) b (restrictDSection _ le_top n))
    h0).trans ?_
  refine (congrArg (functionSMul (exponentialModule f) b)
    (map_zero (restrictDSection (exponentialModule f) (le_top : U.unop ≤ ⊤)))).trans ?_
  exact smul_zero _

end SatakeTheory
