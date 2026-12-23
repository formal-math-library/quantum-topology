import Canon.Lemmas.Comodule.Grothendieck
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.DerivedCofree
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.VectorSpaceCompact
import Canon.Lemmas.Triangulated.FiniteFactorization
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Finite-dimensional comodules are compact in the derived category

The cofree functor commutes with coproducts, also on derived categories, so maps from a
finite-dimensional comodule into a coproduct of cofree objects meet finitely many summands.  By
induction from cofree objects the same holds for all coproducts when comodules have bounded
injective dimension.

## Main results

* `Comod.factorsFiniteSums_single_of_finite`: finite-dimensional comodules are compact.
-/

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick

universe w u

noncomputable section

namespace Comod

variable (k : Type u) [Field k] (A : Type u) [AddCommMonoid A] [Module k A] [Coalgebra k A]

instance (J : Type u) : PreservesColimitsOfShape (Discrete J) (tensorFunctor k A) := by
  let _ := Module.addCommMonoidToAddCommGroup k (M := A)
  let e : MonoidalCategory.tensorRight (ModuleCat.of k A) ≅ tensorFunctor k A :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  have : PreservesColimitsOfShape (Discrete J) (MonoidalCategory.tensorRight (ModuleCat.of k A)) :=
    preservesColimitsOfShape_of_natIso
      (BraidedCategory.tensorLeftIsoTensorRight (ModuleCat.of k A))
  exact preservesColimitsOfShape_of_natIso e

instance (J : Type u) : PreservesColimitsOfShape (Discrete J) (cofree k A) := by
  have : PreservesColimitsOfShape (Discrete J) (cofree k A ⋙ forget k A) :=
    preservesColimitsOfShape_of_natIso (cofreeForgetIso k A).symm
  have : ReflectsColimitsOfShape (Discrete J) (forget k A) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves (cofree k A) (forget k A)

variable [HasDerivedCategory.{w} (Comod.{u, u, u} k A)]
  [HasDerivedCategory.{w} (ModuleCat.{u} k)]

variable {k A}

/-- The derived cofree functor commutes with coproducts. -/
theorem isIso_sigmaComparison_cofreeDerived {J : Type u}
    (Z : J → DerivedCategory (ModuleCat.{u} k)) :
    IsIso (sigmaComparison (cofreeDerived k A) Z) := by
  rw [DerivedCategory.isIso_iff]
  intro n
  let H := DerivedCategory.homologyFunctor (Comod.{u, u, u} k A) n
  have : PreservesColimitsOfShape (Discrete J) (cofreeDerived k A ⋙ H) :=
    preservesColimitsOfShape_of_natIso ((cofree k A).mapDerivedHomologyIso n).symm
  have h : sigmaComparison (cofreeDerived k A ⋙ H) Z =
      sigmaComparison H (fun j => (cofreeDerived k A).obj (Z j)) ≫
        H.map (sigmaComparison (cofreeDerived k A) Z) :=
    Sigma.hom_ext _ _ fun j => by
      rw [ι_comp_sigmaComparison]
      change H.map ((cofreeDerived k A).map (Sigma.ι Z j)) =
        Sigma.ι (fun b => H.obj ((cofreeDerived k A).obj (Z b))) j ≫
          sigmaComparison H (fun b => (cofreeDerived k A).obj (Z b)) ≫
            H.map (sigmaComparison (cofreeDerived k A) Z)
      rw [ι_comp_sigmaComparison_assoc, ← H.map_comp, ι_comp_sigmaComparison]
  have : IsIso (sigmaComparison H (fun j => (cofreeDerived k A).obj (Z j)) ≫
      H.map (sigmaComparison (cofreeDerived k A) Z)) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_left (sigmaComparison H fun j => (cofreeDerived k A).obj (Z j)) _

/-- Maps from a finite-dimensional comodule in one degree into a coproduct of cofree objects
meet only finitely many summands. -/
theorem exists_sigmaRestrict_cofreeDerived (V : Comod.{u, u, u} k A)
    [Module.Finite k ((forget k A).obj V)] (n : ℤ) {J : Type u}
    (Z : J → DerivedCategory (ModuleCat.{u} k))
    (f : (DerivedCategory.singleFunctor _ n).obj V ⟶ ∐ fun j => (cofreeDerived k A).obj (Z j)) :
    ∃ s, f ≫ sigmaRestrict _ s = f := by
  let adj := derivedAdjunction k A
  let c := sigmaComparison (cofreeDerived k A) Z
  have hc := isIso_sigmaComparison_cofreeDerived (k := k) (A := A) Z
  have hV : factorsFiniteSums.{u} _
      ((forgetDerived k A).obj ((DerivedCategory.singleFunctor _ n).obj V)) :=
    (factorsFiniteSums.{u} _).prop_of_iso (((forget k A).mapDerivedCategorySingleFunctor n).app V).symm
      (DerivedCategory.factorsFiniteSums_single_of_finite ((forget k A).obj V) n)
  obtain ⟨s, hs⟩ := hV Z ((adj.homEquiv _ _).symm (f ≫ c))
  refine ⟨s, ?_⟩
  have hcomm : sigmaRestrict _ s ≫ c = c ≫ (cofreeDerived k A).map (sigmaRestrict Z s) := by
    refine Sigma.hom_ext _ _ fun j => ?_
    rw [ι_comp_sigmaComparison_assoc, ← (cofreeDerived k A).map_comp]
    by_cases h : j ∈ s
    · rw [reassoc_of% ι_sigmaRestrict_of_mem _ h, ι_comp_sigmaComparison,
        ι_sigmaRestrict_of_mem Z h]
    · rw [reassoc_of% ι_sigmaRestrict_of_notMem _ h, zero_comp, ι_sigmaRestrict_of_notMem Z h,
        Functor.map_zero]
  have h := congrArg (adj.homEquiv _ _) hs
  rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply] at h
  rw [← cancel_mono c, Category.assoc, hcomm, ← Category.assoc]
  exact h

/-- A finite-dimensional comodule in one degree is compact in the derived category, when comodules
have bounded injective dimension. -/
theorem factorsFiniteSums_single_of_finite (V : Comod.{u, u, u} k A)
    [Module.Finite k ((forget k A).obj V)] (n : ℤ) (N : ℕ)
    (hdim : ∀ M : Comod.{u, u, u} k A, HasInjectiveDimensionLT M (N + 1)) :
    factorsFiniteSums.{u} (DerivedCategory (Comod.{u, u, u} k A))
      ((DerivedCategory.singleFunctor _ n).obj V) := by
  intro J Y _
  refine prop_of_cofree (J := J)
    (fun X => ∀ f : (DerivedCategory.singleFunctor _ n).obj V ⟶ ∐ X,
      ∃ s, f ≫ sigmaRestrict X s = f)
    (fun T hT h₁ h₃ f => exists_sigmaRestrict_of_triangles _ T hT h₁ h₃ f) (fun X X' r h f => ?_)
    (exists_sigmaRestrict_cofreeDerived V n) N hdim Y
  obtain ⟨r⟩ : Nonempty (∀ j, Retract (X j) (X' j)) := Classical.nonempty_pi.2 r
  obtain ⟨s, hs⟩ := h (f ≫ Limits.Sigma.map fun j => (r j).i)
  refine ⟨s, ?_⟩
  have h' := congrArg (· ≫ Limits.Sigma.map fun j => (r j).r) hs
  have e : (Limits.Sigma.map fun j => (r j).i) ≫ (Limits.Sigma.map fun j => (r j).r) =
      𝟙 (∐ X) := Sigma.hom_ext _ _ fun j => by simp
  simpa [sigmaRestrict_comp_map, reassoc_of% e, e] using h'

end Comod
