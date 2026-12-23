/-
Compact projective objects are the compact objects that are projective.
-/
import Canon.CategoryTheory.Linear.CompactProjective
import Canon.Lemmas.PrTensor.RightExact

/-!
# Compact projective objects and compact objects that are projective

Let `X` be a category with all small colimits that is linear over a commutative ring `k`. An object
of `X` is compact projective, in the sense that its functor of morphisms to the `k`-modules
preserves all small colimits, exactly when it is finitely presentable and this functor is right
exact. If `X` is abelian, then the second condition says that the object is projective. This is
Remark 2.5 of Brochier, Jordan and Snyder, over any commutative ring.

## Main results

* `Checks.isCompactProjective_iff_isFinitelyPresentable_and_preservesFiniteColimits`
* `Checks.isCompactProjective_iff_isFinitelyPresentable_and_projective`
-/

open CategoryTheory Limits Opposite

universe w v u

namespace Checks

variable (k : Type w) [CommRing k]

/-- The forgetful functor from modules to sets preserves filtered colimits. -/
theorem preservesColimitsOfShape_forget_moduleCat (J : Type v) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (forget (ModuleCat.{v} k)) :=
  have : PreservesColimitsOfShape J (forget AddCommGrpCat.{v}) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits J
  inferInstanceAs (PreservesColimitsOfShape J
    (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v} ⋙ forget AddCommGrpCat.{v}))

section Preadditive

variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]

/-- The functor of morphisms out of an object preserves filtered colimits of modules exactly when it
preserves them as sets. -/
theorem preservesColimitsOfShape_linearCoyoneda_iff (x : X) (J : Type v) [SmallCategory J]
    [IsFiltered J] :
    PreservesColimitsOfShape J ((linearCoyoneda k X).obj (op x)) ↔
      PreservesColimitsOfShape J (coyoneda.obj (op x)) := by
  have := preservesColimitsOfShape_forget_moduleCat k J
  have : ReflectsColimitsOfShape J (forget (ModuleCat.{v} k)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  constructor <;> intro h
  · exact inferInstanceAs (PreservesColimitsOfShape J
      ((linearCoyoneda k X).obj (op x) ⋙ forget (ModuleCat.{v} k)))
  · have : PreservesColimitsOfShape J
        ((linearCoyoneda k X).obj (op x) ⋙ forget (ModuleCat.{v} k)) := h
    exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget (ModuleCat.{v} k))

/-- An object is compact projective exactly when it is finitely presentable and its functor of
morphisms is right exact. -/
theorem isCompactProjective_iff_isFinitelyPresentable_and_preservesFiniteColimits
    [HasColimitsOfSize.{v, v} X] (x : X) :
    Linear.IsCompactProjective k x ↔ IsFinitelyPresentable.{v} x ∧
      PreservesFiniteColimits ((linearCoyoneda k X).obj (op x)) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  constructor
  · intro (h : PreservesColimitsOfSize.{v, v} ((linearCoyoneda k X).obj (op x)))
    exact ⟨⟨fun J _ _ => (preservesColimitsOfShape_linearCoyoneda_iff k x J).1 inferInstance⟩,
      h.preservesFiniteColimits⟩
  · rintro ⟨h, _⟩
    have (J : Type v) : PreservesColimitsOfShape (Discrete J) ((linearCoyoneda k X).obj (op x)) :=
      have := (preservesColimitsOfShape_linearCoyoneda_iff k x (Finset (Discrete J))).2
        (h.preserves_filtered_colimits _)
      PrTensorLemmas.preservesColimitsOfShape_discrete_of_finite_of_filtered _ J
    exact preservesColimits_of_preservesCoequalizers_and_coproducts _

end Preadditive

/-- In an abelian category with small colimits, an object is compact projective exactly when it is
finitely presentable and projective. -/
theorem isCompactProjective_iff_isFinitelyPresentable_and_projective {X : Type u} [Category.{v} X]
    [Abelian X] [Linear k X] [HasColimitsOfSize.{v, v} X] (x : X) :
    Linear.IsCompactProjective k x ↔ IsFinitelyPresentable.{v} x ∧ Projective x := by
  rw [isCompactProjective_iff_isFinitelyPresentable_and_preservesFiniteColimits]
  refine and_congr_right fun _ => ⟨fun _ => ⟨fun {E Y} f e _ => ?_⟩, fun _ => ?_⟩
  · exact (ModuleCat.epi_iff_surjective _).1
      (inferInstance : Epi (((linearCoyoneda k X).obj (op x)).map e)) f
  · have : ((linearCoyoneda k X).obj (op x)).PreservesEpimorphisms := ⟨fun e _ =>
      (ModuleCat.epi_iff_surjective _).2 fun f =>
        ⟨Projective.factorThru f e, Projective.factorThru_comp f e⟩⟩
    have : PreservesFiniteLimits ((linearCoyoneda k X).obj (op x)) := by
      have : PreservesFiniteLimits
          ((linearCoyoneda k X).obj (op x) ⋙ forget (ModuleCat.{v} k)) :=
        inferInstanceAs (PreservesFiniteLimits (coyoneda.obj (op x)))
      exact preservesFiniteLimits_of_reflects_of_preserves _ (forget (ModuleCat.{v} k))
    have := Functor.preservesHomology_of_preservesEpis_and_kernels
      ((linearCoyoneda k X).obj (op x))
    exact Functor.preservesFiniteColimits_of_preservesHomology _

end Checks
