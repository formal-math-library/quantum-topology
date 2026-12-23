import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Circle
import Canon.Lemmas.ComplementaryLemmas.HomotopyColimit.FiniteColimits

/-!
# Unipotent local systems and closures of pulled back objects

The unipotent local system of rank two on the circle is an extension of objects pulled back along
any functor from the circle. If the functor takes an edge to an initial object, it does not lie in
the smallest class that contains the pulled back objects and is closed under retracts and under
colimits over finite categories in the derived category.
-/

open CategoryTheory Limits Pretriangulated

universe w'

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

variable (k : Type) [Field k] [∀ X : Cat.{0, 0}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{0} k)]
  {Y : Cat.{0, 0}} {q : circle ⥤ Y}

/-- The unipotent local system of rank two lies in every class closed under extensions that contains
the objects pulled back along a functor. -/
theorem prop_circleUnipotent (Q : ObjectProperty (Sheaves k circle)) [Q.IsTriangulatedClosed₂]
    [Q.IsClosedUnderIsomorphisms] (h : (restrict k q).essImage ≤ Q) :
    Q ((DerivedCategory.singleFunctor _ 0).obj (circleUnipotent k)) := by
  have h₁ : Q (constantSheaf k circle) := h _ ⟨_, ⟨restrictConstant q⟩⟩
  obtain ⟨f, g, d, hT⟩ := exists_triangle_unipotent (fun {x y : circle} _ => twist k x y)
    (twist_self k) (twist_comp k)
  exact Q.ext_of_isTriangulatedClosed₂ _ hT h₁ h₁

/-- The unipotent local system of rank two does not lie in every class closed under retracts and
under colimits over finite categories that contains the objects pulled back along a functor, if the
functor takes an edge to an initial object. -/
theorem exists_not_prop_circleUnipotent (hq : IsInitial (q.obj (edge 1))) :
    ∃ Q : ObjectProperty (Sheaves k circle), (restrict k q).essImage ≤ Q ∧
      (∀ (J : Type) [SmallCategory J] [FinCategory J], Q.IsClosedUnderColimitsOfShape J) ∧
        Q.IsStableUnderRetracts ∧
          ¬ Q ((DerivedCategory.singleFunctor _ 0).obj (circleUnipotent k)) := by
  have : (restrict k q).Additive := inferInstanceAs (Functor.mapDerivedCategory _).Additive
  refine ⟨(restrict k q).essImage.retractClosure, (restrict k q).essImage.le_retractClosure,
    fun J _ _ => Telescope.isClosedUnderColimitsOfShape_retractClosure (restrict k q) J,
    inferInstance, ?_⟩
  rintro ⟨_, ⟨N, ⟨e⟩⟩, ⟨r⟩⟩
  exact (isEmpty_retract_circleUnipotent k hq N).false (r.trans (Retract.ofIso e.symm))

end ComplementaryLemmas.DerivedFunctors
