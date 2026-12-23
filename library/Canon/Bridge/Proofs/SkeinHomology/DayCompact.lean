/-
The Day convolution extension keeps finitely presentable objects.
-/
import Canon.CategoryTheory.Linear.DayConvolutionExtension
import Canon.Lemmas.CategoryTheory.Linear.LinearPresheafPresentable

/-!
# Finitely presentable presheaves under Day convolution

The finitely presentable linear presheaves on a small linear category are the retracts of the
finite colimits of representable ones. In a Day convolution extension the unit is representable,
the product of two representables is representable and tensoring preserves colimits, so the unit
and the product of two finitely presentable presheaves are finitely presentable.

## Main results

* `CategoryTheory.Linear.isFinitelyPresentable_obj_of_forall_yonedaModule`: a cocontinuous
  functor on presheaves keeps finite presentability if it does so on representables.
* `CategoryTheory.Linear.IsDayConvolutionExtension.isFinitelyPresentable_tensorUnit`,
  `CategoryTheory.Linear.IsDayConvolutionExtension.isFinitelyPresentable_tensor`: the unit and
  the tensor products.
-/

open CategoryTheory MonoidalCategory Limits Opposite

universe w

noncomputable section

namespace CategoryTheory.Linear

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]

/-- Representable presheaves are finitely presentable. -/
theorem isFinitelyPresentable_yonedaModule (X : A) :
    IsFinitelyPresentable.{w} ((yonedaModule k A).obj X) :=
  PrTensorLemmas.isFinitelyPresentable_of_preservesColimits_linearCoyoneda k _
    (isCompactProjective_yonedaModule k X)

/-- A cocontinuous functor on linear presheaves that sends representables to finitely presentable
objects sends all finitely presentable presheaves to such objects. -/
theorem isFinitelyPresentable_obj_of_forall_yonedaModule {D : Type (w + 1)} [Category.{w} D]
    (G : LeftModule k A ⥤ D) [PreservesColimitsOfSize.{w, w} G]
    (h : ∀ X, IsFinitelyPresentable.{w} (G.obj ((yonedaModule k A).obj X))) (P : LeftModule k A)
    [hP : IsFinitelyPresentable.{w} P] : IsFinitelyPresentable.{w} (G.obj P) := by
  have := Cardinal.fact_isRegular_aleph0.{w}
  have hP' : isCardinalPresentable (LeftModule k A) Cardinal.aleph0.{w} P := hP
  have hgen : ObjectProperty.ofObj (yonedaModule k A).obj ≤
      isCardinalPresentable (LeftModule k A) Cardinal.aleph0.{w} := by
    rintro _ ⟨X⟩
    exact isFinitelyPresentable_yonedaModule X
  rw [IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable
    (isStrongGenerator_ofObj_yonedaModule k A) hgen] at hP'
  let Q : ObjectProperty (LeftModule k A) :=
    (isCardinalPresentable D Cardinal.aleph0.{w}).inverseImage G
  refine ObjectProperty.colimitsCardinalClosure_le.{w, w, w + 1} (Q := Q) _ _ ?_ ?_ P hP'
  · exact fun J i hJ =>
      have := @isClosedUnderColimitsOfShape_isCardinalPresentable.{w, w, w, w, w + 1} D _ _ _ _ J i
        _ hJ
      inferInstance
  · rintro _ ⟨X⟩
    exact h X

namespace IsDayConvolutionExtension

variable [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  [MonoidalCategory (LeftModule k A)] [BraidedCategory (LeftModule k A)]
  (h : IsDayConvolutionExtension k A)

include h

/-- The unit of a Day convolution extension is finitely presentable. -/
theorem isFinitelyPresentable_tensorUnit :
    IsFinitelyPresentable.{w} (𝟙_ (LeftModule k A)) := by
  obtain ⟨_⟩ := h.isExtension.1
  have := Cardinal.fact_isRegular_aleph0.{w}
  have := isFinitelyPresentable_yonedaModule (k := k) (𝟙_ A)
  exact isCardinalPresentable_of_iso (Functor.Monoidal.εIso (yonedaModule k A)).symm _

/-- In a Day convolution extension the product of two finitely presentable presheaves is
finitely presentable. -/
theorem isFinitelyPresentable_tensor (P Q : LeftModule k A) (hP : IsFinitelyPresentable.{w} P)
    (hQ : IsFinitelyPresentable.{w} Q) : IsFinitelyPresentable.{w} (P ⊗ Q) := by
  obtain ⟨_⟩ := h.isExtension.1
  have hr (F : LeftModule k A) : PreservesColimitsOfSize.{w, w} (tensorRight F) :=
    h.isExtension.2.2.1 F
  have hl (F : LeftModule k A) : PreservesColimitsOfSize.{w, w} (tensorLeft F) :=
    h.isExtension.2.1 F
  refine isFinitelyPresentable_obj_of_forall_yonedaModule (tensorRight Q) (fun X => ?_) P
  refine isFinitelyPresentable_obj_of_forall_yonedaModule
    (tensorLeft ((yonedaModule k A).obj X)) (fun Y => ?_) Q
  have := Cardinal.fact_isRegular_aleph0.{w}
  have := isFinitelyPresentable_yonedaModule (k := k) (X ⊗ Y)
  exact isCardinalPresentable_of_iso (Functor.Monoidal.μIso (yonedaModule k A) X Y).symm _

end IsDayConvolutionExtension

end CategoryTheory.Linear

end
