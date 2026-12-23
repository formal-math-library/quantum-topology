/-
Slice sections along functors and relative nerves: the base change square.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.Along

/-!
# The comparison along a functor with the relative nerve

The relative nerve of a restricted diagram is the pullback of that of the diagram, and the
comparison of slice sections along a functor with it lies over the comparison of all slice
sections with the relative nerve of the rectified diagram.

## Main results

* `InfinityCat.Rectification.isPullback_nerveAlong`, `alongToRelativeNerve_nerveAlong`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat.Rectification

noncomputable section

variable {I : Type u} [Category.{0} I] {A : Type u} [Category.{0} A] (G : A ⥤ I)

/-- The relative nerve of a restricted diagram maps to that of the diagram. -/
def nerveAlong (F : I ⥤ SSet.{u}) : Canon.relativeNerve (G ⋙ F) ⟶ Canon.relativeNerve F where
  app _ := ↾fun s ↦ { base := s.base ⋙ G, fibre := s.fibre, compat := s.compat }
  naturality _ _ _ := rfl

/-- The relative nerve of a restricted diagram is a pullback. -/
theorem isPullback_nerveAlong (F : I ⥤ SSet.{u}) :
    IsPullback (nerveAlong G F) (relativeNerveBase (G ⋙ F)) (relativeNerveBase F)
      (nerveMap G) := by
  refine IsPullback.of_forall_isPullback_app fun m =>
    (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun s t h => ?_, fun s c h => ?_⟩
  · obtain ⟨b, f, hf⟩ := s
    obtain ⟨b', f', hf'⟩ := t
    obtain ⟨h₁, h₂⟩ := h
    obtain rfl : b = b' := h₂
    obtain rfl : f = f' := eq_of_heq (Canon.RelativeNerve.Simplex.mk.inj h₁).2
    rfl
  · obtain ⟨b, f, hf⟩ := s
    obtain rfl : b = (show ComposableArrows A m.unop.len from c) ⋙ G := h
    exact ⟨⟨c, f, hf⟩, rfl, rfl⟩

variable {C : SSet.{u}} {p : C ⟶ nerve I}

/-- The comparison along a functor lies over that of all slice sections. -/
theorem alongToRelativeNerve_nerveAlong :
    alongToRelativeNerve p G ≫ nerveAlong G (straighten p) =
      alongElements p G ≫ elementsToRelativeNerve p := by
  refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  show (_ : Canon.RelativeNerve.Simplex (straighten p) Δ.unop.len) =
    (elementsToRelativeNerve p).app Δ z.1.2
  exact congrArg ((elementsToRelativeNerve p).app Δ)
    (SectionSimplex.ext' (s := ⟨z.1.1 ⋙ G, alongSect z, isSliceSection_alongSect z⟩) (t := z.1.2)
      z.2 fun Δ' w hs ht ↦ congrArg (z.1.2.sect.app Δ') (Subtype.ext rfl))

end

end InfinityCat.Rectification
