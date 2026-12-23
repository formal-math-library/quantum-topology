/-
A turn back at a bubble.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.BubbleBeside
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformShiftTwist

/-!
# A turn back at a bubble

The transform of a turn back is a cup followed by a shifted and twisted cap.  So an arrow that
links the ends of a bubble below the cup gives one that links their images under that cap, and
these are shifts and twists of the cap at the object, with no maps from the first to the second.

## Main results

* `CautisKamnitzer.linksEnds_turnTransform`
-/

open CategoryTheory Pretriangulated AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace CautisKamnitzer

attribute [local instance] wordOrder

variable (w : Fin 2 → ℤ) {N n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (i : Fin (n + 1))

/-- **A turn back carries a linking arrow at a bubble to one.** -/
theorem linksEnds_turnTransform {s t : ℤ}
    {f : Arrow (DerivedCategory (chartDiagram hn₂ 2 w).Modules)}
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (hX : HasNoNegativeHom X)
    (hb : isBoundedCoherent _ X)
    (h : LinksEnds ((chartDiagram hn 2 w).derivedTwist (-2) ⋙
          shiftFunctor (DerivedCategory (chartDiagram hn 2 w).Modules) (2 : ℤ))
      ((cupTransform w hn₂ hn i).mapArrow.obj f) (((chartDiagram hn 2 w).shiftTwist 1 (-1)).obj X)
      (((chartDiagram hn 2 w).shiftTwist (-1) 1).obj X)) :
    let A := ((chartDiagram hn₂ 2 w).shiftTwist 1 (-1)).obj
      (((chartDiagram hn₂ 2 w).shiftTwist s (t - 1)).obj ((capTransform w hn hn₂ i).obj X))
    let B := ((chartDiagram hn₂ 2 w).shiftTwist (-1) 1).obj
      (((chartDiagram hn₂ 2 w).shiftTwist s (t - 1)).obj ((capTransform w hn hn₂ i).obj X))
    LinksEnds ((chartDiagram hn₂ 2 w).derivedTwist (-2) ⋙
        shiftFunctor (DerivedCategory (chartDiagram hn₂ 2 w).Modules) (2 : ℤ))
      ((kernelTransform w ((shiftTwist _ s t).obj
        (inDegreeZero hn₂ 2 w (capComponentSheaf hn₂ 2 w i)))).mapArrow.obj f) A B ∧
      (∀ u : A ⟶ B, u = 0) ∧
      ∀ u : (shiftFunctor (DerivedCategory (chartDiagram hn₂ 2 w).Modules) (1 : ℤ)).obj A ⟶ B,
        u = 0 := by
  intro A B
  let K := (shiftTwist _ s (t - 1)).obj (capKernel w hn hn₂ i)
  obtain ⟨e⟩ := nonempty_turnTransform_iso w hn hn₂ i (s := s) (sub_add_cancel t 1)
  let g : (kernelTransform w K).obj X ≅
      ((chartDiagram hn₂ 2 w).shiftTwist s (t - 1)).obj ((capTransform w hn hn₂ i).obj X) :=
    fourierMukaiShiftTwistAppIso _ _ _ s (t - 1) X
  have hY : HasNoNegativeHom
      (((chartDiagram hn₂ 2 w).shiftTwist s (t - 1)).obj ((capTransform w hn hn₂ i).obj X)) :=
    (hX.capTransform hn₂ hn i hb).shiftTwist s (t - 1)
  refine ⟨?_, hY.bubble_ends.1, hY.bubble_ends.2⟩
  exact ((h.map (kernelTransform w K)
      ((fourierMukaiObjectTwistShiftIso 2 (-2) (chartDiagram hn 2 w)
        (chartDiagram hn₂ 2 w)).app K)).of_iso
      (((Functor.mapArrowFunctor _ _).mapIso e).app f).symm).of_ends
    ((kernelTransformShiftTwistIso w K 1 (-1)).app X ≪≫ (shiftTwist _ 1 (-1)).mapIso g)
    ((kernelTransformShiftTwistIso w K (-1) 1).app X ≪≫ (shiftTwist _ (-1) 1).mapIso g)

end CautisKamnitzer

end
