import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageClosed
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImagePreservation
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.AdjunctionUnit
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Comparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageCompositionHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily
import Canon.Lemmas.LanglandsSatake.DirectImagePreservesHolonomic

/-!
# Extraordinary inverse images and the adjunction of a closed immersion on `Hol`

Over an algebraically closed field of characteristic zero every `f^!` keeps holonomic complexes,
so with duality and the direct images the preservation data of `Hol` are complete, and for closed
immersions `g_* ⊣ g^!` there with invertible unit.

## Main results

* `ClassicalLanglands.ProperComparison.holonomicComplexes_shriekPullback`
* `ClassicalLanglands.ProperComparison.holonomicPreservation`
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.exists_closedAdjunction`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Every extraordinary inverse image keeps bounded complexes with holonomic cohomology.** -/
theorem holonomicComplexes_shriekPullback {X Y : SmoothVariety k} (f : X ⟶ Y) :
    ∀ N, holonomicComplexes Y.obj N →
      holonomicComplexes X.obj ((shriekPullback f.hom).obj N) := fun N hN => by
  refine holonomicComplexes_shriekPullback_of_closed (fun {X Y} _ _ _ _ _ _ g hg N hN => ?_)
    f.hom hN
  let X' : SmoothVariety k := ⟨X, ‹_›, ‹_›, ‹_›⟩
  let Y' : SmoothVariety k := ⟨Y, ‹_›, ‹_›, ‹_›⟩
  let g' : X' ⟶ Y' := ObjectProperty.homMk g
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Y)
  exact holonomicComplexes_derivedInverseImage_of_rightComparison g
    (nonempty_rightComparison g' hg) hN

/-- **Duality, direct and extraordinary inverse images keep holonomic complexes.** -/
theorem holonomicPreservation : HolonomicPreservation.{w} k where
  dual X := holonomicComplexes_duality X.obj
  push {_ Y} f M hM :=
    haveI : Y.obj.left.IsSeparated := ⟨by
      rw [← terminal.comp_from Y.obj.hom]
      infer_instance⟩
    LanglandsSatake.holonomicComplexes_directImage f.hom M hM
  pull := holonomicComplexes_shriekPullback

/-- Along a closed immersion `g_* ⊣ g^!` on holonomic complexes, with invertible unit. -/
theorem HolonomicPreservation.exists_closedAdjunction (P : HolonomicPreservation.{w} k)
    {X Y : SmoothVariety k} (g : X ⟶ Y) (hg : IsClosedImmersion (toSchemeHom g)) :
    ∃ adj : P.holPush g ⊣ P.holPull g, IsIso adj.unit := by
  have := hg
  have : IsClosedImmersion g.hom.left := hg
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Y.obj)
  exact P.exists_holPush_adjunction_of_comparison g (nonempty_rightComparison g hg)

end ClassicalLanglands.ProperComparison

end
