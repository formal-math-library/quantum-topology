import Canon.CobordismProgram.InvertibleTheories.Witnesses.PicardFactor
import Canon.HigherCat.PicardCompletion
import Canon.Lemmas.CobordismProgram.Invertible.Postcomp
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.Strictification
import Canon.Lemmas.Links2.GrouplikeGamma.Invertible

/-!
# The maximal Picard subgroupoid is maximal

Symmetric monoidal functors out of a higher Picard groupoid have invertible values, so they are the
symmetric monoidal functors into the maximal Picard subgroupoid of their target.

## Main statements

* `CobordismProgram.isInvertibleTheory_of_isHigherPicardGroupoid`
* `CobordismProgram.isIso_postcomp_inclusion`
-/

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat
open HigherCat.NUpleSimplicialSpace

universe u

namespace CobordismProgram

variable {n : ℕ} {P C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- A symmetric monoidal functor out of a higher Picard groupoid has invertible values. -/
theorem isInvertibleTheory_of_isHigherPicardGroupoid (hP : IsHigherPicardGroupoid P)
    (hC : IsSymmetricMonoidalComplete C) (Z : (symmMonoidalFun P C).Obj) :
    symmMonoidalFun.IsInvertibleTheory Z := by
  have kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K) := fun m K => (hC.2 m).2.1 K.unop
  have kR : ∀ m K, SSet.KanComplex (((symmMonoidalFun.resolution C).obj m).obj K) :=
    fun m K => inferInstance
  have hu := symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app C
  refine ⟨fun x => ?_, fun j hj hjn f => ?_⟩
  · refine (Published2.SegalGamma.isInvertibleObj_iff_of_levelwise
      (symmMonoidalFun.resolutionUnit C) kC kR hu _).1 ?_
    exact Published2.SegalGamma.isInvertibleObj_congr kR
      (symmMonoidalFun.π₀_mk_strictify Z (1 : ℕ) (op (zeroIndex n)) x)
      (isInvertibleObj_app (symmMonoidalFun.strictify Z) (hP.2.1 x))
  · refine (isInvertible_iff_of_isWeakEquivalence (Functor.whiskerRight
      (Functor.curry.map (Functor.whiskerLeft (prodOpEquiv SimplexCategory).inverse
        (Functor.whiskerLeft (cellIndexFunctor j n).op
          ((symmMonoidalFun.resolutionUnit C).app (1 : ℕ)))))
      ((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌))) (fun _ => hu _ _) (fun _ => kC _ _)
      (fun _ => kR _ _) _).1 ?_
    exact (isInvertible_congr_of_π₀_mk_eq (fun _ => kR _ _)
      (symmMonoidalFun.π₀_mk_strictify Z (1 : ℕ)
        (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌))) f)).1
      (isInvertible_app (symmMonoidalFun.strictify Z) (hP.2.2 j hj hjn f))

/-- **The maximal Picard subgroupoid is maximal**: composition with its inclusion is an isomorphism
from the space of symmetric monoidal functors from a higher Picard groupoid `P` into it onto the
space of symmetric monoidal functors from `P` to `C`. -/
theorem isIso_postcomp_inclusion (hP : IsHigherPicardGroupoid P)
    (hC : IsSymmetricMonoidalComplete C) :
    IsIso (coherentNat.postcomp _ (Functor.uncurry.map (picardSubgroupoid.inclusion C)) :
      (symmMonoidalFun P (picardSubgroupoid C)).core ⟶ (symmMonoidalFun P C).core) := by
  have : ∀ Δ, IsIso ((coherentNat.postcomp _
      (Functor.uncurry.map (picardSubgroupoid.inclusion C)) :
        (symmMonoidalFun P (picardSubgroupoid C)).core ⟶ (symmMonoidalFun P C).core).app Δ) := by
    rintro ⟨q⟩
    rw [isIso_iff_bijective]
    exact ⟨postcomp_inclusion_app_injective _, fun Z => (mem_range_postcomp_inclusion_iff hC Z).2
      fun _ => isInvertibleTheory_of_isHigherPicardGroupoid hP hC _⟩
  exact NatIso.isIso_of_isIso_app _

end CobordismProgram
