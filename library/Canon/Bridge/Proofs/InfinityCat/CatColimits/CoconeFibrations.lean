import Canon.Bridge.Proofs.InfinityCat.CatLimits.CellInduction
import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.InfinityCat.CatColimits.CoconeFamily
import Canon.Lemmas.InfinityCat.CoherentQuasiHorn
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.KanFibrationIsofibration
import Canon.Lemmas.InfinityCat.Straightening.Point

/-!
# Kan fibrations between families of cocones

The cocones with a fixed apex form Kan complexes, glued from simplices, and their restriction
along a monomorphism of shapes is a Kan fibration, hence an isofibration.

## Main results

* `InfinityCat.isGluedOnSimplices_coconeFamily`, `InfinityCat.kanComplex_coconeFamily`.
* `InfinityCat.fibration_coconeRestrict`.
-/

universe w v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace InfinityCat

variable {K : SSet.{w}} (p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w}) (T : CatObj.{w})

/-- The cocones with a fixed apex are glued on simplices. -/
theorem isGluedOnSimplices_coconeFamily :
    CatLimits.IsGluedOnSimplices (coconeFamily p T) :=
  isSheafOnSimplicesOver_coconeFamily p T

/-- The cocones with a fixed apex form a Kan complex. -/
theorem kanComplex_coconeFamily (C : (Over K)ᵒᵖ) : KanComplex ((coconeFamily p T).obj C) := by
  have : KanComplex (Δ[0] : SSet.{w + 1}) := HigherCat.kanComplex_stdSimplex_zero
  have := Straightening.quasicategory_catInfty.{w}
  have hp : leftFibrations (sliceOver.proj (apexMap T) (overDiagram p C.unop)) :=
    sliceOver.leftFibrations_proj
  have := hp.fibration_of_kanComplex
  exact @CobordismProgram.kanComplex_of_fibration _ _ (sliceOver.proj (apexMap T) (overDiagram p C.unop)) this _

/-- Restriction of cocones along a monomorphism of shapes is a Kan fibration. -/
theorem fibration_coconeRestrict {C D : Over K} (g : C ⟶ D) [Mono g.left] :
    Fibration ((coconeFamily p T).map g.op) := by
  have : ∀ m, Mono ((SSet.uliftFunctor.{w + 1, w}.map g.left).app m) := fun m =>
    (mono_iff_injective _).2 fun a b h => ULift.ext _ _
      ((mono_iff_injective (g.left.app m)).1 inferInstance (congrArg ULift.down h))
  have := NatTrans.mono_of_mono_app (SSet.uliftFunctor.{w + 1, w}.map g.left)
  have : KanComplex (sliceOver (apexMap T) (overDiagram p C)) := kanComplex_coconeFamily p T (op C)
  have := Straightening.quasicategory_catInfty.{w}
  exact (sliceOver.leftFibrations_restrict (π := apexMap T)
    (SSet.uliftFunctor.{w + 1, w}.map g.left) (overDiagram_comp p g)).fibration_of_kanComplex

/-- Restriction of cocones to the boundary of a simplex is an isofibration. -/
theorem isIsofibration_coconeFamily_boundary (n : ℕ) (s : (Δ[n] : SSet.{w}) ⟶ K) :
    IsIsofibration ((coconeFamily p T).map (CatLimits.boundaryOver s).op) := by
  have := kanComplex_coconeFamily p T
  have : Mono (CatLimits.boundaryOver s).left := inferInstanceAs (Mono ∂Δ[n].ι)
  have := fibration_coconeRestrict p T (CatLimits.boundaryOver s)
  exact isIsofibration_of_fibration _

end InfinityCat
