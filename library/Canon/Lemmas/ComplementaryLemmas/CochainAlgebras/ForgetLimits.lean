import Canon.Lemmas.ComplementaryLemmas.CochainAlgebras.Adjoints
import Canon.Lemmas.ComplementaryLemmas.CochainAlgebras.AlgebraLimits
import Canon.Lemmas.InfinityCat.PreservesLimitsOp

/-!
# The object underlying the cochains

The cochains on a space `X` with coefficients in a commutative algebra `e` are the limit over `X` of
the constant diagram at `e`. The forgetful functor preserves limits, so the underlying object of the
cochains is the limit over `X` of the constant diagram at the underlying object of `e`.

## Main results

* `ComplementaryLemmas.CochainAlgebras.isColimitExtensionOfPoint_of_isLeftAdjoint`
* `ComplementaryLemmas.CochainAlgebras.isColimitExtensionOfPoint_forget`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat InfinityFoundations FoundationalLemmas.SigmaInfinity FurtherNotions.MappingSpectrum

namespace ComplementaryLemmas.CochainAlgebras

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {D D' : SSet.{w + 1}}

/-- A functor that preserves colimits carries the extension of `c` along the point to the extension
of its value at `c`. -/
theorem isColimitExtensionOfPoint_comp {F : infinityCategoryOfSpaces.{w} ⟶ D} {c : D _⦋0⦌}
    (hF : IsColimitExtensionOfPoint F c) {G : D ⟶ D'} (hG : SSet.PreservesSmallColimits.{w} G) :
    IsColimitExtensionOfPoint (F ≫ G) (G.app _ c) := by
  refine ⟨fun K hK p c hc => (hF.1 K hK p c hc).comp (hG K hK _), ?_⟩
  obtain ⟨i⟩ := hF.2
  exact ⟨(SSet.hoFunctor.map G).toFunctor.mapIso i⟩

/-- The functor `X ↦ lim_X e` takes colimits to limits and the point to `e`. -/
theorem isColimitExtensionOfPoint_of_isLeftAdjoint [Quasicategory D]
    {m : D.op ⊗ D ⟶ infinityCategoryOfSpaces.{w}}
    (hm : IsClassifiedBySpaces (SSet.twistedDiagonal D) m) {e : D _⦋0⦌}
    {F : infinityCategoryOfSpaces.{w} ⟶ D.op}
    (hF : IsLeftAdjoint F (lift (𝟙 D.op) (SSet.const e) ≫ m)) :
    IsColimitExtensionOfPoint F (opObjEquiv.symm e) := by
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  have h := IsPullback.of_hasPullback D.twistedDiagonal (lift (𝟙 D.op) (SSet.const e))
  obtain ⟨v, hv, hvi⟩ := exists_isStronglyInitial_target e h
  obtain ⟨v', hv', hvi'⟩ := exists_isStronglyInitial_of_isClassifiedBySpaces
    (isClassifiedBySpaces_comp hm h) hvi
  obtain ⟨a, ha⟩ := exists_isUniversalArrow _ hvi'
  obtain ⟨u, -, -, hu⟩ := id hF
  obtain ⟨b, -, hb⟩ := hu kanComplexNerve.point.{w}
  exact ⟨preservesSmallColimits_of_isLeftAdjoint hF,
    (hv'.trans hv) ▸ vertexIso_of_isUniversalArrow hb ha⟩

/-- **The underlying object of the cochains on a space is the limit over the space of the constant
diagram** at the underlying object of the coefficients. -/
theorem isColimitExtensionOfPoint_forget {V : SSet.{w + 1}} {q : V ⟶ NFin.{w + 1}}
    (hq : IsSymmetricMonoidal q) (hV : HasSmallLimits.{w} (underlying q : SSet.{w + 1}))
    {m : SSet.op (commutativeAlgebras q) ⊗ commutativeAlgebras q ⟶ infinityCategoryOfSpaces.{w}}
    (hm : IsClassifiedBySpaces (SSet.twistedDiagonal (commutativeAlgebras q)) m)
    {e : (commutativeAlgebras q) _⦋0⦌}
    {F : infinityCategoryOfSpaces.{w} ⟶ SSet.op (commutativeAlgebras q)}
    (hF : IsLeftAdjoint F (lift (𝟙 _) (SSet.const e) ≫ m)) :
    IsColimitExtensionOfPoint (F ≫ opFunctor.map (commutativeAlgebraForget q))
      (opObjEquiv.symm ((commutativeAlgebraForget q).app _ e)) := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras q) := quasicategory_commutativeAlgebras
  exact isColimitExtensionOfPoint_comp (isColimitExtensionOfPoint_of_isLeftAdjoint hm hF)
    (preservesSmallColimits_opFunctor_map (preservesSmallLimits_commutativeAlgebraForget hq hV))

end ComplementaryLemmas.CochainAlgebras
