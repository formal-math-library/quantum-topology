import Canon.Lemmas.DerivedGeometry.MappingPrestack.BaseChangedDiagram
import Canon.Lemmas.InfinityCat.CommaInitialOverSource

/-!
# Vertices of the base change of a diagram

For a point `s` of `S`, a strongly initial object of `a / (s / S)`, that is a coproduct of `s` and
`a`, gives over every vertex of a diagram with value `a` a triple that is initial over the
diagram.  These are the values of the base change of the diagram at `s`.

## Main results

* `InfinityCat.LeftLocalization.pointTriples.exists_isInitialOver_base`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization.pointTriples

open mappingFibration

variable {S : SSet.{u}} (s : S _⦋0⦌) (K : Over S)

/-- A triple read as an arrow into the end of an arrow out of `s`. -/
abbrev toArrowsInto : pointTriples s K ⟶ pullback (sliceEnd s) (arrowTarget S) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd K.hom (arrowSource S))
    (pullback.condition.trans (Category.assoc _ _ _).symm)

/-- The triples are the arrows into ends of arrows out of `s`, pulled back along the diagram. -/
theorem isPullback_toArrowsInto :
    IsPullback (toArrowsInto s K) (base s K)
      (pullback.snd (sliceEnd s) (arrowTarget S) ≫ arrowSource S) K.hom := by
  have sq : IsPullback (toArrowsInto s K) (pullback.snd _ _)
      (pullback.snd (sliceEnd s) (arrowTarget S)) (pullback.snd K.hom (arrowSource S)) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback (sliceEnd s) (arrowTarget S))
    rw [pullback.lift_fst]
    exact IsPullback.of_hasPullback (sliceEnd s) ((outgoingArrows S).obj K).hom
  exact sq.paste_vert (IsPullback.of_hasPullback K.hom (arrowSource S)).flip

/-- Coproducts with `s` give triples that are initial over the diagram. -/
theorem exists_isInitialOver_base [SSet.Quasicategory S]
    (h : ∀ a : S _⦋0⦌, ∃ u : (underObjects (sliceEnd s) a) _⦋0⦌, IsStronglyInitial u)
    (b : K.left _⦋0⦌) :
    ∃ m : (pointTriples s K) _⦋0⦌, (base s K).app _ m = b ∧ IsInitialOver (base s K) m := by
  obtain ⟨u, hu⟩ := h (K.hom.app _ b)
  let v : (Δ[0] : SSet.{u}) ⟶ pullback (sliceEnd s) (arrowTarget S) :=
    SSet.const u ≫ underToArrowsInto _ _
  have hv : v ≫ pullback.snd _ _ ≫ arrowSource S = SSet.const b ≫ K.hom := by
    have e := congrArg (fun f => f ≫ fst S S) (pullback.condition
      (f := lift (arrowEnd S 0) (arrowEnd S 1)) (g := lift (SSet.const (K.hom.app _ b))
        (sliceEnd s)))
    simp only [Category.assoc, lift_fst, SSet.comp_const] at e
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    refine (congrArg (SSet.const u ≫ ·) ?_).trans (SSet.comp_const _ _)
    refine Eq.trans ?_ e
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ arrowSource S) (pullback.lift_snd _ _ _))
  let l := (isPullback_toArrowsInto s K).lift v (SSet.const b) hv
  refine ⟨SSet.yonedaEquiv l, ?_, isInitialOver_of_isPullback (isPullback_toArrowsInto s K) ?_⟩
  · rw [← SSet.yonedaEquiv_comp, IsPullback.lift_snd, SSet.yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, IsPullback.lift_fst, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]
    exact isInitialOver_source_of_isStronglyInitial _ hu

end InfinityCat.LeftLocalization.pointTriples
