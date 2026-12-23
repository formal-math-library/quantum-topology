import Canon.Bordism.Higher.BoundaryTheory
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismGeneral.Slices.Proofs.Evaluation
import Canon.CobordismLow.Powers.Proofs.Continuous
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.StrictificationPrecomp

/-!
# Spaces of functors as spaces of coherent transformations

The space of objects of the symmetric monoidal functors out of `A` is, by a natural weak
equivalence, the space of coherent transformations out of the diagram of `A`. So a square made of
a restriction of functors along `ι : B ⟶ A` and of restrictions along maps of diagrams into `A`
and `B` has the comparison map into the homotopy fibre product a weak equivalence as soon as the
square of coherent transformations out of the four diagrams has.

## Main definitions

* `CobordismSingularities.coreToCoherentNat A C`: the comparison.

## Main results

* `CobordismSingularities.isWeakEquivalence_coreSquare`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismSingularities

variable {N : ℕ} (A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} N)
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N)

/-- The space of objects of the functors out of `A`, into the coherent transformations out of
the diagram of `A`. -/
abbrev coreToCoherentNat : (symmMonoidalFun A C).core ⟶
    coherentNat (Functor.uncurry.obj A) (Functor.uncurry.obj C) :=
  coherentNat.precomp (symmMonoidalFun.pointCell A) (Functor.uncurry.obj C)

variable {A B C}

/-- The comparison is a weak equivalence. -/
theorem isWeakEquivalence_coreToCoherentNat
    (hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d)) :
    IsWeakEquivalence (coreToCoherentNat A C) :=
  Bridge.isWeakEquivalence_precomp
    (fun d ↦ have := CobordismLow.isIso_pointCell_app N A d
      isWeakEquivalence_of_isIso _) hK

/-- The restriction of the spaces of objects along a map of sources. -/
abbrev coreRestrict (ι : B ⟶ A) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) :
    (symmMonoidalFun A C).core ⟶ (symmMonoidalFun B C).core :=
  (symmMonoidalFun.precomp ι C).app (op (zeroIndex N))

/-- The comparison commutes with restriction. -/
theorem precomp_coreToCoherentNat (ι : B ⟶ A) :
    coreRestrict ι C ≫ coreToCoherentNat B C =
      coreToCoherentNat A C ≫
        coherentNat.precomp (Functor.uncurry.map ι) (Functor.uncurry.obj C) := by
  refine (coherentNat.precomp_comp _ _ _).symm.trans
    (Eq.trans ?_ (coherentNat.precomp_comp _ _ _))
  exact congrArg (coherentNat.precomp · (Functor.uncurry.obj C))
    (symmMonoidalFun.pointCell_naturality ι)

/-- Replacing the corner and one side of a square of Kan complexes by weakly equivalent ones
keeps the comparison map into the homotopy fibre product a weak equivalence. -/
theorem isWeakEquivalence_lift_replace_side {W W' X X' Y Z : SSet.{0}} [SSet.KanComplex X]
    [SSet.KanComplex X'] [SSet.KanComplex Y] [SSet.KanComplex Z] {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} {w : a ≫ f = b ≫ g} (h : IsWeakEquivalence (hoPullback.lift w))
    {ω : W' ⟶ W} (hω : IsWeakEquivalence ω) {α : X' ⟶ X} (hα : IsWeakEquivalence α)
    {a' : W' ⟶ X'} (e : a' ≫ α = ω ≫ a) (w' : a' ≫ α ≫ f = (ω ≫ b) ≫ g) :
    IsWeakEquivalence (hoPullback.lift w') := by
  have w'' : (a' ≫ α) ≫ f = ((ω ≫ b) ≫ 𝟙 Y) ≫ g := by
    rw [Category.comp_id, Category.assoc, w']
  refine (isWeakEquivalence_hoPullback_lift_comp_iff hα (isWeakEquivalence_id Y)
    (isWeakEquivalence_id Z) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) w' w'').1 ?_
  have hw : (ω ≫ a) ≫ f = (ω ≫ b) ≫ g := by rw [Category.assoc, w, Category.assoc]
  rw [hoPullback.lift_congr w'' e (Category.comp_id _)]
  exact (hoPullback.comp_lift (w := w) ω).symm ▸ hω.comp h

/-- **A square with two spaces of functors.** Let `ι : B ⟶ A` be a map and `t : S ⟶ B`,
`l : S ⟶ T`, `b : T ⟶ A` a commutative square with it. If the square of coherent transformations
maps by a weak equivalence into the homotopy fibre product, so does the space of objects of the
functors out of `A`, by restriction along `ι` and along `b`. -/
theorem isWeakEquivalence_coreSquare
    (hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d))
    {S T : CobordismLow.Local.Diagram N} (ι : B ⟶ A) {t : S ⟶ Functor.uncurry.obj B}
    {l : S ⟶ T} {b : T ⟶ Functor.uncurry.obj A}
    {w : coherentNat.precomp (Functor.uncurry.map ι) (Functor.uncurry.obj C) ≫
        coherentNat.precomp t (Functor.uncurry.obj C) =
      coherentNat.precomp b (Functor.uncurry.obj C) ≫
        coherentNat.precomp l (Functor.uncurry.obj C)}
    (h : IsWeakEquivalence (hoPullback.lift w))
    (w' : coreRestrict ι C ≫
        coreToCoherentNat B C ≫ coherentNat.precomp t (Functor.uncurry.obj C) =
      (coreToCoherentNat A C ≫ coherentNat.precomp b (Functor.uncurry.obj C)) ≫
        coherentNat.precomp l (Functor.uncurry.obj C)) :
    IsWeakEquivalence (hoPullback.lift w') :=
  have := Bridge.kanComplex_coherentNat (Functor.uncurry.obj B) hK
  have := Bridge.kanComplex_coherentNat S hK
  have := Bridge.kanComplex_coherentNat T hK
  have : SSet.KanComplex (symmMonoidalFun B C).core := Bridge.kanComplex_coherentNat _ hK
  isWeakEquivalence_lift_replace_side h (isWeakEquivalence_coreToCoherentNat hK)
    (isWeakEquivalence_coreToCoherentNat hK) (precomp_coreToCoherentNat ι) w'

end CobordismSingularities
