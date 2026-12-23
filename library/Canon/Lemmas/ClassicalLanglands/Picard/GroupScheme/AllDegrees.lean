import Canon.Lemmas.ClassicalLanglands.Picard.Functor.Representable
import Canon.Lemmas.ClassicalLanglands.Picard.RigidifiedKernel
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.DegreeSplit
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# The Picard scheme of a curve

The rigidified Picard functor of a smooth projective curve is represented by the sum of the Picard
schemes of each degree, a smooth group scheme.

See more: Kleiman, *The Picard scheme*, Section 9.4.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.exists_smooth_groupScheme`
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands.Picard.TwoChartCover

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **The Picard scheme of a curve** is a smooth group scheme. -/
theorem exists_smooth_groupScheme (C : TwoChartCover X.hom)
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ (W : Over (Spec (CommRingCat.of k))) (_ : GrpObj W) (_ : Smooth W.hom),
      Nonempty ((rigidifiedPicard x).RepresentableBy W) := by
  choose P r _ _ _ _ hP using fun d => C.exists_picardScheme x (d := d)
  obtain ⟨ρ⟩ := nonempty_representableBy_sigma P x (surjective_app_snd_left x) r
    fun S L q ↦ C.exists_hasFibreDegree_near x L q
  refine ⟨∐ P, GrpObj.ofRepresentableBy _
    (FurtherNotions.RigidifiedPicard.groupFunctor x ⋙ forget₂ CommGrpCat GrpCat) ρ, ?_, ⟨ρ⟩⟩
  have h : (∐ P).hom = (sigmaLeftIso P).hom ≫ Sigma.desc fun d => (P d).hom :=
    (Iso.inv_comp_eq _).1 (Sigma.hom_ext _ _ fun d => by
      rw [Sigma.ι_desc, ← sigmaι_left_sigmaLeftIso_hom_assoc, Iso.hom_inv_id_assoc]
      exact Over.w (Sigma.ι P d))
  have hs (d : ℤ) : Smooth (P d).hom := SmoothOfRelativeDimension.smooth
    (n := (TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1) _
  have : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{u})
  have : Smooth (Sigma.desc fun d => (P d).hom) :=
    IsZariskiLocalAtSource.sigmaDesc (P := @Smooth.{u}) hs
  rw [h]
  infer_instance

end ClassicalLanglands.Picard.TwoChartCover

end
