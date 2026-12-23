import Canon.DerivedGeometry.DeRhamPrestack
import Canon.DerivedGeometry.RestrictedPoints
import Canon.Lemmas.ComplementaryLemmas.DiscretePoints.FullPart
import Canon.Lemmas.DerivedGeometry.ClassicalInitial
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.UnitLocus

/-!
# Prestacks determined by their points over ordinary algebras

Let discrete dg points of a prestack `Y` detect sections of left fibrations.  Then `Y` receives
universally its points over ordinary algebras: it is the left Kan extension of its restriction to
them.

## Main results

* `ComplementaryLemmas.isUniversalMapTo_ofAlgebra`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas

open DerivedGeometry.Prestack DerivedGeometry.animatedAlgebras

variable (k : Type u) [CommRing k]

/-- Ordinary algebras, as the discrete objects among the animated ones. -/
theorem exists_isEquivalence_discreteObjects :
    ∃ j : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶
        (InfinityCat.fullSubcomplex (animatedAlgebras k) (discreteAnimatedObjects k) :
          SSet.{u + 1}),
      j ≫ (InfinityCat.fullSubcomplex (animatedAlgebras k) (discreteAnimatedObjects k)).ι =
        ofAlgebraFunctor k ∧ InfinityCat.IsEquivalence j := by
  obtain ⟨J, hJ, hJe⟩ := exists_isEquivalence_toDiscrete k
  let E := InfinityCat.fullSubcomplex (animatedAlgebras k) (discreteAnimatedObjects k)
  let F := InfinityCat.fullSubcomplex (presheafQCat k).obj (discreteVertices k)
  let φ : (E : SSet.{u + 1}) ⟶ F := Subcomplex.lift (E.ι ≫ animatedAlgebras.ι k)
    (range_le_fullSubcomplex _ fun v => (mem_discreteAnimatedObjects_iff k _).1
      ((vertex_mem_fullSubcomplex_iff _).1 v.2))
  let i : (F : SSet.{u + 1}) ⟶ animatedAlgebras k := Subcomplex.homOfLE fun m x hx v => (hx v).1
  let ψ : (F : SSet.{u + 1}) ⟶ E := Subcomplex.lift i
    (range_le_fullSubcomplex _ fun v => (mem_discreteAnimatedObjects_iff k _).2
      ((vertex_mem_fullSubcomplex_iff _).1 v.2))
  have : IsIso ψ := ⟨φ, rfl, rfl⟩
  have : Quasicategory (F : SSet.{u + 1}) := hJe.2.1
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (Subcomplex.ι _))
  exact ⟨J ≫ ψ, (cancel_mono (animatedAlgebras.ι k)).1 hJ, hJe.comp (isEquivalence_of_isIso ψ)⟩

variable {k} (Y : Prestack k)

/-- The points of a prestack over ordinary algebras are its discrete points. -/
theorem exists_isEquivalence_restrictedPoints :
    ∃ m : (restrictedPoints Y (ofAlgebraFunctor k) : SSet.{u + 1}) ⟶
        (InfinityCat.fullSubcomplex Y.points {x | Y.proj.app _ x ∈ discreteAnimatedObjects k} :
          SSet.{u + 1}),
      m ≫ (InfinityCat.fullSubcomplex Y.points _).ι =
        restrictedPoints.point Y (ofAlgebraFunctor k) ∧ InfinityCat.IsEquivalence m := by
  obtain ⟨j, hj, hje⟩ := exists_isEquivalence_discreteObjects k
  obtain ⟨f, hf, sq⟩ := exists_isPullback_fullSubcomplex_preimage Y.proj (discreteAnimatedObjects k)
  have sq' := isPullback_fibreProduct Y.proj (ofAlgebraFunctor k)
  obtain ⟨m, hm, hm'⟩ := sq.exists_lift (restrictedPoints.point Y (ofAlgebraFunctor k))
    (restrictedPoints.base Y (ofAlgebraFunctor k) ≫ j) (sq'.w.trans
      ((congrArg (restrictedPoints.base Y _ ≫ ·) hj.symm).trans (Category.assoc _ _ _).symm))
  have sqm : IsPullback m (restrictedPoints.base Y (ofAlgebraFunctor k)) f j :=
    IsPullback.of_right (by rw [hm, hj]; exact sq') hm' sq
  obtain ⟨-, -, g, -, hg⟩ := id hje
  exact ⟨m, hm, ((leftFibrations.isCoCartesianFibration (MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) sq Y.property)).exists_isEquivalence_lift_of_isPullback sqm hje
      hg.symm).1⟩

/-- **Prestacks determined by their points over ordinary algebras.**  If discrete dg points of a
prestack detect sections of left fibrations, the prestack receives universally its points over
ordinary algebras. -/
theorem isUniversalMapTo_ofAlgebra [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    {Q : Set ((dgPoints Y : SSet.{u + 1}) _⦋0⦌)} (hQ : DetectsSections Q)
    (hQ' : ∀ y ∈ Q, ∀ i : ℤ, i ≠ 0 →
      (DGModule.self (algebraOf ((dgPoints.algebra Y).app _ y)).1.obj).HomologyVanishes i) :
    IsUniversalMapTo (B := animatedAlgebras k) ⊤
      (Over.homMk (restrictedPoints.point Y (ofAlgebraFunctor k))
          (restrictedPoints.point_proj _ _) :
        Over.mk (restrictedPoints.base Y (ofAlgebraFunctor k) ≫ ofAlgebraFunctor k) ⟶
          Over.mk Y.proj) := by
  refine ⟨Y.property, trivial, fun W hW _ => ?_⟩
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Y.proj := leftFibrations.innerFibration Y.property
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨m, hm, hme⟩ := exists_isEquivalence_restrictedPoints Y
  let V : Over Y.points := Over.mk (pullback.snd W.hom Y.proj)
  have hV : leftFibrations V.hom := MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback W.hom Y.proj) hW
  have h := isLocalAlong_fullSubcomplex (P := {x | Y.proj.app _ x ∈ discreteAnimatedObjects k})
    (P' := ((dgPoints Y).ι ≫ fst _ _).app _ '' Q) ?_
    (detectsSections_image (isEquivalence_dgPoints_fst hT Y) hQ) hV
  · have h' : IsLocalOver V (restrictedPoints.point Y (ofAlgebraFunctor k)) (𝟙 Y.points) := by
      rw [← hm]
      exact IsLocalOver.comp (isLocalAlong_of_isEquivalence _ hme hV)
        ((IsLocalOver.iff_of_eq (Category.comp_id _)).2 h)
    refine (IsLocalOver.iff_of_eq (restrictedPoints.point_proj _ _)).1 ?_
    have := isLocalOver_of_pullback Y.proj _ (𝟙 Y.points) h'
    rwa [Category.id_comp] at this
  · rintro _ ⟨y, hy, rfl⟩
    have e : Y.proj.app (op ⦋0⦌) (((dgPoints Y).ι ≫ fst _ _).app _ y) =
        (toAnimated k).app _ ((dgPoints.algebra Y).app _ y) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_dgPoints Y).w (op ⦋0⦌)) y
    have h' := toAnimated_mem_discreteAnimatedObjects (hQ' y hy)
    rw [← e] at h'
    exact h'

end ComplementaryLemmas

end
