import Canon.Lemmas.ComplementaryLemmas.DiscretePoints.OrdinaryAlgebras
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.LiftedPoints
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Classical points of a smooth algebra as dg points of its de Rham prestack

Let `R` be a smooth algebra over a field of characteristic zero.  The de Rham prestack of its
spectrum has over the resolution of an algebra `A` the points of `R` in the reduction of `A`, which
lift to points in `A`.  So the points of `R`, with maps up to nilpotents, are the points of the de
Rham prestack over ordinary algebras.

## Main definitions and results

* `ComplementaryLemmas.toDeRhamPoints R`: classical points as dg points, with `toDeRhamPoints_algebra`;
* `ComplementaryLemmas.exists_isEquivalence_classicalPoints`: they are the points over ordinary algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat DerivedGeometry DerivedGeometry.SmoothCrystals

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k] [CharZero k] (R : Type u) [CommRing R] [Algebra k R]

variable (k) in
/-- The points of an algebra, as a functor. -/
abbrev algebraPoints : CommAlgCat.{u} k ⥤ Type u := coyoneda.obj (op (CommAlgCat.of k R))

/-- A map of algebras is compatible with two points in the reduced components when it is so in the
reductions. -/
theorem reduced_comp_inv {z w : ClassicalPoint k R} (g : z.alg ⟶ w.alg) :
    (z.reduced ≫ (resolvedReductionIso k).inv.app z.alg) ≫ (resolvedReduction k).map g =
        w.reduced ≫ (resolvedReductionIso k).inv.app w.alg ↔
      z.reduced ≫ (CommAlgCat.nilradicalReduction k).map g = w.reduced := by
  rw [Category.assoc, ← (resolvedReductionIso k).inv.naturality, ← Category.assoc]
  exact cancel_mono _

/-- Points of an algebra, in the reduced components of the resolutions. -/
def toResolved : ClassicalPoint k R ⥤ (resolvedReduction k ⋙ algebraPoints k R).Elements where
  obj z := ⟨z.alg, z.reduced ≫ (resolvedReductionIso k).inv.app z.alg⟩
  map g := ⟨CommAlgCat.ofHom g.toAlgHom,
    (reduced_comp_inv R _).2 (ClassicalPoint.reduced_comp g)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The points of a smooth algebra in reductions lift.** -/
theorem isEquivalence_toResolved [Algebra.Smooth k R] :
    (toResolved (k := k) R).IsEquivalence where
  faithful := ⟨fun {z w} g g' h => ClassicalPoint.hom_ext (congrArg (fun f => f.1.hom) h)⟩
  full := ⟨fun {z w} f => ⟨⟨f.1.hom, fun r => mem_nilradical.1 (Ideal.Quotient.eq.1
    (congrArg (fun e => e.hom r) ((reduced_comp_inv R f.1).1 f.2)))⟩, rfl⟩⟩
  essSurj := ⟨fun x => by
    obtain ⟨f, hf⟩ := exists_lift_reduced_point (k := k) (R := R) (A := x.1)
      (x.2 ≫ (resolvedReductionIso k).hom.app x.1).hom
    refine ⟨⟨x.1, f⟩, ⟨eqToIso (congrArg (Sigma.mk x.1) ?_)⟩⟩
    exact (Iso.comp_inv_eq ((resolvedReductionIso k).app x.1)).2 (CommAlgCat.hom_ext hf)⟩

variable (k) in
/-- The spectrum of an algebra, as a prestack in sets. -/
abbrev specPrestack : ClassicalPrestack.{u} k := ClassicalPrestack.ofFunctor (algebraPoints k R)

/-- The points lie over the reduced components of the resolutions. -/
theorem toResolved_pointsProjection :
    nerveMap (toResolved R ⋙ elementsBaseMap (resolvedReduction k) (algebraPoints k R)) ≫
        (specPrestack k R).pointsProjection =
      (PointModels.standard k R).pointAlgebras ≫ ClosedSupport.dgReducedPiZero k := by
  let u : ClassicalPoint k R ⥤ CommAlgCat.{u} k := toResolved R ⋙ CategoryOfElements.π _
  have h : (PointModels.standard k R).pointAlgebras = nerveMap u ≫ resolvedPoints k := rfl
  rw [h, Category.assoc, resolvedPoints_reducedPiZero]
  rfl

/-- **Points of an algebra as dg points of the de Rham prestack of its spectrum.** -/
def toDeRhamPoints :
    nerve (ClassicalPoint k R) ⟶ (Prestack.dgPoints (specPrestack k R).deRham : SSet.{u + 1}) :=
  (ClassicalPrestack.isPullback_classicalPoints (specPrestack k R)).lift
    (nerveMap (toResolved R ⋙ elementsBaseMap (resolvedReduction k) (algebraPoints k R)))
    (PointModels.standard k R).pointAlgebras (toResolved_pointsProjection R)

/-- Their algebras are the standard models. -/
theorem toDeRhamPoints_algebra :
    toDeRhamPoints R ≫ Prestack.dgPoints.algebra (specPrestack k R).deRham =
      (PointModels.standard k R).pointAlgebras :=
  (ClassicalPrestack.isPullback_classicalPoints (specPrestack k R)).lift_snd _ _ _

/-- Their points over ordinary algebras are the given ones. -/
theorem toDeRhamPoints_classicalPoints :
    toDeRhamPoints R ≫ ClassicalPrestack.classicalPoints (specPrestack k R) =
      nerveMap (toResolved R ⋙ elementsBaseMap (resolvedReduction k) (algebraPoints k R)) :=
  (ClassicalPrestack.isPullback_classicalPoints (specPrestack k R)).lift_fst _ _ _

variable (k) in
/-- The animated algebras of the resolutions of ordinary algebras. -/
abbrev resolvedAlgebras : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  resolvedPoints k ≫ toAnimated k

/-- The points of the de Rham prestack over the resolved algebras. -/
theorem isPullback_restrictedPoints :
    IsPullback
      (Prestack.restrictedPoints.point (specPrestack k R).deRham (resolvedAlgebras k) ≫
        (fibreProduct (specPrestack k R).pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫
          fst _ _)
      (Prestack.restrictedPoints.base (specPrestack k R).deRham (resolvedAlgebras k))
      (nerveMap (CategoryOfElements.π (algebraPoints k R))) (nerveMap (resolvedReduction k)) := by
  have h := (isPullback_fibreProduct (specPrestack k R).deRham.proj
    (resolvedAlgebras k)).paste_horiz (isPullback_fibreProduct (specPrestack k R).pointsProjection
      (animatedAlgebras.reducedPiZero k))
  have e : resolvedAlgebras k ≫ animatedAlgebras.reducedPiZero k = nerveMap (resolvedReduction k) :=
    (Category.assoc _ _ _).trans (resolvedPoints_reducedPiZero k)
  rwa [e] at h

/-- Classical points as points of the de Rham prestack over the resolved algebras. -/
theorem exists_isEquivalence_resolvedAlgebras [Algebra.Smooth k R] :
    ∃ θ : nerve (ClassicalPoint k R) ⟶ (Prestack.restrictedPoints (specPrestack k R).deRham
        (resolvedAlgebras k) : SSet.{u + 1}),
      InfinityCat.IsEquivalence θ ∧ θ ≫ Prestack.restrictedPoints.point _ _ =
        toDeRhamPoints R ≫ (Prestack.dgPoints _).ι ≫ fst _ _ := by
  have := isEquivalence_toResolved (k := k) R
  let φ := (isPullback_nerve_elementsBaseMap (resolvedReduction k)
    (algebraPoints k R)).flip.isoIsPullback _ _ (isPullback_restrictedPoints R)
  have hφ₁ := (isPullback_nerve_elementsBaseMap (resolvedReduction k)
    (algebraPoints k R)).flip.isoIsPullback_hom_fst _ _ (isPullback_restrictedPoints R)
  have hφ₂ := (isPullback_nerve_elementsBaseMap (resolvedReduction k)
    (algebraPoints k R)).flip.isoIsPullback_hom_snd _ _ (isPullback_restrictedPoints R)
  refine ⟨nerveMap (toResolved R) ≫ φ.hom, ?_, ?_⟩
  · exact (isEquivalence_nerveMap_of_isEquivalence (toResolved R)).comp
      (isEquivalence_of_isIso φ.hom)
  · refine (isPullback_fibreProduct (specPrestack k R).pointsProjection
      (animatedAlgebras.reducedPiZero k)).hom_ext ?_ ?_
    · exact (congrArg (nerveMap (toResolved R) ≫ ·) hφ₁).trans
        (toDeRhamPoints_classicalPoints R).symm
    · refine (congrArg ((nerveMap (toResolved R) ≫ φ.hom) ≫ ·)
        (Prestack.restrictedPoints.point_proj _ _)).trans ?_
      refine (congrArg (fun e => nerveMap (toResolved R) ≫ e ≫ resolvedAlgebras k) hφ₂).trans ?_
      exact (congrArg (· ≫ toAnimated k) (toDeRhamPoints_algebra R).symm).trans
        (congrArg (toDeRhamPoints R ≫ ·)
          (Prestack.isPullback_dgPoints (specPrestack k R).deRham).w.symm)

/-- **The classical points are the points over ordinary algebras**, up to equivalence. -/
theorem exists_isEquivalence_classicalPoints [Algebra.Smooth k R] :
    ∃ θ : nerve (ClassicalPoint k R) ⟶ (Prestack.restrictedPoints (specPrestack k R).deRham
        (animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}),
      InfinityCat.IsEquivalence θ ∧ AreNaturallyEquivalent
        (θ ≫ Prestack.restrictedPoints.point _ _)
        (toDeRhamPoints R ≫ (Prestack.dgPoints _).ι ≫ fst _ _) := by
  have := animatedAlgebras.quasicategory k
  let Y := (specPrestack k R).deRham
  obtain ⟨θ, hθ, hθ'⟩ := exists_isEquivalence_resolvedAlgebras (k := k) R
  obtain ⟨G, h₀, h₁, hG⟩ := areNaturallyEquivalent_resolvedPoints_toAnimated k
  obtain ⟨e, he, hea⟩ := leftFibrations.exists_isEquivalenceOver_of_invertibleTransformation
    Y.property G h₀ h₁ hG
    (show IsPullback (Prestack.restrictedPoints.point Y (resolvedAlgebras k))
      (Prestack.restrictedPoints.base _ _) Y.proj _ from isPullback_fibreProduct _ _)
    (show IsPullback (Prestack.restrictedPoints.point Y (animatedAlgebras.ofAlgebraFunctor k))
      (Prestack.restrictedPoints.base _ _) Y.proj _ from isPullback_fibreProduct _ _)
  have hl (i : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ animatedAlgebras k) :
      Quasicategory (Prestack.restrictedPoints Y i : SSet.{u + 1}) :=
    have : InnerFibration (Prestack.restrictedPoints.base Y i) :=
      leftFibrations.innerFibration (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (isPullback_fibreProduct Y.proj i) Y.property)
    quasicategory_of_innerFibration (Prestack.restrictedPoints.base Y i)
  have := hl (resolvedAlgebras k)
  have := hl (animatedAlgebras.ofAlgebraFunctor k)
  have : InnerFibration Y.proj := leftFibrations.innerFibration Y.property
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  refine ⟨θ ≫ e, hθ.comp he.isEquivalence, ?_⟩
  rw [← hθ', Category.assoc]
  exact (hea.comp_left θ).symm

/-- **Crystals on a smooth algebra are the sections over its classical points**, if discrete dg
points of its de Rham prestack detect sections of left fibrations. -/
theorem isEquivalence_restrict_toDeRhamPoints [Algebra.Smooth k R]
    {Q : Set ((Prestack.dgPoints (specPrestack k R).deRham : SSet.{u + 1}) _⦋0⦌)}
    (hQ : DetectsSections Q) (hQ' : ∀ y ∈ Q, ∀ i : ℤ, i ≠ 0 → (DGModule.self
      (algebraOf ((Prestack.dgPoints.algebra _).app _ y)).1.obj).HomologyVanishes i) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (specPrestack k R).deRham ▷ NFin.{u + 1}) (toDeRhamPoints R)) :=
  let hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  let ⟨_, hθ, h⟩ := exists_isEquivalence_classicalPoints (k := k) R
  DeRhamLine.isEquivalence_restrict_of_model hT
    (isUniversalMapTo_ofAlgebra (specPrestack k R).deRham hT hQ hQ') hθ h

end ComplementaryLemmas

end
