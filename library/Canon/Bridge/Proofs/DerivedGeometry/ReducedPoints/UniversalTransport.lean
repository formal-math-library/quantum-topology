import Canon.DerivedGeometry.DeRham
import Canon.DerivedGeometry.RestrictedPoints
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LeftFibrationTransport
import Canon.Lemmas.InfinityCat.SectionsOfUniversal

/-!
# Universality moves from dg points to points

When semifree dg algebras are a model of animated algebras, the dg points of a prestack are
equivalent to its points, and the discrete algebra of an algebra of finite type is the animated
algebra of its resolution.  So universality of the restriction of the dg points along the
resolutions gives universality of the restriction of the points along the discrete algebras.

## Main results

* `DerivedGeometry.Prestack.isUniversalMapTo_restrictedPoints_of_dgPoints`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat Limits

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Universality moves from dg points to points.** -/
theorem isUniversalMapTo_restrictedPoints_of_dgPoints
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (Y : Prestack k)
    (h : ∀ W : Over (DGAlgebra k), leftFibrations W.hom → IsLocalAlong
      (Over.homMk
          (Limits.pullback.fst (dgPoints.algebra Y) (RanContractible.resolutionPoints k)) :
        Over.mk (Limits.pullback.fst (dgPoints.algebra Y) (RanContractible.resolutionPoints k) ≫
            dgPoints.algebra Y) ⟶
          Over.mk (dgPoints.algebra Y)) W) :
    let fg : ObjectProperty (CommAlgCat.{u} k) := fun B => Algebra.FiniteType k B
    let i := nerveMap fg.ι ≫ animatedAlgebras.ofAlgebraFunctor k
    IsUniversalMapTo (B := animatedAlgebras k) ⊤
      (Over.homMk (restrictedPoints.point Y i) (restrictedPoints.point_proj Y i) :
        Over.mk (restrictedPoints.base Y i ≫ i) ⟶ Over.mk Y.proj) := by
  intro fg i
  have := animatedAlgebras.quasicategory k
  refine ⟨Y.property, trivial, fun G hG _ => (isLocalAlong_iff_isEquivalence_precomp _ _).2 ?_⟩
  -- restriction of maps into `G` along the dg points over the resolutions
  let a := Limits.pullback.fst (dgPoints.algebra Y) (RanContractible.resolutionPoints k)
  let c := dgPoints.algebra Y
  let g := toAnimated k
  let t : (dgPoints Y : SSet.{u + 1}) ⟶ Y.points := (dgPoints Y).ι ≫ fst _ _
  have htq : t ≫ Y.proj = c ≫ g := (isPullback_dgPoints Y).w
  have sqG := IsPullback.of_hasPullback G.hom g
  have ha : InfinityCat.IsEquivalence (mapOver.precomp a (rfl : a ≫ c ≫ g = _) G.hom) := by
    have := ((isLocalAlong_iff_isEquivalence_precomp _ _).1
      (h (Over.mk (Limits.pullback.snd G.hom g))
        (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sqG hG))).iso_comp_iso
      (mapOverIsoOfIsPullback sqG c).symm (mapOverIsoOfIsPullback sqG (a ≫ c))
    erw [Iso.symm_hom, mapOverIsoOfIsPullback_precomp sqG a (rfl : a ≫ c = _),
      Iso.inv_hom_id_assoc] at this
    exact this
  -- the animated algebras of the resolutions are the discrete algebras
  have hJ : AreNaturallyEquivalent i (RanContractible.resolutionPoints k ≫ g) := by
    have := (areNaturallyEquivalent_resolvedPoints_toAnimated k).comp_left (nerveMap fg.ι)
    exact (show AreNaturallyEquivalent (RanContractible.resolutionPoints k ≫ g) i from this).symm
  obtain ⟨K, K₀, K₁, hK⟩ := hJ
  obtain ⟨e, he, hea⟩ := leftFibrations.exists_isEquivalenceOver_of_invertibleTransformation
    Y.property K K₀ K₁ hK
    (show IsPullback (restrictedPoints.point Y i) (restrictedPoints.base Y i) Y.proj i from
      isPullback_fibreProduct Y.proj i)
    ((IsPullback.of_hasPullback c (RanContractible.resolutionPoints k)).paste_horiz
      (isPullback_dgPoints Y))
  have hb : leftFibrations (restrictedPoints.base Y i) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_fibreProduct Y.proj i) Y.property
  have hc : leftFibrations
      (Limits.pullback.snd (dgPoints.algebra Y) (RanContractible.resolutionPoints k)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      ((IsPullback.of_hasPullback c (RanContractible.resolutionPoints k)).paste_horiz
        (isPullback_dgPoints Y)) Y.property
  have := hb.innerFibration
  have := hc.innerFibration
  have : Quasicategory (restrictedPoints Y i : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (restrictedPoints.base Y i)
  have : Quasicategory
      (Limits.pullback (dgPoints.algebra Y) (RanContractible.resolutionPoints k) :
        SSet.{u + 1}) :=
    quasicategory_of_innerFibration
      (Limits.pullback.snd (dgPoints.algebra Y) (RanContractible.resolutionPoints k))
  have hcomp := (((isEquivalence_dgPoints_fst hT Y).precomp htq hG).comp ha).comp
    (he.isEquivalence.precomp (rfl : e ≫ a ≫ c ≫ g = _) hG)
  rw [mapOver.precomp_precomp, mapOver.precomp_precomp] at hcomp
  exact (isEquivalence_precomp_iff_of_transformation hea hG
    (g₁ := e ≫ a ≫ c ≫ g) (restrictedPoints.point_proj Y i)
    (by rw [Category.assoc, Category.assoc]; exact congrArg (e ≫ a ≫ ·) htq)).2 hcomp

end DerivedGeometry.Prestack
