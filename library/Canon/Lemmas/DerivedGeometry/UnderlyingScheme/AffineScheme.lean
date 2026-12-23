import Canon.Lemmas.DerivedGeometry.AnimatedDG.PiZeroAdjunction
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Points
import Canon.Lemmas.DerivedGeometry.SpecRestrictedPoints
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.UnderObjectsAltSlice
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# The scheme underlying the spectrum of an animated algebra

The unit `A → π₀ A` is the first of the maps from `A` to ordinary algebras, so on these the points
of `Spec A` are those of `Spec (π₀ A)`.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_classicalPoints`: the unit, as a strongly initial point.
* `DerivedGeometry.exists_isUnderlyingScheme_spec`: the scheme underlying `Spec A` is `Spec (π₀ A)`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The points of `Spec A` on ordinary algebras have a strongly initial vertex over `π₀ A`. -/
theorem exists_isStronglyInitial_classicalPoints (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ v : (classicalPoints (Prestack.Spec A).obj).left _⦋0⦌, InfinityCat.IsStronglyInitial v ∧
      (classicalPointsAlgebra (Prestack.Spec A).obj).app _ v =
        (animatedAlgebras.piZero k).app _ A := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  obtain ⟨e, -, he⟩ := adj.isUnitTransformation.2.2 A
  obtain ⟨i, hi⟩ := underObjects.exists_iso_altSlice A
  have sq : IsPullback (underObjects.toArrowsUnder (animatedAlgebras.ofAlgebraFunctor k) A ≫ i.hom)
      (underObjects.base (animatedAlgebras.ofAlgebraFunctor k) A) (Prestack.Spec A).proj
      (animatedAlgebras.ofAlgebraFunctor k) :=
    (underObjects.isPullback_toArrowsUnder _ A).of_iso (Iso.refl _) i (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) ((Category.comp_id _).trans hi.symm) (by simp)
  let φ := sq.isoIsPullback _ _
    (isPullback_fibreProduct (Prestack.Spec A).proj (animatedAlgebras.ofAlgebraFunctor k))
  refine ⟨φ.hom.app _ (underObjects.ofEdge e), (isStronglyInitial_app_iff_of_isIso φ.hom _).2
    (underObjects.isStronglyInitial_of_isUniversalArrow he), ?_⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (sq.isoIsPullback_hom_snd _ _
    (isPullback_fibreProduct _ _)) (op ⦋0⦌)) _).trans (underObjects.base_ofEdge e)

/-- The identity of an algebra, as a point of its spectrum. -/
abbrev spectrumIdentity (R : CommAlgCat.{u} k) :
    (schemePointsNerve ((algSpec (CommRingCat.of k)).obj (op R))) _⦋0⦌ :=
  ComposableArrows.mk₀ (Functor.elementsMk
    ((Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj (op R))) R
    (𝟙 _))

/-- It is strongly initial among the points of the spectrum. -/
theorem isStronglyInitial_spectrumIdentity (R : CommAlgCat.{u} k) :
    InfinityCat.IsStronglyInitial (spectrumIdentity R) := by
  let F := (Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj (op R))
  let hf := algSpec.fullyFaithful (R := CommRingCat.of k)
  have h : Limits.IsInitial (Functor.elementsMk F R (𝟙 _) : F.Elements) :=
    Limits.IsInitial.ofUniqueHom
      (fun z => CategoryOfElements.homMk _ _ (hf.preimage z.2).unop
        ((Category.comp_id _).trans (hf.map_preimage z.2)))
      fun z g => CategoryOfElements.ext _ _ _ (Quiver.Hom.op_inj (hf.map_injective
        (((Category.comp_id _).symm.trans g.2).trans (hf.map_preimage z.2).symm)))
  exact InfinityCat.nerve_boundary_extension_of_isInitial h

/-- **The scheme underlying the spectrum of an animated algebra is the spectrum of its `π₀`.** -/
theorem exists_isUnderlyingScheme_spec (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ e, IsUnderlyingScheme (Prestack.Spec A).obj
      ((algSpec (CommRingCat.of k)).obj (op ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1)))) e := by
  obtain ⟨v, hv, hA⟩ := exists_isStronglyInitial_classicalPoints A
  let R : CommAlgCat.{u} k := (animatedAlgebras.piZeroChain A).obj (0 : Fin 1)
  have hp := ClosedSupport.leftFibrations_classicalPointsAlgebra (Prestack.Spec A)
  have hq := leftFibrations_nerveMap_π_small ((Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op R)))
  obtain ⟨e, he, hev⟩ := hq.exists_map_of_isStronglyInitial
    (classicalPointsAlgebra (Prestack.Spec A).obj) hv (spectrumIdentity R)
    ((ComposableArrows.ext₀ rfl : (schemePointsProjection _).app (op ⦋0⦌) (spectrumIdentity R) =
      (animatedAlgebras.piZero k).app _ A).trans hA.symm)
  exact ⟨e, he, SSet.leftFibrations.isEquivalence_of_isStronglyInitial hp hq e he hv
    ((congrArg InfinityCat.IsStronglyInitial hev).mpr (isStronglyInitial_spectrumIdentity R))⟩

end DerivedGeometry

end
