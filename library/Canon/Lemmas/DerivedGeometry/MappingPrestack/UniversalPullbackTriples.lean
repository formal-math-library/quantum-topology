import Canon.Lemmas.DerivedGeometry.MappingPrestack.UniversalPullback
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Recognising the universal map to a pullback

In the situation of the pullback of a universal map, let a simplicial set `D` over the base map to
the triples over `T`, let a map from `T` to `D` give a section of the triples with initial values,
and let `E` map to `D`.  If left fibrations are local along both maps, every map from `E` to
`W ×_S Q` that has the same triples is universal.  With `D` the nerve of a category of triples
this computes a fibre of a stackification as the stackification of a category of points.

## Main results

* `SSet.isUniversalMapTo_pullback_of_triples`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat SSet.ArrowRetraction InfinityCat.mappingFibration

noncomputable section

namespace SSet

variable {B : SSet.{u}} [Quasicategory B] {T W S D E : Over B} {Q : Over S.left}

omit [Quasicategory B] in
/-- Locality from a weak equivalence on mapping complexes. -/
theorem isLocalAlong_of_isWeakEquivalence {X Y V : Over B} (g : X ⟶ Y)
    (hV : leftFibrations V.hom)
    (h : HigherCat.IsWeakEquivalence (mapOver.precomp g.left (Over.w g) V.hom)) :
    IsLocalAlong g V := by
  have := hV.kanComplex_mapOver X.hom
  have := hV.kanComplex_mapOver Y.hom
  rw [isLocalAlong_iff_isEquivalence_precomp]
  exact (isEquivalence_iff_isWeakEquivalence _).2 h

/-- **The universal map to a pullback, through triples.** -/
theorem isUniversalMapTo_pullback_of_triples {P : ObjectProperty (Over B)} {η : T ⟶ W}
    (φ : W ⟶ S) (hφ : leftFibrations φ.left) (hS : leftFibrations S.hom)
    (hQ : leftFibrations Q.hom) (hlS : IsLocalAlong η S)
    (hlM : ∀ V : Over B, leftFibrations V.hom → P V → IsLocalAlong η (relativeMaps Q V))
    (κ : D ⟶ Over.mk (arrowTriples.hom (η.left ≫ φ.left) Q.hom ≫ S.hom))
    (u : T.left ⟶ D.left) (hu : (u ≫ κ.left) ≫ triplePoint (η.left ≫ φ.left) Q.hom = 𝟙 _)
    (hinit : ∀ a, IsInitialOver (triplePoint (η.left ≫ φ.left) Q.hom)
      ((u ≫ κ.left).app _ a))
    (hul : ∀ V : Over B, leftFibrations V.hom →
      IsLocalAlong (Over.homMk u rfl : Over.mk (u ≫ D.hom) ⟶ D) V)
    (c : E ⟶ D) (hcl : ∀ V : Over B, leftFibrations V.hom → IsLocalAlong c V)
    (hP : P (Over.mk (pullback.snd φ.left Q.hom ≫ Q.hom ≫ S.hom)))
    (e : E ⟶ Over.mk (pullback.snd φ.left Q.hom ≫ Q.hom ≫ S.hom))
    (he : c.left ≫ κ.left ≫ arrowTriplesMap η.left (rfl : η.left ≫ φ.left = _) Q.hom =
      e.left ≫ constTriple φ.left Q.hom) :
    IsUniversalMapTo P e := by
  have hWQ : leftFibrations (pullback.snd φ.left Q.hom ≫ Q.hom ≫ S.hom) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback φ.left Q.hom) hφ)
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hQ hS)
  refine ⟨hWQ, hP, fun V hV hPV ↦ ?_⟩
  let TrT : Over B := Over.mk (arrowTriples.hom (η.left ≫ φ.left) Q.hom ≫ S.hom)
  let TrW : Over B := Over.mk (arrowTriples.hom φ.left Q.hom ≫ S.hom)
  let uκ : Over.mk (u ≫ D.hom) ⟶ TrT := (Over.homMk u rfl : Over.mk (u ≫ D.hom) ⟶ D) ≫ κ
  have hκ : IsLocalAlong κ V :=
    IsLocalAlong.of_comp_left (hul V hV)
      (isLocalAlong_of_leftAnodyne uκ (IsInitialOver.leftAnodyne_section hu hinit) hV)
  let j : TrT ⟶ TrW := Over.homMk (arrowTriplesMap η.left (rfl : η.left ≫ φ.left = _) Q.hom) (by
    change _ ≫ arrowTriples.hom φ.left Q.hom ≫ S.hom = _
    rw [← Category.assoc, arrowTriplesMap_hom]
    rfl)
  have hj : IsLocalAlong j V :=
    isLocalAlong_of_isWeakEquivalence j hV
      (hlS.isWeakEquivalence_precomp_triples φ hS hV (hlM V hV hPV))
  let k₀ : Over.mk (pullback.snd φ.left Q.hom ≫ Q.hom ≫ S.hom) ⟶ TrW :=
    Over.homMk (constTriple φ.left Q.hom) (by
      change _ ≫ arrowTriples.hom φ.left Q.hom ≫ S.hom = pullback.snd φ.left Q.hom ≫ Q.hom ≫ S.hom
      rw [← Category.assoc, constTriple_hom, Category.assoc])
  have hk₀ : IsLocalAlong k₀ V := by
    obtain ⟨r, H, hr, her, h₀, h₁, hH⟩ := exists_deformation φ.left Q.hom hφ
    refine isLocalAlong_of_isWeakEquivalence k₀ hV
      (isWeakEquivalence_precomp_of_deformation V.hom _ _ r ?_ her H h₀ h₁ ?_)
    · change r ≫ pullback.snd φ.left Q.hom ≫ Q.hom ≫ S.hom = arrowTriples.hom _ _ ≫ S.hom
      rw [← hr]
      simp only [Category.assoc]
    · change H ≫ arrowTriples.hom φ.left Q.hom ≫ S.hom = fst _ _ ≫ arrowTriples.hom _ _ ≫ S.hom
      rw [← Category.assoc, hH, Category.assoc]
  refine IsLocalAlong.of_comp_right hk₀ ?_
  have hcomp : e ≫ k₀ = c ≫ κ ≫ j := Over.OverMorphism.ext he.symm
  rw [hcomp]
  exact (hcl V hV).comp (hκ.comp hj)

end SSet
