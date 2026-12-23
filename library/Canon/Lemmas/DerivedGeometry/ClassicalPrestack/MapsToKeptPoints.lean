import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.KeepsPoints
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.CoreflectiveAnodyne
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# Maps to a prestack whose points over ordinary algebras are known

Let a map `β` from a prestack in groupoids `Y` on ordinary algebras to a prestack `Z` on animated
algebras keep the points over ordinary algebras.  Then the maps to `Z` from prestacks in groupoids
on ordinary algebras are the composites of `β` with the maps to `Y`.

## Main results

* `DerivedGeometry.ClassicalPrestack.KeepsPoints.exists_toPrestackMap_comp`: the map to `Y`.
* `DerivedGeometry.ClassicalPrestack.KeepsPoints.nonempty_hom`: its uniqueness up to isomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.CatTransfer
open SatakeTheory.DerivedFoundations

noncomputable section

namespace DerivedGeometry.ClassicalPrestack.KeepsPoints

variable {k : Type u} [CommRing k] {V Y : ClassicalPrestack k} {Z : Prestack k}
  {β : Y.toPrestack ⟶ Z}

/-- A map that keeps points is an equivalence over the ordinary algebras. -/
theorem isEquivalenceOver (h : KeepsPoints β) :
    IsEquivalenceOver Y.pointsProjection (classicalPointsProjection Z.obj)
      (toClassicalPoints (Y.toPrestackUnit ≫ β.hom)) :=
  have := animatedAlgebras.quasicategory k
  have hq : leftFibrations (classicalPointsProjection Z.obj) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) isPullback_classicalPoints
      Z.property
  InfinityCat.IsEquivalence.isEquivalenceOver h
    Y.leftFibrations_pointsProjection.isCoCartesianFibration hq.isCoCartesianFibration rfl

/-- **Maps to a prestack whose points are those of `Y`** are maps to `Y`. -/
theorem exists_toPrestackMap_comp (h : KeepsPoints β) (g : V.toPrestack ⟶ Z) :
    ∃ F : V.toBasedCategory ⥤ᵇ Y.toBasedCategory, AreNaturallyEquivalentOver Z.proj
      (Prestack.Hom.points (toPrestackMap F ≫ β)) (Prestack.Hom.points g) := by
  have := animatedAlgebras.quasicategory k
  let e := toClassicalPoints (Y.toPrestackUnit ≫ β.hom)
  obtain ⟨-, r, hr, -, hre⟩ := h.isEquivalenceOver
  let c : V.points ⟶ (classicalPoints Z.obj).left := toClassicalPoints (V.toPrestackUnit ≫ g.hom)
  let F₀ : V.obj ⥤ Y.obj := functorOfNerveMap (c ≫ r)
  have hF₀ : nerveMap F₀ = c ≫ r := nerveMap_functorOfNerveMap _
  let F : V.toBasedCategory ⥤ᵇ Y.toBasedCategory :=
    { toFunctor := F₀
      w := NerveCone.nerveMap_injective ((congrArg (· ≫ Y.pointsProjection) hF₀).trans
        ((Category.assoc _ _ _).trans (congrArg (c ≫ ·) hr))) }
  refine ⟨F, (V.isLocalAlong_toPrestackUnit Z.property).areNaturallyEquivalentOver Z.property
    (f := (toPrestackMap F ≫ β).hom) (f' := g.hom) ?_⟩
  have := Z.property.innerFibration
  have h₁ := (areNaturallyEquivalentOver_comp_left c hre).comp_of_comm (q := Z.obj.hom)
    (classicalPointsInclusion Z.obj).left (animatedAlgebras.ofAlgebraFunctor k)
    isPullback_classicalPoints.w
  have h₂ : (V.toPrestackUnit ≫ (toPrestackMap F ≫ β).hom).left =
      (c ≫ r ≫ e) ≫ (classicalPointsInclusion Z.obj).left := by
    refine (congrArg (· ≫ (classicalPointsInclusion Z.obj).left)
      (toClassicalPoints_toPrestackMap_comp F β)).trans ?_
    exact congrArg (fun x => (x ≫ e) ≫ (classicalPointsInclusion Z.obj).left) hF₀
  rw [h₂]
  exact h₁

/-- **Maps to `Y` that are homotopic as maps to the prestack** are isomorphic. -/
theorem nonempty_hom (h : KeepsPoints β) {F F' : V.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (hF : AreNaturallyEquivalentOver Z.proj (Prestack.Hom.points (toPrestackMap F ≫ β))
      (Prestack.Hom.points (toPrestackMap F' ≫ β))) : Nonempty (F ⟶ F') := by
  have := animatedAlgebras.quasicategory k
  have hp := Y.leftFibrations_pointsProjection
  have hp' := hp.isCoCartesianFibration
  let e := toClassicalPoints (Y.toPrestackUnit ≫ β.hom)
  obtain ⟨-, r, hr, her, -⟩ := h.isEquivalenceOver
  have hpt (G : V.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
      (pointsMap G ≫ e) ≫ (classicalPointsInclusion Z.obj).left =
        V.toPrestackUnit.left ≫ Prestack.Hom.points (toPrestackMap G ≫ β) :=
    congrArg (· ≫ (classicalPointsInclusion Z.obj).left)
      (toClassicalPoints_toPrestackMap_comp G β).symm
  have h₁ : AreNaturallyEquivalentOver (classicalPointsProjection Z.obj) (pointsMap F ≫ e)
      (pointsMap F' ≫ e) := by
    refine areNaturallyEquivalentOver_of_isPullback isPullback_classicalPoints
      Z.property.isCoCartesianFibration ?_ ?_
    · exact (congrArg nerveMap F.w).trans (congrArg nerveMap F'.w).symm
    · rw [hpt, hpt]
      exact areNaturallyEquivalentOver_comp_left _ hF
  have := hp.innerFibration
  have h₂ := areNaturallyEquivalentOver_comp_right (r := Y.pointsProjection) r hr h₁
  have h₃ (G : V.toBasedCategory ⥤ᵇ Y.toBasedCategory) :=
    areNaturallyEquivalentOver_comp_left (pointsMap G) her
  simp only [Category.comp_id, Category.assoc] at h₂ h₃
  obtain ⟨U, U₀, U₁, hU, -⟩ := (areNaturallyEquivalentOver_trans hp' (h₃ F)
    (areNaturallyEquivalentOver_trans hp' h₂
      (areNaturallyEquivalentOver_symm hp' (h₃ F')))).exists_invertibleTransformation
  let α : F.toFunctor ⟶ F'.toFunctor := homotopyTransformation U U₀ U₁
  have hα : Functor.whiskerRight α Y.p = eqToHom (F.w.trans F'.w.symm) := by
    refine nerveHomotopy_injective ?_
    refine ((nerveHomotopy_comp_nerveMap_eq_whiskerRight α Y.p).symm.trans ?_).trans
      (nerveHomotopy_eqToHom (F.w.trans F'.w.symm)).symm
    exact (congrArg (· ≫ nerveMap Y.p) (eq_nerveHomotopy U U₀ U₁)).symm.trans hU
  refine ⟨{ α with isHomLift' := fun a => ?_ }⟩
  refine IsHomLift.of_fac' Y.p _ _ (F.w_obj a) (F'.w_obj a) ?_
  rw [Category.id_comp, eqToHom_trans]
  exact (congrArg (fun t => t.app a) hα).trans (eqToHom_app _ a)

end DerivedGeometry.ClassicalPrestack.KeepsPoints

end
