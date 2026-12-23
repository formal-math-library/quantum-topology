import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SectionsUniversal
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.QCohComparison.LiftedPoints
import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.SectionsOfUniversal

/-!
# Quasi-coherent sheaves are determined at lifted points

When semifree dg algebras model animated algebras and the model of the family of modules has
descent, restriction of quasi-coherent sheaves on the derived stack of a scheme to its lifted
affine points is an equivalence: these map to the affine points by a trivial fibration, compatibly
up to the lifted homotopy with the universal map.

## Main results

* `DerivedGeometry.liftedPoints.areNaturallyEquivalent_target`;
* `DerivedGeometry.liftedPoints.isEquivalence_restrict_toDgPointsAt`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat SSet

noncomputable section

namespace DerivedGeometry.liftedPoints

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  (D : DiscreteHomotopy k) (F : P.FullSubcategory ⥤ Prestack k)
  (η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _) (X : P.FullSubcategory)

/-- The point of the stack of a lifted point is naturally equivalent to that of its affine
point. -/
theorem areNaturallyEquivalent_target :
    AreNaturallyEquivalent
      ((pointwiseLifts.source : (liftsAt D F η X : SSet.{u + 1}) ⟶ _) ≫ (η.app X).left)
      (pointwiseLifts.target : (liftsAt D F η X : SSet.{u + 1}) ⟶ (F.obj X).points) := by
  have := animatedAlgebras.quasicategory k
  have hp : leftFibrations (F.obj X).proj := (F.obj X).property
  have := hp.innerFibration
  have : Quasicategory ((F ⋙ ObjectProperty.ι _).obj X).left :=
    quasicategory_of_innerFibration (F.obj X).proj
  refine ⟨pointwiseLifts.homotopy, pointwiseLifts.ι₀_homotopy, rfl, fun x => ?_⟩
  refine (InfinityCat.isInvertibleEdge_iff_edge _).2 (hp.isInvertibleEdge_of_map ?_)
  have h := (InfinityCat.isInvertibleEdge_iff_edge _).1
    (D.invertible ((pointwiseLifts.source ≫ affinePointAlgebras X).app _ x))
  change (animatedAlgebras k).IsInvertibleEdge ((F.obj X).proj.app _
    (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ pointwiseLifts.homotopy)))
  rw [← SSet.yonedaEquiv_comp, Category.assoc]
  refine Eq.mpr (congrArg (fun z => (animatedAlgebras k).IsInvertibleEdge (yonedaEquiv
    (lift (SSet.const x) (𝟙 Δ[1]) ≫ z))) pointwiseLifts.homotopy_comp) ?_
  rw [lift_whiskerRight_assoc, SSet.const_comp]
  exact h

variable {XM : SSet.{u + 1}} {qM : XM ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}}
  {j : moduleFamily k ⟶ XM}

/-- **Restriction of quasi-coherent sheaves to lifted points is an equivalence.** -/
theorem isEquivalence_restrict_toDgPointsAt (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hM : IsCoCartesianFibration (moduleFamilyProj k)) (hqM : IsCoCartesianFibration qM)
    (hj : InfinityCat.IsEquivalence j)
    (hw : j ≫ qM = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1})
    (hdesc : ∀ c : DescentCone k, InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict qM (c.cone.hom ▷ NFin.{u + 1}) c.inclusion.left))
    (hη : IsUniversalMapTo IsDerivedStack (η.app X)) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (F.obj X) ▷ NFin.{u + 1}) (toDgPointsAt D F η X)) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory ((animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}) :=
    quasicategory_tensorObj _ _
  obtain ⟨hDG, -, -⟩ := id hT
  have := hqM.1
  let Y := F.obj X
  let t : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ Y.points := (Prestack.dgPoints Y).ι ≫ fst _ _
  have ht : InfinityCat.IsEquivalence t := Prestack.isEquivalence_dgPoints_fst hT Y
  let a := toDgPointsAt D F η X
  have hat : a ≫ t = pointwiseLifts.target := by
    rw [← Category.assoc, toDgPointsAt_ι, pair, lift_fst]
  -- the affine points are modelled by the lifted ones
  have : Quasicategory ((affinePointsDiagram P).obj X) :=
    inferInstanceAs (Quasicategory (nerve _))
  have hs : trivialFibrations
      (pointwiseLifts.source : (liftsAt D F η X : SSet.{u + 1}) ⟶ _) :=
    trivialFibrations_source D F η X
  have : Quasicategory (liftsAt D F η X : SSet.{u + 1}) := quasicategory_of_trivialFibrations hs
  have hθ : InfinityCat.IsEquivalence
      (pointwiseLifts.source : (liftsAt D F η X : SSet.{u + 1}) ⟶ _) :=
    isEquivalence_of_trivialFibration _ fun n => hs _ (MorphismProperty.monomorphisms.infer_property
      (∂Δ[n] : (Δ[n] : SSet.{u + 1}).Subcomplex).ι)
  -- the sections of the model
  have hM₁ : InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict qM ((t ≫ Y.proj) ▷ NFin.{u + 1} ≫ 𝟙 _) a) := by
    refine isEquivalence_coCartesianSectionsRestrict_of_isLocalAlong (χ := 𝟙 _) hqM (t ≫ Y.proj) a
      fun z Q => ?_
    let G : Over (animatedAlgebras k : SSet.{u + 1}) :=
      Over.mk (markedFamiliesProj qM (lift (𝟙 _) (SSet.const z) ≫ 𝟙 _) Q)
    have hG : leftFibrations G.hom := leftFibrations_markedFamiliesProj hqM _ Q
    have hloc : IsLocalAlong (η.app X) G :=
      isLocalAlong_markedFamilies_of_isUniversalMapTo hqM _ (fun c => by
        have e := isStablyExtendable_of_isEquivalence_restrict hqM _ _ (hdesc c) z
        rw [lift_whiskerRight, Category.id_comp] at e
        rw [Category.comp_id, comp_lift, Category.comp_id, SSet.comp_const]
        exact e) hη Q
    rw [isLocalAlong_iff_isEquivalence_precomp]
    refine IsEquivalence.of_comp_left (ht.precomp (p := t ≫ Y.proj) rfl hG) ?_
    change InfinityCat.IsEquivalence (mapOver.precomp t (rfl : t ≫ Y.proj = t ≫ Y.proj) G.hom ≫
      mapOver.precomp a (rfl : a ≫ t ≫ Y.proj = a ≫ t ≫ Y.proj) G.hom)
    rw [mapOver.precomp_precomp]
    refine (isEquivalence_precomp_iff_of_transformation
      (hat ▸ areNaturallyEquivalent_target D F η X) hG rfl (Category.assoc _ _ _)).1 ?_
    have := ((isLocalAlong_iff_isEquivalence_precomp _ _).1 hloc).comp
      (hθ.precomp (p := (pointwiseLifts.source ≫ (η.app X).left) ≫ Y.proj)
        (g := ((schemeOrdinaryPoints k).obj X.obj).hom)
        ((congrArg (_ ≫ ·) (Over.w (η.app X)).symm).trans (Category.assoc _ _ _).symm) hG)
    exact (mapOver.precomp_precomp _ _ _ _ _).symm ▸ this
  -- transfer to the family of modules
  have hP := (hT.whiskerRight NFin.{u + 1})
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  let f := Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}
  obtain ⟨Φ, hΦ, hΦι⟩ := exists_isEquivalence_coCartesianSections_postcomp hM hqM hP hj hw f
  obtain ⟨Φ₁, hΦ₁, hΦ₁ι⟩ :=
    exists_isEquivalence_coCartesianSections_postcomp hM hqM hP hj hw (a ▷ NFin.{u + 1} ≫ f)
  have hf : f ≫ toAnimated k ▷ NFin.{u + 1} = (t ≫ Y.proj) ▷ NFin.{u + 1} ≫ 𝟙 _ := by
    rw [Category.comp_id, ← comp_whiskerRight, (Prestack.isPullback_dgPoints Y).w]
  have hr : InfinityCat.IsEquivalence (coCartesianSectionsRestrictTo qM a
      (g := f ≫ toAnimated k ▷ NFin.{u + 1}) (Category.assoc _ _ _).symm) := by
    rw [coCartesianSectionsRestrictTo]
    refine InfinityCat.IsEquivalence.comp ?_
      (isEquivalence_homOfLE_of_eq (Category.assoc _ _ _).symm _)
    rw [hf]
    exact hM₁
  refine InfinityCat.IsEquivalence.of_comp_right hΦ₁ ?_
  have e := coCartesianSectionsRestrictTo_postcomp (p := moduleFamilyProj k) (q := qM) a
    (g := f ≫ toAnimated k ▷ NFin.{u + 1}) (Category.assoc _ _ _).symm (rfl : a ▷ _ ≫ f = _)
    hΦι hΦ₁ι
  rw [coCartesianSectionsRestrictTo, show Subcomplex.homOfLE
      (le_refl (coCartesianSections (moduleFamilyProj k) (a ▷ NFin.{u + 1} ≫ f))) = 𝟙 _ from rfl,
    Category.comp_id] at e
  rw [e]
  exact hΦ.comp hr

end DerivedGeometry.liftedPoints

end
