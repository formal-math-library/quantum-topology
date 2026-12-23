import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.RanContractible.InitialConstants
import Canon.Lemmas.DerivedGeometry.RanContractible.MapConstantsEquivalence
import Canon.Lemmas.DerivedGeometry.RanContractible.Proofs.GroundMapsSections
import Canon.Lemmas.DerivedGeometry.RanContractible.Proofs.MapSections
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.FullyFaithfulRepresentatives
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialModels
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps

/-!
# Modules over the ground field inside the coCartesian sections over the points

Restriction of coCartesian sections from all semifree algebras to the resolutions of the points of
a functor is fully faithful, if the functor has only constant natural families and no higher
derived limits: the points with an initial point at the ground field added still detect the
sections from all algebras, and dropping that point is an equivalence on the maps between base
changes of complexes with zero differential.

## Main results

* `DerivedGeometry.RanContractible.isFullyFaithful_restriction_familyAlgebras`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet

noncomputable section

namespace DerivedGeometry.RanContractible

open InfinityCat (sectionsAt NFin)

variable {k : Type u} [CommRing k] [Algebra ℚ k] {J : Type (u + 1)} [Category.{u} J]
  (ι : J ⥤ CommDGAlgCat.{u} k)

/-- A family, with the ground ring added as an initial value. -/
abbrev groundExtension : WithInitial J ⥤ CommDGAlgCat.{u} k :=
  WithInitial.lift ι (fun j => fromGround (ι.obj j)) fun _ _ _ => groundAlgebra_hom_ext _ _

omit [Algebra ℚ k] in
/-- The extended family of semifree algebras is semifree. -/
theorem isSemifree_groundExtension (hι : ∀ j, IsSemifree (ι.obj j)) :
    ∀ j, IsSemifree ((groundExtension ι).obj j) := by
  intro j
  cases j with
  | of j => exact hι j
  | star => exact isSemifree_groundAlgebra k

/-- The family of semifree algebras, as a map to all of them. -/
abbrev familyAlgebras (hι : ∀ j, IsSemifree (ι.obj j)) :
    nerve (ULiftHom.{u + 1} J) ⟶ DGAlgebra k :=
  CoherentNerve.nerveToCoherent (ULiftHom.down ⋙ semifreeFamily ι hι)

/-- The extended family passes through an initial vertex at the ground ring. -/
theorem const_comp_familyAlgebras (hι : ∀ j, IsSemifree (ι.obj j)) :
    (SSet.yonedaEquiv (X := nerve (ULiftHom.{u + 1} (WithInitial J))) (n := ⦋0⦌)).symm
        (nerveEquiv.symm (ULiftHom.objUp WithInitial.star)) ≫
      familyAlgebras (groundExtension ι) (isSemifree_groundExtension ι hι) =
    SSet.yonedaEquiv.symm (algebraVertex (groundSemifree k)) := by
  apply SSet.yonedaEquiv.injective
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans
    (Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
  exact (CoherentNerve.eq_vertexOf_obj _).trans ((congrArg CoherentNerve.vertexOf (by rfl)).trans
    (CoherentNerve.eq_vertexOf_obj (algebraVertex (groundSemifree k))).symm)

variable {k : Type u} [Field k] [Algebra ℚ k]

attribute [local instance 2000] CommRing.toRing Functor.hasLimits_moduleCat_succ

variable {G : Algebras k ⥤ Type u}

/-- **Restriction from all algebras to the resolutions of the points is fully faithful.** -/
theorem isFullyFaithful_restriction_familyAlgebras
    (hq : InfinityCat.IsCoCartesianFibration (moduleFamilyProj k)) (hG : HasConstantFamilies G)
    (a₀ : Points G) [Nontrivial a₀.1.1]
    (hvanish : ∀ (M : ModuleCat.{u + 1} k) (q : ℕ), Subsingleton (Cohomology G M (q + 1)))
    (hrep : ∀ a : (sectionsAt (moduleFamilyProj k) (𝟙 (DGAlgebra k) ▷ NFin.{u + 1}) (NFin.pt 1) :
        SSet.{u + 1}) _⦋0⦌,
      ∃ V : SemifreeModule (groundAlgebra k).obj, (∀ i, V.differential i = 0) ∧
        ∃ a' : (sectionsAt (moduleFamilyProj k) (𝟙 (DGAlgebra k) ▷ NFin.{u + 1}) (NFin.pt 1) :
            SSet.{u + 1}) _⦋0⦌,
          sectionsAt.value _ _ _ a' = baseChangeSection V ∧
            ∃ e : SSet.Edge a' a, InfinityCat.IsInvertibleEdge e)
    (R : (sectionsAt (moduleFamilyProj k) (𝟙 (DGAlgebra k) ▷ NFin.{u + 1}) (NFin.pt 1) :
        SSet.{u + 1}) ⟶
      sectionsAt (moduleFamilyProj k)
        (familyAlgebras (pointResolution G) (isSemifree_pointResolution G) ▷ NFin.{u + 1})
        (NFin.pt 1))
    (hR : nerve (SmallPoints G) ◁ R ≫ sectionsAt.family (moduleFamilyProj k) _ (NFin.pt 1) =
      familyAlgebras (pointResolution G) (isSemifree_pointResolution G) ▷ _ ≫
        sectionsAt.family (moduleFamilyProj k) _ (NFin.pt 1)) :
    InfinityCat.IsFullyFaithful R := by
  let ι := groundExtension (pointResolution G)
  let hι := isSemifree_groundExtension (pointResolution G) (isSemifree_pointResolution G)
  let c := familyAlgebras ι hι
  let P : Points G ⥤ WithInitial (Points G) := WithInitial.incl
  have := hq.1
  have := quasicategory_dgAlgebra k
  have := InfinityCat.innerFibration_familiesProj (q := moduleFamilyProj k)
    (g := 𝟙 (DGAlgebra k) ▷ NFin.{u + 1}) hq.1
  have := InfinityCat.innerFibration_familiesProj (q := moduleFamilyProj k)
    (g := c ▷ NFin.{u + 1}) hq.1
  have := InfinityCat.innerFibration_familiesProj (q := moduleFamilyProj k)
    (g := familyAlgebras (pointResolution G) (isSemifree_pointResolution G) ▷ NFin.{u + 1}) hq.1
  -- from all algebras to the extended family
  obtain ⟨R₁, hR₁⟩ := sectionsAt.exists_restriction (q := moduleFamilyProj k) (t := NFin.pt 1)
    (j := c) (G' := 𝟙 (DGAlgebra k) ▷ NFin.{u + 1}) (G := c ▷ NFin.{u + 1})
    (by rw [← comp_whiskerRight, Category.comp_id])
  have hff₁ : InfinityCat.IsFullyFaithful R₁ := by
    refine sectionsAt.isFullyFaithful_of_restriction
      (by rw [← comp_whiskerRight, Category.comp_id]) hR₁
      (InfinityCat.isFullyFaithful_fibreMap_coCartesianSectionsRestrict hq
        (fun p hp => InfinityCat.isHomotopyEquivalence_restrict_of_leftAnodyne _
          (InfinityCat.sectionArrows.leftAnodyne_vertex_of_isInitial
            (J := ULiftHom.{u + 1} (WithInitial (Points G)))
            (j₀ := ULiftHom.objUp WithInitial.star)
            (IsInitial.ofUniqueHom (fun j => ⟨WithInitial.starInitial.to _⟩)
              fun j f => ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _)))
          ((const_comp_familyAlgebras (pointResolution G) (isSemifree_pointResolution G)).symm ▸
            (isStronglyInitial_groundSemifree k).leftAnodyne) hp) _ _)
  -- from the extended family to the points
  have hc : nerveMap (liftedFunctor P) ≫ c =
      familyAlgebras (pointResolution G) (isSemifree_pointResolution G) := rfl
  have hg : nerveMap (liftedFunctor P) ▷ NFin.{u + 1} ≫ c ▷ NFin.{u + 1} =
      familyAlgebras (pointResolution G) (isSemifree_pointResolution G) ▷ NFin.{u + 1} := by
    rw [← comp_whiskerRight, hc]
  obtain ⟨R₂, hR₂⟩ := sectionsAt.exists_restriction (q := moduleFamilyProj k) (t := NFin.pt 1) hg
  have hRR : R = R₁ ≫ R₂ := sectionsAt.hom_ext (hR.trans (by
    rw [sectionsAt.whiskerLeft_comp_restriction hR₁ hR₂, hc]))
  let S : Set ((sectionsAt (moduleFamilyProj k) (𝟙 (DGAlgebra k) ▷ NFin.{u + 1}) (NFin.pt 1) :
      SSet.{u + 1}) _⦋0⦌) :=
    {a | ∃ V : SemifreeModule (groundAlgebra k).obj, (∀ i, V.differential i = 0) ∧
      sectionsAt.value _ _ _ a = baseChangeSection V}
  refine InfinityCat.isFullyFaithful_of_representatives R S (fun a => ?_) ?_
  · obtain ⟨V, hV, a', ha', he⟩ := hrep a
    exact ⟨a', ⟨V, hV, ha'⟩, he⟩
  rintro a ⟨V, hV, ha⟩ b ⟨W, -, hb⟩
  rw [hRR]
  refine InfinityCat.isHomotopyEquivalence_mapSpaceMap_comp
    (InfinityCat.isFullyFaithful_iff.1 hff₁ a b)
    (sectionsAt.isHomotopyEquivalence_mapSpaceMap_of_restriction hg hR₂ ?_)
  have : IsIso (fromGround (ι.obj WithInitial.star)) := by
    rw [show fromGround (ι.obj WithInitial.star) = 𝟙 (groundAlgebra k) from
      groundAlgebra_hom_ext _ _]
    exact inferInstanceAs (IsIso (𝟙 _))
  refine isHomotopyEquivalence_mapSpaceMap_restrict V W P ι hι hq _ _ ?_ ?_
    (isWeakEquivalence_constantsOver_mapConstants_of_isInitial V W ι WithInitial.starInitial)
    (isWeakEquivalence_constantsOver_mapConstants W hV hG a₀ hvanish)
  · rw [sectionsAt.value_app_of_whiskerLeft_family hR₁ a, ha, familySection_eq]
    rfl
  · rw [sectionsAt.value_app_of_whiskerLeft_family hR₁ b, hb, familySection_eq]
    rfl

end DerivedGeometry.RanContractible

end
