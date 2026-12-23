import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TorsorFamily
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Canon.Lemmas.DerivedGeometry.QCohUniversalPoints
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible

/-!
# Quasi-coherent sheaves on a classifying stack, over the trivial torsors

The trivial torsors with the resolutions of their algebras are dg points of every prestack under
the classifying prestack, and on a classifying stack restriction of quasi-coherent sheaves to them
is a symmetric monoidal equivalence.

## Main results

* `DerivedGeometry.exists_torsorPoints`: the dg points.
* `DerivedGeometry.exists_restrict_torsorPoints`: restriction to them on a classifying stack.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The resolutions of the trivial torsors are those of their algebras. -/
theorem TrivialTorsors.resolutionsMap_eq :
    TrivialTorsors.resolutionsMap k H =
      nerveMap (ActedFunctor.QuotientPoint.forget (ActedFunctor.point (affineGroupFunctor k H))) ≫
        resolvedPoints k := by
  change nerveMap (TrivialTorsors.resolutions k H ⋙ algebraConstantForms k) ≫
      CoherentNerve.ofNerve (semifreeAlgebras k).Obj =
    nerveMap (ActedFunctor.QuotientPoint.forget (ActedFunctor.point (affineGroupFunctor k H)) ⋙
      resolvedSemifree k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj
  congr 2

/-- The trivial torsors with their resolutions are dg points of a prestack under the classifying
prestack, with the given underlying points up to equivalence. -/
theorem exists_torsorPoints {Z : Prestack k} (η : classifyingPoints k H ⟶ Z.obj) :
    ∃ s : nerve (TrivialTorsors k H) ⟶ (Prestack.dgPoints Z : SSet.{u + 1}),
      s ≫ Prestack.dgPoints.algebra Z = TrivialTorsors.resolutionsMap k H ∧
        AreNaturallyEquivalent (η.left : nerve (TrivialTorsors k H) ⟶ Z.points) (s ≫ (Prestack.dgPoints Z).ι ≫ fst _ _) := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Z.proj := Z.2.innerFibration
  have : Quasicategory Z.points := quasicategory_of_innerFibration Z.proj
  have : Quasicategory (classifyingPoints k H).left :=
    inferInstanceAs (Quasicategory (nerve _))
  have h : AreNaturallyEquivalent (η.left ≫ Z.proj)
      (TrivialTorsors.resolutionsMap k H ≫ toAnimated k) := by
    refine (congrArg₂ AreNaturallyEquivalent (Over.w η) ((congrArg (· ≫ toAnimated k)
      TrivialTorsors.resolutionsMap_eq).trans (Category.assoc _ _ _))).mpr ?_
    exact (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm.comp_left
      (nerveMap (ActedFunctor.QuotientPoint.forget (ActedFunctor.point (affineGroupFunctor k H))))
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := h
  let u₀ : ((⊥ : (classifyingPoints k H).left.Subcomplex) : SSet.{u + 1}) ⊗ Δ[1] ⟶ Z.points :=
    { app := fun d => ↾fun x => (x.1.2 : False).elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => (x.1.2 : False).elim }
  obtain ⟨l, hl, -, hl₀⟩ := leftFibrations.exists_homotopy_lift Z.2
    (⊥ : (classifyingPoints k H).left.Subcomplex).ι Φ u₀ η.left
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => (x.1.2 : False).elim))
    hΦ₀.symm
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => (x.2 : False).elim))
  let r : (classifyingPoints k H).left ⟶ Z.points ⊗ DGAlgebra k :=
    lift (ι₁ ≫ l) (TrivialTorsors.resolutionsMap k H)
  have hr : Subcomplex.range r ≤ Prestack.dgPoints Z := by
    rintro d _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hl).trans hΦ₁)) :
        (ι₁ ≫ l) ≫ Z.proj = TrivialTorsors.resolutionsMap k H ≫ toAnimated k) d) x
  refine ⟨Subcomplex.lift r hr, (Subcomplex.lift_ι_assoc r hr _).trans (lift_snd _ _),
    l, hl₀, ((Subcomplex.lift_ι_assoc r hr _).trans (lift_fst _ _)).symm, fun z => ?_⟩
  have e : Z.proj.app _ (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ l)) =
      SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ Φ) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hl]
  obtain ⟨I⟩ := Z.2.isInvertibleEdge_of_map (e := SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ l))
    ((hΦ z).nonempty_invStruct.map fun I => I.ofEq e.symm)
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- On a classifying stack, quasi-coherent sheaves are the coCartesian sections of the module
family over the resolutions of the trivial torsors, as symmetric monoidal infinity-categories. -/
theorem exists_restrict_torsorPoints (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hM : IsCoCartesianFibration (moduleFamilyProj k)) {X : SSet.{u + 1}}
    {q : X ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}} {j : moduleFamily k ⟶ X}
    (hq : IsCoCartesianFibration q) (hj : InfinityCat.IsEquivalence j)
    (hw : j ≫ q = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1})
    (hdesc : ∀ c : DescentCone k, InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict q (c.cone.hom ▷ NFin.{u + 1} ≫ 𝟙 _) c.inclusion.left))
    {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η) :
    ∃ (s : nerve (TrivialTorsors k H) ⟶ (Prestack.dgPoints Z : SSet.{u + 1}))
      (hs : s ≫ Prestack.dgPoints.algebra Z = TrivialTorsors.resolutionsMap k H),
      AreNaturallyEquivalent (η.left : nerve (TrivialTorsors k H) ⟶ Z.points) (s ≫ (Prestack.dgPoints Z).ι ≫ fst _ _) ∧
        let R : (Prestack.QCohTensor Z : SSet.{u + 1}) ⟶
            (coCartesianSections (moduleFamilyProj k)
              (TrivialTorsors.resolutionsMap k H ▷ NFin.{u + 1}) : SSet.{u + 1}) :=
          coCartesianSectionsRestrictTo (moduleFamilyProj k) s
            ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ NFin.{u + 1}) hs))
        InfinityCat.IsEquivalence R ∧
          IsSymMonFunctor (Prestack.qcohProj Z)
            (coCartesianSectionsProj (moduleFamilyProj k)
              (TrivialTorsors.resolutionsMap k H ▷ NFin.{u + 1})) R := by
  have : Quasicategory (classifyingPoints k H).left :=
    inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory ((DGAlgebra k) ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    (hT.whiskerRight NFin.{u + 1}).1
  obtain ⟨s, hs, hsη⟩ := exists_torsorPoints η
  refine ⟨s, hs, hsη, ?_⟩
  intro R
  have he := isEquivalenceOver_coCartesianSectionsRestrictTo hM s
    ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ NFin.{u + 1}) hs) :
      s ▷ NFin.{u + 1} ≫ Prestack.dgPoints.algebra Z ▷ NFin.{u + 1} =
        TrivialTorsors.resolutionsMap k H ▷ NFin.{u + 1})
    (Prestack.isEquivalence_restrict_universalPoints hT hM hq hj hw hdesc hη s hsη)
  obtain ⟨hp, hc, -⟩ := CatTransfer.exists_inverse_preserving
    hM.isCoCartesianFibration_familiesProj hM.isCoCartesianFibration_familiesProj he
  have := hM.1
  have := quasicategory_coCartesianSections_of_innerFibration (moduleFamilyProj k)
    (Prestack.dgPoints.algebra Z ▷ NFin.{u + 1})
  have := quasicategory_coCartesianSections_of_innerFibration (moduleFamilyProj k)
    (TrivialTorsors.resolutionsMap k H ▷ NFin.{u + 1})
  exact ⟨he.isEquivalence, hp, hc⟩

end DerivedGeometry

end
