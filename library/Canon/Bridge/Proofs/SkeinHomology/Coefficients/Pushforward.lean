/-
The free cocompletions of skein categories along inclusions of open subsets.
-/
import Canon.Bridge.Proofs.SkeinHomology.Locality

/-!
# Free cocompletions along inclusions

An inclusion of open subsets gives a cocontinuous linear functor of the linear presheaves on the
skein categories, extending the inclusion of skein categories, and these functors compose.

## Main definitions

* `RibbonGraphB.freePush`: the functor of an inclusion.
* `RibbonGraphB.freePushIso`: it extends the inclusion of skein categories.
* `RibbonGraphB.freePushComp`: the functors compose.

## Main results

* `RibbonGraphB.freePushComp_app`: the comparisons at representables.
-/

open CategoryTheory Limits MonoidalCategory TopologicalSpace
open FactorizationHomology.Bridge
open scoped Manifold ContDiff

attribute [local instance] Canon.PresentableLinearCategory.isLocallyPresentable

noncomputable section

namespace RibbonGraphB

universe w

variable {A : Type w} [SmallCategory A] [MonoidalCategory A] [RightRigidCategory A]
  [BraidedCategory A] [Preadditive A] (k : Type w) [CommRing k] [Linear k A]
  [MonoidalPreadditive A] [MonoidalLinear k A] (θ : 𝟭 A ≅ 𝟭 A)
  {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U V W : Opens M}

/-- The representable presheaves on the skein category of an open subset. -/
abbrev skeinYoneda (U : Opens M) : SkeinCat k θ U ⥤ (freePr k (SkeinCat k θ U)).carrier :=
  Linear.yonedaModule k (SkeinCat k θ U)

theorem exists_freePush (h : U ≤ V) :
    ∃ T : freePr k (SkeinCat k θ U) ⟶ freePr k (SkeinCat k θ V),
      Nonempty (SkeinCat.inclusion k θ h ⋙ skeinYoneda k θ V ≅
        skeinYoneda k θ U ⋙ T.functor) := by
  have := SkeinCat.inclusion_additive k θ h
  have : (SkeinCat.inclusion k θ h).Linear k :=
    { map_smul := fun f r => SkeinCat.inclusion_map_smul k θ _ r f }
  have : (skeinYoneda k θ V).Additive := additive_yonedaModule k (SkeinCat k θ V)
  have : (skeinYoneda k θ V).Linear k := linear_yonedaModule k (SkeinCat k θ V)
  have := hasColimitsOfSize_of_isLocallyPresentable (freePr k (SkeinCat k θ V)).carrier
  obtain ⟨T, hT, ⟨e⟩⟩ := exists_extension_yonedaModule k (SkeinCat k θ U)
    (SkeinCat.inclusion k θ h ⋙ skeinYoneda k θ V)
  exact ⟨@Canon.PresentableLinearCategory.Hom.mk _ _ _ _ T hT.additive hT.linear
    hT.preservesColimits, ⟨e.symm⟩⟩

/-- The functor of free cocompletions of an inclusion. -/
def freePush (h : U ≤ V) : freePr k (SkeinCat k θ U) ⟶ freePr k (SkeinCat k θ V) :=
  (exists_freePush k θ h).choose

/-- The functor of an inclusion extends that of the skein categories. -/
def freePushIso (h : U ≤ V) :
    SkeinCat.inclusion k θ h ⋙ skeinYoneda k θ V ≅ skeinYoneda k θ U ⋙ (freePush k θ h).functor :=
  (exists_freePush k θ h).choose_spec.some

theorem exists_freePushComp (h : U ≤ V) (h' : V ≤ W) (h'' : U ≤ W) :
    ∃ φ : (freePush k θ h'').functor ≅ (freePush k θ h).functor ⋙ (freePush k θ h').functor,
      ∀ x, (freePushIso k θ h').hom.app ((SkeinCat.inclusion k θ h).obj x) ≫
          (freePush k θ h').functor.map ((freePushIso k θ h).hom.app x) =
        (freePushIso k θ h'').hom.app x ≫ φ.hom.app ((skeinYoneda k θ U).obj x) := by
  have : (Canon.linearNerve k (skeinYoneda k θ U)).Full :=
    full_linearNerve_yonedaModule k (SkeinCat k θ U)
  have : (Canon.linearNerve k (skeinYoneda k θ U)).Faithful :=
    faithful_linearNerve_yonedaModule k (SkeinCat k θ U)
  have := (freePush k θ h).linear
  have := (freePush k θ h').linear
  have := (freePush k θ h'').linear
  have := (freePush k θ h).preservesColimits
  have := (freePush k θ h').preservesColimits
  have := (freePush k θ h'').preservesColimits
  obtain ⟨φ, hφ⟩ := exists_iso_of_restriction k (skeinYoneda k θ U)
    (A := (freePush k θ h'').functor)
    (A' := (freePush k θ h).functor ⋙ (freePush k θ h').functor)
    ((freePushIso k θ h'').symm ≪≫
      Functor.isoWhiskerRight (SkeinCat.inclusionIso k θ h h' h'').symm _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (freePushIso k θ h') ≪≫
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (freePushIso k θ h) _ ≪≫ Functor.associator _ _ _)
  refine ⟨φ, fun x => ?_⟩
  rw [hφ x]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
  erw [Iso.hom_inv_id_app_assoc, map_comp_of_eq_id (skeinYoneda k θ W)
    (SkeinCat.inclusionIso_inv_app k θ h h' h'' x)]

/-- The functors of inclusions compose. -/
def freePushComp (h : U ≤ V) (h' : V ≤ W) (h'' : U ≤ W) :
    (freePush k θ h'').functor ≅ (freePush k θ h).functor ⋙ (freePush k θ h').functor :=
  (exists_freePushComp k θ h h' h'').choose

theorem freePushComp_app (h : U ≤ V) (h' : V ≤ W) (h'' : U ≤ W) (x : SkeinCat k θ U) :
    (freePushIso k θ h').hom.app ((SkeinCat.inclusion k θ h).obj x) ≫
        (freePush k θ h').functor.map ((freePushIso k θ h).hom.app x) =
      (freePushIso k θ h'').hom.app x ≫
        (freePushComp k θ h h' h'').hom.app ((skeinYoneda k θ U).obj x) :=
  (exists_freePushComp k θ h h' h'').choose_spec x

end RibbonGraphB

end
