import Canon.Bridge.Proofs.DerivedGeometry.ModuleColimits
import Canon.Bridge.Proofs.DerivedGeometry.ModuleExactSquares
import Canon.DerivedGeometry.DG.ModuleFamily.Proofs.DiscreteAlgebra
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Proofs.RestrictionColimits
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.UniversalEvaluation
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# The crystals at the universal point preserve colimits

The modules over the model of `R` are a localisation of semifree modules, and that of complexes
over `H₀` of the model.  So the functor that the crystals at the universal point induce on a
localisation of complexes of modules over the operators is restriction followed by an
equivalence, and preserves small colimits.

## Main results

* `DerivedGeometry.SmoothCrystals.PointModels.isLocalizationAt_toUniversalModules`;
* `DerivedGeometry.SmoothCrystals.PointModels.preservesSmallColimits_of_evalUniversal`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat CobordismGeneral.Localisation

namespace InfinityCat

variable {X Y L D : SSet.{u}}

/-- Of two maps inverse after localising, the second induces the inverse of the equivalence
that the first induces. -/
theorem natEquiv_comp_inverse {i : X ⟶ L} {j : Y ⟶ D} {e : L ⟶ D} {g : D ⟶ L} {r : X ⟶ Y}
    {s : Y ⟶ X} (hne : NatEquiv (i ≫ e) (r ≫ j)) (hge : NatEquiv (𝟙 L) (e ≫ g))
    (hsr : NatEquiv (s ≫ r ≫ j) j) : NatEquiv (j ≫ g) (s ≫ i) := by
  refine natEquiv_trans (natEquiv_comp_right (natEquiv_symm hsr) g) ?_
  rw [Category.assoc, Category.assoc]
  refine natEquiv_comp_left _ ?_
  rw [← Category.assoc]
  refine natEquiv_trans (natEquiv_comp_right (natEquiv_symm hne) g) ?_
  rw [Category.assoc]
  have h := natEquiv_comp_left i (natEquiv_symm hge)
  rwa [Category.comp_id] at h

variable {A B C : Type (u + 1)} [Category.{u} A] [Category.{u} B] [Category.{u} C]

/-- The nerve of a composite of functors, before a map. -/
theorem nerveMap_comp_comp (F : A ⥤ B) (G : B ⥤ C) {Z : SSet.{u + 1}} (h : nerve C ⟶ Z) :
    nerveMap (F ⋙ G) ≫ h = nerveMap F ≫ nerveMap G ≫ h :=
  rfl

/-- Functors inverse up to maps that become invertible are inverse after localising. -/
theorem natEquiv_nerveMap_section {L : SSet.{u + 1}} [Quasicategory L] {j : nerve B ⟶ L}
    {T : MorphismProperty B} (hj : ∀ e, nerveEdges T e → L.IsInvertibleEdge (j.app _ e))
    {S : B ⥤ C} {R : C ⥤ B} (ε : S ⋙ R ⟶ 𝟭 B) (hε : ∀ b, T (ε.app b)) :
    NatEquiv (nerveMap S ≫ nerveMap R ≫ j) j := by
  have h := natEquiv_nerveMap_comp_of_app hj ε hε
  rwa [nerveMap_comp_comp, show nerveMap (𝟭 B) = 𝟙 (nerve B) from rfl, Category.id_comp] at h

/-- A map that agrees on the source with a composite through an inverse is that composite. -/
theorem natEquiv_comp_through {L L' D : SSet.{u + 1}} [Quasicategory L] [Quasicategory D]
    {i : nerve A ⟶ L'} {P : L' ⟶ L} {Λ : nerve C ⟶ L} {j : nerve B ⟶ D} {Φ : L' ⟶ D}
    {g : D ⟶ L} {G : A ⥤ C} {F : A ⥤ B} {S : B ⥤ C}
    (hP : NatEquiv (i ≫ P) (nerveMap G ≫ Λ)) {T : MorphismProperty C}
    (hΛ : ∀ e, nerveEdges T e → L.IsInvertibleEdge (Λ.app _ e)) (η : G ⟶ F ⋙ S)
    (hη : ∀ a, T (η.app a)) (hΦ : NatEquiv (i ≫ Φ) (nerveMap F ≫ j))
    (hg : NatEquiv (j ≫ g) (nerveMap S ≫ Λ)) : NatEquiv (i ≫ P) (i ≫ Φ ≫ g) := by
  refine natEquiv_trans hP (natEquiv_trans (natEquiv_nerveMap_comp_of_app hΛ η hη)
    (natEquiv_symm ?_))
  rw [← Category.assoc, nerveMap_comp_comp]
  refine natEquiv_trans (natEquiv_comp_right hΦ g) ?_
  rw [Category.assoc]
  exact natEquiv_comp_left _ hg

end InfinityCat

namespace DerivedGeometry.SmoothCrystals.PointModels

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] (Q : PointModels k R)

attribute [local instance] functionsModule

/-- The semifree modules over the model of `R`, mapped to the infinity-category of modules. -/
abbrev toUniversalModules :
    nerve (SemifreeModuleCat Q.universalAlg.1.obj) ⟶ moduleCategory Q.universalAlg :=
  nerveMap (moduleFunctor Q.universalAlg) ≫
    CoherentNerve.ofNerve (semifreeModules Q.universalAlg).Obj ≫ toModuleCategory Q.universalAlg

/-- The modules over the model of `R` are a localisation of semifree modules. -/
theorem isLocalizationAt_toUniversalModules :
    IsLocalizationAt
      (nerveEdges (SemifreeModuleCat.quasiIsomorphisms Q.universalAlg.1.obj))
      Q.toUniversalModules := by
  have := quasicategory_moduleCategory Q.universalAlg
  have := quasicategory_semifreeModulesNerve Q.universalAlg
  exact isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_semifreeModules Q.universalAlg)
    (isEquivalence_of_isIso (toModuleCategory Q.universalAlg))

variable [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]
  {Q}

/-- **The crystals at the universal point preserve small colimits after localising.** -/
theorem preservesSmallColimits_of_evalUniversal (hQ : Q.IsResolved) {LA : SSet.{u + 1}}
    [Quasicategory LA]
    {i : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶ LA}
    (hi : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
      (ModuleCat.{u} (differentialOperators k R)) (ComplexShape.up ℤ))) i)
    {P : LA ⟶ moduleCategory Q.universalAlg}
    (hP : NatEquiv (i ≫ P) (crystalSections hQ ≫ Q.evalUniversal)) :
    SSet.PreservesSmallColimits.{u} P := by
  have := quasicategory_moduleCategory Q.universalAlg
  have hΛ := Q.isLocalizationAt_toUniversalModules
  let W := HomologicalComplex.quasiIso
    (ModuleCat.{u} (CommDGAlgCat.zeroHomology Q.universalAlg.1)) (ComplexShape.down ℤ)
  obtain ⟨LB, j, hLB, hj⟩ := InfinityCat.exists_isLocalizationAt (nerveEdges W)
  obtain ⟨e, ⟨_, _, g, hge, heg⟩, hne⟩ := exists_isEquivalence_zeroBaseChange
    deg_universalAlg_eq_bot (homologyVanishes_universalAlg hQ) hΛ hj
  obtain ⟨L, hL, hLc⟩ := exists_preservesSmallColimits_restrictedComplex hQ hi hj
  have hjg : NatEquiv (j ≫ g) (nerveMap (zeroResolution deg_universalAlg_eq_bot) ≫
      Q.toUniversalModules) :=
    natEquiv_comp_inverse hne (natEquiv_of_areNaturallyEquivalent hge)
      (natEquiv_nerveMap_section hj.1 (zeroResolutionCounit deg_universalAlg_eq_bot)
        (quasiIso_zeroResolutionCounit_app deg_universalAlg_eq_bot
          (homologyVanishes_universalAlg hQ)))
  rw [crystalSections_evalUniversal hQ, nerveMap_comp_comp] at hP
  have hiP : NatEquiv (i ≫ P) (i ≫ L ≫ g) :=
    natEquiv_comp_through hP hΛ.1 Q.toRestricted quasiIsomorphisms_toRestricted
      (natEquiv_of_areNaturallyEquivalent hL) hjg
  have hLg : SSet.PreservesSmallColimits.{u} (L ≫ g) :=
    PresentableObj.preservesSmallColimits_comp hLc
      (IsEquivalence.preservesSmallColimits ⟨inferInstance, inferInstance, e, heg.symm, hge.symm⟩)
  refine preservesSmallColimits_of_areNaturallyEquivalent (fun K hK =>
      hasColimitsOfShape_of_isCocomplete
        (fun K hK p => moduleCategory_exists_isColimitCocone Q.universalAlg K hK p) hK) hLg
    (areNaturallyEquivalent_of_natEquiv (natEquiv_symm (natEquiv_of_comp hi inferInstance hiP)))

end DerivedGeometry.SmoothCrystals.PointModels

end
