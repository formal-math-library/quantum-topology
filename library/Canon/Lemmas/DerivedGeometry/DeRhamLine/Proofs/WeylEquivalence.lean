import Canon.Bridge.Proofs.DerivedGeometry.ModuleSectionsStable
import Canon.Lemmas.CategoryTheory.CorepresentedFullyFaithful
import Canon.Lemmas.CategoryTheory.Triangulated.LocallySmallGenerated
import Canon.Lemmas.DerivedGeometry.DGModule.UnitBaseChangeComplex
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.CrystalUniversal
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.EvaluationColimits
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.LineComparison
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylDomain
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylGeneratorComplex
import Canon.Lemmas.InfinityCat.DerivedCategory.Proofs.RestrictedFree
import Canon.Lemmas.InfinityCat.EquivalenceOnCompactGenerators
import Canon.Lemmas.InfinityCat.Proofs.RightAdjointSquareColimits
import Canon.Lemmas.InfinityCat.Proofs.StableCoverEquivalence
import Canon.Lemmas.InfinityCat.Stable.Octahedron

/-!
# Complexes of Weyl modules and crystals on the line

The crystal of the free connection is the compact generator that a map out of localised complexes
of Weyl modules, extending the crystals, gives the Weyl algebra, and evaluation at the
tautological point shows that the map is bijective on maps out of it.  So it is an equivalence.

## Main results

* `DerivedGeometry.DeRhamLine.isEquivalence_of_singleSections`: the equivalence.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat CobordismGeneral.Localisation
open CategoryTheory.Triangulated InfinityFoundations
open SSet.Truncated (mapHomotopyCategory)

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- One-sided inverses of endomorphisms of the free Weyl module are inverses. -/
theorem end_comp_eq_id_symm
    (a b : ModuleCat.of (WeylAlgebra k (Fin 1)) (WeylAlgebra k (Fin 1)) ⟶
      ModuleCat.of (WeylAlgebra k (Fin 1)) (WeylAlgebra k (Fin 1)))
    (h : a ≫ b = 𝟙 _) : b ≫ a = 𝟙 _ := by
  have := noZeroDivisors_weylAlgebra k (Fin 1)
  have happ : ∀ (f : ModuleCat.of (WeylAlgebra k (Fin 1)) (WeylAlgebra k (Fin 1)) ⟶
      ModuleCat.of (WeylAlgebra k (Fin 1)) (WeylAlgebra k (Fin 1))) (x : WeylAlgebra k (Fin 1)),
      f.hom x = x * f.hom (1 : WeylAlgebra k (Fin 1)) := fun f x => by
    conv_lhs => rw [← mul_one x]
    exact f.hom.map_smul x 1
  have h1 : a.hom (1 : WeylAlgebra k (Fin 1)) * b.hom (1 : WeylAlgebra k (Fin 1)) = 1 := by
    rw [← happ]
    exact congrArg (fun f : ModuleCat.of (WeylAlgebra k (Fin 1)) (WeylAlgebra k (Fin 1)) ⟶ _ =>
      f.hom (1 : WeylAlgebra k (Fin 1))) h
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change a.hom (b.hom x) = x
  rw [happ a, happ b, mul_assoc, mul_eq_one_symm h1, mul_one]

/-- The unit is a free module at the tautological point. -/
theorem toTautModules_app_unit :
    (toTautModules k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (SemifreeModule.unit (tautAlgebra k).1.obj)) =
      unitObject (tautAlgebra k) := by
  refine Subtype.ext (Subtype.ext ?_)
  refine (NatTrans.comp_app_apply (toTautModules k) (moduleCategoryIncl (tautAlgebra k))
    (op ⦋0⦌) _).symm.trans ?_
  have h : toTautModules k ≫ moduleCategoryIncl (tautAlgebra k) =
      nerveMap (moduleFunctor (tautAlgebra k) ⋙
        CoherentNerve.underlying (semifreeModulesIncl (tautAlgebra k))) ≫
        CoherentNerve.ofNerve (moduleTuples k).Obj := by
    simp only [Category.assoc, toModuleCategory_incl]
    exact congrArg (nerveMap (moduleFunctor (tautAlgebra k)) ≫ ·)
      (CoherentNerve.ofNerve_comp_mapOfEnriched (semifreeModulesIncl (tautAlgebra k)))
  rw [h]
  refine (CoherentNerve.eq_ofNerve_obj_zero _).trans ?_
  exact congrArg tupleVertex rfl

/-- The section of a single module with connection is its crystal. -/
theorem singleSections_app (W : ConnectionModule (lineDerivation k)) :
    (singleSections k).app (op ⦋0⦌) (ComposableArrows.mk₀ W) = crystalSection W := by
  refine Subtype.ext ?_
  change (connectionSections k).app _ _ = (connectionSections k).app _ _
  exact congrArg ((connectionSections k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

variable {LA : SSet.{u + 1}} [Quasicategory LA]
  {i : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶ LA}
  (hi : IsLocalizationAt (nerveEdges (weylQuasiIsos k)) i)
  {E₀ : LA ⟶ lineSections k}
  (hE : NatEquiv ((nerveMap (toWeylComplex k) ≫ i) ≫ E₀) (singleSections k))

include hi hE

/-- A map extending the crystals preserves small colimits. -/
theorem preservesSmallColimits_of_singleSections : SSet.PreservesSmallColimits.{u} E₀ := by
  have := quasicategory_lineSections k
  have := quasicategory_moduleCategory (tautAlgebra k)
  exact preservesSmallColimits_of_comp_conservative
    (fun K hK => hasColimitsOfShape_of_isCocomplete (isCocomplete_lineSections k) hK)
    (isConservative_evalTaut k)
    ((preservesSmallColimits_iff _).2 fun K hK => preservesColimitsOfShape_evalTaut k hK)
    (preservesSmallColimits_of_evalTaut hi (by
      rw [← Category.assoc]; exact natEquiv_comp_right hE (evalTaut k)))

omit hi in
/-- It carries the Weyl algebra to the crystal of the free connection. -/
theorem nonempty_map_free_iso :
    Nonempty ((hoFunctor.map E₀).toFunctor.obj
        ((complexClass i).obj (ModuleCat.freeSingle (WeylAlgebra k (Fin 1)) 0)) ≅
      hoObj (crystalSection (weylGenerator k))) := by
  have := quasicategory_lineSections k
  obtain ⟨θ⟩ := (areNaturallyEquivalent_of_natEquiv hE).nonempty_iso_hoFunctor
  obtain ⟨e⟩ := nonempty_toWeylComplex_weylGenerator_iso k
  rw [hoFunctor.map_comp, hoFunctor.map_comp] at θ
  refine ⟨(hoFunctor.map E₀).toFunctor.mapIso ((complexClass i).mapIso e.symm) ≪≫ ?_⟩
  refine ?_ ≪≫ θ.app (hoObj (ComposableArrows.mk₀ (weylGenerator k))) ≪≫ eqToIso ?_
  · exact Iso.refl _
  · exact congrArg hoObj (singleSections_app (weylGenerator k))

/-- It is bijective on maps out of the Weyl algebra. -/
theorem bijective_map_free (Y : hoFunctor.obj LA) :
    Function.Bijective ((hoFunctor.map E₀).toFunctor.map :
      ((complexClass i).obj (ModuleCat.freeSingle (WeylAlgebra k (Fin 1)) 0) ⟶ Y) → _) := by
  have := quasicategory_lineSections k
  have := quasicategory_moduleCategory (tautAlgebra k)
  obtain ⟨LB, hLB, j, L, e, hj, he, hiL, -, hej, hPe⟩ :=
    exists_tautComparison hi (P := E₀ ≫ evalTaut k) (by
      rw [← Category.assoc]; exact natEquiv_comp_right hE (evalTaut k))
  have := isEquivalence_hoFunctor_map he
  obtain ⟨η, hη⟩ := exists_universal_unit_crystal k
  obtain ⟨c⟩ := nonempty_map_free_iso hE
  obtain ⟨θ⟩ := (areNaturallyEquivalent_of_natEquiv hPe).nonempty_iso_hoFunctor
  obtain ⟨θ'⟩ := (areNaturallyEquivalent_of_natEquiv hej).nonempty_iso_hoFunctor
  obtain ⟨a⟩ := nonempty_zeroBaseChange_unit_iso (R := (tautAlgebra k).1) (deg_tautModel_eq_bot k)
  rw [Category.assoc, hoFunctor.map_comp, hoFunctor.map_comp] at θ
  rw [hoFunctor.map_comp (nerveMap (zeroBaseChange _)) j] at θ'
  obtain ⟨v, hv⟩ := exists_bijective_restrictedFree (tautWeylScalars k) hi hj hiL 0
  have ι : (hoFunctor.map e).toFunctor.obj (hoObj (unitObject (tautAlgebra k))) ≅
      (complexClass j).obj (ModuleCat.freeSingle
        (CommDGAlgCat.zeroHomology (tautAlgebra k).1) 0) :=
    eqToIso (congrArg (fun x => (hoFunctor.map e).toFunctor.obj (hoObj x))
      toTautModules_app_unit.symm) ≪≫
      θ'.app (hoObj (ComposableArrows.mk₀ (SemifreeModule.unit (tautAlgebra k).1.obj))) ≪≫
      eqToIso (congrArg (fun x => hoObj (j.app (op ⦋0⦌) x))
        (ComposableArrows.ext₀ rfl : (nerveMap (zeroBaseChange (deg_tautModel_eq_bot k))).app
          (op ⦋0⦌) (ComposableArrows.mk₀ (SemifreeModule.unit (tautAlgebra k).1.obj)) =
          ComposableArrows.mk₀ ((zeroBaseChange (deg_tautModel_eq_bot k)).obj
            (SemifreeModule.unit (tautAlgebra k).1.obj)))) ≪≫
      (complexClass j).mapIso a
  refine bijective_map_of_corepresented (hoFunctor.map E₀).toFunctor
    (evalTautHo k ⋙ (hoFunctor.map e).toFunctor) θ
    (ι.inv ≫ (hoFunctor.map e).toFunctor.map (η ≫ (evalTautHo k).map c.inv))
    (bijective_comp_map_of_iso (evalTautHo k) (hoFunctor.map e).toFunctor η hη c ι)
    v hv (fun f g hfg => ?_) Y
  obtain ⟨f, rfl⟩ := (bijective_freeClass hi 0).2 f
  obtain ⟨g, rfl⟩ := (bijective_freeClass hi 0).2 g
  refine ((complexClass i).map_comp _ _).symm.trans ?_
  rw [← Functor.map_comp]
  refine (congrArg (fun x => (complexClass i).map ((HomologicalComplex.single _ _ 0).map x))
    (end_comp_eq_id_symm f g ((bijective_freeClass hi 0).1 ?_))).trans ?_
  · dsimp only
    rw [Functor.map_comp, Functor.map_comp, hfg, CategoryTheory.Functor.map_id]
    exact ((complexClass i).map_id _).symm
  · rw [CategoryTheory.Functor.map_id]
    exact (complexClass i).map_id _

/-- **A map extending the crystals from localised complexes of Weyl modules is an equivalence.** -/
theorem isEquivalence_of_singleSections (hLA : IsStableCategory LA)
    (hLAc : SSet.IsCocomplete.{u} LA) [LocallySmall.{u} (hoFunctor.obj LA)] :
    InfinityCat.IsEquivalence E₀ := by
  have hF := preservesSmallColimits_of_singleSections hi hE
  let hD : IsStableCategory (lineSections k) :=
    isStableCategory_moduleSectionsUnderlying (finitePointsMap k) exists_isPresentable_moduleCategory
  let hM := isStableCategory_moduleCategory (tautAlgebra k)
  have := quasicategory_lineSections k
  have := quasicategory_moduleCategory (tautAlgebra k)
  let := hasZeroObject_hoFunctor hLA.exists_zero
  let := hasZeroObject_hoFunctor hD.exists_zero
  let := hasZeroObject_hoFunctor hM.exists_zero
  let := hoPreadditive hLA
  let := hoPreadditive hD
  let := hoPreadditive hM
  let := suspensionHasShift hLA
  let := suspensionHasShift hD
  let := suspensionHasShift hM
  let := additive_shiftFunctor_hoFunctor hLA
  let := additive_shiftFunctor_hoFunctor hD
  let := additive_shiftFunctor_hoFunctor hM
  let := cofiberPretriangulated hLA (suspensionShiftIso hLA)
  let := cofiberPretriangulated hD (suspensionShiftIso hD)
  let := cofiberPretriangulated hM (suspensionShiftIso hM)
  have := isTriangulated_of_isCofiberTriangle hLA (φ := suspensionShiftIso hLA) fun _ => Iff.rfl
  have := isTriangulated_of_isCofiberTriangle hD (φ := suspensionShiftIso hD) fun _ => Iff.rfl
  have hhorn : ∀ d, Small.{u} ((Λ[2, 0] : SSet.{u + 1}).obj d) := fun _ => inferInstance
  obtain ⟨hFs, hFt⟩ := exists_isTriangulated_suspension hLA hD hF
    (hasColimitsOfShape_of_isCocomplete hLAc hhorn)
  obtain ⟨hGs, hGt⟩ := exists_isTriangulated_suspension (F := evalTaut k) hD hM
    ((preservesSmallColimits_iff _).2 fun K hK => preservesColimitsOfShape_evalTaut k hK)
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_lineSections k) hhorn)
  obtain ⟨η, hη⟩ := exists_universal_unit_crystal k
  obtain ⟨c⟩ := nonempty_map_free_iso hE
  obtain ⟨hc, hg⟩ := compact_detecting_of_universal k (suspensionShiftIso hM)
    (η ≫ (evalTautHo k).map c.inv) (fun b => by
      refine (congrArg Function.Bijective (funext fun f => ?_)).mp
        ((hη b).comp (Iso.homCongr c (Iso.refl b)).bijective)
      simp)
  let F := (hoFunctor.map E₀).toFunctor
  let S := (complexClass i).obj (ModuleCat.freeSingle (WeylAlgebra k (Fin 1)) 0)
  have hb : ∀ Y, Function.Bijective fun f : S ⟶ Y => 𝟙 (F.obj S) ≫ F.map f := fun Y => by
    simpa using bijective_map_free hi hE Y
  have : Limits.HasCoproducts.{u} (hoFunctor.obj (lineSections k)) :=
    DiscreteDiagram.hasCoproducts.{u} (C := lineSections k) (isCocomplete_lineSections k)
  have : ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) F :=
    DiscreteDiagram.preservesCoproducts E₀ hLAc fun S' _ =>
      (preservesSmallColimits_iff _).1 hF _ fun _ => small_map (Equiv.refl S')
  obtain ⟨LB, hLB, j, L, e, hj, he, hiL, -, -, hPe⟩ :=
    exists_tautComparison hi (P := E₀ ≫ evalTaut k) (by
      rw [← Category.assoc]; exact natEquiv_comp_right hE (evalTaut k))
  obtain ⟨θ⟩ := (areNaturallyEquivalent_of_natEquiv hPe).nonempty_iso_hoFunctor
  rw [Category.assoc, hoFunctor.map_comp, hoFunctor.map_comp] at θ
  obtain ⟨_, hMp⟩ := exists_isPresentable_moduleCategory (tautAlgebra k)
  have : LocallySmall.{u} (hoFunctor.obj (moduleCategory (tautAlgebra k))) := ⟨fun X Y => by
    obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    exact (hasSmallFillers_of_locallySmall hMp.2.1).small_hom a b⟩
  let T : PUnit.{u + 1} → hoFunctor.obj (lineSections k) := fun _ => F.obj S
  have : ∀ (i' : PUnit.{u + 1}) (n : ℤ) (Y : hoFunctor.obj (lineSections k)),
      Small.{u} ((T i')⟦n⟧ ⟶ Y) := fun _ n Y =>
    small_map (Equiv.ofBijective _ (bijective_shift_comp_map (evalTautHo k)
      (η ≫ (evalTautHo k).map c.inv) (fun b => by
        refine (congrArg Function.Bijective (funext fun f => ?_)).mp
          ((hη b).comp (Iso.homCongr c (Iso.refl b)).bijective)
        simp) n Y))
  have : LocallySmall.{u} (hoFunctor.obj (lineSections k)) :=
    @CompactLocalizing.locallySmall_of_compact_generators _ _ _ _ _ _ _ _ _ _ T this
      (fun _ n J Y f => by
        obtain ⟨s, hs⟩ := hc n Y f
        exact ⟨s, hs.symm.trans ((Preadditive.comp_sum _ f _).trans
          (Finset.sum_congr rfl fun _ _ => (Category.assoc _ _ _).symm))⟩)
      fun X hX => hg X fun n f => hX ⟨⟩ n f
  refine @isEquivalence_of_compact_generators LA (lineSections k) _ _ _
    (inferInstanceAs (HasShift (hoFunctor.obj LA) ℤ))
    (inferInstanceAs (Preadditive (hoFunctor.obj LA)))
    (inferInstanceAs (Limits.HasZeroObject (hoFunctor.obj LA)))
    (inferInstanceAs (∀ n : ℤ, (shiftFunctor (hoFunctor.obj LA) n).Additive))
    (inferInstanceAs (Pretriangulated (hoFunctor.obj LA)))
    (inferInstanceAs (IsTriangulated (hoFunctor.obj LA)))
    (inferInstanceAs (LocallySmall.{u} (hoFunctor.obj LA)))
    (inferInstanceAs (HasShift (hoFunctor.obj (lineSections k)) ℤ))
    (inferInstanceAs (Preadditive (hoFunctor.obj (lineSections k))))
    (inferInstanceAs (Limits.HasZeroObject (hoFunctor.obj (lineSections k))))
    (inferInstanceAs (∀ n : ℤ, (shiftFunctor (hoFunctor.obj (lineSections k)) n).Additive))
    (inferInstanceAs (Pretriangulated (hoFunctor.obj (lineSections k))))
    (inferInstanceAs (IsTriangulated (hoFunctor.obj (lineSections k))))
    (inferInstanceAs (LocallySmall.{u} (hoFunctor.obj (lineSections k)))) E₀ hFs hFt hLAc
    (isCocomplete_lineSections k) (fun K hK => (preservesSmallColimits_iff _).1 hF K hK)
    PUnit.{u + 1} (fun _ => S)
    (fun _ n => factorsFiniteSums_shift_of_universal F (𝟙 _) hb (hc n))
    (fun (X : hoFunctor.obj LA) hX => ?_) (fun _ Y => bijective_map_free hi hE Y) (fun _ n => hc n)
    (fun X hX => hg X fun n f => hX ⟨⟩ n f)
  have hFX : Limits.IsZero (F.obj X) := hg _ fun n g => by
    obtain ⟨f, rfl⟩ := (bijective_shift_comp_map F (𝟙 (F.obj S)) hb n X).2 g
    refine (congrArg (fun h => (shiftFunctor _ n).map (𝟙 (F.obj S)) ≫
      (F.commShiftIso n).inv.app S ≫ F.map h)
      (hX ⟨⟩ n f)).trans ?_
    exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (F.map_zero _ _)).trans Limits.comp_zero)).trans
      Limits.comp_zero
  refine isZero_of_isZero_restricted (tautWeylScalars k) hi hj hiL hLA ?_
  have := isEquivalence_hoFunctor_map he
  let H := (hoFunctor.map e).toFunctor.asEquivalence
  have hGX : Limits.IsZero ((evalTautHo k).obj (F.obj X)) := Functor.map_isZero _ hFX
  exact Limits.IsZero.of_iso (Limits.IsZero.of_full_of_faithful_of_isZero H.inverse _
    (Limits.IsZero.of_iso hGX (H.unitIso.app _).symm)) (θ.app X).symm

end DerivedGeometry.DeRhamLine

end
