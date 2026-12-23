import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleUnitGenerated
import Canon.DerivedGeometry.DG.ModuleMaps
import Canon.Lemmas.CategoryTheory.Triangulated.CorepresentedCompact
import Canon.Lemmas.DerivedGeometry.DG.Proofs.ModuleSectionsValues
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ClassifiedPoints
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.UnitSection
import Canon.Lemmas.DerivedGeometry.DGModule.UnitHomology
import Canon.Lemmas.InfinityCat.ConservativeHo
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts

/-!
# Evaluation at the tautological point

The points of finite type under the tautological point have it as initial object, so their
sections are the modules over the resolution of the polynomials, the unit section being the unit.
Every point of finite type receives a map from the tautological point, so the value there is
conservative on sections over all points of finite type, and it preserves small colimits.  Hence a
section with a universal arrow from the unit to its value at the tautological point is compact and
detects zero objects.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.evalTaut k`, `evalUnder k`: the values at the tautological point;
* `DerivedGeometry.DeRhamLine.isEquivalence_evalUnder`;
* `DerivedGeometry.DeRhamLine.restrictUnder_evalUnder`;
* `DerivedGeometry.DeRhamLine.evalUnder_rankOneSection`;
* `DerivedGeometry.DeRhamLine.isConservative_evalTaut`, `preservesColimitsOfShape_evalTaut`;
* `DerivedGeometry.DeRhamLine.compact_detecting_of_universal`: compact generators of sections.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick InfinityFoundations

namespace DerivedGeometry.DeRhamLine

variable (k : Type u) [Field k] [CharZero k]

/-- The resolution of the polynomials, as the algebra of the tautological point. -/
abbrev tautAlgebra : {A : CommDGAlgCat.{u} k // IsSemifree A} :=
  (pointsModel k).obj (LinePoint.taut k)

/-- The tautological point, among the points under it. -/
abbrev underTautVertex : (nerve (UnderTaut k)) _⦋0⦌ :=
  nerveEquiv.symm (Under.mk (𝟙 (finiteTaut k)))

omit [CharZero k] in
/-- The tautological point is initial among the points under it. -/
theorem isStronglyInitial_underTautVertex : IsStronglyInitial (underTautVertex k) :=
  fun n σ hσ => nerve_boundary_extension_of_isInitial Under.mkIdInitial n σ hσ

/-- The algebra of the tautological point. -/
theorem finitePointsMap_app_finiteTautVertex :
    (finitePointsMap k).app _ (finiteTautVertex k) = algebraVertex (tautAlgebra k) :=
  congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- The algebra of the tautological point under itself. -/
theorem underMap_app_underTautVertex :
    (underMap k).app _ (underTautVertex k) = algebraVertex (tautAlgebra k) :=
  congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- The value of sections over the points of finite type at the tautological point. -/
def evalTaut : lineSections k ⟶ moduleCategory (tautAlgebra k) :=
  moduleSectionsValueAt (finitePointsMap k) (finiteTautVertex k)
    (finitePointsMap_app_finiteTautVertex k)

/-- The value of sections over the points under the tautological point at that point. -/
def evalUnder : underSections k ⟶ moduleCategory (tautAlgebra k) :=
  moduleSectionsValueAt (underMap k) (underTautVertex k) (underMap_app_underTautVertex k)

/-- The value is that of the family. -/
theorem evalTaut_incl :
    evalTaut k ≫ moduleCategoryIncl (tautAlgebra k) =
      lift (SSet.const (finiteTautVertex k)) (𝟙 _) ≫
        sectionsAt.family (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) := by
  rw [evalTaut, moduleSectionsValueAt_ι]
  rfl

/-- The value is that of the family. -/
theorem evalUnder_incl :
    evalUnder k ≫ moduleCategoryIncl (tautAlgebra k) =
      lift (SSet.const (underTautVertex k)) (𝟙 _) ≫
        sectionsAt.family (moduleFamilyProj k) (underMap k ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) := by
  rw [evalUnder, moduleSectionsValueAt_ι]
  rfl

/-- **Sections over the points under the tautological point are modules over the resolution of
the polynomials.** -/
theorem isEquivalence_evalUnder : InfinityCat.IsEquivalence (evalUnder k) :=
  isEquivalence_moduleSectionsValueAt _ (isStronglyInitial_underTautVertex k) _

/-- The value of a restricted section at the tautological point is its value there. -/
theorem restrictUnder_evalUnder : restrictUnder k ≫ evalUnder k = evalTaut k := by
  rw [← cancel_mono (moduleCategoryIncl (tautAlgebra k)), Category.assoc, evalUnder_incl,
    evalTaut_incl, comp_lift_assoc, SSet.comp_const, Category.comp_id]
  have h : lift (SSet.const (underTautVertex k)) (restrictUnder k) =
      lift (SSet.const (underTautVertex k)) (𝟙 _) ≫ nerve (UnderTaut k) ◁ restrictUnder k := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [h, Category.assoc, whiskerLeft_restrictUnder, ← Category.assoc, lift_whiskerRight,
    SSet.const_comp]
  exact congrArg (fun v => lift (SSet.const v) (𝟙 _) ≫ _) (ComposableArrows.ext₀ rfl)

omit [CharZero k] in
/-- Every point of finite type receives a map from the tautological point. -/
theorem nonempty_edge_finiteTautVertex (b : (nerve (finitePoints k).FullSubcategory) _⦋0⦌) :
    Nonempty (Edge (finiteTautVertex k) b) := by
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective b
  exact ⟨nerve.edgeMk (ObjectProperty.homMk (LinePoint.ofTaut y.obj (coord k y.obj.alg)
    (by rw [sub_self]; exact .zero)) : finiteTaut k ⟶ y)⟩

/-- **The value at the tautological point is conservative.** -/
theorem isConservative_evalTaut : IsConservative (evalTaut k) :=
  isConservative_moduleSectionsValueAt _ (nonempty_edge_finiteTautVertex k) _

/-- Sections over the points of finite type have small colimits. -/
theorem isCocomplete_lineSections : SSet.IsCocomplete.{u} (lineSections k) :=
  isCocomplete_moduleSectionsUnderlying (finitePointsMap k) exists_isPresentable_moduleCategory

/-- **The value at the tautological point preserves small colimits.** -/
theorem preservesColimitsOfShape_evalTaut {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n)) :
    PreservesColimitsOfShape L (evalTaut k) :=
  preservesColimitsOfShape_moduleSectionsValueAt _ exists_isPresentable_moduleCategory _ _ hL

/-- Base changes of the free module of rank one to itself are the unit. -/
theorem baseChange_rankOne
    (φ : (tautAlgebra k).1.obj ⟶ (tautAlgebra k).1.obj) :
    (rankOneModule k).baseChange φ = SemifreeModule.unit (tautAlgebra k).1.obj := by
  have h : ∀ i : PUnit.{u + 1}, (0 : PUnit.{u + 1} →₀ (tautAlgebra k).1.obj.carrier).mapRange
      φ.toAlgHom (map_zero _) = 0 := fun _ => Finsupp.mapRange_zero
  simp only [SemifreeModule.baseChange, SemifreeModule.free]
  congr 1
  exact funext h

/-- **The unit section is the unit at the tautological point.** -/
theorem evalUnder_rankOneSection :
    (evalUnder k).app _ (rankOneSection k) = unitObject (tautAlgebra k) := by
  have key : ∀ x y : (moduleCategory (tautAlgebra k)) _⦋0⦌,
      (moduleCategoryIncl (tautAlgebra k)).app _ x = (moduleCategoryIncl (tautAlgebra k)).app _ y →
        x = y := fun _ _ h => Subtype.ext (Subtype.ext h)
  refine key _ _ ?_
  rw [← NatTrans.comp_app_apply, evalUnder_incl]
  let F := sectionsAt.family (moduleFamilyProj k) (underMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)
  rw [NatTrans.comp_app_apply]
  have e : (lift (SSet.const (underTautVertex k)) (𝟙 (underSections k))).app (op ⦋0⦌)
      (rankOneSection k) = (lift (𝟙 (nerve (UnderTaut k))) (SSet.const (rankOneSection k))).app
        (op ⦋0⦌) (underTautVertex k) :=
    Prod.ext (const_app_zero (underTautVertex k) (rankOneSection k))
      (const_app_zero (rankOneSection k) (underTautVertex k)).symm
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (value_rankOneSection k) (op ⦋0⦌))
    (underTautVertex k)
  rw [NatTrans.comp_app_apply] at h
  refine (congrArg (F.app (op ⦋0⦌)) e).trans (h.trans ?_)
  refine (CoherentNerve.eq_ofNerve_obj_zero _).trans ?_
  refine congrArg tupleVertex ?_
  refine congrArg (fun M => (⟨tautAlgebra k, FinPtd.of 1, fun _ => M⟩ : SemifreeTuple k)) ?_
  exact baseChange_rankOne k _

/-- The sections over the points of finite type form a quasicategory. -/
theorem quasicategory_lineSections : Quasicategory (lineSections k) :=
  (isStableCategory_moduleSectionsUnderlying (finitePointsMap k)
    exists_isPresentable_moduleCategory).quasicategory

/-- The value at the tautological point, on homotopy categories. -/
abbrev evalTautHo : hoFunctor.obj (lineSections k) ⥤
    hoFunctor.obj (moduleCategory (tautAlgebra k)) :=
  (hoFunctor.map (evalTaut k)).toFunctor

/-- On homotopy categories the value at the tautological point is conservative. -/
theorem reflectsIsomorphisms_evalTautHo : (evalTautHo k).ReflectsIsomorphisms := by
  have := quasicategory_lineSections k
  have := quasicategory_moduleCategory (tautAlgebra k)
  exact (isConservative_evalTaut k).reflectsIsomorphisms_hoFunctor

/-- On homotopy categories the value at the tautological point preserves coproducts. -/
theorem preservesCoproducts_evalTautHo (J : Type u) :
    Limits.PreservesColimitsOfShape (Discrete J) (evalTautHo k) := by
  have := quasicategory_lineSections k
  have := quasicategory_moduleCategory (tautAlgebra k)
  exact DiscreteDiagram.preservesCoproducts (evalTaut k) (isCocomplete_lineSections k)
    (fun _ hS => preservesColimitsOfShape_evalTaut k fun _ => hS) J

/-- The homotopy category of modules over the resolution of the polynomials has coproducts. -/
theorem hasCoproducts_moduleCategory_taut :
    Limits.HasCoproducts.{u} (hoFunctor.obj (moduleCategory (tautAlgebra k))) := by
  have := quasicategory_moduleCategory (tautAlgebra k)
  let _ : Algebra ℚ k := DivisionRing.toRatAlgebra
  exact DiscreteDiagram.hasCoproducts.{u} (C := moduleCategory (tautAlgebra k))
    fun K hK p => moduleCategory_exists_isColimitCocone _ K hK p

section Generator

variable [HasShift (hoFunctor.obj (moduleCategory (tautAlgebra k))) ℤ]
  [Preadditive (hoFunctor.obj (moduleCategory (tautAlgebra k)))]
  (φ : SuspensionIso (moduleCategory (tautAlgebra k))
    (shiftFunctor (hoFunctor.obj (moduleCategory (tautAlgebra k))) (1 : ℤ)))

include φ

/-- The shifts of the unit are compact. -/
theorem factorsFiniteSums_shift_unitObject (n : ℤ) :
    factorsFiniteSums.{u} _ ((hoObj (unitObject (tautAlgebra k)))⟦n⟧) := by
  obtain ⟨e⟩ := nonempty_shift_int_iso φ (SemifreeModule.unit (tautAlgebra k).1.obj) n
  exact (factorsFiniteSums.{u} _).prop_of_iso e.symm (factorsFiniteSums_shift_unit _ n)

variable [HasShift (hoFunctor.obj (lineSections k)) ℤ]
  [Preadditive (hoFunctor.obj (lineSections k))]
  [(evalTautHo k).CommShift ℤ] [(evalTautHo k).Additive]

/-- **A section with a universal arrow from the unit to its value at the tautological point is
compact and its shifts detect zero objects.** -/
theorem compact_detecting_of_universal {W : hoFunctor.obj (lineSections k)}
    (η : hoObj (unitObject (tautAlgebra k)) ⟶ (evalTautHo k).obj W)
    (hη : ∀ b, Function.Bijective fun f : W ⟶ b => η ≫ (evalTautHo k).map f) :
    (∀ n : ℤ, factorsFiniteSums.{u} _ (W⟦n⟧)) ∧
      ∀ X, (∀ (n : ℤ) (f : W⟦n⟧ ⟶ X), f = 0) → Limits.IsZero X := by
  have := hasCoproducts_moduleCategory_taut k
  have := preservesCoproducts_evalTautHo k
  have := reflectsIsomorphisms_evalTautHo k
  exact ⟨fun n => factorsFiniteSums_shift_of_universal (evalTautHo k) η hη
      (factorsFiniteSums_shift_unitObject k φ n),
    fun _ hX => isZero_of_universal (evalTautHo k) η hη
      (fun _ => isZero_of_forall_shift_unit_hom_eq_zero φ) hX⟩

end Generator

end DerivedGeometry.DeRhamLine
