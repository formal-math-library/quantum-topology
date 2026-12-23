import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleFinalObjects
import Canon.Lemmas.DerivedGeometry.FormsComplexes.Proofs.FamilyMap
import Canon.Lemmas.DerivedGeometry.ModulePairs.Proofs.OverAlgebras
import Canon.Lemmas.DerivedGeometry.SemifreeLocalisation.Proofs.Localisation
import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.CartesianInvertibleBase

/-!
# Modules over dg algebras and over simplicial algebras

Over a ring that contains the rational numbers, the modules over semifree dg algebras map to the
modules over the simplicial algebras of cycles of forms, as families over the category of semifree
algebras: the map extends the simplicial modules of forms with values in a semifree module along a
localisation.  It keeps Cartesian edges, that is, restriction of scalars.

## Main results

* `DerivedGeometry.SemifreePair.exists_comparison`
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.RelativeLocalization

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- Semifree algebras and their maps embed in the simplicial category. -/
theorem algebraConstantForms_comp_semifreeToMaps :
    algebraConstantForms k ⋙ semifreeToMaps k = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq
    (InducedCategory.hom_ext (underlyingAlgMap_homOfMap f.hom))

/-- Chains of semifree algebras are simplices of the infinity-category of dg algebras. -/
theorem algebraConstantForms_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((nerveMap (algebraConstantForms k) ≫
      CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app d) := by
  refine (CoherentNerve.ofNerve_app_injective (semifreeAlgebras k).Obj d).comp
    (Function.LeftInverse.injective (g := (nerveMap (semifreeToMaps k)).app d) fun x => ?_)
  exact congrArg (fun F : SemifreeAlgebraMaps k ⥤ SemifreeAlgebraMaps k => (nerveMap F).app d x)
    (algebraConstantForms_comp_semifreeToMaps k)

namespace SemifreePair

variable {k : Type u} [CommRing k] {E F : SSet.{u + 1}} {π : E ⟶ (singleModules k : SSet.{u + 1})}
  {q : E ⟶ nerve (SemifreeAlgebraMaps k)} {L : nerve (SemifreePair k) ⟶ E}

/-- Every edge of single modules over a map of semifree algebras is that of a map of pairs. -/
theorem exists_app_mk₁_eq (sq : IsPullback π q (moduleOneProj k)
      (nerveMap (algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj))
    (hπ : L ≫ π = toSingle k) (e : E _⦋1⦌) :
    ∃ (X Y : SemifreePair k) (f : X ⟶ Y), L.app (op ⦋1⦌) (ComposableArrows.mk₁ f) = e := by
  obtain ⟨X, Y, f, hf⟩ := exists_edgeOne_eq (π.app _ e)
  have h : π.app _ (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = π.app _ e :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hπ (op ⦋1⦌)) _).trans hf
  refine ⟨X, Y, f, app_ext_of_isPullback sq h (algebraConstantForms_injective k _ ?_)⟩
  have hw : ∀ x : E _⦋1⦌, (moduleOneProj k).app _ (π.app _ x) = _ := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋1⦌)) x
  exact (hw _).symm.trans ((congrArg _ h).trans (hw e))

/-- The edge of a map of pairs is Cartesian over the semifree algebras exactly when the map is a
quasi-isomorphism of modules. -/
theorem isCartesianEdge_app_mk₁_iff [Algebra ℚ k] (sq : IsPullback π q (moduleOneProj k)
      (nerveMap (algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj))
    (hπ : L ≫ π = toSingle k) {X Y : SemifreePair k} (f : X ⟶ Y) :
    SSet.IsCartesianEdge q (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ↔
      DGModule.quasiIsomorphisms X.alg.1.obj (DGModuleOver.Hom.map f) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have h : π.app _ (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = edgeOne f :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hπ (op ⦋1⦌)) _
  rw [← isCartesianEdge_edgeOne_iff, ← h]
  refine ⟨fun he => ?_, fun he => IsCartesianEdge.of_isPullback sq he⟩
  obtain ⟨g, hg, hg₀, hgc⟩ := exists_cartesianEdge_moduleOneProj
    ((nerveMap (algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _
      (q.app _ (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f))))
    (π.app _ (E.δ 0 (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f))))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) _).trans
      (δ_naturality_apply (q ≫ _) 0 _))
  exact IsCartesianEdge.app_of_isPullback sq (FamilySheaves.isCoCartesianFibration_oneProj
    (isCoCartesianFibration_moduleFamilyProj k)).1 he hgc hg hg₀

variable {ρ : F ⟶ (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ snd _ _)
    (NFin.pt.{u + 1} 1) : SSet.{u + 1})} {r : F ⟶ nerve (SemifreeAlgebraMaps k)}
  {T : nerve (SemifreePair k) ⟶ F}

/-- The edge of a quasi-isomorphism of modules is Cartesian in simplicial modules. -/
theorem isCartesianEdge_simplicial [Algebra ℚ k]
    (sq' : IsPullback ρ r (modulesProj k) (nerveMap (cyclesFunctor k)))
    (hρ : T ≫ ρ = toSimplicialModules k) {X Y : SemifreePair k} (f : X ⟶ Y)
    (hf : DGModule.quasiIsomorphisms X.alg.1.obj (DGModuleOver.Hom.map f)) :
    SSet.IsCartesianEdge r (T.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
  IsCartesianEdge.of_isPullback sq' (cast (congrArg (SSet.IsCartesianEdge (modulesProj k))
    (ConcreteCategory.congr_hom (NatTrans.congr_app hρ (op ⦋1⦌)) _).symm)
      (isCartesianEdge_toSimplicialModules f hf))

/-- **Modules over dg algebras map to modules over simplicial algebras**, over the category of
semifree algebras: the map extends the simplicial modules of the pairs and keeps Cartesian edges. -/
theorem exists_comparison [Algebra ℚ k]
    (sq : IsPullback π q (moduleOneProj k)
      (nerveMap (algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj))
    (sq' : IsPullback ρ r (modulesProj k) (nerveMap (cyclesFunctor k)))
    (hπ : L ≫ π = toSingle k) (hq : L ≫ q = nerveMap (toAlgebra k))
    (hρ : T ≫ ρ = toSimplicialModules k) (hr : T ≫ r = nerveMap (toAlgebra k)) :
    ∃ J : E ⟶ F, J ≫ r = q ∧ AreNaturallyEquivalentOver r (L ≫ J) T ∧
      ∀ e, SSet.IsCartesianEdge q e → SSet.IsCartesianEdge r (J.app _ e) := by
  have hcc : IsCoCartesianFibration q := (FamilySheaves.isCoCartesianFibration_oneProj
    (isCoCartesianFibration_moduleFamilyProj k)).of_isPullback sq
  have hcr : IsCoCartesianFibration r := (FamilySheaves.isCoCartesianFibration_oneProj
    (isCoCartesianFamily_simplicialModuleFamilyProj k).1).of_isPullback sq'
  have := hcc.1
  have := hcr.1
  have : Quasicategory E := quasicategory_of_innerFibration q
  have : Quasicategory F := quasicategory_of_innerFibration r
  have hT : ∀ e, nerveEdges (verticalQuasiIso k) e → F.IsInvertibleEdge (T.app _ e) := by
    intro e he
    obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hv : verticalQuasiIso k f := he
    have hf : IsIso ((toAlgebra k).map f) := by
      have := hv.1
      rw [IsHomLift.fac' (toAlgebra k) (𝟙 ((toAlgebra k).obj X)) f]
      infer_instance
    refine IsCartesianEdge.isInvertibleEdge_of_base hcr.1 (Edge.mk' _)
      (isCartesianEdge_simplicial sq' hρ f hv.2) ?_
    refine cast (congrArg (nerve (SemifreeAlgebraMaps k)).IsInvertibleEdge ?_)
      (isInvertibleEdge_nerve_mk₁ ((toAlgebra k).map f))
    exact (nerveMap_app_mk₁ (toAlgebra k) f).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋1⦌)) _).symm
  obtain ⟨J, hJ, hJT⟩ := exists_extension_over_of_isLocalizationAt hcr
    (isLocalizationAt_of_isPullback sq hπ hq) hT (hq.trans hr.symm)
  refine ⟨J, hJ, hJT, fun e he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := exists_app_mk₁_eq sq hπ e
  exact IsCartesianEdge.of_areNaturallyEquivalent hcr.1 hJT.areNaturallyEquivalent.symm
    (isCartesianEdge_simplicial sq' hρ f ((isCartesianEdge_app_mk₁_iff sq hπ f).1 he))

end SemifreePair

end DerivedGeometry
