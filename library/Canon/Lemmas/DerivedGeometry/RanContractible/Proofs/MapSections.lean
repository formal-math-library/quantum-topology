import Canon.Lemmas.DerivedGeometry.RanContractible.MapConstants
import Canon.Lemmas.DerivedGeometry.RanContractible.Proofs.MapComparisonEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianSectionsFullyFaithful
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.UniversalPairs
import Canon.Lemmas.InfinityCat.RelativeNerveConstants

/-!
# Constant maps as maps of coCartesian sections

Where the constant maps between base changes exhaust the sections of the diagram of maps, the maps
over the ground ring are the mapping space of the two sections of base changes. This is natural
in the family, so restriction between two such families is a homotopy equivalence on the mapping
spaces of these sections.

## Main results

* `DerivedGeometry.RanContractible.isHomotopyEquivalence_mapSpaceMap_restrict`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory Limits
  CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.RelativeNerve

variable {I : Type u} [SmallCategory I] {P : I ⥤ SSet.{u}} {B : SSet.{u}}
  (c : (Functor.const I).obj B ⟶ P)

/-- The family of the constant sections is the family of the constants. -/
theorem whiskerLeft_constantsOver_ev :
    nerve I ◁ constantsOver c ≫ InfinityCat.mapOver.ev _ _ = (constantFamily c).toHom := by
  ext d ⟨x, b⟩
  refine congrArg ((constantFamily c).toHom.app d) (Prod.ext rfl ?_)
  exact B.map_id_apply _ b

/-- Moving the value of a constant is the constant at the new object. -/
theorem map_app_app {i j : I} (f : i ⟶ j) {d : SimplexCategoryᵒᵖ} (b : B.obj d) :
    (P.map f).app d ((c.app i).app d b) = (c.app j).app d b :=
  (congr($(congr($(c.naturality f).app d)) b)).symm

end InfinityCat.RelativeNerve

namespace CoherentNerve.StrictArrows

open InfinityCat.RelativeNerve (constantFamily)

variable {I : Type (u + 1)} [SmallCategory I] {D : I ⥤ SSet.{u + 1}} {B : SSet.{u + 1}}
  (c : (Functor.const I).obj B ⟶ D)

/-- The value at a crossing of a constant is the constant at the end of the paths. -/
theorem crossValue_constantFamily {d : SimplexCategoryᵒᵖ} (σ : (nerve I).obj d) (b : B.obj d)
    (τ : Fin (d.unop.len + 1) →o Fin 2) {i j : ULift.{u} (Fin (d.unop.len + 1))}
    {e : SimplexCategoryᵒᵖ} (w : (Chains i j).obj e) (hi : τ i.down = 0) :
    crossValue (show Export.RelativeNerveSimplex D d.unop from
        (constantFamily c).toHom.app d (σ, b)) τ w hi =
      (c.app ((σ : ComposableArrows I d.unop.len).obj j.down)).app e
        (B.map (crossing τ hi w).op b) :=
  (congrArg ((D.map _).app e)
    (InfinityCat.RelativeNerve.map_app_app c _ _)).trans
      (InfinityCat.RelativeNerve.map_app_app c _ _)

end CoherentNerve.StrictArrows

namespace DerivedGeometry.RanContractible

open InfinityCat (sectionArrows sectionsAt mapOver)
open InfinityCat.RelativeNerve (constantsOver constantFamily)

variable {k : Type u} [CommRing k] (V W : SemifreeModule (groundAlgebra k).obj)
  {J J' : Type (u + 1)} [Category.{u} J] [Category.{u} J'] (P : J ⥤ J')
  (ι : J' ⥤ CommDGAlgCat.{u} k) (hι : ∀ j, IsSemifree (ι.obj j))

/-- A functor, on the categories with lifted morphisms. -/
abbrev liftedFunctor : ULiftHom.{u + 1} J ⥤ ULiftHom.{u + 1} J' :=
  ULiftHom.down ⋙ P ⋙ ULiftHom.up

/-- The section along a restricted family is the restricted section. -/
theorem familySection_restrict :
    familySection V (P ⋙ ι) (fun j => hι (P.obj j)) =
      nerveMap (liftedFunctor P) ≫ familySection V ι hι := by
  ext d x
  rfl

/-- The value between two ends along a restricted family is the value at the images. -/
theorem sigma_endApp_restrict (σ τ : Fin 2) (h : σ ≤ τ) {i j : ULiftHom.{u + 1} J} (f : i ⟶ j)
    {d : SimplexCategoryᵒᵖ} (x : σ = 0 → τ = 1 → ((mapDiagram V W (P ⋙ ι)).obj j).obj d) :
    (⟨_, _, (mapArrows V W (P ⋙ ι) fun j => hι (P.obj j)).endApp σ τ h f x⟩ :
        Σ X Y : (moduleTuples k).Obj, (sHom X Y).obj d) =
      ⟨_, _, (mapArrows V W ι hι).endApp σ τ h ((liftedFunctor P).map f)
        (show σ = 0 → τ = 1 → ((mapDiagram V W ι).obj ((liftedFunctor P).obj j)).obj d from x)⟩ := by
  fin_cases σ <;> fin_cases τ
  · rfl
  · rfl
  · exact absurd h (by decide)
  · rfl

/-- The cylinder of the constants along a restricted family is the restricted one. -/
theorem constantFamily_cylinder_restrict :
    Δ[1] ◁ (constantFamily (mapConstants V W (P ⋙ ι))).toHom ≫
        (mapArrows V W (P ⋙ ι) fun j => hι (P.obj j)).cylinder =
      Δ[1] ◁ (nerveMap (liftedFunctor P) ▷ groundMaps V W) ≫
        Δ[1] ◁ (constantFamily (mapConstants V W ι)).toHom ≫ (mapArrows V W ι hι).cylinder := by
  ext d ⟨t, c, b⟩
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ e w => ?_
  let τ := SSet.stdSimplex.asOrderHom t
  have hij := CoherentNerve.StrictArrows.down_le w
  refine (sigma_endApp_restrict V W P ι hι (τ i.down) (τ j.down) (τ.monotone hij) _ _).trans ?_
  refine congrArg (fun z => (⟨_, _, (mapArrows V W ι hι).endApp (τ i.down) (τ j.down)
    (τ.monotone hij) ((liftedFunctor P).map ((c : ComposableArrows _ _).map (homOfLE hij))) z⟩ :
      Σ X Y : (moduleTuples k).Obj, (sHom X Y).obj e)) ?_
  funext ha _
  exact (CoherentNerve.StrictArrows.crossValue_constantFamily
      (mapConstants V W (P ⋙ ι)) c b τ w ha).trans
    (CoherentNerve.StrictArrows.crossValue_constantFamily
      (mapConstants V W ι) ((nerveMap (liftedFunctor P)).app d c) b τ w ha).symm

variable [Algebra ℚ k] (hq : InfinityCat.IsCoCartesianFibration (moduleFamilyProj k))
  {T : SSet.{u + 1}} {t : T _⦋0⦌}

include hq in
/-- The constants map by a weak equivalence to the mapping space of the two sections of base
changes, with the constant cylinder. -/
theorem exists_constants_mapSpace {g : nerve (ULiftHom.{u + 1} J') ⊗ T ⟶ DGAlgebra k ⊗
      InfinityCat.NFin.{u + 1}}
    (a b : (sectionsAt (moduleFamilyProj k) g t : SSet.{u + 1}) _⦋0⦌)
    (ha : sectionsAt.value _ g t a = familySection V ι hι)
    (hb : sectionsAt.value _ g t b = familySection W ι hι)
    (hc : HigherCat.IsWeakEquivalence (constantsOver (mapConstants V W ι))) :
    ∃ c : groundMaps V W ⟶ (sectionsAt (moduleFamilyProj k) g t : SSet.{u + 1}).mapSpace a b,
      HigherCat.IsWeakEquivalence c ∧
        InfinityCat.intervalInward _ _ ≫ nerve (ULiftHom.{u + 1} J') ◁ SSet.homSpaceCylinder c ≫
            sectionsAt.family _ g t =
          Δ[1] ◁ (constantFamily (mapConstants V W ι)).toHom ≫ (mapArrows V W ι hι).cylinder := by
  obtain ⟨m, hm, hm'⟩ := exists_comparison V W ι hι
  obtain ⟨φ, hφ⟩ := sectionsAt.exists_mapSpaceIso (a := a) (b := b) (𝟙 _)
    (familySection V ι hι) (familySection W ι hι) (ha.trans (Category.id_comp _).symm)
    (hb.trans (Category.id_comp _).symm)
  refine ⟨(constantsOver (mapConstants V W ι) ≫ mapOver.postcomp (𝟙 _) m hm) ≫ φ.inv,
    (hc.comp (isWeakEquivalence_postcomp_comparison V W ι hι hm hm' _ hq)).comp
      (HigherCat.isWeakEquivalence_of_isIso φ.inv), ?_⟩
  rw [← hφ, Category.assoc, φ.inv_hom_id, Category.comp_id, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, mapOver.whiskerLeft_postcomp_ev, ← Category.assoc,
    InfinityCat.RelativeNerve.whiskerLeft_constantsOver_ev, sectionArrows.arrow_comp, hm']
  rfl

include hq in
/-- **Restriction between two families along which the constants are the sections is a homotopy
equivalence on the maps between two sections of base changes.** -/
theorem isHomotopyEquivalence_mapSpaceMap_restrict
    {g : nerve (ULiftHom.{u + 1} J') ⊗ T ⟶ DGAlgebra k ⊗ InfinityCat.NFin.{u + 1}}
    (a b : (sectionsAt (moduleFamilyProj k) g t : SSet.{u + 1}) _⦋0⦌)
    (ha : sectionsAt.value _ g t a = familySection V ι hι)
    (hb : sectionsAt.value _ g t b = familySection W ι hι)
    (hc : HigherCat.IsWeakEquivalence (constantsOver (mapConstants V W ι)))
    (hc' : HigherCat.IsWeakEquivalence (constantsOver (mapConstants V W (P ⋙ ι)))) :
    InfinityFoundations.IsHomotopyEquivalence (InfinityCat.mapSpaceMap
      (InfinityCat.fibreMap (InfinityCat.coCartesianSectionsRestrict (moduleFamilyProj k) g
        (nerveMap (liftedFunctor P)))
        (InfinityCat.coCartesianSectionsRestrict_proj _ g _) t) a b) := by
  let R := InfinityCat.fibreMap (InfinityCat.coCartesianSectionsRestrict (moduleFamilyProj k) g
    (nerveMap (liftedFunctor P))) (InfinityCat.coCartesianSectionsRestrict_proj _ g _) t
  have hR := InfinityCat.whiskerLeft_fibreMap_restrict_family (moduleFamilyProj k) g
    (nerveMap (liftedFunctor P)) t
  have ha' : sectionsAt.value _ (nerveMap (liftedFunctor P) ▷ T ≫ g) t (R.app _ a) =
      familySection V (P ⋙ ι) (fun j => hι (P.obj j)) := by
    rw [sectionsAt.value_app_of_whiskerLeft_family hR a, ha, familySection_restrict]
  have hb' : sectionsAt.value _ (nerveMap (liftedFunctor P) ▷ T ≫ g) t (R.app _ b) =
      familySection W (P ⋙ ι) (fun j => hι (P.obj j)) := by
    rw [sectionsAt.value_app_of_whiskerLeft_family hR b, hb, familySection_restrict]
  obtain ⟨c, hcw, hcc⟩ := exists_constants_mapSpace V W ι hι hq a b ha hb hc
  obtain ⟨c', hcw', hcc'⟩ := exists_constants_mapSpace V W (P ⋙ ι) (fun j => hι (P.obj j)) hq
    (R.app _ a) (R.app _ b) ha' hb' hc'
  have key : c ≫ InfinityCat.mapSpaceMap R a b = c' := by
    refine SSet.homSpaceCylinder_injective (sectionsAt.hom_ext ?_)
    suffices h : InfinityCat.intervalInward _ _ ≫ nerve (ULiftHom.{u + 1} J) ◁
        SSet.homSpaceCylinder (c ≫ InfinityCat.mapSpaceMap R a b) ≫
          sectionsAt.family _ (nerveMap (liftedFunctor P) ▷ T ≫ g) t =
        InfinityCat.intervalInward _ _ ≫ nerve (ULiftHom.{u + 1} J) ◁ SSet.homSpaceCylinder c' ≫
          sectionsAt.family _ (nerveMap (liftedFunctor P) ▷ T ≫ g) t by
      have : IsIso (InfinityCat.intervalInward (nerve (ULiftHom.{u + 1} J)) (groundMaps V W)) :=
        ⟨InfinityCat.intervalOutward _ _, InfinityCat.intervalInward_intervalOutward _ _,
          InfinityCat.intervalOutward_intervalInward _ _⟩
      exact (cancel_epi _).1 h
    refine Eq.trans ?_ hcc'.symm
    rw [constantFamily_cylinder_restrict V W P ι hι, ← hcc]
    have h₁ : SSet.homSpaceCylinder (c ≫ InfinityCat.mapSpaceMap R a b) =
        SSet.homSpaceCylinder c ≫ R :=
      (SSet.homSpaceCylinder_comp c _).trans ((congrArg (_ ≫ ·)
        (InfinityCat.homSpaceCylinder_mapSpaceMap R a b)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ R) ((SSet.homSpaceCylinder_comp c _).symm.trans
            (congrArg SSet.homSpaceCylinder (Category.comp_id c))))))
    have h₂ : Δ[1] ◁ (nerveMap (liftedFunctor P) ▷ groundMaps V W) ≫
        InfinityCat.intervalInward _ _ =
      InfinityCat.intervalInward _ _ ≫ nerveMap (liftedFunctor P) ▷ _ := rfl
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg
      (· ≫ nerve (ULiftHom.{u + 1} J') ◁ SSet.homSpaceCylinder c ≫ sectionsAt.family _ g t)
        h₂).symm).symm
    rw [h₁]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact congrArg (fun f => InfinityCat.intervalInward _ _ ≫ f)
      ((congrArg (nerve (ULiftHom.{u + 1} J) ◁ SSet.homSpaceCylinder c ≫ ·) hR).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sectionsAt.family _ g t)
          (whisker_exchange (nerveMap (liftedFunctor P)) (SSet.homSpaceCylinder c))).trans
            (Category.assoc _ _ _))))
  have := hq.1
  have := InfinityCat.innerFibration_familiesProj (q := moduleFamilyProj k)
    (g := g) hq.1
  have := InfinityCat.innerFibration_familiesProj (q := moduleFamilyProj k)
    (g := nerveMap (liftedFunctor P) ▷ T ≫ g) hq.1
  exact InfinityCat.MapSpace.isHomotopyEquivalence_of_isWeakEquivalence
    (hcw.of_comp_left (key ▸ hcw'))

end DerivedGeometry.RanContractible
