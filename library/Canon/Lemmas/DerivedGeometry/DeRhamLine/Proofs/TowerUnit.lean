import Canon.Lemmas.DerivedGeometry.DeRhamLine.FreeCompare
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.UnitSection
import Canon.Lemmas.DerivedGeometry.DeRhamLine.TowerMaps
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.Proofs.TowerModelCriterion
import Canon.Lemmas.InfinityCat.TransformationComponents

/-!
# The rank one section on the thickenings

On the thickenings of a point the base changes of the unit over its resolution are those of the
rank one free module over the polynomials: the two sections are equivalent, by identities of
generators.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.towerToUnder y`: the thickenings under the tautological point;
* `DerivedGeometry.DeRhamLine.unitCompare y n`: the identification at a thickening;
* `DerivedGeometry.DeRhamLine.exists_towerUnitArrows`: the invertible section.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.Monadicity (objVertex)

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] [CharZero k]

/-- Free modules of rank one over isomorphic generators are isomorphic as one-module tuples. -/
theorem isIso_oneHom_freeCompare {R₁ R₂ : CommDGAlgCat.{u} k} (ι : Type u)
    {S : {A : CommDGAlgCat.{u} k // IsSemifree A}} (ψ₁ : R₁ ⟶ S.1) (ψ₂ : R₂ ⟶ S.1) :
    IsIso (SemifreeTuples.oneHom (freeCompare ι ψ₁ ψ₂)) := by
  have h : ∀ {R R' : CommDGAlgCat.{u} k} (χ : R ⟶ S.1) (χ' : R' ⟶ S.1),
      SemifreeTuples.oneHom (freeCompare ι χ χ') ≫ SemifreeTuples.oneHom (freeCompare ι χ' χ) =
        𝟙 _ := fun χ χ' => by
    rw [SemifreeTuples.oneHom_comp]
    refine InducedCategory.hom_ext (ModuleTuple.Hom.ext rfl rfl fun a x => ?_)
    exact (freeCompare_apply ι χ' χ _).trans (freeCompare_apply ι χ χ' _)
  exact ⟨_, h ψ₁ ψ₂, h ψ₂ ψ₁⟩

variable (y : (finitePoints k).FullSubcategory)

/-- The thickenings, as points of finite type under the tautological point. -/
abbrev towerToUnder : AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ AsSmall.{u + 1} (UnderTaut k) :=
  towerArrows y ⋙ StructuredArrow.proj _ _ ⋙ AsSmall.up

/-- The identification of the unit over a thickening with the rank one module. -/
abbrev unitCompare (n : ℕ) :
    (unitAt y n).toDGModule ⟶ (StrictModels.moduleAt (underStructureMap k) (rankOneModule k)
      ((towerToUnder y).obj (AsSmall.up.obj (op n)))).toDGModule :=
  freeCompare PUnit.{u + 1} ((towerStructureMap y).app (towerStage n))
    ((underStructureMap k).app ((towerToUnder y).obj (AsSmall.up.obj (op n))))

/-- The identifications are natural. -/
def unitTransformation :
    WithInitial.incl ⋙ StrictModels.strictFamily (towerStructureMap y)
        (SemifreeModule.unit ((pointsModel k).obj y.obj).1.obj) ⟶
      towerToUnder y ⋙ StrictModels.strictFamily (underStructureMap k) (rankOneModule k) where
  app n := SemifreeTuples.oneHom (freeCompare PUnit.{u + 1}
    ((towerStructureMap y).app (WithInitial.incl.obj n))
    ((underStructureMap k).app ((towerToUnder y).obj n)))
  naturality m n g := changeTupleHom_freeCompare (k := k) PUnit.{u + 1}
    ((towerModel y).map (WithInitial.incl.map g)).hom
    (StrictModels.app_comp_map (towerStructureMap y) (WithInitial.incl.map g))
    (StrictModels.app_comp_map (underStructureMap k) ((towerToUnder y).map g))

/-- **The rank one section on the thickenings is equivalent to the unit there.** -/
theorem exists_towerUnitArrows :
    ∃ eO : TowerSections.index.{u + 1} ⟶ sectionArrows (moduleFamilyProj k)
        (nerveMap (WithInitial.incl : AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ TowerIndex.{u}) ≫
          StrictModels.strictSection (towerStructureMap y)
            (SemifreeModule.unit ((pointsModel k).obj y.obj).1.obj))
        (towerArrowsMap y ≫ nerveMap (StructuredArrow.proj y (Under.forget (finiteTaut k))) ≫
          rankOneValues k),
      eO ≫ sectionArrows.proj _ _ _ = 𝟙 _ ∧
      IsInvertibleTransformation (sectionArrows.cylinder eO) ∧
      ∀ n : ℕ, TowerSections.point n ▷ Δ[1] ≫ sectionArrows.cylinder eO =
        snd _ _ ≫ SSet.yonedaEquiv.symm
          (SemifreeTuples.edge (SemifreeTuples.oneHom (unitCompare y n))) := by
  obtain ⟨η, hη, hη'⟩ := SemifreeTuples.exists_transformationSection (unitTransformation y)
    (fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩
  have ha : CoherentNerve.nerveToCoherent ((WithInitial.incl ⋙ StrictModels.strictFamily
      (towerStructureMap y) (SemifreeModule.unit ((pointsModel k).obj y.obj).1.obj)) ⋙
        tupleConstantForms k) =
      nerveMap (WithInitial.incl : AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ TowerIndex.{u}) ≫
        StrictModels.strictSection (towerStructureMap y)
          (SemifreeModule.unit ((pointsModel k).obj y.obj).1.obj) :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  have hb : CoherentNerve.nerveToCoherent ((towerToUnder y ⋙ StrictModels.strictFamily
      (underStructureMap k) (rankOneModule k)) ⋙ tupleConstantForms k) =
      towerArrowsMap y ≫ nerveMap (StructuredArrow.proj y (Under.forget (finiteTaut k))) ≫
        rankOneValues k :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  obtain ⟨eO, heO, heO'⟩ := sectionArrows.exists_lift (q := moduleFamilyProj k)
    (a := nerveMap (WithInitial.incl : AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ TowerIndex.{u}) ≫
      StrictModels.strictSection (towerStructureMap y)
        (SemifreeModule.unit ((pointsModel k).obj y.obj).1.obj))
    (b := towerArrowsMap y ≫ nerveMap (StructuredArrow.proj y (Under.forget (finiteTaut k))) ≫
      rankOneValues k)
    (𝟙 _) (sectionArrows.arrow η)
    ((sectionArrows.endIncl_zero_arrow η).trans (((reassoc_of% hη) _).trans
      (ha.trans (Category.id_comp _).symm)))
    ((sectionArrows.endIncl_one_arrow η).trans (((reassoc_of% hη) _).trans
      (hb.trans (Category.id_comp _).symm)))
    ((sectionArrows.arrow_comp_proj η).trans (congrArg (snd _ _ ≫ ·) (((reassoc_of% hη) _).trans
      ((congrArg (· ≫ moduleFamilyProj k) ha).trans (Category.id_comp _).symm))))
  have hcyl : ∀ n : AsSmall.{u + 1, 0, 0} ℕᵒᵖ,
      (SSet.const (objVertex n) : Δ[0] ⟶ _) ▷ Δ[1] ≫ sectionArrows.cylinder eO =
        snd _ _ ≫ SSet.yonedaEquiv.symm
          (SemifreeTuples.edge ((unitTransformation y).app n)) := fun n => by
    rw [sectionArrows.cylinder, heO', hη']
    refine (CoherentNerve.vertex_transformationCylinder
      (Functor.whiskerRight (unitTransformation y) (tupleConstantForms k)) n).trans ?_
    refine congrArg (fun e => snd _ _ ≫ SSet.yonedaEquiv.symm e) ?_
    exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine ⟨eO, heO, fun v => ?_, fun n => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n : AsSmall.{u + 1, 0, 0} ℕᵒᵖ, objVertex n = v :=
      ⟨_, ComposableArrows.ext₀ rfl⟩
    have e : SSet.yonedaEquiv (lift (SSet.const (objVertex n)) (𝟙 Δ[1]) ≫
        sectionArrows.cylinder eO) = SemifreeTuples.edge ((unitTransformation y).app n) := by
      have h : (lift (SSet.const (objVertex n)) (𝟙 Δ[1]) : Δ[1] ⟶ _) =
          lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
            (SSet.const (objVertex n) : Δ[0] ⟶ _) ▷ Δ[1] := by
        rw [lift_whiskerRight, SSet.comp_const]
      rw [h, Category.assoc, hcyl, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    have : IsIso ((unitTransformation y).app n) := isIso_oneHom_freeCompare (k := k) PUnit.{u + 1}
      ((towerStructureMap y).app (WithInitial.incl.obj n))
      ((underStructureMap k).app ((towerToUnder y).obj n))
    have hinv : (moduleFamily k).IsInvertibleEdge (SSet.yonedaEquiv
        (lift (SSet.const (objVertex n)) (𝟙 Δ[1]) ≫ sectionArrows.cylinder eO)) := by
      rw [e]
      exact LocalizationExistence.isInvertibleEdge_app
        (SemifreeTuples.toFamily k) (isInvertibleEdge_nerve_mk₁ ((unitTransformation y).app n))
    obtain ⟨I⟩ := hinv
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  · exact hcyl (AsSmall.up.obj (op n))

end DerivedGeometry.DeRhamLine
