import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.EquivalenceCategories
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.ParameterSections
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.FirstVertex

/-!
# Constant families of calculi

Over a simplex every family of calculi is naturally equivalent to a constant one, given by its
sections.  So the nerves of the categories of families over the simplices are all equivalent.

## Main definition

* `Supplements.familySections p`: the sections of families of calculi over a simplex.

## Main result

* `Supplements.isWeakEquivalence_calculusNerves_map`
-/

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherCat HigherFusion

noncomputable section

namespace Supplements

variable (p : SimplexCategory)

/-- The operators to a simplex form a contractible simplicial set. -/
theorem isWeakEquivalence_toUnit_operatorSSet : IsWeakEquivalence (toUnit (operatorSSet p)) := by
  let e : operatorSSet p ≅ Δ[p.len] := NatIso.ofComponents fun m =>
    (show (Fin (m.unop.len + 1) →o Fin (p.len + 1)) ≃ (Δ[p.len] : SSet.{0}).obj m from
      { toFun b := SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk b)
        invFun s := SSet.stdSimplex.asOrderHom s
        left_inv _ := rfl
        right_inv _ := rfl }).toIso
  have : IsIso (toUnit (Δ[0] : SSet.{0})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  have h : IsWeakEquivalence (toUnit (Δ[p.len] : SSet.{0})) := .of_comp_left (.of_anodyneExtensions
    (FurtherTheory.AnimatedEquivalence.anodyneExtensions_firstVertex.{0} p.len))
      ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mpr
        (isWeakEquivalence_of_isIso (toUnit (Δ[0] : SSet.{0}))))
  exact (congrArg IsWeakEquivalence (toUnit_unique _ _)).mpr
    ((isWeakEquivalence_of_isIso e.hom).comp h)

/-- The operator of a framing over a simplex. -/
def framingOperator : solidFramings p ⟶ pictureParam.op ⋙ operatorSSet p where
  app _ := ↾fun x => x.2

variable {p}

/-- A framing over a simplex is a framing over a point with an operator. -/
theorem bijective_framingOperator (J : PictureCellᵒᵖ) :
    Function.Bijective fun x : (solidFramings p).obj J =>
      ((solidFramings.map (SimplexCategory.const p ⦋0⦌ 0)).app J x, (framingOperator p).app J x) :=
  ⟨fun _ _ h => Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2) h),
    fun z => ⟨(z.1.1, z.2), Prod.ext (Prod.ext rfl
      (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))) rfl⟩⟩

variable (p) in
/-- The sections of families of calculi are calculi. -/
def familySections : CalculusFamilies p ⥤ CalculusFamilies ⦋0⦌ :=
  EquivalenceCategory.lift
    (EquivalenceCategory.forget _ ⋙ sectionsOver (bijective_framingOperator (p := p)))
    (fun F => isCalculusFamily_sectionsOver _ (isWeakEquivalence_toUnit_operatorSSet p)
      F.property.1 F.property.2.1 (s := solidFramings.map (SimplexCategory.const ⦋0⦌ p 0))
        (congrArg solidFramings.map (Subsingleton.elim
          (SimplexCategory.const ⦋0⦌ p 0 ≫ SimplexCategory.const p ⦋0⦌ 0) (𝟙 _)))
        ((CalculusFamilies.restrict (SimplexCategory.const ⦋0⦌ p 0)).obj F).property)
    fun {F F'} f => isWeakEquivalence_sectionsOver_map _ (isWeakEquivalence_toUnit_operatorSSet p)
      (fun J (x : (solidFramings ⦋0⦌).obj J) => ⟨(x.1, OrderHom.const _ 0), Prod.ext rfl
        (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))⟩)
      F.property.1 F'.property.1 F.property.2.1 F'.property.2.1 f.1 f.2

/-- The constant family of the sections of a family of calculi maps to the family. -/
def familySections.counit :
    familySections p ⋙ CalculusFamilies.restrict (SimplexCategory.const p ⦋0⦌ 0) ⟶ 𝟭 _ :=
  EquivalenceCategory.liftHom
    { app F := (sectionsOver.counit bijective_framingOperator).app F.diagram
      naturality _ _ f := (sectionsOver.counit bijective_framingOperator).naturality f.1 }
    fun F => isWeakEquivalence_sectionsOver_counit _ F.property.1
      (isWeakEquivalence_toUnit_operatorSSet p) F.property.2.1

/-- **The strings of equivalences of families over all simplices are equivalent.** -/
theorem isWeakEquivalence_calculusNerves_map {p q : SimplexCategoryᵒᵖ} (θ : p ⟶ q) :
    IsWeakEquivalence (calculusNerves.map θ) := by
  have key (p : SimplexCategory) :
      IsWeakEquivalence (calculusNerves.map (SimplexCategory.const p ⦋0⦌ 0).op) := by
    let c := CalculusFamilies.restrict (SimplexCategory.const p ⦋0⦌ 0)
    let r := CalculusFamilies.restrict (SimplexCategory.const ⦋0⦌ p 0)
    have h : c ⋙ r = 𝟭 _ := congrArg CalculusFamilies.restrict
      (Subsingleton.elim (SimplexCategory.const ⦋0⦌ p 0 ≫ SimplexCategory.const p ⦋0⦌ 0) (𝟙 _))
    have h₁ := homotopyClass_nerveMap_eq (familySections.counit (p := p))
    have h₂ := homotopyClass_nerveMap_eq
      (Functor.whiskerRight (familySections.counit (p := p)) (r ⋙ c))
    refine isWeakEquivalence_of_homotopyInverse _ (nerveMap r) (congrArg _ ?_) ?_
    · exact congrArg nerveMap h
    · refine h₂.symm.trans (Eq.trans (congrArg (fun T => HomotopyClass.mk (nerveMap T)) ?_) h₁)
      exact congrArg (fun T => familySections p ⋙ T ⋙ c) h
  refine (key p.unop).of_comp_left ?_
  rw [← calculusNerves.map_comp, Subsingleton.elim (_ ≫ θ) (SimplexCategory.const _ ⦋0⦌ 0).op]
  exact key q.unop

end Supplements
