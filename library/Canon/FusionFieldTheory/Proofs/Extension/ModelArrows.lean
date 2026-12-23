/-
Two different arrows in the fibrant models of a truncation and of its target of arrows.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PinnedFull
import Canon.CobordismLow.Structured.Proofs.Local.Corepresentable
import Canon.FusionFieldTheory.Proofs.Extension.ExchangeTransfer

/-!
# Two different arrows in the fibrant models

A levelwise weak equivalence of targets is full and faithful on 2-morphisms. So the relation of
having two different arrows does not change along a levelwise weak equivalence of a target and its
target of arrows that commutes with identity arrows and ends. The fibrant models of a target, of
its target of arrows and of the three maps are such a pair.

## Main definitions and results

* `FusionFieldTheory.Extension.full_faithful_targetHom`
* `FusionFieldTheory.Extension.hasTwoCells_targetHom_iff_of_fullyFaithful`: the criterion.
* `FusionFieldTheory.Extension.hasTwoCells_targetHom_iff`: levelwise weak equivalences.
* `FusionFieldTheory.Extension.modelHom`, `modelUnit`, `hasTwoCells_modelUnit_iff`: the models.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)

noncomputable section

namespace FusionFieldTheory.Extension

universe u

section WeakEquivalence

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'} {F : C ⟶ C'}

/-- **A levelwise weak equivalence of targets is full and faithful on 2-morphisms.** -/
theorem full_faithful_targetHom (hF : ∀ m k, IsWeakEquivalence ((F.app m).app k)) {k : SegalGamma}
    {x y : LabelBicat hC k} {a b : LabelBicat hC' k}
    (hx : (targetMap hC hC' F k).obj x = a) (hy : (targetMap hC hC' F k).obj y = b) :
    (targetHom F hx hy).Full ∧ (targetHom F hx hy).Faithful := by
  subst hx hy
  have hψ : ∀ i j, IsWeakEquivalence (((cellsMap 1 (F.app k)).app i).app j) := fun _ _ ↦ hF _ _
  have hW := (isMarked_label hC k).isPinned
  have hW' := (isMarked_label hC' k).isPinned
  have key : ∀ f g : x ⟶ y, marksOf f.edge = marksOf g.edge := fun f g ↦ funext fun v ↦ by
    fin_cases v
    · exact ((marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) f.edge 0).symm.trans
        (f.start_eq.trans g.start_eq.symm)).trans
          (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) g.edge 0)
    · exact ((marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) f.edge 0).symm.trans
        (f.end_eq.trans g.end_eq.symm)).trans
          (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) g.edge 0)
  refine ⟨⟨fun {f g} θ ↦ ?_⟩, ⟨fun {f g} η η' e ↦ ?_⟩⟩
  · exact exists_pinnedCell_lift (isSegalSpace_cells_row hC' k) (isSegalSpace_cells_row hC k) hψ
      hW hW' rfl rfl (key f g) θ
  · exact pinnedCell_ext (isSegalSpace_cells_row hC' k) (isSegalSpace_cells_row hC k) hψ hW hW'
      rfl rfl e

variable {AR AR' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hA : IsSymmetricMonoidalComplete AR}
  {hA' : IsSymmetricMonoidalComplete AR'} {i : C ⟶ AR} {s t : AR ⟶ C} {i' : C' ⟶ AR'}
  {s' t' : AR' ⟶ C'}

/-- **Maps of targets which are full and faithful on 2-morphisms keep and reflect two different
arrows**, when they commute with identity arrows and with both ends. -/
theorem hasTwoCells_targetHom_iff_of_fullyFaithful (hs : i ≫ s = 𝟙 C) (ht : i ≫ t = 𝟙 C)
    (hs' : i' ≫ s' = 𝟙 C') (ht' : i' ≫ t' = 𝟙 C') (G : AR ⟶ AR') (hi : i ≫ G = F ≫ i')
    (hGs : G ≫ s' = s ≫ F) (hGt : G ≫ t' = t ≫ F)
    (hF : ∀ x y : LabelBicat hC oneLabel,
      (targetHom (hC := hC) (hC' := hC') F (x := x) (y := y) rfl rfl).Faithful)
    (hG : ∀ {x y : LabelBicat hA oneLabel} {x' y' : LabelBicat hA' oneLabel}
      (hx : (targetMap hA hA' G oneLabel).obj x = x')
      (hy : (targetMap hA hA' G oneLabel).obj y = y'),
      (targetHom G hx hy).Full ∧ (targetHom G hx hy).Faithful)
    {a b : LabelBicat hC oneLabel}
    {a' b' : LabelBicat hC' oneLabel} (ha : (targetMap hC hC' F oneLabel).obj a = a')
    (hb : (targetMap hC hC' F oneLabel).obj b = b') {f g : a ⟶ b} (p q : f ⟶ g) :
    HasTwoCells hA' hs' ht' ((targetHom F ha hb).map p) ((targetHom F ha hb).map q) ↔
      HasTwoCells hA hs ht p q := by
  subst ha hb
  have hobj : ∀ x : LabelBicat hC oneLabel,
      (targetMap hA hA' G oneLabel).obj ((targetMap hC hA i oneLabel).obj x) =
        (targetMap hC' hA' i' oneLabel).obj ((targetMap hC hC' F oneLabel).obj x) := fun x ↦
    (targetMap_obj_trans i hi x).trans (targetMap_obj_trans F rfl x).symm
  have hend : ∀ {r : AR ⟶ C} {r' : AR' ⟶ C'}, i ≫ r = 𝟙 C → G ≫ r' = r ≫ F →
      ∀ x : LabelBicat hC oneLabel, (targetMap hA hC' (r ≫ F) oneLabel).obj
        ((targetMap hC hA i oneLabel).obj x) = (targetMap hC hC' F oneLabel).obj x :=
    fun {r r'} hr _ x ↦ (targetMap_obj_trans r rfl ((targetMap hC hA i oneLabel).obj x)).symm.trans
      (congrArg _ (end_obj hr x))
  let B' := targetHom G (hobj a) (hobj b)
  have hB := hF a b
  have hB' := hG (hobj a) (hobj b)
  have comm : ∀ {r : AR ⟶ C} {r' : AR' ⟶ C'} (hr : i ≫ r = 𝟙 C) (hr' : i' ≫ r' = 𝟙 C')
      (h : G ≫ r' = r ≫ F), B' ⋙ endCells hA' hr' _ _ ≅
        endCells hA hr a b ⋙ targetHom F rfl rfl := fun {r r'} hr hr' h ↦
    targetHomTrans G h (hobj a) (hobj b) (end_obj hr' _) (end_obj hr' _)
        (hend hr h a) (hend hr h b) ≪≫
      (targetHomTrans r rfl (end_obj hr a) (end_obj hr b) rfl rfl (hend hr h a) (hend hr h b)).symm
  let δ : targetHom F rfl rfl ⋙ idCells hA' i' _ _ ≅ idCells hA i a b ⋙ B' :=
    targetHomTrans F rfl rfl rfl rfl rfl (targetMap_obj_trans F rfl a).symm
        (targetMap_obj_trans F rfl b).symm ≪≫
      (targetHomTrans i hi rfl rfl (hobj a) (hobj b) _ _).symm
  have h := hasTwoArrowsOver_map_comp_iff (endIso hA hs a b) (endIso hA ht a b)
    (endIso hA' hs' ((targetMap hC hC' F oneLabel).obj a) ((targetMap hC hC' F oneLabel).obj b))
    (endIso hA' ht' _ _) (comm hs hs' hGs) (comm ht ht' hGt) δ (f := f) (g := g)
    (𝟙 ((targetHom F rfl rfl).obj g))
    (fun u v e ↦ hB.map_injective (by simpa using e)) ?_ p q
  · simpa [HasTwoCells] using h
  · refine (congrArg Function.Bijective (funext fun θ ↦ ?_)).mp
      ((Equiv.bijective ((δ.app g).symm.homToEquiv)).comp
        (⟨hB'.2.map_injective, hB'.1.map_surjective⟩ :
          Function.Bijective (B'.map (X := (idCells hA i a b).obj f)
            (Y := (idCells hA i a b).obj g))))
    show B'.map θ ≫ δ.inv.app g = _
    rw [CategoryTheory.Functor.map_id]
    exact congrArg (B'.map θ ≫ ·) (Category.comp_id (δ.inv.app g)).symm

/-- **Levelwise weak equivalences keep and reflect two different arrows**, when they commute with
identity arrows and with both ends. -/
theorem hasTwoCells_targetHom_iff (hs : i ≫ s = 𝟙 C) (ht : i ≫ t = 𝟙 C) (hs' : i' ≫ s' = 𝟙 C')
    (ht' : i' ≫ t' = 𝟙 C') (G : AR ⟶ AR') (hi : i ≫ G = F ≫ i') (hGs : G ≫ s' = s ≫ F)
    (hGt : G ≫ t' = t ≫ F) (hF : ∀ m k, IsWeakEquivalence ((F.app m).app k))
    (hG : ∀ m k, IsWeakEquivalence ((G.app m).app k)) {a b : LabelBicat hC oneLabel}
    {a' b' : LabelBicat hC' oneLabel} (ha : (targetMap hC hC' F oneLabel).obj a = a')
    (hb : (targetMap hC hC' F oneLabel).obj b = b') {f g : a ⟶ b} (p q : f ⟶ g) :
    HasTwoCells hA' hs' ht' ((targetHom F ha hb).map p) ((targetHom F ha hb).map q) ↔
      HasTwoCells hA hs ht p q := by
  exact hasTwoCells_targetHom_iff_of_fullyFaithful hs ht hs' ht' G hi hGs hGt
    (fun _ _ ↦ (full_faithful_targetHom hF rfl rfl).2)
    (fun hx hy ↦ full_faithful_targetHom hG hx hy) ha hb p q

end WeakEquivalence

/-- The curried map of fibrant models of a map of targets. -/
abbrev modelHom {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ D) :
    Functor.curry.obj (model C) ⟶ Functor.curry.obj (model D) :=
  Functor.curry.map (Canon.InjectiveReplacement.map (Functor.uncurry.map α))

/-- A target maps to its fibrant model. -/
def modelUnit (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    C ⟶ Functor.curry.obj (model C) :=
  Functor.currying.unitIso.hom.app C ≫
    Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))

/-- The map to the model is a levelwise weak equivalence. -/
theorem isWeakEquivalence_modelUnit (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (m : SegalGamma)
    (k : (Fin 2 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (((modelUnit C).app m).app k) :=
  (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (m, k)))

/-- The map to the model is natural. -/
theorem modelUnit_naturality {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ D) :
    modelUnit C ≫ modelHom α = α ≫ modelUnit D := by
  refine NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦
    ConcreteCategory.hom_ext _ _ fun y ↦ ?_))
  exact Canon.InjectiveReplacement.map_unit_apply (Functor.uncurry.map α) (m, k) y

/-- Composites to the identity give composites to the identity. -/
theorem modelHom_comp_eq_id {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {i : C ⟶ D}
    {s : D ⟶ C} (h : i ≫ s = 𝟙 C) : modelHom i ≫ modelHom s = 𝟙 _ := by
  rw [← Functor.map_comp, ← Canon.InjectiveReplacement.map_comp, ← Functor.map_comp, h,
    CategoryTheory.Functor.map_id, Canon.InjectiveReplacement.map_id,
    CategoryTheory.Functor.map_id]

/-- **In the fibrant models two different arrows are those of the targets.** -/
theorem hasTwoCells_modelUnit_iff {C AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hC : IsSymmetricMonoidalComplete C} {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR}
    {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C) (ht : i ≫ t = 𝟙 C)
    {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}
    {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model AR))}
    {a b : LabelBicat hC oneLabel} {a' b' : LabelBicat hM oneLabel}
    (ha : (targetMap hC hM (modelUnit C) oneLabel).obj a = a')
    (hb : (targetMap hC hM (modelUnit C) oneLabel).obj b = b') {f g : a ⟶ b} (p q : f ⟶ g) :
    HasTwoCells hMA (modelHom_comp_eq_id hs) (modelHom_comp_eq_id ht)
        ((targetHom (modelUnit C) ha hb).map p) ((targetHom (modelUnit C) ha hb).map q) ↔
      HasTwoCells hA hs ht p q :=
  hasTwoCells_targetHom_iff hs ht _ _ (modelUnit AR) (modelUnit_naturality i).symm
    (modelUnit_naturality s) (modelUnit_naturality t) (isWeakEquivalence_modelUnit C)
    (isWeakEquivalence_modelUnit AR) ha hb p q

end FusionFieldTheory.Extension
