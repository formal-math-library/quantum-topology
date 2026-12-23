/-
The closed unit and counit of the Serre words in charts.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ChainCharts

/-!
# The closed unit and counit of the Serre words in charts

On a loop, the unit and the counit of the adjunction of the Serre words insert or remove a pair of
opposite twists. Powers which induce these cancellations do not see this, so both atoms are
identities of circles in the charts.

## Main results

* `CobordismLow.FreeFramed.isGeneratedCell_strandUnit`, `isGeneratedCell_strandCounit`.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalPresentation.Free

/-- A 2-morphism of the positive point on a loop. -/
abbrev loopCell {f g : posPt ⟶ posPt} (φ : f ⟶ g) : loopHom f ⟶ loopHom g :=
  inContext negPt coevHom evHom φ

/-- Closings compose. -/
theorem inContext_comp {P : SymmetricMonoidalPresentation} {a b : Free P} (c : Free P)
    (s : unit ⟶ tensorObj a c) (t : tensorObj b c ⟶ unit) {f g h : a ⟶ b} (η : f ⟶ g)
    (θ : g ⟶ h) : inContext c s t (η ≫ θ) = inContext c s t η ≫ inContext c s t θ := by
  simp only [inContext]
  rw [← Bicategory.whiskerLeft_comp, ← comp_whiskerRight, ← HomFunctor.tensorHom₂_comp,
    Category.comp_id]

/-- The closing of an identity is one. -/
theorem inContext_id {P : SymmetricMonoidalPresentation} {a b : Free P} (c : Free P)
    (s : unit ⟶ tensorObj a c) (t : tensorObj b c ⟶ unit) (f : a ⟶ b) :
    inContext c s t (𝟙 f) = 𝟙 _ := by
  simp [inContext, HomFunctor.tensorHom₂_id]

/-- Cells on loops compose. -/
theorem loopCell_comp {f g h : posPt ⟶ posPt} (φ : f ⟶ g) (ψ : g ⟶ h) :
    loopCell (φ ≫ ψ) = loopCell φ ≫ loopCell ψ :=
  inContext_comp _ _ _ φ ψ

variable {F : FramedFrobenius ((unit : presentation.Free) ⟶ unit)} {W : IntPowers posPt}
  {r : rightTwist ≅ W.pow 1} {l : leftTwist ≅ W.pow (-1)}
  {γ : ∀ q : ℤ, loopHom (W.pow q) ≅ F.X (q + 1)}

/-- Equal exponents go to equal circles. -/
theorem loopCell_eqToHom {p q : ℤ} (h : p = q) :
    loopCell (eqToHom (congrArg W.pow h)) ≫ (γ q).hom =
      (γ p).hom ≫ eqToHom (congrArg F.X (congrArg (· + 1) h)) := by
  subst h
  rw [show loopCell (eqToHom (congrArg W.pow (rfl : p = p))) = 𝟙 _ from inContext_id _ _ _ _,
    Category.id_comp]
  exact (Category.comp_id _).symm

/-- A cell between words which is invisible to the charts of powers is so to those of circles. -/
theorem loopCell_loopChart {w w' : List Bool}
    (φ : IntPowers.word rightTwist leftTwist w ⟶ IntPowers.word rightTwist leftTwist w')
    (h : IntPowers.degree w = IntPowers.degree w')
    (hφ : φ ≫ (W.chart r l w').hom = (W.chart r l w).hom ≫ eqToHom (congrArg W.pow h)) :
    loopCell φ ≫ (loopChart F W r l γ w').hom =
      (loopChart F W r l γ w).hom ≫ eqToHom (congrArg F.X (congrArg (· + 1) h)) := by
  change loopCell φ ≫ loopCell (W.chart r l w').hom ≫ (γ _).hom =
    (loopCell (W.chart r l w).hom ≫ (γ _).hom) ≫ _
  rw [← Category.assoc (loopCell φ), ← loopCell_comp, hφ, loopCell_comp, Category.assoc,
    loopCell_eqToHom h, Category.assoc]

section

variable (hC : PastingsGenerated F W r l γ)
  (hex : ∀ f : (unit : presentation.Free) ⟶ unit,
    ∃ (ws : List (List Bool)) (π : f ≅ chainHom ws), IsPastingIso cusps π)

include hC in
/-- A cell between words which is invisible to the charts of powers is, on a loop, a composite of
circle operations. -/
theorem isGeneratedCell_loopCell {w w' : List Bool}
    (φ : IntPowers.word rightTwist leftTwist w ⟶ IntPowers.word rightTwist leftTwist w')
    (h : IntPowers.degree w = IntPowers.degree w')
    (hφ : φ ≫ (W.chart r l w').hom = (W.chart r l w).hom ≫ eqToHom (congrArg W.pow h)) :
    IsGeneratedCell F W r l γ (loopCell φ) := by
  refine .of_chart hC [w] [w'] (ρ_ (wordLoop w)).symm (ρ_ (wordLoop w')).symm
    ((isPastingIso_cohIso (.compId _)).symm) ((isPastingIso_cohIso (.compId _)).symm) ?_
  have e : chainDegrees [w] = chainDegrees [w'] := by simp [chainDegrees, h]
  have h' := FramedFrobenius.Generated.congr (F := F) rfl e (.swaps (.refl (chainDegrees [w])))
  convert h' using 1
  rw [eqToHom_refl, Category.id_comp, Category.id_comp, Iso.inv_comp_eq]
  change ((ρ_ (wordLoop w)).hom ≫ loopCell φ ≫ (ρ_ (wordLoop w')).inv) ≫
    MonoidalCategoryStruct.tensorHom (loopChart F W r l γ w').hom (𝟙 _) =
      MonoidalCategoryStruct.tensorHom (loopChart F W r l γ w).hom (𝟙 _) ≫ _
  have k : (ρ_ (wordLoop w)).hom ≫ loopCell φ ≫ (ρ_ (wordLoop w')).inv =
      MonoidalCategoryStruct.whiskerRight (loopCell φ) (MonoidalCategoryStruct.tensorUnit _) :=
    (Bicategory.whiskerRight_id _).symm
  rw [k, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id]
  change MonoidalCategoryStruct.whiskerRight _ _ ≫
      MonoidalCategoryStruct.whiskerRight _ (MonoidalCategoryStruct.tensorUnit _) =
    MonoidalCategoryStruct.whiskerRight _ (MonoidalCategoryStruct.tensorUnit _) ≫ _
  rw [← MonoidalCategory.comp_whiskerRight, loopCell_loopChart φ h hφ,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.eqToHom_whiskerRight]

/-- The hypothesis on states into a pair: a word twists the evaluation, and circles are beside. -/
abbrev EvChainNormal : Prop :=
  ∀ Y : tensorObj posPt negPt ⟶ (unit : presentation.Free), ∃ (w : List Bool)
    (ws : List (List Bool))
    (i : Y ≅ tensorHom (IntPowers.word rightTwist leftTwist w) (𝟙 negPt) ≫ evHom ≫ chainHom ws),
      IsPastingIso cusps i

variable (hY : EvChainNormal)

include hC hex hY in
/-- A 2-morphism of the positive point, closed by any context, is a composite of circle operations
when it is so on the loops of words. -/
theorem isGeneratedCell_inContext {f g : posPt ⟶ posPt} {η : f ⟶ g}
    (h : ∀ w, IsGeneratedCell F W r l γ
      (loopCell (η ▷ IntPowers.word rightTwist leftTwist w)))
    (q : tensorObj posPt negPt ⟶ unit) :
    IsGeneratedCell F W r l γ (inContext negPt coevHom q η) := by
  obtain ⟨w, ws, i, hi⟩ := hY q
  refine .of_isConjugate hC hex ?_ ((h w).whiskerRight hC hex (chainHom ws))
  exact ((IsConjugate.congr_whiskerRight _ hi).whiskerLeft _).trans
    (((((IsConjugate.whiskerRight_comp _ _ _).symm).trans
      ((IsConjugate.tensor_whiskerRight η _ _).symm.whiskerRight _)).trans
        (IsConjugate.whiskerRight_comp _ _ _).symm).whiskerLeft _ |>.trans
          (IsConjugate.whisker_assoc _ _ _).symm)

include hC hex hY in
/-- The closed unit of the Serre words is a composite of circle operations when powers induce
it. -/
theorem isGeneratedCell_strandUnit
    (hu : (W.cancel r l false).inv = strandAdjunction.unit) (q : tensorObj posPt negPt ⟶ unit) :
    IsGeneratedCell F W r l γ (inContext negPt coevHom q strandAdjunction.unit) := by
  refine isGeneratedCell_inContext hC hex hY (fun w ↦ ?_) q
  have e := W.chart_removePair r l false w []
  refine .of_isConjugate hC hex ?_ (isGeneratedCell_loopCell hC
    (IntPowers.removePair (W.cancel r l false) w []).inv
    (IntPowers.degree_removePair false [] w).symm
    (by
      have e' := congrArg
        (· ≫ eqToHom (congrArg W.pow (IntPowers.degree_removePair false [] w).symm)) e
      rw [Iso.inv_comp_eq]
      simpa using e'.symm))
  rw [← hu]
  refine (IsConjugate.tensor ?_ (.refl _)).whiskerRight evHom |>.whiskerLeft coevHom
  refine ⟨λ_ _, α_ _ _ _, isPastingIso_cohIso (.idComp _),
    by constructor <;> repeat' constructor, ?_⟩
  exact (Iso.hom_inv_id_assoc (λ_ _) _).symm.trans
    (congrArg ((λ_ _).hom ≫ ·) (Category.assoc _ _ _).symm)

include hC hex hY in
/-- The closed counit of the Serre words is a composite of circle operations when powers induce
it. -/
theorem isGeneratedCell_strandCounit
    (hv : (W.cancel r l true).hom = strandAdjunction.counit) (q : tensorObj posPt negPt ⟶ unit) :
    IsGeneratedCell F W r l γ (inContext negPt coevHom q strandAdjunction.counit) := by
  refine isGeneratedCell_inContext hC hex hY (fun w ↦ ?_) q
  refine .of_isConjugate hC hex ?_ (isGeneratedCell_loopCell hC
    (IntPowers.removePair (W.cancel r l true) w []).hom
    (IntPowers.degree_removePair true [] w) (W.chart_removePair r l true w []))
  rw [← hv]
  refine (IsConjugate.tensor ?_ (.refl _)).whiskerRight evHom |>.whiskerLeft coevHom
  refine ⟨α_ _ _ _, λ_ _, by constructor <;> repeat' constructor,
    isPastingIso_cohIso (.idComp _), ?_⟩
  exact (Iso.hom_inv_id_assoc (α_ _ _ _) _).symm

end

end CobordismLow.FreeFramed
