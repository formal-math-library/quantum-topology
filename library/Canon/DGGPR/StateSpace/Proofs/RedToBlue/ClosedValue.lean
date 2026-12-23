import Canon.DGGPR.StateSpace.Proofs.RedToBlue.ClosedTurn
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.TurnCoupon
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.TurnsBlue

/-!
# Red cycles of closed bichrome cobordisms turn blue

Beside a projective edge a red cycle is made blue by a coupon on the edge, and closed bichrome
cobordisms that differ in this way have the same value.

## Main results

* `DGGPR.exists_turnsBlue`: a pair of expressions by which a red cycle turns blue.
* `DGGPR.exists_isTurn_imp_eq`: the values of closed cobordisms agree.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB RibbonGraphB Lyubashenko

noncomputable section

universe w v u

namespace DGGPR

open LabelColour

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Nontrivial C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C]
  [Limits.HasBinaryBiproducts C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}

/-- The arc beside a projective blue edge turns into the coupon `turned c` on the edge. -/
theorem turnsBlue_turned (hθ : TensorCat.IsRibbon θ) (hΛ : IsNonzeroIntegral hF Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) {P V : C} (hV : isProjective C V)
    (c : blue V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => red C 0) (blue V)))
    (hc : (c.app ⟨![P, P]⟩ : V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => P) V)) ≫
      bottomLegs i 1 (fun _ => P) V = (λ_ V).inv ≫ powPoint Λ 1 ▷ V) :
    TurnsBlue k θ hF Λ t P V ![.id (turnRow V), turned c] := by
  refine turnsBlue_of_isotopicB hθ hΛ ht hV (Fin.forall_fin_two.2 ⟨fun z hz => ?_, fun z hz => ?_⟩)
    (.id (turnRow V)) (.id (.of (red C 0, true))) (joinArc (red C 0) (blue V)) c hc
    ((isotopicB_id_zigzag _ _).trans (.symm (.id_comp _))) (.symm (.id_comp _))
  · have e : strandColours (.id (turnRow V)) = {red C 0} ∪ {blue V} :=
      (endColours_tensor _ _).trans (congrArg₂ _ (endColours_of _) (endColours_of _))
    exact (e.subset (colours_figure_subset_strandColours _ ⟨z, hz, rfl⟩)).imp_right
      fun h => ⟨V, h⟩
  · exact (strandColours_turned c (colours_figure_subset_strandColours _ ⟨z, hz, rfl⟩)).imp_right
      fun h => ⟨V, h⟩

/-- **The pair of expressions** by which a red cycle turns blue beside a projective edge. -/
theorem exists_turnsBlue (hθ : TensorCat.IsRibbon θ) (hΛ : IsNonzeroIntegral hF Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (P : C)
    [Epi (TensorCat.toRightCoendLeg i P)] {V : C} (hV : Projective V) :
    ∃ E : RibbonDiagramB (LabelColour (Fin 2) C) (turnRow V) (turnRow V),
      (∀ z ∈ (Spanning.columnFigure E).1, z.2.2.2 = red C 0 ∨ ∃ V, z.2.2.2 = blue V) ∧
      (∀ w ∈ E.figure.2, ∃ f : Arrow C, ∀ X, Arrow.mk (w.2.hom.app ⟨![P, X]⟩) = f) ∧
      TurnsBlue k θ hF Λ t P V ![.id (turnRow V), E] := by
  obtain ⟨c₀, hc₀⟩ := exists_comp_bottomLegs (i := i) Λ P hV
  obtain ⟨c, hc⟩ := exists_family c₀
  exact ⟨turned c, fun z hz => (strandColours_turned c
    (Spanning.mem_strandColours_of_mem_columnFigure _ hz)).imp_right fun h => ⟨V, h⟩,
    fun w hw => exists_arrow_turned c hc hw,
    turnsBlue_turned hθ hΛ ht hV c ((congrArg (· ≫ _) (hc P)).trans hc₀)⟩

/-- **Red cycles turn blue** beside projective edges, for the values of closed cobordisms. -/
theorem exists_isTurn_imp_eq (hθ : TensorCat.IsRibbon θ)
    (hΛ : IsNonzeroIntegral hF Λ) (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hR : IsRenormalizationPair k θ i Λ D δ) (P : C) [Epi (TensorCat.toRightCoendLeg i P)]
    {Z : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k}
    (hZ : ∀ X, X.IsAdmissible → ∀ z, IsClosedValue k θ hF Λ t D δ X z ↔ z = Z X)
    (hcongr : ∀ X X', X.toDecorated.IsDiffeomorphic X'.toDecorated → Z X = Z X')
    (hmul : ∀ M N X, M.toDecorated.IsGluing N.toDecorated X.toDecorated → Z X = Z M * Z N)
    (V : C) (hV : Projective V) : ∃ (P : C)
    (E : RibbonDiagramB (LabelColour (Fin 2) C) (turnRow V) (turnRow V)),
    (∀ z ∈ (Spanning.columnFigure E).1, z.2.2.2 = red C 0 ∨ ∃ V, z.2.2.2 = blue V) ∧
    (∀ w ∈ E.figure.2, ∃ f : Arrow C, ∀ X, Arrow.mk (w.2.hom.app ⟨![P, X]⟩) = f) ∧
    ∀ X X' : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible →
        BichromeCobordism.IsTurn P ![.id _, E] X X' → Z X = Z X' := by
  obtain ⟨E, hE, hE', h⟩ := exists_turnsBlue (θ := θ) (t := t) hθ hΛ ht P hV
  refine ⟨P, E, hE, hE', fun X X' hX hX' hXX' => h.eq_of_isTurn ?_ hR hZ hcongr hmul hX hX' hXX'⟩
  show ∃ z ∈ (Spanning.columnFigure (.id (turnRow V))).1, _
  rw [Spanning.columnFigure_id_pair]
  exact ⟨_, .inl ⟨0, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

end DGGPR

end
