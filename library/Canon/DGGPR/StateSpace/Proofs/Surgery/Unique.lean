import Canon.DGGPR.StateSpace.Proofs.Surgery.Normalised
import Canon.DGGPR.StateSpace.Proofs.Words.BlowDown
import Canon.DGGPR.StateSpace.Proofs.Words.GraphValue
import Canon.DGGPR.StateSpace.Proofs.Words.Reversal
import Canon.Lyubashenko.Proofs.Bichrome.RenormalizedSetting

/-!
# Bichrome graphs in closed manifolds have one value

The value of graphs in space with readable coupons is that of a plain word. It obeys the laws of red
loops, and on the graph of a surgery presentation, with one new label on the red edges, it is the
value of the bichrome graph. So the normalised value does not depend on the presentation.

## Main results

* `DGGPR.redLaws_openedValue_of_unimodular`: the laws of red loops.
* `DGGPR.IsRenormalizedValueAt.unique`: **a bichrome graph in a closed manifold has one value**.
-/

open CategoryTheory MonoidalCategory Set Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat RibbonGraphB
open Lyubashenko.Contraction Lyubashenko.Bichrome
open RibbonDiagramB.OtherBridge (BracketedColour forgetWord rowsReading)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DGGPR

section Space

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {hj : IsRightDualCoend F j} {α : 𝟙_ C ⟶ F}
  {red : C → Prop} {I : ObjectProperty C} {hI : ModifiedTrace.IsIdeal I} {k : Type w} [Zero k]
  {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
  {ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
    t P (f ≫ g) = t Q (g ≫ f)}
  {J : ∀ ⦃s t : List (TangleEnd C)⦄, Box C s t → List (TangleEnd C) → List (Sl C)}

/-- **The value of the graph in space of a diagram** is that of a plain word in the place of the
word of a presentation. -/
theorem openedValue_spaceGraph {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {d : SlicedTangle C (BracketedColour C) [] []} (hE : G.IsPresentedBy E)
    (hd : rowsReading.value E = DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) d)
    (hr : IsReadable J (valueExchange hj α red hI ht) (forgetWord d).slices) {Z : List (Sl C)}
    (hZ : IsOpened J (valueExchange hj α red hI ht) (forgetWord d).slices Z) (R : G.Realisation) :
    IsReadableGraph J (valueExchange hj α red hI ht) R.spaceGraph ∧
      openedValue hj α red hI ht J R.spaceGraph = value j α red t Z := by
  obtain ⟨G₀, hiso, hdraw⟩ := exists_isDrawing_of_isPresentedBy hE hd R
  rw [← slices_mapDiagram_idTransfer] at hr hZ
  have h : R.spaceGraph.IsIsotopic G₀ := by
    rw [Diagram.Realisation.spaceGraph, Diagram.colourLabelling_eq_labelling]
    exact hiso
  have hG := (isReadableGraph_of_isDrawing hr hZ hdraw).of_isIsotopic (.symm _ _ h)
  exact ⟨hG, openedValue_eq hG h hdraw hZ⟩

end Space

section Laws

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}

/-- **The value of readable graphs obeys the laws of red loops** with the factors `Δ±`. -/
theorem redLaws_openedValue_of_unimodular (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C)) (hF : IsDualCoend (𝟭 C) F i)
    (hm : IsDualCoendMul (𝟭 C) hF m) (hε : IsCoendCounit (𝟭 C) F i ε)
    (hΛ : IsTwoSidedIntegral m ε Λ) {dp dm : k} (hs : Lyubashenko.IsStabilizationPair k θ i Λ dp dm)
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) {red : C → Prop} {ρ : C} (hρ : red ρ) :
    letI := toOtherRibbonCategory θ hθ
    ∀ J : ∀ ⦃s t : List (TangleEnd C)⦄, Box C s t → List (TangleEnd C) → List (Sl C),
      RibbonValue.RedLaws (openedValue (isRightDualCoend_toRightCoendLeg hF) Λ red ht.2.1
          (t := fun P f => t P f) ht.2.2.1 J) ρ
        (IsReadableGraph J (valueExchange (isRightDualCoend_toRightCoendLeg hF) Λ red ht.2.1
          (t := fun P f => t P f) ht.2.2.1)) dp dm := by
  let _ := toOtherRibbonCategory θ hθ
  obtain ⟨ε', θF, hε', hθF, hdp, hdm, hp, hq⟩ := hs
  obtain rfl : ε' = ε := hF.hom_ext fun X => (hε'.2 X).trans (hε.2 X).symm
  have : Infinite C := ⟨fun h => by
    obtain ⟨ρ, hρ⟩ := exists_freshColour hC h1 (Set.finite_univ (α := C))
    exact hρ (mem_univ ρ)⟩
  have he : ∀ X : C, i X ≫ ε' = ε_ (ᘁX : C) X := fun X => by simpa using hε.2 X
  obtain ⟨γ, hγ, hΛγ⟩ := exists_antipode_fixing hC h1 hu hF hm he hΛ
  have hθF' : ∀ X : C, i X ≫ θF.inv = ((θ.inv.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X := fun X => by
    rw [Iso.comp_inv_eq, Category.assoc, hθF, ← comp_whiskerRight_assoc]
    simp
  refine fun J => redLaws_openedValue t ht.2.2.1 hp hq (fun o A => ?_)
    (fun _ hS => exists_freshColour hC h1 hS) hρ fun G L s hd hd' hG =>
      openedValue_redLoops_reverse (isReversalFixed_integral hθ hF hγ he hΛγ) hG hρ L s hd hd'
  refine exists_kinkedCircleForm_integral hθ hF hγ hm he hΛ hΛγ o A
    (toRightCoendLeg_comp_twistForm hθ he hθF hθF' o) ?_
  cases o
  exacts [hdm, hdp]

end Laws

section Manifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}
  {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {T : InManifold (BichromeColour C) o}

/-- **A bichrome graph in a closed manifold has one value**, when the pairing of the coend is
non-degenerate. -/
theorem IsRenormalizedValueAt.unique [T2Space M] [CompactSpace M] [Nonempty M]
    (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) (hθ : IsRibbon θ)
    (hu : IsDistinguishedInvertible (𝟙_ C)) {hF : IsDualCoend (𝟭 C) F i}
    (hw : IsLeftCoendPairing F i w) (hn : IsNondegeneratePairing w)
    {V V' : C} {z z' : k} (hz : IsRenormalizedValueAt k θ hF Λ t D δ T V z)
    (hz' : IsRenormalizedValueAt k θ hF Λ t D δ T V' z') : z = z' := by
  let _ := toOtherRibbonCategory θ hθ
  obtain ⟨ht, -, m, ε, hm, hε, hΛ⟩ : ModifiedTrace.IsRightTrace θ (isProjective C) t ∧
      Lyubashenko.IsNonzeroIntegral hF Λ := by
    obtain ⟨-, _, _, _, _, _, _, _, -, -, hx, -⟩ := hz
    exact ⟨hx.1, hx.2.1⟩
  obtain ⟨H, hH⟩ := exists_hasFingers hC h1 ht.2.1 hw hn
  refine IsRenormalizedValueAt.eq_of_redLaws (fun S hS => ?_) hz hz'
  obtain ⟨ρ, hρ⟩ := exists_freshColour hC h1 (hS.union (Set.toFinite {F, (Fᘁ : C), H}))
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hρ
  obtain ⟨hρ, hF₁, hF₂, hH'⟩ := hρ
  refine ⟨ρ, hρ, _, _, fun dp dm hs =>
      redLaws_openedValue_of_unimodular hC h1 hθ hu hF hm hε hΛ hs ht (red := (· = ρ)) rfl
        (legReading i H (· = ρ) fun X => ¬ X = ρ ∧ isProjective C X),
    fun G L hd h => h.of_withLoops fun _ h => h.1 rfl, fun G V x hx hG R => ?_⟩
  obtain ⟨E, d, Z, hE, hd, hr, hZ, -, rfl⟩ := hx.exists_isOpened (red := (· = ρ)) hC h1
    (fun _ => rfl) ht (hH _) (Ne.symm hH') (Ne.symm hF₁) (Ne.symm hF₂)
    (fun r c hr hc => hG r (hc ▸ hr)) rfl
  exact openedValue_spaceGraph hE hd hr hZ R

end Manifold

end DGGPR

end
