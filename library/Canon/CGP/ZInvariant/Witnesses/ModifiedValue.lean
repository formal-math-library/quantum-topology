/-
A value of the invariant `N` computed from a local modification, in the 3-sphere.
-/
import Canon.CGP.ZInvariant
import Canon.CGP.ZInvariant.Witnesses.Compatible
import Canon.Lemmas.CGP.Modification.Example
import Canon.Lemmas.CGP.Modification.UnknotExample
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.Checks.RibbonGraph.Meridian.FreelyHomotopic
import Canon.Lemmas.Links3.Tangle.ClosureValue
import Canon.Lemmas.RibbonDiagram.ClosureTrace
import Canon.Lemmas.RibbonDiagram.RowDuality
import Canon.Lemmas.RibbonGraph.FamilyPieces

/-!
# A value computed from a local modification

In the 3-sphere charted over the half-space let `T` be the graph made of two coupons, coloured by
the coevaluation and the evaluation of a typical module `V_α`, `α` not an integer, and of an edge
coloured `V_α ⊗ V_α^*` from the first to the second, with the zero class.  The edge can be replaced
by `Γ_α`, which gives a local modification `(T', ω')`.  Both graphs are isotopic to the closure of
an expression cut on the projective module `V_α ⊗ V_α^*`, on which the modified trace takes the
value `d(α)`.  So `d(α)` is the value of `N` on both triples.

* `CGP.isotopic_closure_of_row`: cutting a closed expression at a row.
* `CGP.isSurgeryValue_halfSpaceSphereGraph_of_isCompatible`: in the 3-sphere the values of `F'` are
  values of `N`, for every compatible class.
* `CGP.isRenormalizedValue_dualPair`: the value of `F'` on the two graphs.
* `CGP.exists_isProjectiveModification_isSurgeryValue`: the local modification and the two values.
-/

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB RibbonSkein AlgebraicTopology
  QuantumGroup.UnrolledSl2
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

/-- A closed expression that passes through the row `X` is isotopic to the closure of the
expression cut open there. -/
theorem isotopic_closure_of_row {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {X : FreeMonoidalCategory (C × Bool)}
    (A : RibbonDiagramB C FreeMonoidalCategory.unit X)
    (B : RibbonDiagramB C X FreeMonoidalCategory.unit) :
    RibbonDiagramB.IsotopicB (B.comp A).closure (A.comp B) :=
  let _ := RibbonDiagramB.Row.rightRigid (C := C)
  RibbonDiagramB.Row.isotopic ((RibbonDiagramB.Row.mk_closure (B.comp A)).trans
    ((TensorCat.ribbonTrace_comm (RibbonDiagramB.Row.twist (C := C)) (RibbonDiagramB.Row.mk B)
      (RibbonDiagramB.Row.mk A)).trans
      (Published3.ClosureValue.ribbonTrace_unit _ (RibbonDiagramB.Row.isTwist (C := C)) _)))

variable {r : ℕ} [NeZero r]

/-- In the 3-sphere charted over the half-space, with a compatible class, for `r` not divisible by
`4`, every value of `F'` on a closed diagram is a value of `N` on the graph that it draws. -/
theorem isSurgeryValue_halfSpaceSphereGraph_of_isCompatible (h4 : ¬ 4 ∣ r) (Λ : ClosedDiagram r)
    {w : singularCohomologyB ℤ ↥((halfSpaceSphereGraph Λ).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hc : IsCompatible r (halfSpaceSphereGraph Λ) w) {x : ℂ} (hx : IsRenormalizedValue r Λ x) :
    IsSurgeryValue r (halfSpaceSphereGraph Λ) w x := by
  have hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ) := by
    by_contra h
    refine not_isRenormalizedValue_of_forall_not_isProjective (fun V hV hP => h ?_) x hx
    rw [Diagram.colours_figure] at hV
    obtain ⟨ρ, rfl⟩ := hV
    exact ⟨ρ, hP⟩
  choose μ hμ using fun ρ => (halfSpaceSphereDrawing Λ).exists_isMeridian ρ
  refine ⟨h4, hc, 0, emptyLink, emptyTube, _, Λ, fun i => i.elim0,
    fun ρ => singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop (μ ρ)) w,
    fun i => i.elim0, x,
    ⟨⟨isSurgeryPresentation_halfSpaceSphereGraph Λ _, fun ρ p a b hd μ' hμ' => ?_⟩,
      Or.inr ⟨rfl, hΛ⟩⟩, fun i => i.elim0, (isColouredValue_zero_iff _ _ _).2 hx, ?_⟩
  · exact Checks.RibbonGraph.evalLoop_eq_of_isMeridian w
      ((halfSpaceSphereDrawing Λ).isMeridian_of_isMeridianDisc hd (fun _ _ _ => mem_univ _) hμ')
      (hμ ρ)
  · rw [surgeryNormalization, Matrix.posInertia_of_isEmpty, Matrix.negInertia_of_isEmpty]
    simp

/-- The closed expression made of the coupon of the coevaluation of `V`, an expression `D` from the
row `V ⊗ V^*` to itself and the coupon of the evaluation of `V`. -/
def dualPair (V : WeightModuleB r) (D : RibbonDiagramB (WeightModuleB r)
      (FreeMonoidalCategory.of (V ⊗ Vᘁ, true)) (FreeMonoidalCategory.of (V ⊗ Vᘁ, true))) :
    RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (RibbonDiagramB.coupon FreeMonoidalCategory.unit (FreeMonoidalCategory.of (V ⊗ Vᘁ, true))
    (η_ V Vᘁ)).comp (D.comp (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V ⊗ Vᘁ, true))
      FreeMonoidalCategory.unit (ModifiedTrace.twistedEvaluation (WeightModuleB.twist r) V)))

/-- If `D` is the identity of `V_α ⊗ V_α^*` in the category, `α` not an integer, then the pair of
coupons with `D` between them has the value `d(α)` of `F'`: it is cut on `V_α ⊗ V_α^*`, and the
partial trace of the evaluation followed by the coevaluation is the identity of `V_α`. -/
theorem isRenormalizedValue_dualPair (hr : 2 ≤ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    {D : RibbonDiagramB (WeightModuleB r)
      (FreeMonoidalCategory.of (typicalModule r α ⊗ (typicalModule r α)ᘁ, true))
      (FreeMonoidalCategory.of (typicalModule r α ⊗ (typicalModule r α)ᘁ, true))}
    (hD : RibbonDiagramB.eval (WeightModuleB.twist r) D = 𝟙 _) {Λ : ClosedDiagram r}
    (hΛ : Λ.figure = (dualPair (typicalModule r α) D).figure) :
    IsRenormalizedValue r Λ (modifiedDim r α) := by
  obtain ⟨t, ht⟩ := exists_isModifiedTrace r
  have hV : isProjective (WeightModuleB r) (typicalModule r α) :=
    WeightModuleB.projective_typicalModule (Or.inl hα)
  have hP : isProjective (WeightModuleB r) (typicalModule r α ⊗ (typicalModule r α)ᘁ) :=
    projective_typicalModule_tensor (Or.inl hα) _
  refine ⟨hr, t, ht, _, ⟨Λ, hΛ, Relation.EqvGen.refl _⟩, ht.1, _, hP, _,
    isotopic_closure_of_row _ _, ?_⟩
  have h := RibbonDiagramB.trace_whiskerRight_comp_twistedEvaluation ht.1 ⟨_, hV⟩ hP (𝟙 _)
  rw [ht.2 α hV (Or.inl hα)] at h
  have key : ∀ {V U : WeightModuleB r} (b : V ⊗ U ⟶ 𝟙_ _) (a : 𝟙_ _ ⟶ V ⊗ U) (e : V ⊗ U ⟶ V ⊗ U),
      e = 𝟙 _ → (e ≫ b) ≫ a = (𝟙 V ▷ U) ≫ b ≫ a := by
    rintro V U b a _ rfl
    simp
  exact (congrArg (t ⟨_, hP⟩) (key _ _ _ hD)).trans h

/-- **A value computed from a local modification.**  For `r ≥ 2` not divisible by `4` and `α` not an
integer, the pair of coupons joined by an edge coloured `V_α ⊗ V_α^*`, with the zero class, has the
value `d(α)` of `N`; the graph with `Γ_α` in the place of the edge carries a class that makes it a
local modification, and it has the value `d(α)` of `N` too. -/
theorem exists_isProjectiveModification_isSurgeryValue (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n) :
    IsSurgeryValue r (cubeGraph isOrientedCube_halfSpaceStereo
      (dualPair (typicalModule r α) (RibbonDiagramB.id _))) 0 (modifiedDim r α) ∧
    ∃ w' : singularCohomologyB ℤ ↥((cubeGraph isOrientedCube_halfSpaceStereo
        (dualPair (typicalModule r α) (RibbonDiagramB.bigon (𝟙 _) (𝟙 _)))).support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      IsProjectiveModification
        (cubeGraph isOrientedCube_halfSpaceStereo
          (dualPair (typicalModule r α) (RibbonDiagramB.id _))) 0
        (cubeGraph isOrientedCube_halfSpaceStereo
          (dualPair (typicalModule r α) (RibbonDiagramB.bigon (𝟙 _) (𝟙 _)))) w' ∧
      IsSurgeryValue r (cubeGraph isOrientedCube_halfSpaceStereo
        (dualPair (typicalModule r α) (RibbonDiagramB.bigon (𝟙 _) (𝟙 _)))) w'
        (modifiedDim r α) := by
  -- the graph drawn by a pair has the value `d(α)`, for every compatible class
  have hvalue : ∀ (D : RibbonDiagramB (WeightModuleB r)
      (FreeMonoidalCategory.of (typicalModule r α ⊗ (typicalModule r α)ᘁ, true))
      (FreeMonoidalCategory.of (typicalModule r α ⊗ (typicalModule r α)ᘁ, true))),
      RibbonDiagramB.eval (WeightModuleB.twist r) D = 𝟙 _ →
      ∀ w, IsCompatible r (cubeGraph isOrientedCube_halfSpaceStereo
        (dualPair (typicalModule r α) D)) w →
      IsSurgeryValue r (cubeGraph isOrientedCube_halfSpaceStereo
        (dualPair (typicalModule r α) D)) w (modifiedDim r α) := by
    intro D hD
    obtain ⟨Λ, hΛ⟩ : ∃ Λ : ClosedDiagram r, Λ.figure = (dualPair (typicalModule r α) D).figure :=
      (dualPair (typicalModule r α) D).isDrawn
    have e : cubeGraph isOrientedCube_halfSpaceStereo (dualPair (typicalModule r α) D) =
        halfSpaceSphereGraph Λ := InManifold.ext_figure (by
      rw [figure_cubeGraph, StandingUnknot.figure_halfSpaceSphereGraph, hΛ])
    rw [e]
    exact fun w hc => isSurgeryValue_halfSpaceSphereGraph_of_isCompatible h4 Λ hc
      (isRenormalizedValue_dualPair hr hα hD hΛ)
  have hV := (hasDegree_typicalModule_iff r α _).2 rfl
  have hP := WeightModuleB.hasDegree_tensor hV (WeightModuleB.hasDegree_dual hV)
  rw [add_neg_cancel] at hP
  obtain ⟨w', hmod⟩ := exists_isProjectiveModification_halfSpaceSphere _ _ _ _ hα
    (projective_typicalModule_tensor (Or.inl hα) (typicalModule r α)ᘁ) (Category.id_comp _) hP
    (WeightModuleB.hasDegree_dual hV)
    (fun _ hz => colour_eq_of_mem_figure_coupon_unit_of (η_ _ _) hz ▸ hP)
    (fun _ hz => colour_eq_of_mem_figure_coupon_of_unit
      (ModifiedTrace.twistedEvaluation (WeightModuleB.twist r) _) hz ▸ hP)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc⟩ := id hmod
  exact ⟨hvalue _ rfl 0 hmod.isCompatible_left, w', hmod, hvalue _ (Category.comp_id _) w' hc⟩

end CGP
