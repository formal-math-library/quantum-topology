/-
A loop beside a coupon without legs: the union and its renormalised value.
-/
import Canon.Export.CGP.SpaceGraph
import Canon.Lemmas.CGP.UnitValue.Value
import Canon.Lemmas.Export.CGP.CubeCircle

/-!
# A loop beside a coupon

A multiple `a` of the identity of the unit object colours a coupon without legs, which is a closed
ribbon graph.  Its union with a round circle below it, coloured `V_α`, has the renormalised value
`a d(α)`.

## Main definitions and results

* `Export.lowCircle`: the round circle in the lower half of the cube.
* `Export.exists_couponGraph`: the graph of one coupon in the upper half.
* `Export.isWithLoops_lowCircle`: their union.
* `CGP.UnitValue.isRenormalizedValue_loopDiagram_smul`: its renormalised value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB QuantumGroup UnrolledSl2

universe v u

noncomputable section

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- Strands beside a coupon without legs coloured by a multiple of the identity. -/
theorem eval_beside_coupon_smul [Preadditive C] {k : Type*} [CommRing k] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (a : k) (X : FreeMonoidalCategory (C × Bool)) :
    eval θ (beside (RibbonDiagramB.coupon FreeMonoidalCategory.unit FreeMonoidalCategory.unit
      (a • 𝟙 (𝟙_ C))) X) = a • 𝟙 (obj X) := by
  simp only [beside, eval_comp, eval_tensor, eval_id, eval_struct, project_map_leftUnitor_hom,
    project_map_leftUnitor_inv]
  change (λ_ (obj X)).inv ≫ ((a • 𝟙 (𝟙_ C)) ⊗ₘ 𝟙 (obj X)) ≫ (λ_ (obj X)).hom = a • 𝟙 (obj X)
  rw [tensorHom_id, MonoidalLinear.smul_whiskerRight]
  simp

end RibbonDiagramB

namespace CGP.UnitValue

variable {r : ℕ} [NeZero r]

/-- **`F'` of a loop coloured `V_α` below a coupon coloured `a` times the identity of the unit
object is `a d(α)`**, for `α ∈ (ℂ ∖ ℤ) ∪ rℤ`. -/
theorem isRenormalizedValue_loopDiagram_smul (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) (a : ℂ) :
    IsRenormalizedValue r
      (loopDiagram (typicalModule r α) (a • 𝟙 (𝟙_ (WeightModuleB r))) (left_mem_Icc.2 zero_le_one))
      (a * modifiedDim r α) := by
  set V := typicalModule r α
  set c := RibbonDiagramB.coupon (C := WeightModuleB r) FreeMonoidalCategory.unit
    FreeMonoidalCategory.unit (a • 𝟙 (𝟙_ (WeightModuleB r)))
  obtain ⟨D₀, hD₀, hiso⟩ := RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus V
  obtain ⟨G, hG⟩ : ∃ G : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty,
      G.figure = c.figure :=
    RibbonDiagramB.isDrawn_coupon (C := WeightModuleB r)
      FreeMonoidalCategory.unit FreeMonoidalCategory.unit (a • 𝟙 (𝟙_ (WeightModuleB r)))
  obtain ⟨S, hS⟩ := D₀.exists_isStack G
  have hfig : S.figure =
      ((RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).closure.comp c).figure := by
    obtain ⟨h1, h2⟩ := hS
    rw [hD₀, hG] at h1 h2
    exact Prod.ext h1 h2
  have hS' : (Diagram.roundAnnulus V true).IsStack G
      (loopDiagram V (a • 𝟙 (𝟙_ (WeightModuleB r))) (left_mem_Icc.2 zero_le_one)) :=
    figure_loopDiagram_zero V _ hG
  have hdef := (hiso.stack_left hS hS').isDeformableTo Boundary.isCentred_empty
    Boundary.isCentred_empty
  obtain ⟨t, ht⟩ := exists_isModifiedTrace r
  refine (isRenormalizedValue_iff_deformable hr _).2 ⟨t, ht, _, S, hfig, hdef, ht.1, V,
    WeightModuleB.projective_typicalModule hα, _,
    RibbonDiagramB.isotopicB_closure_beside c (FreeMonoidalCategory.of (V, true)), ?_⟩
  rw [RibbonDiagramB.eval_beside_coupon_smul]
  exact ((t ⟨V, WeightModuleB.projective_typicalModule hα⟩).map_smul a (𝟙 V)).trans
    (congrArg (a * ·) (ht.2 α (WeightModuleB.projective_typicalModule hα) hα))

end CGP.UnitValue

namespace Export

/-- The horizontal circle of radius `1/4` about the axis of the cube at the height `1/4`,
counterclockwise, with the vertical field. -/
def lowCircle : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.FramedLink.blackboard
    ((Knot.roundCircle (1 / 4) (1 / 4) (by norm_num)).translate !₂[1 / 2, 1 / 2, 0])
    (EuclideanSpace.single 2 1) fun i t c h => by
      have h0 : HasDerivAt (fun t => ((1 / 4 : ℝ) • Knot.unknotCurve t +
          (1 / 4 : ℝ) • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))) +
            !₂[1 / 2, 1 / 2, 0]) ((1 / 4 : ℝ) • deriv Knot.unknotCurve t) t :=
        ((((Knot.contDiff_unknotCurve.differentiable (by simp)).differentiableAt
          (x := t)).hasDerivAt.const_smul (1 / 4 : ℝ)).add_const _).add_const _
      have hd : deriv (((Knot.roundCircle (1 / 4) (1 / 4) (by norm_num)).translate
          !₂[1 / 2, 1 / 2, 0]) i) t = (1 / 4 : ℝ) • deriv Knot.unknotCurve t := h0.deriv
      rw [hd, smul_smul] at h
      exact Knot.single_ne_smul_deriv_unknotCurve t _ h

/-- The low circle, read with period one, is the round strand retracted to the lower half. -/
theorem spaceCoords_lowCircle (i : Fin 1) (s : ℝ) :
    spaceCoords (lowCircle.toFun i (2 * Real.pi * s)) = CGP.UnitValue.loopAt 0 s := by
  rw [CGP.UnitValue.loopAt_zero]
  simp [lowCircle, Knot.FramedLink.blackboard, Knot.Link.translate, Knot.Link.ofContDiff,
    Knot.roundCircle, Knot.unknotCurve, roundStrand, squeeze, level, spaceCoords, add_comm]
  norm_num

/-- The field of the low circle is vertical. -/
theorem spaceCoords_lowCircle_framing (i : Fin 1) (s : ℝ) :
    spaceCoords (lowCircle.framing i s) = ((0, 0, 1) : ℝ × ℝ × ℝ) := by
  simp [lowCircle, spaceCoords]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- There is a closed graph with one coupon, on the upper square, and no ribbons. -/
theorem exists_couponGraph (f : 𝟙_ C ⟶ 𝟙_ C) :
    ∃ T : Diagram (∅ : Boundary C) ∅, T.figure =
      (∅, {(unitSquare.domRestrict (CGP.UnitValue.squareAt 0), Arrow.mk f)}) := by
  obtain ⟨G, hG⟩ : ∃ G : Diagram (∅ : Boundary C) ∅, G.figure =
      (RibbonDiagramB.coupon FreeMonoidalCategory.unit FreeMonoidalCategory.unit f).figure :=
    RibbonDiagramB.isDrawn_coupon FreeMonoidalCategory.unit FreeMonoidalCategory.unit f
  obtain ⟨T, h1, h2⟩ := (emptyGraph C).exists_isStack G
  have hf2 : (RibbonDiagramB.coupon FreeMonoidalCategory.unit FreeMonoidalCategory.unit
      f).figure.2 = {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk f)} := by
    simp [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends, RibbonDiagramB.rowIso]
    exact congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id f))
  have hf1 : (RibbonDiagramB.coupon FreeMonoidalCategory.unit FreeMonoidalCategory.unit
      f).figure.1 = ∅ := by
    simp [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends]
  have he : unitSquare.domRestrict (CGP.UnitValue.squareAt 0) =
      squeeze true ∘ unitSquare.domRestrict RibbonDiagramB.square :=
    funext fun q => CGP.UnitValue.squareAt_zero q.2
  rw [figure_emptyGraph, hG] at h1 h2
  refine ⟨T, Prod.ext (h1.trans ?_) (h2.trans ?_)⟩
  · simp only [Figure.map_squeeze, hf1, image_empty, union_empty]
  · simp only [Figure.map_squeeze, hf2, image_singleton, image_empty, empty_union]
    rw [he]

/-- The circle and the square are the union of the graph of one coupon with the low circle. -/
theorem isWithLoops_lowCircle (V : C) (f : 𝟙_ C ⟶ 𝟙_ C) {T : Diagram (∅ : Boundary C) ∅}
    (hT : T.figure = (∅, {(unitSquare.domRestrict (CGP.UnitValue.squareAt 0), Arrow.mk f)})) :
    IsWithLoops T lowCircle (fun _ => V)
      (CGP.UnitValue.loopDiagram V f (left_mem_Icc.2 zero_le_one)) fun _ => (0 : Fin 1) := by
  refine ⟨fun i j _ => Subsingleton.elim i j, fun i => ⟨rfl, rfl, rfl, fun s =>
    ⟨(spaceCoords_lowCircle i s).symm, 1, one_pos, 0, ?_⟩⟩, ?_⟩
  · rw [spaceCoords_lowCircle_framing, one_smul, zero_smul, add_zero]
    show CGP.UnitValue.loopFrame 0 = _
    simp [CGP.UnitValue.loopFrame]
  · rw [hT]
    refine Prod.ext (Set.eq_empty_of_forall_notMem ?_) ?_
    · rintro _ ⟨⟨r, s, -, a, -, b, -, e, rfl⟩, hne⟩
      exact hne 0 s rfl
    · refine Set.ext fun w => ⟨?_, ?_⟩
      · rintro ⟨c, rfl⟩
        exact rfl
      · rintro rfl
        exact ⟨(0 : Fin 1), rfl⟩

end Export
