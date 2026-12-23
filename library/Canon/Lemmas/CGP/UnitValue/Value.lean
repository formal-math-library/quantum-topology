/-
The renormalised value of a loop with a coupon of the identity of the unit object beside it.
-/
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.UnitValue.Expression
import Canon.Lemmas.CGP.UnitValue.Loop
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Isotopy
import Canon.Lemmas.RibbonGraph.Stacking

/-!
# The value of `F'` on a loop and a coupon of the unit object

The closure of a strand followed by a coupon without legs is drawn by the stack of the two
drawings, which is deformed into the circle and the square `CGP.UnitValue.loopDiagram` at the
time `1`.  With the coupon coloured by the identity, cutting the loop leaves the identity.

## Main results

* `CGP.UnitValue.figure_loopDiagram_zero`: the straight ends of the deformation.
* `CGP.UnitValue.isRenormalizedValue_loopDiagram`: the value is `d(α)`.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB QuantumGroup UnrolledSl2

universe v u

noncomputable section

namespace CGP.UnitValue

/-- At the time `0` the circle is the round circle retracted to the lower half of the cube. -/
theorem loopAt_zero (s : ℝ) : loopAt 0 s = squeeze false (roundStrand s) := by
  simp [loopAt, planeOne, planeTwo, roundStrand, squeeze, level]
  norm_num

/-- At the time `0` the square is the square of a coupon retracted to the upper half. -/
theorem squareAt_zero {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    squareAt 0 q = squeeze true (RibbonDiagramB.square q) := by
  have h : 2 + q.2 ≤ 6 := by
    have : q.2 ≤ 1 := hq.2.2
    linarith
  simp [squareAt, moebiusRe, moebiusIm, moebiusDen_eq h, squeeze, level, RibbonDiagramB.square]
  constructor <;> ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- At the time `0` the diagram is the stack of the round annulus and a coupon without legs. -/
theorem figure_loopDiagram_zero (V : C) (f : 𝟙_ C ⟶ 𝟙_ C)
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hG : G.figure = (RibbonDiagramB.coupon FreeMonoidalCategory.unit FreeMonoidalCategory.unit
      f).figure) :
    (Diagram.roundAnnulus V true).IsStack G (loopDiagram V f (left_mem_Icc.2 zero_le_one)) := by
  have ho : ∀ a : ℝ, a * outward true = a := fun a => by simp [outward]
  have hd : ∀ s, deriv (loopAt 0) s = squeezeL (deriv roundStrand s) := fun s => by
    rw [show loopAt 0 = fun s => squeeze false (roundStrand s) from funext loopAt_zero]
    exact deriv_squeeze_comp false ((contDiff_roundStrand.differentiable (by simp)) s)
  have hn : loopFrame 0 = (2 : ℝ) • squeezeL ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp [loopFrame, squeezeL_apply]
  have hf2 : (RibbonDiagramB.coupon FreeMonoidalCategory.unit FreeMonoidalCategory.unit
      f).figure.2 = {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk f)} := by
    simp [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends, RibbonDiagramB.rowIso]
    exact congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id f))
  have hf1 : (RibbonDiagramB.coupon FreeMonoidalCategory.unit FreeMonoidalCategory.unit
      f).figure.1 = ∅ := by
    simp [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends]
  unfold Diagram.IsStack
  rw [hG]
  refine ⟨?_, ?_⟩
  · simp only [Figure.map_squeeze, hf1, image_empty, union_empty]
    ext w
    constructor
    · rintro ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨_, ⟨(0 : Fin 1), s, hs, a, ha, b * 2, mul_pos hb two_pos, c, rfl⟩, ?_⟩
      change (squeeze false (roundStrand s), squeezeL ((a * outward true) • deriv roundStrand s),
        squeezeL ((b * 2) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) + c • deriv roundStrand s), V) =
        (loopAt 0 s, (a * outward true) • deriv (loopAt 0) s,
          b • loopFrame 0 + c • deriv (loopAt 0) s, V)
      rw [loopAt_zero, hd, hn, map_smul, map_add, map_smul, map_smul, smul_smul]
    · rintro ⟨_, ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨(0 : Fin 1), s, hs, a, ha, b / 2, by positivity, c, ?_⟩
      change (squeeze false (roundStrand s), squeezeL ((a * outward true) • deriv roundStrand s),
        squeezeL (b • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) + c • deriv roundStrand s), V) =
        (loopAt 0 s, (a * outward true) • deriv (loopAt 0) s,
          (b / 2) • loopFrame 0 + c • deriv (loopAt 0) s, V)
      rw [loopAt_zero, hd, hn, map_smul, map_add, map_smul, map_smul, smul_smul,
        div_mul_cancel₀ b two_ne_zero]
  · simp only [Figure.map_squeeze, hf2, image_singleton]
    have he : unitSquare.domRestrict (squareAt 0) =
        squeeze true ∘ unitSquare.domRestrict RibbonDiagramB.square :=
      funext fun q => squareAt_zero q.2
    have h0 : (Diagram.roundAnnulus V true).figure.2 = ∅ :=
      range_eq_empty_iff.2 (inferInstanceAs (IsEmpty (Fin 0)))
    rw [h0, image_empty, empty_union]
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨c, rfl⟩
      exact Prod.ext he rfl
    · rintro rfl
      exact ⟨(0 : Fin 1), Prod.ext he rfl⟩

variable {r : ℕ} [NeZero r]

/-- **`F'` of a loop coloured `V_α` and a coupon of the identity of the unit object is
`d(α)`**, for `α ∈ (ℂ ∖ ℤ) ∪ rℤ`. -/
theorem isRenormalizedValue_loopDiagram (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    IsRenormalizedValue r
      (loopDiagram (typicalModule r α) (𝟙 (𝟙_ (WeightModuleB r))) (right_mem_Icc.2 zero_le_one))
      (modifiedDim r α) := by
  set V := typicalModule r α
  set c := RibbonDiagramB.coupon (C := WeightModuleB r) FreeMonoidalCategory.unit
    FreeMonoidalCategory.unit (𝟙 (𝟙_ (WeightModuleB r)))
  obtain ⟨D₀, hD₀, hiso⟩ := RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus V
  obtain ⟨G, hG⟩ : ∃ G : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty,
      G.figure = c.figure :=
    RibbonDiagramB.isDrawn_coupon (C := WeightModuleB r)
      FreeMonoidalCategory.unit FreeMonoidalCategory.unit (𝟙 (𝟙_ (WeightModuleB r)))
  obtain ⟨S, hS⟩ := D₀.exists_isStack G
  have hfig : S.figure =
      ((RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).closure.comp c).figure := by
    obtain ⟨h1, h2⟩ := hS
    rw [hD₀, hG] at h1 h2
    exact Prod.ext h1 h2
  have hS' : (Diagram.roundAnnulus V true).IsStack G
      (loopDiagram V (𝟙 (𝟙_ (WeightModuleB r))) (left_mem_Icc.2 zero_le_one)) :=
    figure_loopDiagram_zero V _ hG
  have hdef := ((hiso.stack_left hS hS').isDeformableTo Boundary.isCentred_empty
    Boundary.isCentred_empty).trans (isDeformableTo_loopDiagram V _)
  obtain ⟨t, ht⟩ := exists_isModifiedTrace r
  refine (isRenormalizedValue_iff_deformable hr _).2 ⟨t, ht, _, S, hfig, hdef, ht.1, V,
    WeightModuleB.projective_typicalModule hα, _,
    RibbonDiagramB.isotopicB_closure_beside c (FreeMonoidalCategory.of (V, true)), ?_⟩
  rw [RibbonDiagramB.eval_beside_coupon_id]
  exact ht.2 α (WeightModuleB.projective_typicalModule hα) hα

end CGP.UnitValue
