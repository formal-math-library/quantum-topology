/-
Straight strands fused to one strand.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.Ball
import Canon.Homfly.GraphBasis.Proofs.Spanning.Chart
import Canon.Homfly.GraphBasis.Proofs.Spanning.Regions
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.TensorCat.Dominates

/-!
# Fusion of straight strands

Where a shown figure consists of straight strands in an embedded column, a local function has the
value of a figure with one straight strand, directed upwards, in the middle of the column, and the
value is a combination of those for strands coloured by members of a dominating family.

## Main definitions

* `SkeinStructure.GraphBasis.IsFusedStrand`: figures of the column with one strand in the middle.

## Main results

* `SkeinStructure.GraphBasis.IsLocalFunction.fusion_obj`: one strand with the product colour.
* `SkeinStructure.GraphBasis.IsLocalFunction.fusion`: strands of a dominating family.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- In the middle of the column the figure is one straight upward strand of the colour `c`. -/
structure IsFusedStrand (c : C) (Γ : Figure C) : Prop where
  /-- The figure lies in the column. -/
  inColumn : InColumn Γ
  /-- The strand in the middle. -/
  middle : ∀ z, z ∈ Γ.1 ∧ z.1.2.2 ∈ Ioo (3 / 8 : ℝ) (5 / 8) ↔
    z ∈ rowLines (.of (c, true)) (fun a _ => a) (Ioo (3 / 8) (5 / 8))
  /-- The coupons avoid the middle. -/
  coupons : ∀ w ∈ Γ.2, ∀ q, (w.1 q).2.2 ∉ Icc (3 / 8 : ℝ) (5 / 8)

/-- Straight strands are a straight ball. -/
theorem isStraightBall_id (X : FreeMonoidalCategory (C × Bool)) :
    IsStraightBall X X (1 / 4) (columnFigure (RibbonDiagramB.id X)) := by
  rw [columnFigure_id]
  refine ⟨by norm_num, by norm_num, fun z => ?_, fun z => ?_, ?_, fun w hw => hw.elim⟩
  · exact ⟨fun ⟨⟨a, ha, t, ht, r⟩, h⟩ => ⟨a, ha, t, ⟨ht.1, by
        obtain ⟨x, -, y, -, k, rfl⟩ := r; exact h⟩, r⟩,
      fun ⟨a, ha, t, ht, r⟩ => ⟨⟨a, ha, t, ⟨ht.1, by linarith [ht.2]⟩, r⟩, by
        obtain ⟨x, -, y, -, k, rfl⟩ := r; exact ht.2⟩⟩
  · exact ⟨fun ⟨⟨a, ha, t, ht, r⟩, h⟩ => ⟨a, ha, t, ⟨by
        obtain ⟨x, -, y, -, k, rfl⟩ := r; exact h, ht.2⟩, r⟩,
      fun ⟨a, ha, t, ht, r⟩ => ⟨⟨a, ha, t, ⟨by linarith [ht.1], ht.2⟩, r⟩, by
        obtain ⟨x, -, y, -, k, rfl⟩ := r; exact ht.1⟩⟩
  · rintro z ⟨a, ha, t, -, x, -, y, -, k, rfl⟩ ht
    obtain ⟨-, -, hy⟩ := RibbonDiagramB.boundary_point_shape ha
    exact ⟨⟨by constructor <;> norm_num, hy⟩, ht⟩

/-- The column of two coupons in a row has one strand in the middle. -/
theorem isFusedStrand_comp_coupon {X : FreeMonoidalCategory (C × Bool)} {c : C}
    (f : RibbonDiagramB.obj X ⟶ c) (g : c ⟶ RibbonDiagramB.obj X) :
    IsFusedStrand c (columnFigure ((RibbonDiagramB.coupon X (.of (c, true)) f).comp
      (RibbonDiagramB.coupon (.of (c, true)) X g))) := by
  set E := (RibbonDiagramB.coupon X (.of (c, true)) f).comp
    (RibbonDiagramB.coupon (.of (c, true)) X g)
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn E
  have hcol := mem_column_diagramColumnFigure D
  rw [diagramColumnFigure_eq_columnFigure hD] at hcol
  have hleg : ∀ top s, RibbonDiagramB.leg top (1 / 2) s =
      ((1 / 2, 1 / 2, (if top then 2 / 3 else 0) + s / 3) : ℝ × ℝ × ℝ) := fun top s => by
    rw [RibbonDiagramB.leg_apply]
    norm_num
  have hdleg : ∀ top s, deriv (RibbonDiagramB.leg top (1 / 2)) s =
      ((0, 0, 1 / 3) : ℝ × ℝ × ℝ) := fun top s => by
    rw [RibbonDiagramB.deriv_leg]
    norm_num
  refine ⟨⟨fun z hz => hz.2, hcol.2⟩, fun z => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨(⟨w, hw, rfl⟩ | hz) | ⟨w, hw, rfl⟩, -⟩, ht⟩
    · obtain ⟨a, -, t, ⟨-, h⟩, x, -, y, -, k, rfl⟩ := hw
      simp only [shift, mem_Ioo] at ht
      linarith [ht.1]
    · rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · simp only [RibbonDiagramB.figure, Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union,
          mem_union, mem_iUnion, mem_empty_iff_false, or_false] at hw
        rcases hw with ⟨m, -, s, hs, x, -, b, -, d, rfl⟩ | ⟨m, hm, s, hs, x, hx, b, hb, d, rfl⟩
        · simp only [squeeze, RibbonDiagramB.leg, level, Bool.false_eq_true, if_false,
            mem_Ioo] at ht
          linarith [hs.2, ht.1]
        · simp only [RibbonDiagramB.places, RibbonDiagramB.ends, List.zip_cons_cons,
            List.zip_nil_right, List.mem_singleton] at hm
          subst hm
          simp only [Block.app_one, hleg, hdleg, outward, if_true, mul_one, squeeze, level,
            Bool.false_eq_true, if_false] at ht ⊢
          refine mem_rowLines_of.2 ⟨_, ht, x / 6, by positivity, b, hb, d / 6, ?_⟩
          simp [fderiv_squeeze, squeezeL]
          constructor <;> ring
      · simp only [RibbonDiagramB.figure, Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union,
          mem_union, mem_iUnion, mem_empty_iff_false, or_false] at hw
        rcases hw with ⟨m, hm, s, hs, x, hx, b, hb, d, rfl⟩ | ⟨m, -, s, hs, x, -, b, -, d, rfl⟩
        · simp only [RibbonDiagramB.places, RibbonDiagramB.ends, List.zip_cons_cons,
            List.zip_nil_right, List.mem_singleton] at hm
          subst hm
          simp only [Block.app_one, hleg, hdleg, outward, if_true, mul_one, squeeze, level,
            Bool.false_eq_true, if_false] at ht ⊢
          refine mem_rowLines_of.2 ⟨_, ht, x / 6, by positivity, b, hb, d / 6, ?_⟩
          simp [fderiv_squeeze, squeezeL]
          constructor <;> ring
        · simp only [squeeze, RibbonDiagramB.leg, level, if_true, mem_Ioo] at ht
          linarith [hs.1, ht.2]
    · obtain ⟨a, -, t, ⟨h, -⟩, x, -, y, -, k, rfl⟩ := hw
      simp only [shift, mem_Ioo] at ht
      linarith [ht.2]
  · intro hz
    obtain ⟨t, ht, x, hx, y, hy, k, rfl⟩ := mem_rowLines_of.1 hz
    refine ⟨⟨Or.inl (Or.inr ?_), ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
      by linarith [ht.1], by linarith [ht.2]⟩⟩, ht⟩
    rcases le_or_gt t (1 / 2) with h | h
    · refine Or.inl ⟨(RibbonDiagramB.leg true (1 / 2) (6 * t - 2),
        (6 * x * outward true) • deriv (RibbonDiagramB.leg true (1 / 2)) (6 * t - 2),
        y • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (6 * k) • deriv (RibbonDiagramB.leg true (1 / 2))
          (6 * t - 2), c), ?_, ?_⟩
      · simp only [RibbonDiagramB.figure, Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union,
          mem_union, mem_iUnion, mem_empty_iff_false, or_false]
        refine Or.inr ⟨(Block.one, (c, true)), by simp [RibbonDiagramB.places, RibbonDiagramB.ends],
          6 * t - 2, ⟨by linarith [ht.1], by linarith⟩, 6 * x, by positivity, y, hy, 6 * k,
          by simp [Block.app_one]⟩
      · simp only [hleg, hdleg]
        simp [squeeze, fderiv_squeeze, squeezeL, outward, level]
        refine ⟨?_, ?_, ?_⟩ <;> ring
    · refine Or.inr ⟨(RibbonDiagramB.leg false (1 / 2) (6 * t - 3),
        (6 * x * outward true) • deriv (RibbonDiagramB.leg false (1 / 2)) (6 * t - 3),
        y • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (6 * k) • deriv (RibbonDiagramB.leg false (1 / 2))
          (6 * t - 3), c), ?_, ?_⟩
      · simp only [RibbonDiagramB.figure, Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union,
          mem_union, mem_iUnion, mem_empty_iff_false, or_false]
        refine Or.inl ⟨(Block.one, (c, true)), by simp [RibbonDiagramB.places, RibbonDiagramB.ends],
          6 * t - 3, ⟨by linarith, by linarith [ht.2]⟩, 6 * x, by positivity, y, hy, 6 * k,
          by simp [Block.app_one]⟩
      · simp only [hleg, hdleg]
        simp [squeeze, fderiv_squeeze, squeezeL, outward, level]
        refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro w hw q ⟨h1, h2⟩
    have h : ∀ q : unitSquare, (RibbonDiagramB.square q.1).2.2 ∈ Icc (1 / 3 : ℝ) (2 / 3) :=
      fun q => by
      simp only [RibbonDiagramB.square, mem_Icc]
      constructor <;> linarith [q.2.2.1, q.2.2.2]
    rcases hw with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;>
      simp only [RibbonDiagramB.figure, Prod.snd_sup, Prod.snd_iSup, iSup_eq_iUnion, sup_eq_union,
        mem_union, mem_iUnion, RibbonDiagramB.legFigure, mem_empty_iff_false, exists_false,
        false_or, mem_singleton_iff] at hw <;> subst hw <;>
      simp [squeeze, level, Set.domRestrict] at h1 h2 <;>
      linarith [(h q).1, (h q).2]

variable [BraidedCategory C] [Preadditive C] {θ : 𝟭 C ≅ 𝟭 C} {S₀ S : DecoratedSurface C}
  {N : Type*} [AddCommGroup N] {v : DecoratedCobordism S₀ S → N} {M : DecoratedCobordism S₀ S}

/-- **Expressions in place of straight strands** in an embedded column have values that depend
only on, and linearly on, their values in the category. -/
theorem IsLocalFunction.exists_columnMap {k : Type*} [CommRing k] [Linear k C] [Module k N]
    (hv : IsLocalFunction k θ v) (X : FreeMonoidalCategory (C × Bool)) {U : Set (ℝ × ℝ × ℝ)}
    {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨ : IsChartInto (drawingSpace M) column U Ψ)
    {rest : Figure C} (hrest : Avoids rest Ψ)
    (hsh : IsShown M (rest ⊔ (columnFigure (RibbonDiagramB.id X)).map Ψ)) :
    ∃ L : (RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj X) →ₗ[k] N, ∀ E : RibbonDiagramB C X X,
      IsShown M (rest ⊔ (columnFigure E).map Ψ) ∧
        figureValue v M (rest ⊔ (columnFigure E).map Ψ) = L (RibbonDiagramB.eval θ E) := by
  obtain ⟨hU, hcol, hs, hinj, hmaps, hdet⟩ := hΨ
  obtain ⟨L, hL, -⟩ := hv.exists_ballMap (isStraightBall_id X) hU hcol hs hinj hmaps hdet
    hrest.1 hrest.2 hsh
  refine ⟨L, fun E => ?_⟩
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn E
  have h := hL D E ⟨D, .refl _, hD⟩
  rwa [diagramColumnFigure_eq_columnFigure hD] at h

/-- **Fusion of straight strands in an embedded column** to one strand with the product of their
colours. -/
theorem IsLocalFunction.fusion_obj {k : Type*} [CommRing k] [Linear k C] [Module k N]
    (hv : IsLocalFunction k θ v) (X : FreeMonoidalCategory (C × Bool)) {U : Set (ℝ × ℝ × ℝ)}
    {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨ : IsChartInto (drawingSpace M) column U Ψ)
    {rest : Figure C} (hrest : Avoids rest Ψ)
    (hsh : IsShown M (rest ⊔ (columnFigure (RibbonDiagramB.id X)).map Ψ)) :
    ∃ Δ, IsFusedStrand (RibbonDiagramB.obj X) Δ ∧ IsShown M (rest ⊔ Δ.map Ψ) ∧
      figureValue v M (rest ⊔ (columnFigure (RibbonDiagramB.id X)).map Ψ) =
        figureValue v M (rest ⊔ Δ.map Ψ) := by
  obtain ⟨L, hL⟩ := hv.exists_columnMap X hΨ hrest hsh
  obtain ⟨h1, h2⟩ := hL ((RibbonDiagramB.coupon X (.of (RibbonDiagramB.obj X, true)) (𝟙 _)).comp
    (RibbonDiagramB.coupon (.of (RibbonDiagramB.obj X, true)) X (𝟙 _)))
  exact ⟨_, isFusedStrand_comp_coupon (𝟙 _) (𝟙 _), h1, (hL _).2.trans
    (h2.trans (congrArg L (Category.id_comp (𝟙 (RibbonDiagramB.obj X))))).symm⟩

/-- **Fusion of straight strands in an embedded column** to one strand with a colour of a dominating
family. -/
theorem IsLocalFunction.fusion {k : Type*} [Field k] [Linear k C] [Module k N] {ι : Type*}
    {V : ι → C} (hv : IsLocalFunction k θ v) (hdom : TensorCat.Dominates k V)
    (X : FreeMonoidalCategory (C × Bool)) {U : Set (ℝ × ℝ × ℝ)}
    {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨ : IsChartInto (drawingSpace M) column U Ψ)
    {rest : Figure C} (hrest : Avoids rest Ψ)
    (hsh : IsShown M (rest ⊔ (columnFigure (RibbonDiagramB.id X)).map Ψ)) :
    figureValue v M (rest ⊔ (columnFigure (RibbonDiagramB.id X)).map Ψ) ∈ Submodule.span k
      {x | ∃ Δ, (∃ c ∈ range V, IsFusedStrand c Δ) ∧ IsShown M (rest ⊔ Δ.map Ψ) ∧
        x = figureValue v M (rest ⊔ Δ.map Ψ)} := by
  obtain ⟨L, hL⟩ := hv.exists_columnMap X hΨ hrest hsh
  rw [(hL (RibbonDiagramB.id X)).2]
  refine (Submodule.map_span_le L _ _).2 ?_ (Submodule.mem_map_of_mem (hdom _ _ _))
  rintro _ ⟨j, a, b, rfl⟩
  obtain ⟨h1, h2⟩ := hL ((RibbonDiagramB.coupon X (.of (V j, true)) a).comp
    (RibbonDiagramB.coupon (.of (V j, true)) X b))
  exact Submodule.subset_span
    ⟨_, ⟨_, mem_range_self j, isFusedStrand_comp_coupon a b⟩, h1, h2.symm⟩

end SkeinStructure.GraphBasis

end
