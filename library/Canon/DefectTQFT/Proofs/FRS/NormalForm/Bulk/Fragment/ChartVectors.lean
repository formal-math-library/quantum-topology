/-
Sketches of one value in one chart give one vector.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SpaceMap
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Basic

/-!
# Networks which differ by a sketch in a chart

Two networks which show in the column of a chart of space two sketches with equal rows and equal
values, and elsewhere the same, give one vector.

## Main results

* `DefectTQFT.FRS.fillingVector_eq_of_sketches`.
-/

open CategoryTheory DGGPR
open RibbonGraphB (Figure Boundary Diagram unitSquare)
open DGGPR.Spanning (column columnSlab)
open DefectTQFT.RT (drawingColumn)
open scoped Manifold

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] in
/-- A diagram over equal boundaries. -/
theorem exists_diagram_of_pts {B B' B₁ B₁' : Boundary C} (h : B₁.pts = B.pts)
    (h' : B₁'.pts = B'.pts) (d : Diagram B₁ B₁') {P : (ℝ × ℝ → ℝ × ℝ × ℝ) → Prop}
    (hP : ∀ c, P (d.plaque c)) :
    ∃ d' : Diagram B B', d'.figure = d.figure ∧ (∀ c, P (d'.plaque c)) ∧
      drawingColumn B B' d'.figure = drawingColumn B₁ B₁' d.figure := by
  obtain ⟨⟩ := B
  obtain ⟨⟩ := B'
  obtain ⟨⟩ := B₁
  obtain ⟨⟩ := B₁'
  subst h h'
  exact ⟨d, rfl, hP, rfl⟩

include hθ hd in
/-- **Networks which show two sketches of one value in one chart, and elsewhere the same, give one
vector.**  The coupons are compared through a set `O` over which the column lies. -/
theorem fillingVector_eq_of_sketches {Φ : ℝ × ℝ × ℝ → X.carrier × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hΦ : IsSpaceMap D Φ U) {S₀ S₁ : GraphSketch C} (h₀ : S₀.IsWindow 0 1)
    (h₁ : S₁.IsWindow 0 1) (hlow : (S₁.row 0 h₁.low).pts = (S₀.row 0 h₀.low).pts)
    (hhigh : (S₁.row 1 h₁.high).pts = (S₀.row 1 h₀.high).pts)
    (hval : ∀ d₁ : Diagram (S₀.row 0 h₀.low) (S₀.row 1 h₀.high),
      d₁.figure = (S₁.diagram h₁).figure →
        (S₀.diagram h₀).presentedVal hθ.1.2 (S₀.isCentred_row 0 h₀.low)
            (S₀.isCentred_row 1 h₀.high) =
          d₁.presentedVal hθ.1.2 (S₀.isCentred_row 0 h₀.low) (S₀.isCentred_row 1 h₀.high))
    (O : Set X.carrier) (hO : ∀ p ∈ column, (Φ p).1 ∈ O) {H H' : Network X}
    (hH : {z ∈ H.strandFigure D.height | z.1 ∈ Φ '' columnSlab} =
      (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ
        (drawingColumn (S₀.row 0 h₀.low) (S₀.row 1 h₀.high) (S₀.diagram h₀).figure)).1)
    (hH' : {z ∈ H'.strandFigure D.height | z.1 ∈ Φ '' columnSlab} =
      (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ
        (drawingColumn (S₁.row 0 h₁.low) (S₁.row 1 h₁.high) (S₁.diagram h₁).figure)).1)
    (hc : {w ∈ H.couponFigure | ∃ q, (w.1 q).1 ∈ O} =
      (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ
        (drawingColumn (S₀.row 0 h₀.low) (S₀.row 1 h₀.high) (S₀.diagram h₀).figure)).2)
    (hc' : {w ∈ H'.couponFigure | ∃ q, (w.1 q).1 ∈ O} =
      (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ
        (drawingColumn (S₁.row 0 h₁.low) (S₁.row 1 h₁.high) (S₁.diagram h₁).figure)).2)
    (hout : ∀ z, z.1 ∉ Φ '' columnSlab →
      (z ∈ H.strandFigure D.height ↔ z ∈ H'.strandFigure D.height))
    (hcout : ∀ w, (∀ q, (w.1 q).1 ∉ O) → (w ∈ H.couponFigure ↔ w ∈ H'.couponFigure))
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsCarried D H M)
    (hM' : IsCarried D H' M') :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  let P : (ℝ × ℝ → ℝ × ℝ × ℝ) → Prop := fun π => ∀ q ∈ unitSquare, (π q).1 = 1 / 2 ∧
    ∃ s : ℝ, 0 < s ∧ fderiv ℝ π q (0, 1) = (0, 0, s)
  have hP : ∀ (S : GraphSketch C) (c : S.Coupon), P (S.cubeSquare 0 1 c) := fun S c q _ =>
    ⟨rfl, (S.top c - S.bot c) / (1 - 0) * 1, by simpa using S.bot_lt_top c, by
      rw [S.fderiv_cubeSquare]
      simp⟩
  obtain ⟨d₁, hf₁, hP₁, hcol₁⟩ :=
    exists_diagram_of_pts hlow hhigh (S₁.diagram h₁) (P := P) fun c => hP _ _
  refine fillingVector_eq_of_spaceMap Z hθ hd hΦ (S₀.isCentred_row 0 h₀.low)
    (S₀.isCentred_row 1 h₀.high) (d₀ := S₀.diagram h₀) (d₁ := d₁) (fun c => hP _ _) hP₁
    (hval d₁ hf₁)
    (R := ({z ∈ H.strandFigure D.height | z.1 ∉ Φ '' columnSlab},
      {w ∈ H.couponFigure | ∀ q, (w.1 q).1 ∉ O}))
    (fun z hz => hz.2) (fun w hw q ⟨p, hp, e⟩ => hw.2 q (e ▸ hO p hp)) ?_ ?_ hM hM'
  · refine Prod.ext ?_ ?_
    · show H.strandFigure D.height = _ ∪ _
      rw [← hH]
      ext z
      by_cases hs : z.1 ∈ Φ '' columnSlab
      · exact ⟨fun h => Or.inr ⟨h, hs⟩, fun h => h.elim And.left And.left⟩
      · exact ⟨fun h => Or.inl ⟨h, hs⟩, fun h => h.elim And.left And.left⟩
    · show H.couponFigure = _ ∪ _
      rw [← hc]
      ext w
      by_cases hq : ∃ q, (w.1 q).1 ∈ O
      · exact ⟨fun h => Or.inr ⟨h, hq⟩, fun h => h.elim And.left And.left⟩
      · exact ⟨fun h => Or.inl ⟨h, not_exists.1 hq⟩, fun h => h.elim And.left And.left⟩
  · rw [hcol₁]
    refine Prod.ext ?_ ?_
    · show H'.strandFigure D.height = _ ∪ _
      rw [← hH']
      ext z
      by_cases hs : z.1 ∈ Φ '' columnSlab
      · exact ⟨fun h => Or.inr ⟨h, hs⟩,
          fun h => h.elim (fun h => absurd hs h.2) And.left⟩
      · exact ⟨fun h => Or.inl ⟨(hout z hs).2 h, hs⟩,
          fun h => h.elim (fun h => (hout z hs).1 h.1) And.left⟩
    · show H'.couponFigure = _ ∪ _
      rw [← hc']
      ext w
      by_cases hq : ∃ q, (w.1 q).1 ∈ O
      · exact ⟨fun h => Or.inr ⟨h, hq⟩,
          fun h => h.elim (fun h => (h.2 _ hq.choose_spec).elim) And.left⟩
      · exact ⟨fun h => Or.inl ⟨(hcout w (not_exists.1 hq)).2 h, not_exists.1 hq⟩,
          fun h => h.elim (fun h => (hcout w h.2).1 h.1) And.left⟩

end DefectTQFT.FRS

end
