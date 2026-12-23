import Canon.Bridge.Proofs.CGP.Exists.Straight
import Canon.Bridge.Proofs.CGP.Exists.Value
import Canon.Bridge.Proofs.CGP.Picture.Shown
import Canon.Bridge.Proofs.CGP.SlicedDraws
import Canon.Bridge.Proofs.Skein.Ribbon.CouponsShown
import Canon.Bridge.Proofs.Skein.Ribbon.StackFigures
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.Recursion
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Attainment

/-!
# Words are drawn as the expressions of them

Every closed word of slices is drawn by a closed graph in space. Once the graphs that show straight
slices can be moved to pictures of the expressions of the slices, every such graph is isotopic to
the graph of the drawing of the expression of the word.

## Main results

* `Canon.Skein.RibbonLevel.exists_graph_isDrawing`
* `RibbonSkein.OtherBridge.exists_showsFigure_rowsExpression`
* `CGP.wordsAreDrawn_of_slices`
-/

universe u v w

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Skein.RibbonLevel

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- **Every closed word is drawn by a closed graph in space.** -/
theorem exists_graph_isDrawing (d : SlicedTangle κ Coupon [] []) :
    ∃ G : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      IsDrawing (RibbonPicture.ofGraph G.1) d := by
  obtain ⟨A, hA, hw⟩ := exists_span_word d.slices d.isPath (show (-1 : ℝ) < 1 by norm_num)
    (P := fun i => i.elim0) (R := fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) fun i => i.elim0
  obtain ⟨G, hG, hfree⟩ := hA.joinable.exists_graph hA.paired
  have hd : IsDrawing (RibbonPicture.ofGraph G) d :=
    ⟨fun z hz => ⟨(hA.points_mem (hG ▸ hz)).1, abs_le.2 (hA.points_mem (hG ▸ hz)).2.1,
      (hA.points_mem (hG ▸ hz)).2.2⟩, hG ▸ hw, RibbonPicture.isOfArcs_ofGraph G⟩
  refine ⟨⟨G, ?_⟩, hd⟩
  rcases Nat.eq_zero_or_pos G.numEnds with h | h
  · exact h
  obtain ⟨⟨i, b⟩, hib⟩ := G.endpoint.surjective (.inr ⟨0, h⟩)
  exact absurd (abs_lt.1 (abs_lt_of_isDrawing hd (.inl ⟨_, ⟨Sum.inr i, _, arcEnd_mem_Icc b, 1,
    one_pos, rfl⟩, rfl⟩))) (hfree i b _ hib)

end Canon.Skein.RibbonLevel

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation SlicedTangle TangleEnd)
open Canon.Skein (IsPositiveEmbedding RibbonPicture columnBox)
open RibbonDiagramB.OtherBridge (nest BracketedColour forgetSlice rowsExpression
  rowsSliceExpression Draws)
open RibbonGraphB (Diagram Figure)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- A diagram between rows is one between equal rows. -/
theorem exists_diagram_figure_eq {s s' t t' : List (TangleEnd V)} (hs : s = s') (ht : t = t')
    (D : Diagram (RibbonDiagramB.boundary (nest s)) (RibbonDiagramB.boundary (nest t))) :
    ∃ D' : Diagram (RibbonDiagramB.boundary (nest s')) (RibbonDiagramB.boundary (nest t')),
      D'.figure = D.figure := by
  subst hs ht
  exact ⟨D, rfl⟩

section Word

variable [BraidedCategory V] [Canon.RibbonCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- **A straight word is moved to a picture of the expression of a bracketed word** over it, when
straight slices are moved to pictures of theirs. -/
theorem exists_showsFigure_rowsExpression (hφ : IsPositiveEmbedding o φ)
    (hslice : ∀ x : SlicedTangle.Slice V (BracketedColour V), ∃ F : Figure V,
      Draws F (rowsSliceExpression x) ∧
      ∀ {a b : ℝ} (T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M), a < b →
        IsStraightSlice φ T (forgetSlice x) a b →
        ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ ShowsFigure φ a b T' F) :
    ∀ {s t : List (TangleEnd V)} (w : List (SlicedTangle.Slice V (BracketedColour V)))
      (h : SlicedTangle.IsPath s w t) {a b : ℝ}, a < b →
      ∀ {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M},
        IsStraightWord φ T (w.map forgetSlice) s a b →
        ∃ T', IsMovedIn φ (columnBox a b) T T' ∧
          ∃ F : Figure V, Draws F (rowsExpression w h) ∧ ShowsFigure φ a b T' F
  | s, t, [], h, a, b, hab, T, hT => by
    obtain rfl : s = t := h
    exact ⟨T, IsMovedIn.refl, _, Draws.refl _, IsNestRow.showsFigure hT hφ hab _⟩
  | _, t, x :: w, h, a, b, hab, T, hT => by
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨hs, hrow, hx, hw⟩ := hT
    have ht : x.tgt = (forgetSlice x).tgt := by
      simp [SlicedTangle.Slice.tgt, forgetSlice,
        RibbonDiagramB.OtherBridge.tgt_forgetGenerator]
    obtain ⟨T₁, h₁, G, hG, hD⟩ :=
      exists_showsFigure_rowsExpression hφ hslice w h' (by linarith) (ht ▸ hw)
    obtain ⟨F, hF, hmove⟩ := hslice x
    obtain ⟨Dx, -, hDx, -⟩ := id hF
    obtain ⟨Dw, -, hDw, -⟩ := id hG
    obtain ⟨Dx', hDx'⟩ := exists_diagram_figure_eq hs ht Dx
    obtain ⟨Dw', hDw'⟩ := exists_diagram_figure_eq ht rfl Dw
    rw [← hDw, ← hDw'] at hD
    rw [← hDx, ← hDx'] at hmove
    obtain ⟨T₂, h₂, hrow₂, hS, hD₂⟩ := exists_showsFigure_cons (F := Dx') hφ (a := a)
      (m := (a + b) / 2) (q := (a + 3 * b) / 4) (b := b) (by linarith) (by linarith) (by linarith)
      (fun T' _ e => hmove T' (by linarith) (hx.congr e)) (hs ▸ hrow) hx h₁ hD
    rw [hDx', hDx] at hS
    rw [hDw', hDw] at hD₂
    exact ⟨T₂, h₂, _, (Draws.refl (RibbonDiagramB.struct (eqToHom _))).stack (hF.stack hG),
      ((hs.symm ▸ hrow₂ : IsNestRow φ T₂ x.src a ((a + b) / 2)).showsFigure hφ (by linarith)
        _).stack rfl hab.le (hS.stack (by ring) (by linarith) hD₂)⟩

end Word

variable {T T' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
  {a b : ℝ}

/-- A graph moved inside a column stays inside it. -/
theorem IsMovedIn.image_subset (h : IsMovedIn id (columnBox a b) T T')
    (hT : T.1.image ⊆ columnBox a b) : T'.1.image ⊆ columnBox a b := by
  intro z hz
  by_contra hm
  have hmem : z ∈ ((RibbonPicture.ofGraph T'.1).restrict (id '' columnBox a b)ᶜ).points := by
    rw [image_id]
    rw [← RibbonPicture.points_ofGraph] at hz
    rcases hz with ⟨d, hd, rfl⟩ | hz
    · exact .inl ⟨d, ⟨hd, hm⟩, rfl⟩
    · obtain ⟨c, hc, p, rfl⟩ := mem_iUnion₂.1 hz
      exact .inr (mem_iUnion₂.2 ⟨c, ⟨hc, p, hm⟩, p, rfl⟩)
  rw [h.2, image_id] at hmem
  rcases hmem with ⟨d, hd, rfl⟩ | hz'
  · have hd1 : d.framed.proj ∈ T.1.image := by
      rw [← RibbonPicture.points_ofGraph]
      exact .inl ⟨d, hd.1, rfl⟩
    exact hd.2 (hT hd1)
  · obtain ⟨c, ⟨hc, p, hp⟩, -⟩ := mem_iUnion₂.1 hz'
    have hd1 : c.1 p ∈ T.1.image := by
      rw [← RibbonPicture.points_ofGraph]
      exact .inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩)
    exact hp (hT hd1)

end RibbonSkein.OtherBridge

namespace CGP

open QuantumGroup UnrolledSl2
open RibbonDiagramB.OtherBridge (BracketedColour rowsExpression rowsSliceExpression forgetSlice
  forgetWord)
open RibbonSkein.OtherBridge

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- **Words are drawn**, once straight slices can be moved to pictures of their expressions. -/
theorem wordsAreDrawn_of_slices
    (hslice : ∀ x : Canon.SlicedTangle.Slice (WeightModuleB r) (BracketedColour (WeightModuleB r)),
      ∃ F : RibbonGraphB.Figure (WeightModuleB r),
        RibbonDiagramB.OtherBridge.Draws F (rowsSliceExpression x) ∧
        ∀ {a b : ℝ} (T : Canon.ClosedEmbeddedRibbonGraph (WeightModuleB r)
          (Canon.CouponColour (WeightModuleB r)) (𝓡 3) (EuclideanSpace ℝ (Fin 3))), a < b →
          IsStraightSlice id T (forgetSlice x) a b →
          CouponsShown id T (Canon.Skein.columnBox a b) →
          ∃ T', IsMovedIn id (Canon.Skein.columnBox a b) T T' ∧ ShowsFigure id a b T' F) :
    WordsAreDrawn r := by
  intro d D R hD
  obtain ⟨T, hT⟩ := Canon.Skein.RibbonLevel.exists_graph_isDrawing (forgetWord d)
  have himg : T.1.image ⊆ Canon.Skein.columnBox (-1) 1 := fun z hz => by
    rw [← Canon.Skein.RibbonPicture.points_ofGraph] at hz
    exact ⟨(hT.1 z hz).1.le, (hT.1 z hz).2.2.le, abs_le.1 (hT.1 z hz).2.1⟩
  obtain ⟨T₁, η, hη, h₁, hw⟩ :=
    (isColumnWord_of_isDrawing hT).exists_straightWord isPositiveEmbedding_id_euclidean
  obtain ⟨T₂, h₂, F, hF, hshow⟩ := exists_showsFigure_rowsExpression
    isPositiveEmbedding_id_euclidean
    (fun x => (hslice x).imp fun F hF =>
      ⟨hF.1, fun T hab hx => hF.2 T hab hx fun _ _ _ _ _ _ => ⟨_, rfl⟩⟩)
    d.slices d.isPath (a := -1) (b := 1) (by norm_num) hw
  obtain ⟨D', -, hD', -⟩ := id hF
  obtain ⟨R'⟩ := RibbonGraphB.Diagram.exists_realisation
    (D' : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty)
  have hdef : D.IsDeformableTo D' :=
    RibbonGraphB.Diagram.Isomorphic.isDeformableTo
      (Relation.EqvGen.symm _ _ (hF.isomorphic hD' hD))
      RibbonGraphB.Boundary.isCentred_empty RibbonGraphB.Boundary.isCentred_empty
  have hisoD := hdef.isIsotopic (Lab := fun K => weightLabelling K) (F := Bridge.toOtherObj)
    RibbonGraphB.isEmbeddingOn_ofCoords3 (fun p => RibbonGraphB.preserves_ofCoords3 p)
    (fun _ _ => rfl)
    (fun K K' _ _ he ha => (Bridge.transfer r).labelling_lab_eq K K' he ha) R R'
  refine ⟨T.substitute (Bridge.toOtherModule r).obj (Bridge.transfer r).translateCoupon, ?_,
    (Bridge.transfer r).isDrawing_substitute hT⟩
  have h := (h₁.mono (Canon.Skein.columnBox_subset (a := -1) (b := 1) (by linarith)
    (by linarith))).trans h₂
  rw [← hD'] at hshow
  exact .trans _ _ _ hisoD (.trans _ _ _
    ((Bridge.transfer r).isIsotopic_of_showsFigure R' (h.image_subset himg) hshow)
    (.symm _ _ h.1.substitute))

end CGP

end
