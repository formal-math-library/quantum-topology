/-
Tests for planar diagrams.
-/
import Canon.Geometry.Manifold.Bordism.PlanarDiagram
import Canon.Lemmas.RefinedNotions.PlanarDiagram.DoubleCover
import Canon.Lemmas.RefinedNotions.PlanarDiagram.Sphere

/-!
# Tests for planar diagrams

The unit sphere over the plane has a planar diagram: the unit circle with two 2D Morse points, no
chambering graph, two sheets inside the circle and none outside it.

The sheets over a connected set in one chart form one set.  The double cover of the punctured plane
has two sheets over each of the two slit planes, but these do not form one set over the whole
punctured plane: they change places around the origin.  So the double cover is no planar diagram
without a chambering graph.
-/

namespace GenericMap.PlanarDiagramSanity

open Set RefinedNotions

/-- Example. The unit sphere over the plane: its graphic is the unit circle, without cusps or
crossings, and no chambering graph is needed.  There are two sheets inside the circle and none
outside it. -/
theorem exists_planarDiagram_sphere : ∃ P : PlanarDiagram (univ : Set (Fin 2 → ℝ)),
    P.graphic.locus = {y | y 0 ^ 2 + y 1 ^ 2 = 1} ∧ P.graphic.kindIn univ = .folds 1 ∧
    P.chambering.skeleton 1 = ∅ ∧ ∀ i y (hy : y ∈ P.cover i \ P.graphic.locus),
      Nat.card ((P.sheetData.loc i).Sheets (P.sheetData.region i (.mk ⟨y, hy⟩))) =
        if y 0 ^ 2 + y 1 ^ 2 < 1 then 2 else 0 :=
  ⟨SphereDiagram.diagram, SphereDiagram.graphic_locus,
    SphereDiagram.graphic_kindIn ⟨_, mem_univ _, SphereDiagram.radius_pole true⟩, rfl,
    SphereDiagram.card_sheets⟩

/-! ### One set of sheets -/

/-- Over a set on which the sheets form one set, all pieces have equally many sheets. -/
theorem nonempty_equiv_of_isConstantOn {Y : Type} [TopologicalSpace Y] {Ψ : Set Y}
    {κ : Set Y → LocalKind} {ι : Type} {U : ι → Set Y} {S : SheetData Ψ κ U} {C : Set Y}
    (h : S.IsConstantOn C) :
    ∃ hC : ∀ i, C ∩ U i ⊆ U i \ Ψ, ∀ i j (c : ConnectedComponents ↥(C ∩ U i))
      (d : ConnectedComponents ↥(C ∩ U j)),
        Nonempty ((S.loc i).Sheets (S.region i (componentsIncl (hC i) c)) ≃
          (S.loc j).Sheets (S.region j (componentsIncl (hC j) d))) := by
  obtain ⟨hC, A, φ, -⟩ := h
  exact ⟨hC, fun i j c d => ⟨(φ i c).symm.trans (φ j d)⟩⟩

/-- Example. Over each slit plane the two sheets of the double cover form one set. -/
theorem isConstantOn_chart (i : Bool) :
    (DoubleCover.sheetData2D true).IsConstantOn (DoubleCover.chart i) :=
  SheetData.isConstantOn_of_subset _ (DoubleCover.isPreconnected_chart i)
    (DoubleCover.locus_graphic ▸ disjoint_empty _) subset_rfl

/-- Non-example. Over the punctured plane they do not. -/
theorem not_isConstantOn_plane : ¬ (DoubleCover.sheetData2D true).IsConstantOn DoubleCover.plane :=
  fun ⟨h, A, φ, hφ⟩ => DoubleCover.not_exists_names h ⟨A, φ, hφ⟩

/-! ### Planar diagrams without a graphic -/

/-- The sheets of a planar diagram of a connected region without graphic and chambering graph form
one set. -/
theorem isConstantOn_of_isConnected {X : Set (Fin 2 → ℝ)} (hX : IsConnected X)
    (P : PlanarDiagram X) (hΨ : P.graphic.locus = ∅) (hΓ : P.chambering.skeleton 1 = ∅) :
    P.sheetData.IsConstantOn X := by
  obtain ⟨x, hx⟩ := hX.nonempty
  refine P.isConstantOn X ⟨x, ?_⟩
  have hK : X \ (P.chambering.skeleton 1 ∪ (⋃ c, P.graphic.curve c) ∪ ↑P.graphic.morse ∪
      ↑P.graphic.cusp) = X := by
    rw [hΓ, empty_union]
    exact (congrArg (X \ ·) hΨ).trans sdiff_empty
  rw [hK]
  exact ⟨hx, hX.isPreconnected.connectedComponentIn hx⟩

/-- Example. The punctured plane lies in no chart, but two sheets over each slit plane that fit
together are a planar diagram without graphic and chambering graph. -/
theorem exists_planarDiagram_compl_zero : ∃ P : PlanarDiagram ({0}ᶜ : Set (Fin 2 → ℝ)),
    P.graphic.locus = ∅ ∧ P.chambering.skeleton 1 = ∅ :=
  ⟨{ graphic := DoubleCover.graphic
     chambering := DoubleCover.chambering
     ι := Bool
     cover := DoubleCover.chart
     sheetData := DoubleCover.sheetData2D false
     isConstantOn := fun C _ => ⟨fun i y hy => ⟨hy.2, DoubleCover.notMem_locus y⟩,
       DoubleCover.sheets.Region Fin.elim0, fun _ _ => Equiv.refl _,
       fun i j y hi hj => Equiv.ext fun s => by rcases s with s | t; exacts [rfl, t.1.1.elim0]⟩
     isBounded := DoubleCover.locus_graphic ▸ Bornology.isBounded_empty },
    DoubleCover.locus_graphic, rfl⟩

/-- The sheets of a spatial diagram over a connected region without graphic and chambering foam form
one set. -/
theorem isConstantOn_prism_of_isConnected {X : Set (Fin 2 → ℝ)}
    (hX : IsConnected (prism X (Icc 0 1))) (D : SpatialDiagram X) (hΨ : D.graphic.locus = ∅)
    (hΓ : D.foam.skeleton 2 = ∅) : D.sheetData.IsConstantOn (prism X (Icc 0 1)) := by
  obtain ⟨x, hx⟩ := hX.nonempty
  refine D.isConstantOn _ ⟨x, ?_⟩
  have hK : prism X (Icc 0 1) \ (D.foam.skeleton 2 ∪ (⋃ σ, D.graphic.sheet σ) ∪
      (⋃ a, D.graphic.arc a) ∪ ↑D.graphic.point) = prism X (Icc 0 1) := by
    rw [hΓ, empty_union]
    exact (congrArg (prism X (Icc 0 1) \ ·) hΨ).trans sdiff_empty
  rw [hK]
  exact ⟨hx, hX.isPreconnected.connectedComponentIn hx⟩

end GenericMap.PlanarDiagramSanity
