/-
Planar and spatial diagrams of surfaces over the plane.
-/
import Canon.Geometry.Manifold.GenericMap.SheetData
import Canon.Geometry.Manifold.GenericMap.Chambering
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Planar and spatial diagrams

A generic map from a surface to the plane is described by its graphic, a chambering graph and sheet
data, which say how many sheets lie over each chamber and how they are joined.

## Main definitions

* `GenericMap.SheetData.IsConstantOn`: the sheets over a set form one set, without monodromy.
* `GenericMap.PlanarDiagram`: planar diagrams, over the plane or a region of it.
* `GenericMap.PlanarDiagram.IsBoundaryAdapted`: planar diagrams of the square that can be composed.
* `GenericMap.SpatialDiagram`: the analogue for a family of generic maps.
* `GenericMap.PlanarDiagram.Equivalent`: being the two ends of one spatial diagram.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace GenericMap

/-- The sheets over the set `C` form one set `A`: each piece of `C` in a chart has its sheets
identified with `A`, and the gluing respects these identifications.  So the sheets over `C` have no
monodromy. -/
def SheetData.IsConstantOn {Y : Type} [TopologicalSpace Y] {Ψ : Set Y} {κ : Set Y → LocalKind}
    {ι : Type} {U : ι → Set Y} (S : SheetData Ψ κ U) (C : Set Y) : Prop :=
  ∃ (h : ∀ i, C ∩ U i ⊆ U i \ Ψ) (A : Type)
    (φ : ∀ i (c : ConnectedComponents ↥(C ∩ U i)), A ≃
      (S.loc i).Sheets (S.region i (componentsIncl (h i) c))),
    ∀ i j y (hi : y ∈ C ∩ U i) (hj : y ∈ C ∩ U j),
      (φ i (.mk ⟨y, hi⟩)).trans (S.glue i j (.mk ⟨y, ⟨hi.2, hj.2⟩, (h i hi).2⟩)) =
        φ j (.mk ⟨y, hj⟩)

/-- The sheets over a connected set inside one chart have no monodromy. -/
theorem SheetData.isConstantOn_of_subset {Y : Type} [TopologicalSpace Y] {Ψ : Set Y}
    {κ : Set Y → LocalKind} {ι : Type} {U : ι → Set Y} (S : SheetData Ψ κ U) {C : Set Y}
    (hC : IsPreconnected C) (hΨ : Disjoint C Ψ) {i : ι} (hi : C ⊆ U i) : S.IsConstantOn C := by
  have h : ∀ j, C ∩ U j ⊆ U j \ Ψ := fun j y hy => ⟨hy.2, disjoint_left.1 hΨ hy.1⟩
  have h' : ∀ j, C ∩ U j ⊆ (U i ∩ U j) \ Ψ := fun j y hy => ⟨⟨hi hy.1, hy.2⟩, (h j hy).2⟩
  have hc : ∀ y (hy : y ∈ C) z (hz : z ∈ C), (ConnectedComponents.mk
      (⟨y, hi hy, disjoint_left.1 hΨ hy⟩ : ↥(U i \ Ψ))) =
        .mk ⟨z, hi hz, disjoint_left.1 hΨ hz⟩ := fun y hy z hz => by
    have := isPreconnected_iff_preconnectedSpace.1 hC
    exact congrArg (componentsIncl (s := C) (t := U i \ Ψ) fun w hw =>
      ⟨hi hw, disjoint_left.1 hΨ hw⟩) (a₁ := .mk ⟨y, hy⟩) (a₂ := .mk ⟨z, hz⟩)
      (Subsingleton.elim _ _)
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨h, Empty, fun j c => absurd (Quotient.exists_rep c) fun ⟨⟨_, hy⟩, _⟩ => hy.1,
      fun j k y hy => absurd hy.1 (notMem_empty y)⟩
  · have e₁ : ∀ j (c : ConnectedComponents ↥(C ∩ U j)),
        (S.loc i).Sheets (S.region i (.mk ⟨x, hi hx, disjoint_left.1 hΨ hx⟩)) =
          (S.loc i).Sheets (S.region i (componentsIncl (sdiff_subset_sdiff_left inter_subset_left)
            (componentsIncl (h' j) c))) := fun j c => by
      obtain ⟨⟨y, hy⟩, rfl⟩ := Quotient.exists_rep c
      exact congrArg (fun r => (S.loc i).Sheets (S.region i r)) (hc x hx y hy.1)
    have e₂ : ∀ j (c : ConnectedComponents ↥(C ∩ U j)),
        (S.loc j).Sheets (S.region j (componentsIncl (sdiff_subset_sdiff_left inter_subset_right)
          (componentsIncl (h' j) c))) =
            (S.loc j).Sheets (S.region j (componentsIncl (h j) c)) := fun j c => by
      obtain ⟨⟨y, hy⟩, rfl⟩ := Quotient.exists_rep c
      rfl
    exact ⟨h, _, fun j c => (Equiv.cast (e₁ j c)).trans
      ((S.glue i j (componentsIncl (h' j) c)).trans (Equiv.cast (e₂ j c))), fun j k y hj hk =>
        congrArg (Equiv.trans (Equiv.cast (e₁ j (.mk ⟨y, hj⟩))))
          (S.cocycle i j k y ⟨⟨⟨hi hj.1, hj.2⟩, hk.2⟩, (h j hj).2⟩)⟩

/-- If the chambering graph is subordinate to the cover, the sheets over each chamber form one
set. -/
theorem ChamberingGraph.IsSubordinate.isConstantOn {X : Set (Fin 2 → ℝ)} {G : Graphic2D X}
    {Γ : ChamberingGraph G} {ι : Type} {U : ι → Set (Fin 2 → ℝ)} (h : Γ.IsSubordinate U)
    {κ : Set (Fin 2 → ℝ) → LocalKind} (S : SheetData G.locus κ U) :
    ∀ C ∈ Γ.chambers, S.IsConstantOn C := by
  rintro C hC
  obtain ⟨i, hi⟩ := h C hC
  obtain ⟨x, -, rfl⟩ := hC
  refine S.isConstantOn_of_subset isPreconnected_connectedComponentIn
    (disjoint_left.2 fun y hy hyΨ => ?_) hi
  have hy' := connectedComponentIn_subset _ _ hy
  rcases hyΨ with (hyΨ | hyΨ) | hyΨ
  exacts [hy'.2 (.inl (.inl (.inr hyΨ))), hy'.2 (.inl (.inr hyΨ)), hy'.2 (.inr hyΨ)]

/-- A planar diagram `(Ψ, Γ, S)` over a region `X` of the plane: a graphic `Ψ`, a chambering graph
`Γ` for it and sheet data `S`.  The sheets over each chamber form one set, and at each edge of `Γ`
the gluing identifies the sets of the two chambers beside it.

The sheet data are read in the charts of a cover of `X`.  A chamber that lies in one chart needs no
condition, `GenericMap.ChamberingGraph.IsSubordinate.isConstantOn`.  Over the plane the unbounded
chamber need not lie in one chart: for a sphere, whose graphic is a circle, it does not.

See more: schommer-pries-thesis-2d-extended-tqft p.103
Convention: the passage is the case X = univ; the set of a chamber and the isomorphisms at the edges of Γ come from sheet data for a cover, as on p.104, and the cover is part of the data; the graphic is bounded, as it is for a compact surface. -/
structure PlanarDiagram (X : Set (Fin 2 → ℝ)) where
  graphic : Graphic2D X
  chambering : ChamberingGraph graphic
  ι : Type
  cover : ι → Set (Fin 2 → ℝ)
  sheetData : SheetData2D graphic cover
  /-- Each chamber has one set of sheets. -/
  isConstantOn : ∀ C ∈ chambering.chambers, sheetData.IsConstantOn C
  isBounded : Bornology.IsBounded graphic.locus

/-- A planar diagram of the square is adapted to the boundary: its graphic has given fold points on
the lower and the upper side, and neither its fold curves nor the chambering graph meet the left and
the right side. -/
def PlanarDiagram.IsBoundaryAdapted (P : PlanarDiagram (Icc 0 1)) : Prop :=
  (∃ (β : SingularityType.fold.Index → Finset (Fin 2 → ℝ)) (H : RelativeGraphic2D (Icc 0 1) β),
    H.1 = P.graphic) ∧
  Disjoint ((⋃ c, P.graphic.curve c) ∪ P.chambering.skeleton 1) {y | y 0 = 0 ∨ y 0 = 1}

/-- A spatial diagram `(Ψ, Γ, S)` in the prism `X × [0, 1]`: a graphic `Ψ`, a chambering foam `Γ`
for it and sheet data `S`, with one set of sheets over each chamber.

See more: schommer-pries-thesis-2d-extended-tqft p.103
Convention: as for `GenericMap.PlanarDiagram`; the passage is the case X = univ. -/
structure SpatialDiagram (X : Set (Fin 2 → ℝ)) where
  graphic : Graphic3D X
  foam : ChamberingFoam graphic
  ι : Type
  cover : ι → Set (Fin 3 → ℝ)
  sheetData : SheetData3D graphic cover
  /-- Each chamber has one set of sheets. -/
  isConstantOn : ∀ C ∈ foam.chambers, sheetData.IsConstantOn C
  isBounded : Bornology.IsBounded graphic.locus

variable {X : Set (Fin 2 → ℝ)}

/-- The planar diagram `P` is the slice of the spatial diagram `D` at the time `t`: its graphic, its
chambering graph and its charts are the slices of those of `D`, and its sheets are those of `D` over
them, with the same gluing and the same inclusions across the fold arcs. -/
def PlanarDiagram.IsSlice (P : PlanarDiagram X) (D : SpatialDiagram X) (t : ℝ) : Prop :=
  (∀ ε, P.graphic.foldLocus ε =
    {y | ![y 0, y 1, t] ∈ ⋃ (s) (_ : D.graphic.sheetIndex s = ε), D.graphic.sheet s}) ∧
  (∀ i, P.graphic.morseLocus i =
    {y | ![y 0, y 1, t] ∈ ⋃ (a) (_ : D.graphic.arcLabel a = .inl i), D.graphic.arc a}) ∧
  (∀ i, P.graphic.cuspLocus i =
    {y | ![y 0, y 1, t] ∈ ⋃ (a) (_ : D.graphic.arcLabel a = .inr i), D.graphic.arc a}) ∧
  (∀ j, P.chambering.skeleton j = {y | ![y 0, y 1, t] ∈ D.foam.skeleton (j + 1)}) ∧
  ∃ hΨ : P.graphic.locus = {y | ![y 0, y 1, t] ∈ D.graphic.locus}, ∃ σ : P.ι → D.ι,
    ∃ hU : ∀ k, P.cover k = {y | ![y 0, y 1, t] ∈ D.cover (σ k)},
    ∃ φ : ∀ k (r : ConnectedComponents ↥(P.cover k \ P.graphic.locus)),
      (P.sheetData.loc k).Sheets (P.sheetData.region k r) ≃
        (D.sheetData.loc (σ k)).Sheets (D.sheetData.region (σ k)
          ((Continuous.subtype_mk (p := (· ∈ D.cover (σ k) \ D.graphic.locus))
            (f := fun y : ↥(P.cover k \ P.graphic.locus) => ![y.1 0, y.1 1, t])
            (((continuous_apply 0).comp continuous_subtype_val).matrixVecCons
              (((continuous_apply 1).comp continuous_subtype_val).matrixVecCons
                (continuous_const.matrixVecCons continuous_const)))
            fun y => ⟨(Set.ext_iff.1 (hU k) _).1 y.2.1,
              fun hy => y.2.2 ((Set.ext_iff.1 hΨ _).2 hy)⟩).connectedComponentsMap r)),
    (∀ k l y (hk : y ∈ P.cover k \ P.graphic.locus) (hl : y ∈ P.cover l \ P.graphic.locus),
      (P.sheetData.glue k l (.mk ⟨y, ⟨hk.1, hl.1⟩, hk.2⟩)).trans (φ l (.mk ⟨y, hl⟩)) =
        (φ k (.mk ⟨y, hk⟩)).trans (D.sheetData.glue (σ k) (σ l) (.mk ⟨![y 0, y 1, t],
          ⟨(Set.ext_iff.1 (hU k) _).1 hk.1, (Set.ext_iff.1 (hU l) _).1 hl.1⟩,
          fun hy => hk.2 ((Set.ext_iff.1 hΨ _).2 hy)⟩))) ∧
    ∀ k c p (hp : p ∈ P.cover k ∩ P.graphic.smoothFold c) s
      (hs : ![p 0, p 1, t] ∈ D.cover (σ k) ∩ D.graphic.smoothFold s)
      y (hy : y ∈ P.cover k \ P.graphic.locus) y' (hy' : y' ∈ P.cover k \ P.graphic.locus),
      IsSideAt (.mk ⟨y, hy⟩) p (-P.graphic.foldIndex c) →
      IsSideAt (.mk ⟨y', hy'⟩) p (P.graphic.foldIndex c) →
      ∀ (e : (P.sheetData.loc k).Sheets (P.sheetData.region k (.mk ⟨y, hy⟩)) →
          (P.sheetData.loc k).Sheets (P.sheetData.region k (.mk ⟨y', hy'⟩))) (e' : _ → _),
        (P.sheetData.loc k).IsInclAt (P.sheetData.arcs.wall k c (.mk ⟨p, hp⟩)) e →
        (D.sheetData.loc (σ k)).IsInclAt (D.sheetData.arcs.wall (σ k) s (.mk ⟨_, hs⟩)) e' →
        ∀ x, φ k (.mk ⟨y', hy'⟩) (e x) = e' (φ k (.mk ⟨y, hy⟩) x)

/-- Two planar diagrams are equivalent if they are the two ends of one spatial diagram. -/
def PlanarDiagram.Equivalent (P₀ P₁ : PlanarDiagram X) : Prop :=
  ∃ D : SpatialDiagram X, P₀.IsSlice D 0 ∧ P₁.IsSlice D 1

end GenericMap

end
