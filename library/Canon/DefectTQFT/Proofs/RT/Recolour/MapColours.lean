/-
Decorated cobordisms and surgery presentations with the colours carried along a functor.
-/
import Canon.CGP.RenormalizedGraph
import Canon.CGP.SurgeryPresentation
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.RecolourGraph

/-!
# Colours of decorated cobordisms carried along a functor

A functor that carries products, the unit and right duals to those of its target on objects
carries diagrams, deformations, surgery presentations and decorated cobordisms of one category to
those of the other, and commutes with gluing, disjoint union and mapping cylinders.

## Main definitions

* `DefectTQFT.RT.Recolour.diagram`: a diagram with the colours carried along.
* `DefectTQFT.RT.Recolour.surface`, `DefectTQFT.RT.Recolour.surfaceWith`: a surface with the
  carried marks.
* `DefectTQFT.RT.Recolour.cobordism`: a cobordism with the colours carried along.

## Main results

* `DefectTQFT.RT.Recolour.isPresentedBy`, `DefectTQFT.RT.Recolour.isSurgeryPresentation`.
* `DefectTQFT.RT.Recolour.isGluing` and the same for the other operations.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB BordismB DGGPR Metric
open scoped ContDiff Manifold

noncomputable section

universe v u v' u'

namespace DefectTQFT.RT.Recolour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  {F : C ⥤ V}

open LatticeConjectures.Skein (IsStrictOnObjects mapSpaceFigure mapPt mapFigure)

section Diagrams

variable {A B : Boundary C} {A' B' : Boundary V}

/-- A diagram with the colours carried along, between boundaries with the carried points. -/
def diagram (hF : IsStrictOnObjects F) (D : Diagram A B) (hA : A'.pts = mapPt F '' A.pts)
    (hB : B'.pts = mapPt F '' B.pts) : Diagram A' B' where
  graph := D.graph
  colouring := LatticeConjectures.Skein.mapColouring hF D.colouring
  strand := D.strand
  framing := D.framing
  plaque := D.plaque
  boundary_covered top a ha := by
    cases top
    · obtain ⟨b, hb, rfl⟩ := (hA ▸ ha : a ∈ mapPt F '' A.pts)
      exact D.boundary_covered false b hb
    · obtain ⟨b, hb, rfl⟩ := (hB ▸ ha : a ∈ mapPt F '' B.pts)
      exact D.boundary_covered true b hb
  plaque_upward := D.plaque_upward
  strand_contDiff := D.strand_contDiff
  framing_contDiff := D.framing_contDiff
  plaque_contDiff := D.plaque_contDiff
  framing_independent := D.framing_independent
  plaque_immersion := D.plaque_immersion
  annular_periodic := D.annular_periodic
  strand_injective := D.strand_injective
  plaque_injective := D.plaque_injective
  strand_plaque := D.strand_plaque
  legs_attached := D.legs_attached
  strand_mem_openCube := D.strand_mem_openCube
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := by
    obtain ⟨top, a, ha, hc, hd, he⟩ := D.free_end b hb
    refine ⟨top, mapPt F a, ?_, congrArg F.obj hc, hd, he⟩
    cases top
    · exact hA ▸ mem_image_of_mem _ ha
    · exact hB ▸ mem_image_of_mem _ ha

/-- Its figure is the carried figure. -/
theorem figure_diagram (hF : IsStrictOnObjects F) (D : Diagram A B)
    (hA : A'.pts = mapPt F '' A.pts) (hB : B'.pts = mapPt F '' B.pts) :
    (diagram hF D hA hB).figure = mapSpaceFigure F D.figure := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, ⟨c, rfl⟩,
      Prod.ext rfl (LatticeConjectures.Skein.mapColouring_arrow hF _ c).symm⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, Prod.ext rfl (LatticeConjectures.Skein.mapColouring_arrow hF _ c)⟩

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- The empty boundary carried along is empty. -/
theorem empty_pts_eq_image : (Boundary.empty : Boundary V).pts =
    mapPt F '' (Boundary.empty : Boundary C).pts :=
  (image_empty _).symm

/-- A closed diagram with the colours carried along. -/
abbrev closed (hF : IsStrictOnObjects F)
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    Diagram (Boundary.empty : Boundary V) Boundary.empty :=
  diagram hF D empty_pts_eq_image empty_pts_eq_image

variable (hF : IsStrictOnObjects F)

/-- The data of a diagram with the colours carried along. -/
def data (hF : IsStrictOnObjects F)
    (x : Σ Γ : RibbonGraphB, Γ.Colouring C × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
      (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)) :
    Σ Γ : RibbonGraphB, Γ.Colouring V × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
      (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ) :=
  ⟨x.1, LatticeConjectures.Skein.mapColouring hF x.2.1, x.2.2⟩

/-- Carried diagrams of deformable diagrams are deformable. -/
theorem isDeformableTo {D D' : Diagram A B} (h : D.IsDeformableTo D')
    (hA : A'.pts = mapPt F '' A.pts) (hB : B'.pts = mapPt F '' B.pts) :
    (diagram hF D hA hB).IsDeformableTo (diagram hF D' hA hB) := by
  induction h with
  | rel E E' h =>
    refine Relation.EqvGen.rel _ _ ?_
    rcases h with h | ⟨γ, ν, κ, hγ, hν, hκ, hS, h0, h1⟩
    · exact Or.inl (by rw [figure_diagram, figure_diagram, h])
    · refine Or.inr ⟨γ, ν, κ, hγ, hν, hκ, fun t ht => ?_, ?_, ?_⟩
      · obtain ⟨S, hS⟩ := hS t ht
        exact ⟨diagram hF S hA hB, congrArg (data hF) hS⟩
      · exact congrArg (data hF) h0
      · exact congrArg (data hF) h1
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A carried recolouring is a recolouring by the carried colours. -/
theorem isRecolouring {n : ℕ} {D D' : Diagram A B} {κ : Fin n → Fin D.graph.ribbons}
    {X : Fin n → C} (h : D.IsRecolouring κ X D') (hA : A'.pts = mapPt F '' A.pts)
    (hB : B'.pts = mapPt F '' B.pts) :
    (diagram hF D hA hB).IsRecolouring κ (fun j => F.obj (X j))
      (diagram hF D' hA hB) := by
  obtain ⟨h2, h1⟩ := h
  refine ⟨?_, ?_⟩
  · rw [figure_diagram, figure_diagram]
    exact congrArg (fun W => (mapSpaceFigure F ((∅, W) : Figure C)).2) h2
  rw [figure_diagram, figure_diagram]
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    rw [h1] at hy
    obtain ⟨Y, hY, hc⟩ := hy
    refine ⟨F.obj Y, ⟨_, hY, rfl⟩, ?_⟩
    rcases hc with ⟨hne, he⟩ | ⟨i, s, hs, hp, he⟩
    · exact Or.inl ⟨hne, congrArg F.obj he⟩
    · exact Or.inr ⟨i, s, hs, hp, congrArg F.obj he⟩
  · rintro ⟨Y, ⟨⟨p, τ, ν, X₀⟩, hy, e⟩, hc⟩
    obtain ⟨p', τ', ν', Y'⟩ := z
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    rcases hc with ⟨hne, he⟩ | ⟨i, s, hs, hp, he⟩
    · exact ⟨(p, τ, ν, X₀), h1.ge ⟨X₀, hy, Or.inl ⟨hne, rfl⟩⟩,
        Prod.ext rfl (Prod.ext rfl (Prod.ext rfl he.symm))⟩
    · exact ⟨(p, τ, ν, X i), h1.ge ⟨X₀, hy, Or.inr ⟨i, s, hs, hp, rfl⟩⟩,
        Prod.ext rfl (Prod.ext rfl (Prod.ext rfl he.symm))⟩

variable [BraidedCategory C] [BraidedCategory V] [F.Braided] {θ : 𝟭 C ≅ 𝟭 C} {θV : 𝟭 V ≅ 𝟭 V}
  (hR : LatticeConjectures.Skein.IsRecolouring F θ θV)

/-- A carried expression presents the carried diagram. -/
theorem isPresentedBy
    {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (h : D.IsPresentedBy E) :
    (closed hR.toIsStrictOnObjects D).IsPresentedBy
      (LatticeConjectures.Skein.mapDiagram hR E) := by
  obtain ⟨D₀, hD₀, hdef⟩ := h
  refine ⟨closed hR.toIsStrictOnObjects D₀, ?_,
    isDeformableTo hR.toIsStrictOnObjects hdef empty_pts_eq_image empty_pts_eq_image⟩
  rw [figure_diagram, hD₀]
  exact (LatticeConjectures.Skein.figure_mapDiagram hR E).symm

end Diagrams

section Presentations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A carried surgery presentation presents the carried graph. -/
theorem isSurgeryPresentation (hF : IsStrictOnObjects F) {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {κ : Fin n → Fin Λ.graph.ribbons} {T : InManifold C o} {T' : InManifold V o}
    (h : CGP.IsSurgeryPresentation Tb φ Λ κ T) (hT : T'.figure = mapFigure F T.figure) :
    CGP.IsSurgeryPresentation Tb φ (closed hF Λ) κ T' := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [hT, h.2.2.2, LatticeConjectures.Skein.mapFigure_image]
  refine congrArg _ (Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_)
  · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
    exact ⟨(figure_diagram hF Λ _ _).symm ▸ mem_image_of_mem _ hy, hne⟩
  · rintro ⟨hz, hne⟩
    rw [figure_diagram] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨y, ⟨hy, hne⟩, rfl⟩
  · rw [figure_diagram]
    rfl

end Presentations



/-- A marked point with its colour carried along. -/
def mark (F : C ⥤ V) {S : ClosedOrientedManifold 2} (p : MarkedPoint C S) :
    MarkedPoint V S where
  pt := p.pt
  positive := p.positive
  vec := p.vec
  vec_ne_zero := p.vec_ne_zero
  colour := F.obj p.colour


section Surfaces

/-- The surface of `S` with the set `A` of carried marks.  The set is a parameter, so that the
sum of two such surfaces is one by definition. -/
def surfaceWith (F : C ⥤ V) (S : DecoratedSurface C) (A : Set (MarkedPoint V S.surface))
    (hA : A = mark F '' S.marks) : DecoratedSurface V where
  toExtendedSurface := S.toExtendedSurface
  marks := A
  finite_marks := hA ▸ S.finite_marks.image _
  injOn_pt := by
    rw [hA]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    exact congrArg _ (S.injOn_pt hp hq h)

/-- A surface with the colours of its marks carried along. -/
abbrev surface (F : C ⥤ V) (S : DecoratedSurface C) : DecoratedSurface V :=
  surfaceWith F S _ rfl

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- The carried marks of a sum. -/
theorem marks_sum (F : C ⥤ V) (S T : DecoratedSurface C) :
    ((surface F S).sum (surface F T)).marks =
      mark F '' (S.sum T).marks := by
  show MarkedPoint.inl '' (mark F '' S.marks) ∪
      MarkedPoint.inr '' (mark F '' T.marks) =
    mark F '' (MarkedPoint.inl '' S.marks ∪ MarkedPoint.inr '' T.marks)
  rw [image_union, image_image, image_image, image_image, image_image]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- No mark is carried to the empty surface. -/
theorem marks_empty (F : C ⥤ V) :
    (DecoratedSurface.empty : DecoratedSurface V).marks =
      mark F '' (DecoratedSurface.empty : DecoratedSurface C).marks :=
  (image_empty _).symm

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- A surface with the carried marks is the carried surface. -/
theorem surfaceWith_eq (F : C ⥤ V) (S : DecoratedSurface C) {A : Set (MarkedPoint V S.surface)}
    (hA : A = mark F '' S.marks) : surfaceWith F S A hA = surface F S := by
  subst hA
  rfl

end Surfaces

section Figures

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- Carrying colours along commutes with maps of manifolds. -/
theorem mapFigure_map (F : C ⥤ V) (j : X → Y) (T : BordismFigure C X) :
    mapFigure F (T.map j) = BordismFigure.map j (mapFigure F T) := by
  simp only [mapFigure, BordismFigure.map, image_image]

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- A product end with the colours carried along. -/
theorem isProductEnd {S : ClosedOrientedManifold 2} {W : Type*}
    {c : EuclideanHalfSpace 1 × S.carrier → W} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → W}
    {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C S}
    (h : IsProductEnd c N φ top a p) :
    IsProductEnd c N φ top (mapPt F a) (mark F p) :=
  ⟨congrArg F.obj h.1, h.2.1, h.2.2⟩

end Figures

/-- A boundary with the colours of its points carried along. -/
def boundary (F : C ⥤ V) (A : Boundary C) : Boundary V where
  pts := mapPt F '' A.pts
  finite := A.finite.image _
  mem_openSquare := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.mem_openSquare a ha
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.framing_ne_zero a ha
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    exact congrArg _ (A.position_injective a ha b hb h)

variable {S T U : DecoratedSurface C}

/-- A graph of a bordism with the colours carried along. -/
def graph (hF : IsStrictOnObjects F) {W : BordismB S.surface T.surface}
    (G : CobordismGraph (S := S) (S' := T) W) {A : Set (MarkedPoint V S.surface)}
    (hA : A = mark F '' S.marks) {B : Set (MarkedPoint V T.surface)}
    (hB : B = mark F '' T.marks) :
    CobordismGraph (S := surfaceWith F S A hA) (S' := surfaceWith F T B hB) W where
  bottom := boundary F G.bottom
  top := boundary F G.top
  diagram := Recolour.diagram hF G.diagram rfl rfl
  nhd := G.nhd
  chart := G.chart
  isOpen_nhd := G.isOpen_nhd
  support_subset_nhd := G.support_subset_nhd
  contMDiffOn_chart := G.contMDiffOn_chart
  injOn_chart := G.injOn_chart
  preservesAt_chart := G.preservesAt_chart
  bottom_end := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨p, hp, h, he⟩ := G.bottom_end a ha
    exact ⟨mark F p, hA.ge (mem_image_of_mem _ hp), h, isProductEnd he⟩
  marks_bottom q hq := by
    obtain ⟨p, hp, rfl⟩ := hA.le hq
    obtain ⟨a, ha, h, he⟩ := G.marks_bottom p hp
    exact ⟨mapPt F a, mem_image_of_mem _ ha, h, isProductEnd he⟩
  top_end := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨p, hp, h, he⟩ := G.top_end a ha
    exact ⟨mark F p, hB.ge (mem_image_of_mem _ hp), h, isProductEnd he⟩
  marks_top q hq := by
    obtain ⟨p, hp, rfl⟩ := hB.le hq
    obtain ⟨a, ha, h, he⟩ := G.marks_top p hp
    exact ⟨mapPt F a, mem_image_of_mem _ ha, h, isProductEnd he⟩

variable (hF : IsStrictOnObjects F) {A : Set (MarkedPoint V S.surface)}
  {hA : A = mark F '' S.marks} {B : Set (MarkedPoint V T.surface)}
  {hB : B = mark F '' T.marks}

/-- The figure of a carried graph is the carried figure. -/
theorem figure_graph {W : BordismB S.surface T.surface}
    (G : CobordismGraph (S := S) (S' := T) W) :
    (graph hF G hA hB).figure = mapFigure F G.figure := by
  by_cases h : G.nhd.Nonempty
  · change (⨆ h' : G.nhd.Nonempty, _) = mapFigure F (⨆ h' : G.nhd.Nonempty, _)
    rw [iSup_pos h, iSup_pos h, LatticeConjectures.Skein.mapFigure_image]
    have e : (Recolour.diagram hF G.diagram (A' := boundary F G.bottom)
        (B' := boundary F G.top) rfl rfl).figure = mapSpaceFigure F G.diagram.figure :=
      figure_diagram hF G.diagram _ _
    refine congrArg (Figure.image _ _) (Prod.ext (Set.ext fun z => ⟨?_, ?_⟩)
      (congrArg Prod.snd e :))
    · rintro ⟨hz, hc⟩
      obtain ⟨y, hy, rfl⟩ := (congrArg Prod.fst e).le hz
      exact ⟨y, ⟨hy, hc⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hc⟩, rfl⟩
      exact ⟨(congrArg Prod.fst e).ge (mem_image_of_mem _ hy), hc⟩
  · have : IsEmpty G.nhd.Nonempty := ⟨h⟩
    change (⨆ h' : G.nhd.Nonempty, _) = mapFigure F (⨆ h' : G.nhd.Nonempty, _)
    rw [iSup_of_empty, iSup_of_empty]
    exact (Prod.ext (image_empty _) (image_empty _)).symm

/-- A carried graph has the points of the graph. -/
theorem support_graph {W : BordismB S.surface T.surface}
    (G : CobordismGraph (S := S) (S' := T) W) :
    (graph hF G hA hB).support = G.support := by
  subst hA hB
  simp only [CobordismGraph.support, surfaceWith, image_image]
  rfl

/-- The points of a moved carried figure of a graph. -/
theorem fst_mapFigure_map {W : BordismB S.surface T.surface} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : W.carrier → Y)
    (G : CobordismGraph (S := S) (S' := T) W) :
    (mapFigure F (G.figure.map j)).1 = ((graph hF G hA hB).figure.map j).1 :=
  (congrArg Prod.fst (mapFigure_map F j G.figure)).trans
    (congrArg (fun T => (BordismFigure.map j T).1) (figure_graph hF G).symm)

/-- The coupons of a moved carried figure of a graph. -/
theorem snd_mapFigure_map {W : BordismB S.surface T.surface} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : W.carrier → Y)
    (G : CobordismGraph (S := S) (S' := T) W) :
    (mapFigure F (G.figure.map j)).2 = ((graph hF G hA hB).figure.map j).2 :=
  (congrArg Prod.snd (mapFigure_map F j G.figure)).trans
    (congrArg (fun T => (BordismFigure.map j T).2) (figure_graph hF G).symm)

section Cobordisms

/-- A cobordism with the colours carried along, between surfaces with the carried marks. -/
def cobordism (hF : IsStrictOnObjects F) (M : DecoratedCobordism S T)
    {A : Set (MarkedPoint V S.surface)} (hA : A = mark F '' S.marks)
    {B : Set (MarkedPoint V T.surface)} (hB : B = mark F '' T.marks) :
    DecoratedCobordism (surfaceWith F S A hA) (surfaceWith F T B hB) :=
  ⟨M.toBordismB, graph hF M.graph hA hB, M.weight⟩

/-- Carried cobordisms of diffeomorphic cobordisms are diffeomorphic. -/
theorem isDiffeomorphic {M M' : DecoratedCobordism S T} (h : M.IsDiffeomorphic M') :
    (cobordism hF M hA hB).IsDiffeomorphic (cobordism hF M' hA hB) := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := h
  refine ⟨ψ, hψ, ?_, hw⟩
  simp only [cobordism, figure_graph]
  exact (mapFigure_map F ψ _).symm.trans (congrArg _ hfig)

/-- A carried composite is a composite. -/
theorem isGluing {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T U}
    {X : DecoratedCobordism S U} (h : M₁.IsGluing M₂ X) {C' : Set (MarkedPoint V U.surface)}
    {hC : C' = mark F '' U.marks} :
    (cobordism hF M₁ hA hB).IsGluing (cobordism hF M₂ hB hC) (cobordism hF X hA hC) := by
  obtain ⟨j₁, j₂, hg, hsup, h1, h2, hw⟩ := h
  refine ⟨j₁, j₂, hg, ?_, ?_, ?_, hw⟩
  · simp only [cobordism, support_graph]
    exact hsup
  · refine Eq.trans (Eq.trans ?_ ((congrArg _ h1).trans (image_union _ _ _)))
      (congrArg₂ (· ∪ ·) (fst_mapFigure_map hF j₁ M₁.graph) (fst_mapFigure_map hF j₂ M₂.graph))
    simp only [cobordism, figure_graph]
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨y, hy, rfl⟩, hn⟩
      exact ⟨y, ⟨hy, hn⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hn⟩
  · refine Eq.trans ?_
      (congrArg₂ (· ∪ ·) (snd_mapFigure_map hF j₁ M₁.graph) (snd_mapFigure_map hF j₂ M₂.graph))
    exact (congrArg Prod.snd (figure_graph hF X.graph)).trans
      ((congrArg _ h2).trans (image_union _ _ _))

/-- A carried disjoint union is a disjoint union. -/
theorem isDisjointUnion {S₁ S₁' S₂ S₂' : DecoratedSurface C}
    {M₁ : DecoratedCobordism S₁ S₁'} {M₂ : DecoratedCobordism S₂ S₂'}
    {X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')} (h : M₁.IsDisjointUnion M₂ X) :
    (cobordism hF M₁ rfl rfl).IsDisjointUnion (cobordism hF M₂ rfl rfl)
      (cobordism hF X (marks_sum F S₁ S₂)
        (marks_sum F S₁' S₂')) := by
  obtain ⟨ψ, hψ, h1, h2, hw⟩ := h
  refine ⟨ψ, hψ, ?_, ?_, hw⟩
  · refine Eq.trans ?_ (congrArg₂ (· ∪ ·) (fst_mapFigure_map hF (ψ ∘ Sum.inl) M₁.graph)
      (fst_mapFigure_map hF (ψ ∘ Sum.inr) M₂.graph))
    exact (congrArg Prod.fst (figure_graph hF X.graph)).trans
      ((congrArg _ h1).trans (image_union _ _ _))
  · refine Eq.trans ?_ (congrArg₂ (· ∪ ·) (snd_mapFigure_map hF (ψ ∘ Sum.inl) M₁.graph)
      (snd_mapFigure_map hF (ψ ∘ Sum.inr) M₂.graph))
    exact (congrArg Prod.snd (figure_graph hF X.graph)).trans
      ((congrArg _ h2).trans (image_union _ _ _))

/-- A carried mapping cylinder is a mapping cylinder. -/
theorem isMappingCylinder {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {M : DecoratedCobordism S T} (h : M.IsMappingCylinder f) :
    DecoratedCobordism.IsMappingCylinder (S := surfaceWith F S A hA) (S' := surfaceWith F T B hB) f
      (cobordism hF M hA hB) := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := h
  subst hA hB
  refine ⟨ψ, hψ, ?_, hw⟩
  simp only [cobordism, figure_graph]
  rw [hfig]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (image_empty _)
  · rintro ⟨_, ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨_, mem_image_of_mem _ hp, t, ht, a, ha, b, hb, c, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩

/-- The graph of a carried closed cobordism is the carried graph. -/
theorem hasClosedGraph {M : DecoratedCobordism S T}
    {G : InManifold C M.toBordismB.orientation} (h : M.HasClosedGraph G) :
    (cobordism hF M hA hB).HasClosedGraph (LatticeConjectures.Skein.mapGraph hF G) :=
  (LatticeConjectures.Skein.figure_mapGraph hF G).trans
    ((congrArg _ h).trans (figure_graph hF M.graph).symm)

end Cobordisms

end DefectTQFT.RT.Recolour

end
