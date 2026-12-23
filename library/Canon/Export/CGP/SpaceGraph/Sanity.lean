import Canon.Export.CGP.SpaceGraph
import Canon.Lemmas.CategoryTheory.DiscreteGroupCat
import Canon.Lemmas.Export.CGP.DrawnInCubeWitness
import Canon.Lemmas.Export.CGP.Marks
import Canon.Lemmas.Knot.PlaneFraming
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.DumbbellSlide
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.Lemmas.RibbonGraph.Surface.CubeValues
import Canon.Lemmas.RibbonGraph.TurnedAnnulus
import Canon.Lemmas.Export.CGP.CubeCircle

/-!
# Tests for closed ribbon graphs and framed links in space

* Isotopy: an equivalence that contains the isotopies by maps of space, lets a ribbon slide along
  the base of its coupon, which those cannot do, and keeps colours and framings.
* Disjointness: the round circle is disjoint from the empty graph and not from the round annulus;
  a circle that leaves the cube is disjoint from nothing.
* Unions: the round annulus is the union of the empty graph and the round circle with the
  vertical field, and not with another framing, direction, colour or remaining graph; a union
  with no loop is the graph; a union only exists for a link in space that misses the graph.
* Cubes: closed expressions are drawn in the middle box, and expressions between any rows in the
  standard cube over the plane; a graph away from a cube is drawn in it
  by the empty expression; graphs that differ outside are not; the cube lies in space; the
  vanishing of a combination of the expressions makes a relation of the skein category.
* Planar diagrams: without a link a diagram depicts the graphs isotopic to its drawing; marked
  components have the colours of the link; the round circle beside the empty graph is depicted
  by some diagram.
-/

noncomputable section

namespace Export.SpaceGraphTest

universe w v u

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped ContDiff Manifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Isotopy is an equivalence relation. -/
theorem isIsotopic_equivalence : Equivalence (IsIsotopic (C := C)) :=
  ⟨Diagram.IsDeformableTo.refl, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Graphs with the same figure are isotopic. -/
theorem isIsotopic_of_figure_eq (G G' : Diagram (∅ : Boundary C) ∅) (h : G.figure = G'.figure) :
    IsIsotopic G G' :=
  Diagram.isDeformableTo_of_figure_eq h

/-- Isomorphic graphs over the square are isotopic. -/
theorem isIsotopic_of_isomorphic (G G' : Diagram (∅ : Boundary C) ∅) (h : G.Isomorphic G') :
    IsIsotopic G G' :=
  h.isDeformableTo Boundary.isCentred_empty Boundary.isCentred_empty

/-- A ribbon may slide along the bases of its coupons, which no deformation of space does. -/
theorem isIsotopic_dumbbellSlide :
    ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
      (col : (dumbbellGraph true).Colouring C),
      IsIsotopic (Diagram.dumbbell rfl rfl true col)
          (Diagram.dumbbellSlide rfl rfl true col (1 / 6) (by norm_num)) ∧
        ¬ Relation.EqvGen (fun F G => ∃ H, F.IsIsotopy H G)
          (Diagram.dumbbell (A := (∅ : Boundary C)) (B := ∅) rfl rfl true col)
          (Diagram.dumbbellSlide rfl rfl true col (1 / 6) (by norm_num)) :=
  fun {_} _ _ _ col => ⟨Diagram.isDeformableTo_dumbbellSlide rfl rfl true col,
    Diagram.not_eqvGen_isIsotopy_dumbbellSlide rfl rfl true col⟩

/-- Isotopic unknots have the same colour. -/
theorem colour_eq_of_isIsotopic_roundAnnulus (X Y : C)
    (h : IsIsotopic (Diagram.roundAnnulus X true) (Diagram.roundAnnulus Y true)) : X = Y := by
  have e := Diagram.IsDeformableTo.colours_eq h
  rw [Diagram.colours_figure_eq_range, Diagram.colours_figure_eq_range] at e
  obtain ⟨r, hr⟩ := e.le ⟨(0 : Fin 1), rfl⟩
  exact hr.symm

/-- A full turn of the framing cannot be undone. -/
theorem not_isIsotopic_turnedAnnulus :
    ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (X : C),
      ¬ IsIsotopic (Diagram.roundAnnulus X true) (Diagram.turnedAnnulus X) :=
  fun {_} _ _ _ X => Diagram.not_isDeformableTo_turnedAnnulus X

/-- The round circle lies in space and misses the empty graph. -/
theorem isDisjointFrom_cubeCircle : IsDisjointFrom (emptyGraph C) cubeCircle := by
  intro i t
  rw [show spaceCoords (cubeCircle.toFun i t) = roundStrand (t / (2 * Real.pi)) from
    coords_cubeCircle i t, support_emptyGraph]
  exact ⟨roundStrand_mem_openCube _, Set.notMem_empty _⟩

/-- The round circle meets the round annulus. -/
theorem not_isDisjointFrom_roundAnnulus :
    ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (X : C),
      ¬ IsDisjointFrom (Diagram.roundAnnulus X true) cubeCircle := by
  intro C _ _ _ X h
  refine (h 0 0).2 ?_
  rw [show spaceCoords (cubeCircle.toFun 0 0) = roundStrand (0 / (2 * Real.pi)) from
    coords_cubeCircle 0 0, Diagram.roundAnnulus_support]
  exact mem_range_self _

/-- A circle that leaves the cube is not disjoint from the empty graph. -/
theorem not_isDisjointFrom_verticalCircle :
    ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C],
      ¬ IsDisjointFrom (emptyGraph C) Knot.verticalCircle := by
  intro C _ _ _ h
  have h0 := (h 0 0).1.1.2.1
  simp [Knot.verticalCircle, Knot.FramedLink.blackboard, Knot.unknot, Knot.unknotCurve,
    spaceCoords] at h0

/-- The round annulus is the union of the empty graph and the round circle. -/
theorem isWithLoops_roundAnnulus :
    ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (X : C),
      IsWithLoops (emptyGraph C) cubeCircle (fun _ => X) (Diagram.roundAnnulus X true)
        (fun _ => (0 : Fin 1)) := by
  intro C _ _ _ X
  refine ⟨fun i j _ => Subsingleton.elim i j,
    fun i => ⟨rfl, rfl, rfl, fun s => ⟨?_, 1, one_pos, 0, ?_⟩⟩, ?_⟩
  · rw [show spaceCoords (cubeCircle.toFun i (2 * Real.pi * s)) =
      roundStrand (2 * Real.pi * s / (2 * Real.pi)) from coords_cubeCircle i _,
      mul_div_cancel_left₀ s Real.two_pi_pos.ne']
    rfl
  · rw [show spaceCoords (cubeCircle.framing i (2 * Real.pi * s)) = ((0, 0, 1) : ℝ × ℝ × ℝ) from
      coords_cubeCircle_framing i _, one_smul, zero_smul, add_zero]
    rfl
  · rw [figure_emptyGraph]
    refine Prod.ext (Set.eq_empty_of_forall_notMem ?_) (Set.eq_empty_of_forall_notMem ?_)
    · rintro _ ⟨⟨r, s, -, a, -, b, -, e, rfl⟩, hne⟩
      exact hne 0 s rfl
    · rintro _ ⟨c, rfl⟩
      exact Fin.elim0 c

/-- The round annulus with a turned framing is no union with the vertical field. -/
theorem not_isWithLoops_turnedAnnulus :
    ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (X : C),
      ¬ IsWithLoops (emptyGraph C) cubeCircle (fun _ => X) (Diagram.turnedAnnulus X)
        (fun _ => (0 : Fin 1)) := by
  intro C _ _ _ X h
  obtain ⟨-, a, ha, b, e⟩ := (h.2.1 0).2.2.2 (1 / 2)
  rw [show spaceCoords (cubeCircle.framing 0 (2 * Real.pi * (1 / 2))) = ((0, 0, 1) : ℝ × ℝ × ℝ)
    from coords_cubeCircle_framing 0 _] at e
  have hd : spaceCoords (deriv (cubeCircle.toFun 0) (2 * Real.pi * (1 / 2))) =
      (0, -(1 / 4 : ℝ), 0) := by
    have h0 : HasDerivAt (cubeCircle.toFun 0)
        ((1 / 4 : ℝ) • deriv Knot.unknotCurve (2 * Real.pi * (1 / 2))) (2 * Real.pi * (1 / 2)) :=
      ((((Knot.contDiff_unknotCurve.differentiable (by simp)).differentiableAt).hasDerivAt
        |>.const_smul (1 / 4 : ℝ)).add_const _).add_const _
    rw [h0.deriv, (Knot.hasDerivAt_unknotCurve _).deriv,
      show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    simp [spaceCoords]
  rw [hd] at e
  change turnedFrame (1 / 2) = _ at e
  rw [turnedFrame, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi] at e
  have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  simp at e3
  linarith

/-- A union is directed as the link is parametrised. -/
theorem not_isWithLoops_reversed (X : C) :
    ¬ IsWithLoops (emptyGraph C) cubeCircle (fun _ => X) (Diagram.roundAnnulus X false)
      (fun _ => (0 : Fin 1)) :=
  fun h => Bool.noConfusion (h.2.1 0).2.1

/-- The loops of a union have the colours given. -/
theorem colour_eq_of_isWithLoops (X Y : C)
    (h : IsWithLoops (emptyGraph C) cubeCircle (fun _ => Y) (Diagram.roundAnnulus X true)
      (fun _ => (0 : Fin 1))) : X = Y :=
  (h.2.1 0).2.2.1

/-- A union with no loop is the graph. -/
theorem isWithLoops_zero_iff :
    ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
      (G Λ : Diagram (∅ : Boundary C) ∅) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 0)
      (c : Fin 0 → C) (κ : Fin 0 → Fin Λ.graph.ribbons),
      IsWithLoops G L c Λ κ ↔ Λ.figure = G.figure := by
  intro C _ _ _ G Λ L c κ
  have e : ({z ∈ Λ.figure.1 | ∀ (i : Fin 0) (s : ℝ), z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2) =
      Λ.figure :=
    Prod.ext (Set.ext fun z => ⟨And.left, fun h => ⟨h, fun i => i.elim0⟩⟩) rfl
  constructor
  · rintro ⟨-, -, h⟩
    exact e.symm.trans h
  · exact fun h => ⟨fun i => i.elim0, fun i => i.elim0, e.trans h⟩

/-- A union only exists for a link in space that misses the graph. -/
theorem isDisjointFrom_of_isWithLoops {n : ℕ} {G Λ : Diagram (∅ : Boundary C) ∅}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} {c : Fin n → C}
    {κ : Fin n → Fin Λ.graph.ribbons} (h : IsWithLoops G L c Λ κ) : IsDisjointFrom G L := by
  intro i t
  obtain ⟨hann, -, -, hp⟩ := h.2.1 i
  obtain ⟨s, hs, hst⟩ := (Λ.annular_periodic _ hann).1.exists_mem_Ico₀ one_pos (t / (2 * Real.pi))
  have hpt : spaceCoords (L.toFun i t) = Λ.strand (κ i) s := by
    rw [← hst, (hp _).1, mul_div_cancel₀ t Real.two_pi_pos.ne']
  rw [hpt]
  refine ⟨Λ.strand_mem_openCube _ s (Ico_subset_Icc_self hs)
    (fun e he => absurd (hann.symm.trans he.1) (by decide)), ?_⟩
  rintro (hG | hG)
  · obtain ⟨r, u, hu, he⟩ := mem_iUnion.1 hG
    have hz : (G.strand r u, ((1 : ℝ) * outward (G.graph.dir r)) • deriv (G.strand r) u,
        (1 : ℝ) • G.framing r u + (0 : ℝ) • deriv (G.strand r) u, G.colouring.ribbon r) ∈
          G.figure.1 :=
      ⟨r, u, hu, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [← h.2.2] at hz
    exact hz.2 i s he
  · obtain ⟨k, q, hq, he⟩ := mem_iUnion.1 hG
    have hw : (unitSquare.domRestrict (G.plaque k), Arrow.mk (G.colouring.coupon k)) ∈
        G.figure.2 := ⟨k, rfl⟩
    rw [← h.2.2] at hw
    obtain ⟨k', hk'⟩ := hw
    obtain ⟨e, top, hleg, -⟩ := Λ.strand_plaque (κ i) k' s q (Ico_subset_Icc_self hs) hq
      (he.symm.trans (congrFun (congrArg Prod.fst hk') ⟨q, hq⟩).symm)
    exact Λ.graph.annular_not_leg _ _ _ _ hann hleg

/-- Closed expressions are drawn in the middle box. -/
theorem exists_isDrawnInCube {n : ℕ}
    (D : Fin n → RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    ∃ (ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ) (G : Fin n → Diagram (∅ : Boundary C) ∅),
      IsDrawnInCube ε D fun i => (G i).toSurface :=
  let ⟨G, h, _⟩ := exists_isDrawnInCube_middle D
  ⟨_, G, h⟩

/-- Expressions between any rows of coloured points are drawn in the standard cube over the plane,
with strands that cross its bottom and top faces. -/
theorem exists_isDrawnInCube_rows {n : ℕ} {A B : FreeMonoidalCategory (C × Bool)}
    (D : Fin n → RibbonDiagramB C A B) :
    ∃ T : Fin n → SurfaceDiagram (⊤ : TopologicalSpace.Opens (ℝ × ℝ))
        ((RibbonDiagramB.boundary A).toSurface.inclusion le_top)
        ((RibbonDiagramB.boundary B).toSurface.inclusion le_top),
      IsDrawnInCube (fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1), p.2.2)) D T := by
  choose E hE using fun i => RibbonDiagramB.isDrawn (D i)
  set ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun p => ((p.1, p.2.1), p.2.2) with hε
  have hs : ∀ x v, spaceDeriv (M := ℝ × ℝ) ε x v = v := fun x v => by
    rw [hε, spaceDeriv_plane (f := fun p : ℝ × ℝ × ℝ => p) differentiableAt_id v]
    simp
  refine ⟨fun i => (E i).toSurface.inclusion le_top, ⟨?_, ?_, ?_, fun x hx => ⟨trivial, ?_, ?_⟩⟩,
    fun i => ⟨E i, E i, .refl _, hE i, ?_⟩, fun i j => ?_⟩
  · exact contMDiff_iff_contDiff.2 (contDiff_fst.prodMk contDiff_snd.fst)
  · exact contDiff_snd.snd
  · intro x _ y _ h
    simpa [hε, Prod.ext_iff, and_assoc] using h
  · exact ⟨hx.1.2.2, hx.2.2.2⟩
  · simp only [hs, det3]
    norm_num
  · have hf : ((E i).toSurface.inclusion le_top : SurfaceDiagram (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) _ _).figure
        = (E i).figure.push ε := by
      show (E i).toSurface.figure = _
      rw [Diagram.figure_toSurface]
      simp only [Figure.toSurface, Figure.push, hs]
      rfl
    rw [hf]
    refine Prod.ext (Set.ext fun z => ⟨And.left, fun h => ⟨h, ?_⟩⟩)
      (Set.ext fun w => ⟨And.left, fun h => ⟨h, ?_⟩⟩)
    · obtain ⟨z, hz, rfl⟩ := h
      exact mem_image_of_mem ε ((E i).mem_Icc_of_mem_figure.1 z hz)
    · obtain ⟨w, hw, rfl⟩ := h
      exact ⟨ε (w.1 ⟨(0, 0), by simp [unitSquare]⟩), mem_range_self _,
        mem_image_of_mem ε ((E i).mem_Icc_of_mem_figure.2 w hw _)⟩
  · have key : ∀ i, ((E i).toSurface.inclusion le_top :
        SurfaceDiagram (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) _ _).figure.outside (ε '' Icc 0 1) = (∅, ∅) := by
      intro i
      show (E i).toSurface.figure.outside _ = _
      rw [Diagram.figure_toSurface]
      refine Prod.ext (eq_empty_of_forall_notMem ?_) (eq_empty_of_forall_notMem ?_)
      · rintro _ ⟨⟨z, hz, rfl⟩, h⟩
        exact h (mem_image_of_mem ε ((E i).mem_Icc_of_mem_figure.1 z hz))
      · rintro _ ⟨⟨w, hw, rfl⟩, h⟩
        exact Set.disjoint_left.1 h (mem_range_self ⟨(0, 0), by simp [unitSquare]⟩)
          (mem_image_of_mem ε ((E i).mem_Icc_of_mem_figure.2 w hw _))
    rw [key i, key j]

/-- A graph away from a cube is drawn in it by the empty expression. -/
theorem isDrawnInCube_centre (X : C) :
    IsDrawnInCube centreCube (fun _ : Fin 2 => RibbonDiagramB.id FreeMonoidalCategory.unit)
      (fun _ => (Diagram.roundAnnulus X true).toSurface) := by
  refine ⟨isSurfaceCube_centreCube, fun i => ⟨emptyGraph C, emptyGraph C,
    Diagram.IsDeformableTo.refl _, (Export.figure_id_unit (C := C)).symm, ?_⟩, fun i j => rfl⟩
  rw [Diagram.figure_toSurface]
  refine Eq.trans ?_ (congrArg (Figure.push centreCube) (figure_emptyGraph C)).symm
  refine Prod.ext (Eq.trans (Set.eq_empty_of_forall_notMem ?_) (Set.image_empty _).symm)
    (Eq.trans (Set.eq_empty_of_forall_notMem ?_) (Set.image_empty _).symm)
  · rintro _ ⟨⟨z, ⟨r, s, -, a, -, b, -, e, rfl⟩, rfl⟩, hz⟩
    exact roundStrand_notMem_centreCube s hz
  · rintro _ ⟨⟨z, ⟨c, rfl⟩, rfl⟩, -⟩
    exact Fin.elim0 c

/-- Graphs that differ outside the cube are not drawn in it. -/
theorem not_isDrawnInCube_centre :
    ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (X : C),
      ¬ IsDrawnInCube centreCube (fun _ : Fin 2 => RibbonDiagramB.id FreeMonoidalCategory.unit)
        (fun i => (![Diagram.roundAnnulus X true, emptyGraph C] i).toSurface) := by
  intro C _ _ _ X h
  have e := congrArg Prod.fst (h.2.2 0 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Diagram.figure_toSurface,
    figure_emptyGraph] at e
  have hz : ((((roundStrand 0).1, (roundStrand 0).2.1), (roundStrand 0).2.2),
      ((1 : ℝ) * outward true) • deriv roundStrand 0,
      (1 : ℝ) • ((0, 0, 1) : ℝ × ℝ × ℝ) + (0 : ℝ) • deriv roundStrand 0, X) ∈
      ((Diagram.roundAnnulus X true).figure.toSurface.outside (centreCube '' Icc 0 1)).1 :=
    ⟨⟨_, ⟨(0 : Fin 1), 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩,
      roundStrand_notMem_centreCube 0⟩
  rw [e] at hz
  obtain ⟨⟨_, h0, -⟩, -⟩ := hz
  exact h0

/-- The cube lies in space. -/
theorem cube_mem_of_isDrawnInCube :
    ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}
      {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ} {A B : FreeMonoidalCategory (C × Bool)}
      {D : Fin n → RibbonDiagramB C A B} {G : Fin n → Diagram (∅ : Boundary C) ∅},
      (IsDrawnInCube ε D fun i => (G i).toSurface) → InjOn ε (Icc 0 1) ∧ ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, (ε x).1 ∈ openSquare :=
  fun h => ⟨h.1.2.2.1, fun x hx => (h.1.2.2.2 x hx).1⟩

/-- Over every surface and between all boundaries, a vanishing combination of expressions drawn
in a cube is a relation of the skein category, and every such relation is of this kind. -/
theorem isCubeRelation_iff [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k]
    [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : TopologicalSpace.Opens M}
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ} (a : Fin n → k)
    (T : Fin n → SurfaceDiagram U X Y) :
    SurfaceDiagram.IsCubeRelation k θ a T ↔
      ∃ (ε : ℝ × ℝ × ℝ → M × ℝ) (A B : FreeMonoidalCategory (C × Bool))
        (D : Fin n → RibbonDiagramB C A B),
        IsDrawnInCube ε D T ∧ ∑ i, a i • RibbonDiagramB.eval θ (D i) = 0 :=
  ⟨fun ⟨_, ε, A, B, D, h1, h2, h3, h4⟩ => ⟨ε, A, B, D, ⟨h1, h2, h3⟩, h4⟩,
    fun ⟨ε, A, B, D, ⟨h1, h2, h3⟩, h4⟩ => ⟨hθ, ε, A, B, D, h1, h2, h3, h4⟩⟩

/-- Closed expressions are drawn in the middle box of space. -/
theorem exists_isDrawnInSpaceCube {n : ℕ}
    (D : Fin n → RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    ∃ (ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ) (G : Fin n → Diagram (∅ : Boundary C) ∅),
      IsDrawnInSpaceCube ε D G :=
  exists_isDrawnInCube D

/-- A closed graph away from a cube of space is drawn in it by the empty expression. -/
theorem isDrawnInSpaceCube_centre (X : C) :
    IsDrawnInSpaceCube centreCube
      (fun _ : Fin 2 => RibbonDiagramB.id FreeMonoidalCategory.unit)
      (fun _ => Diagram.roundAnnulus X true) :=
  isDrawnInCube_centre X

/-- Closed graphs that differ outside a cube of space are not drawn in it. -/
theorem not_isDrawnInSpaceCube_centre :
    ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (X : C),
      ¬ IsDrawnInSpaceCube centreCube
        (fun _ : Fin 2 => RibbonDiagramB.id FreeMonoidalCategory.unit)
        ![Diagram.roundAnnulus X true, emptyGraph C] :=
  fun {_} _ _ _ X => not_isDrawnInCube_centre X

/-- The cube of closed graphs lies in space, and a subfamily of the graphs is drawn in it by the
corresponding expressions. -/
theorem isDrawnInSpaceCube_comp {n m : ℕ} {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    {A B : FreeMonoidalCategory (C × Bool)} {D : Fin n → RibbonDiagramB C A B}
    {G : Fin n → Diagram (∅ : Boundary C) ∅} (h : IsDrawnInSpaceCube ε D G) (f : Fin m → Fin n) :
    (InjOn ε (Icc 0 1) ∧ ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, (ε x).1 ∈ openSquare) ∧
      IsDrawnInSpaceCube ε (D ∘ f) (G ∘ f) :=
  ⟨cube_mem_of_isDrawnInCube h,
    h.1, fun i => h.2.1 (f i), fun i j => h.2.2 (f i) (f j)⟩

/-- Closed graphs drawn in a cube by expressions with a vanishing combination of evaluations make
a relation of the skein category of the open square. -/
theorem isCubeRelation_of_isDrawnInSpaceCube [BraidedCategory C] [Preadditive C] {k : Type w}
    [CommRing k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) {n : ℕ} (a : Fin n → k) {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    {A B : FreeMonoidalCategory (C × Bool)} {D : Fin n → RibbonDiagramB C A B}
    {G : Fin n → Diagram (∅ : Boundary C) ∅} (h : IsDrawnInSpaceCube ε D G)
    (hsum : ∑ i, a i • RibbonDiagramB.eval θ (D i) = 0) :
    SurfaceDiagram.IsCubeRelation k θ a fun i => (G i).toSurface :=
  (isCubeRelation_iff hθ a _).2 ⟨ε, A, B, D, h, hsum⟩

/-- Without a link a diagram depicts the graphs isotopic to its drawing. -/
theorem depicts_zero_iff :
    ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
      (E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
      (D : Diagram (∅ : Boundary C) ∅) (κ : Fin 0 → Fin D.graph.ribbons)
      (G : Diagram (∅ : Boundary C) ∅) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 0)
      (c : Fin 0 → C), Depicts E D κ G L c ↔ D.figure = E.figure ∧ IsIsotopic G D := by
  intro C _ _ _ E D κ G L c
  constructor
  · rintro ⟨hE, -, -, Λ, m, hΛ, h⟩
    refine ⟨hE, (Diagram.isDeformableTo_of_figure_eq
      ((isWithLoops_zero_iff G Λ L c m).1 hΛ).symm).trans ?_⟩
    have key : ∀ P Q : Σ Λ : Diagram (∅ : Boundary C) ∅, Fin 0 → Fin Λ.graph.ribbons,
        Relation.EqvGen IsMarkedStep P Q → P.1.IsDeformableTo Q.1 := by
      intro P Q h
      induction h with
      | rel P Q h => exact .rel _ _ (h.imp And.left And.left)
      | refl P => exact .refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact key _ _ h
  · rintro ⟨hE, h⟩
    refine ⟨hE, fun i => i.elim0, fun i => i.elim0, G, fun i => i.elim0,
      (isWithLoops_zero_iff G G L c _).2 rfl, ?_⟩
    have key : ∀ G D : Diagram (∅ : Boundary C) ∅, G.IsDeformableTo D →
        ∀ (m : Fin 0 → Fin G.graph.ribbons) (κ : Fin 0 → Fin D.graph.ribbons),
          Relation.EqvGen IsMarkedStep (⟨G, m⟩ : Σ Λ : Diagram (∅ : Boundary C) ∅,
            Fin 0 → Fin Λ.graph.ribbons) ⟨D, κ⟩ := by
      intro G D h
      induction h with
      | rel G D h =>
        exact fun m κ => .rel _ _ (h.imp (fun e => ⟨e, fun i => i.elim0⟩)
          fun e => ⟨e, fun i => i.elim0⟩)
      | refl G =>
        exact fun m κ => by rw [show m = κ from funext fun i => i.elim0]; exact .refl _
      | symm _ _ _ ih => exact fun m κ => .symm _ _ (ih κ m)
      | trans _ _ _ _ _ ih ih' =>
        exact fun m κ => .trans _ _ _ (ih m fun i => i.elim0) (ih' _ κ)
    exact key G D h _ κ

/-- The marked components of a diagram have the colours of the loops. -/
theorem colour_eq_of_depicts {n : ℕ}
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {D : Diagram (∅ : Boundary C) ∅} {κ : Fin n → Fin D.graph.ribbons}
    {G : Diagram (∅ : Boundary C) ∅} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    {c : Fin n → C} (h : Depicts E D κ G L c) (i : Fin n) :
    D.colouring.ribbon (κ i) = c i := by
  obtain ⟨-, -, -, Λ, m, hΛ, hm⟩ := h
  suffices key : ∀ P Q : Σ Λ : Diagram (∅ : Boundary C) ∅, Fin n → Fin Λ.graph.ribbons,
      Relation.EqvGen IsMarkedStep P Q →
        Q.1.colouring.ribbon (Q.2 i) = P.1.colouring.ribbon (P.2 i) from
    (key _ _ hm).trans (hΛ.2.1 i).2.2.1
  intro P Q h
  induction h with
  | rel P Q h =>
    rcases h with ⟨hf, hs⟩ | ⟨hd, hn⟩
    · have hz : (P.1.strand (P.2 i) 0,
          ((1 : ℝ) * outward (P.1.graph.dir (P.2 i))) • deriv (P.1.strand (P.2 i)) 0,
          (1 : ℝ) • P.1.framing (P.2 i) 0 + (0 : ℝ) • deriv (P.1.strand (P.2 i)) 0,
          P.1.colouring.ribbon (P.2 i)) ∈ Q.1.figure.1 :=
        hf ▸ ⟨P.2 i, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩
      obtain ⟨r, s, hs', a, -, b, -, e, heq⟩ := hz
      simp only [Prod.mk.injEq] at heq
      have hcol : Q.1.colouring.ribbon r = P.1.colouring.ribbon (P.2 i) := heq.2.2.2.symm
      have he : Q.1.strand r s = P.1.strand (P.2 i) 0 := heq.1.symm
      obtain ⟨s₁, hs₁, he₁⟩ : P.1.strand (P.2 i) 0 ∈ Q.1.strand (Q.2 i) '' Icc 0 1 :=
        (hs i) ▸ mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)
      rw [← (Q.1.strand_injective _ _ _ _ hs' hs₁ (he.trans he₁.symm)).1]
      exact hcol
    · obtain ⟨γ, ν, κ', -, -, -, -, h0, h1⟩ := hd
      let p : (Σ Γ : RibbonGraphB, Γ.Colouring C × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
          (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)) → Prop :=
        fun x => ∀ ρ : Fin x.1.ribbons, (ρ : ℕ) = P.2 i → x.2.1.ribbon ρ = P.1.colouring.ribbon (P.2 i)
      have hp : p P.1.data := fun ρ hρ => congrArg _ (Fin.ext hρ)
      rw [h0] at hp
      have hq : p Q.1.data := by
        rw [h1]
        exact hp
      exact hq (Q.2 i) (hn i).symm
  | refl P => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

/-- Beside an upper circle of another colour, the marked component is the circle of the link. -/
theorem colour_eq_of_depicts_pair :
    ∀ (E : RibbonDiagramB (DiscreteGroupCat (Multiplicative (ZMod 2))) FreeMonoidalCategory.unit
        FreeMonoidalCategory.unit)
      (D : Diagram (∅ : Boundary (DiscreteGroupCat (Multiplicative (ZMod 2)))) ∅)
      (κ : Fin 1 → Fin D.graph.ribbons),
      Depicts E D κ (Diagram.ofLoops isLoopSystem_upper fun _ => ⟨Multiplicative.ofAdd 0⟩)
          cubeCircle (fun _ => ⟨Multiplicative.ofAdd 1⟩) →
        D.colouring.ribbon (κ 0) = ⟨Multiplicative.ofAdd 1⟩ :=
  fun _ _ _ h => colour_eq_of_depicts h 0

/-- The round circle beside the empty graph is depicted by a diagram with one marked
component, whatever its colour. -/
theorem exists_depicts_cubeCircle (X : C) :
    ∃ (E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
      (D : Diagram (∅ : Boundary C) ∅) (κ : Fin 1 → Fin D.graph.ribbons),
      Depicts E D κ (emptyGraph C) cubeCircle (fun _ => X) := by
  obtain ⟨E, D, hD, hdef'⟩ := Diagram.exists_isDeformableTo_drawn
    (X := FreeMonoidalCategory.unit) (Y := FreeMonoidalCategory.unit) (Diagram.roundAnnulus X true)
  have hdef := hdef'.symm
  have key : ∀ G D : Diagram (∅ : Boundary C) ∅, G.IsDeformableTo D →
      ∀ (m : Fin 1 → Fin G.graph.ribbons) (κ : Fin 1 → Fin D.graph.ribbons),
        (∀ ρ, G.colouring.ribbon ρ = X ↔ ρ = m 0) → (∀ ρ, D.colouring.ribbon ρ = X ↔ ρ = κ 0) →
        HasMarks G (fun _ : Fin 1 => X) →
        Relation.EqvGen IsMarkedStep (⟨G, m⟩ : Σ Λ : Diagram (∅ : Boundary C) ∅,
          Fin 1 → Fin Λ.graph.ribbons) ⟨D, κ⟩ := by
    intro G D h
    induction h with
    | rel G D h =>
      intro m κ hm hκ hG
      refine .rel _ _ ?_
      rcases h with h | h
      · refine .inl ⟨h, fun i => ?_⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨s, hs, rfl⟩
          obtain ⟨r, t, ht, hc, he⟩ := exists_strand_eq_of_figure_eq h (m 0) hs
          rw [(hm _).2 rfl] at hc
          obtain rfl := (hκ r).1 hc
          exact ⟨t, ht, he⟩
        · rintro _ ⟨s, hs, rfl⟩
          obtain ⟨r, t, ht, hc, he⟩ := exists_strand_eq_of_figure_eq h.symm (κ 0) hs
          rw [(hκ _).2 rfl] at hc
          obtain rfl := (hm r).1 hc
          exact ⟨t, ht, he⟩
      · refine .inr ⟨h, fun i => ?_⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain ⟨γ, ν, p, -, -, -, -, h0, h1⟩ := h
        let P : (Σ Γ : RibbonGraphB, Γ.Colouring C ×
            (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
            (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)) → Prop :=
          fun x => ∀ ρ, x.2.1.ribbon ρ = X → (ρ : ℕ) = m 0
        have hp : P G.data := fun ρ hρ => congrArg Fin.val ((hm ρ).1 hρ)
        rw [h0] at hp
        have hq : P D.data := by
          rw [h1]
          exact hp
        exact (hq (κ 0) ((hκ _).2 rfl)).symm
    | refl G =>
      intro m κ hm hκ _
      rw [show m = κ from funext fun i => by
        rw [Subsingleton.elim i 0]; exact (hκ _).1 ((hm _).2 rfl)]
      exact .refl _
    | symm G D h ih =>
      exact fun m κ hm hκ hD =>
        .symm _ _ (ih κ m hκ hm ((hasMarks_iff_of_isDeformableTo h).2 hD))
    | trans G K D h h' ih ih' =>
      intro m κ hm hκ hG
      have hK := (hasMarks_iff_of_isDeformableTo h).1 hG
      obtain ⟨ρ, -, hρ⟩ := hK 0
      exact .trans _ _ _ (ih m (fun _ => ρ) hm hρ hG) (ih' (fun _ => ρ) κ hρ hκ hK)
  have hround : HasMarks (Diagram.roundAnnulus X true) (fun _ : Fin 1 => X) :=
    fun _ => ⟨(0 : Fin 1), rfl, fun ρ => ⟨fun _ => Subsingleton.elim (α := Fin 1) ρ 0,
      fun _ => rfl⟩⟩
  have hmarks := (hasMarks_iff_of_isDeformableTo hdef.symm).1 hround
  obtain ⟨ρ, hρ, hρc⟩ := hmarks 0
  refine ⟨E, D, fun _ => ρ, hD, fun i j _ => Subsingleton.elim i j, fun _ => hρ,
    Diagram.roundAnnulus X true, fun _ => (0 : Fin 1), ?_,
    key _ _ hdef.symm _ _ (fun r => ?_) hρc hround⟩
  · exact isWithLoops_roundAnnulus X
  · exact ⟨fun _ => Subsingleton.elim (α := Fin 1) r 0, fun _ => rfl⟩

end Export.SpaceGraphTest

end
