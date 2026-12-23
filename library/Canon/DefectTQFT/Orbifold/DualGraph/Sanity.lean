import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.DefectTQFT.Orbifold.SpecialDatum.Sanity
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.DefectTQFT.Orbifold.SphereTriangulation
import Canon.Lemmas.FurtherTheory.DualBall.Triangulation
import Canon.Lemmas.FurtherTheory.DualSphere.Coordinates
import Canon.Lemmas.FurtherTheory.VertexWeights
import Canon.Lemmas.FurtherNotions.DualGraph.Duality
import Canon.Lemmas.FurtherNotions.DualGraph.DualSurface
import Canon.Lemmas.FurtherNotions.DualGraph.TwistedRibbon
import Canon.Lemmas.TensorCat.PointedTwoPow

/-!
# Tests for the dual ribbon graph of a triangulation

The dual surface has one mark at the barycentre of each triangle; that of the boundary of a
tetrahedron is computed.  A dual graph has one ribbon for every triangle and two ribbons on each
base of each coupon; for the 3-sphere, the boundary of the 4-simplex, one is drawn, for every datum.
With a full twist in a ribbon a graph need not stay dual.  The surface weights in the colour of a
coupon may act on any of its lines; for the datum on a line the colours are numbers, computed on the
3-sphere and on the closed ball, where a surface that ends on the boundary carries its weight once.
-/

noncomputable section

namespace DefectTQFT.DualGraphSanity

open scoped Manifold
open BordismB CategoryTheory MonoidalCategory MonObj RibbonGraphB Set TensorCat TensorCat.Pointed
open FurtherNotions.DualGraph

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ) {S S' : ExtendedSurface} {τ : OrderedTriangulation S.surface}
  {τ' : OrderedTriangulation S'.surface}

/-- The marks of the dual surface are as many as the triangles. -/
theorem ncard_marks_dualSurface :
    (D.dualSurface S τ).marks.ncard = Fintype.card (τ.toTriangulation.Simplex 2) := by
  have hi : Function.Injective (D.dualMark τ) := fun s s' h =>
    triangleLine_zero_injective (congrArg DGGPR.MarkedPoint.pt h)
  exact (Set.ncard_range_of_injective hi).trans Nat.card_eq_fintype_card

/-- Every mark of the dual surface has the colour `T` and sits at the barycentre of a triangle,
positive exactly when that triangle is negative. -/
theorem isBarycentre_of_mem_dualSurface (p : DGGPR.MarkedPoint C S.surface)
    (hp : p ∈ (D.dualSurface S τ).marks) :
    p.colour = D.T ∧ ∃ s : τ.toTriangulation.Simplex 2,
      τ.toTriangulation.IsBarycentre s.1 p.pt ∧ (p.positive = true ↔ τ.sign s = -1) := by
  obtain ⟨s, rfl⟩ := hp
  exact ⟨rfl, s, isBarycentre_dualMark D s, decide_eq_true_iff⟩

/-- **The marks are the points of the decorated dual.**  The dual stratification of the surface,
decorated by any orbifold datum, has the points `v` of index one; each of them carries one mark
of the dual surface, at its barycentre and with the opposite sign. -/
theorem existsUnique_mark_of_point {B : DefectData.{u} (2 + 1)} (A : OrbifoldLabels B) (v : ℕ)
    (hv : ∃ x, (A.dualObjectComplex τ).label {v} = some ⟨1, x⟩) :
    ∃! p, p ∈ (D.dualSurface S τ).marks ∧
      τ.toTriangulation.IsBarycentre (vertexSetOf _ v) p.pt ∧
      (p.positive = true ↔ (A.dualObjectComplex τ).orient {v} = -1) := by
  obtain ⟨s, rfl⟩ := (exists_label_iff τ A v).1 hv
  rw [vertexSetOf_barycentreNumber, orient_point]
  refine ⟨D.dualMark τ s, ⟨⟨s, rfl⟩, isBarycentre_dualMark D s, decide_eq_true_iff⟩, ?_⟩
  rintro _ ⟨⟨r, rfl⟩, hr, -⟩
  exact congrArg _ (Subtype.ext ((isBarycentre_dualMark_iff D r).1 hr))

/-- **Every line of the dual runs between two marks**, so the empty set is a 0-skeleton of it: an
edge lies in exactly two triangles. -/
theorem ncard_marks_around_edge (e : τ.toTriangulation.Simplex 1) :
    {p ∈ (D.dualSurface S τ).marks | ∃ s : τ.toTriangulation.Simplex 2, e.1 ⊆ s.1 ∧
      τ.toTriangulation.IsBarycentre s.1 p.pt}.ncard = 2 := by
  have hi : Function.Injective (D.dualMark τ) := fun s s' h =>
    triangleLine_zero_injective (congrArg DGGPR.MarkedPoint.pt h)
  refine (congrArg Set.ncard (Set.ext fun p => ⟨?_, ?_⟩)).trans
    ((Set.ncard_image_of_injective {s : τ.toTriangulation.Simplex 2 | e.1 ⊆ s.1} hi).trans
      (natCard_triangles τ e))
  · rintro ⟨⟨r, rfl⟩, s, hs, h⟩
    exact ⟨r, hs.trans ((isBarycentre_dualMark_iff D r).1 h).ge, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, rfl⟩, r, hr, isBarycentre_dualMark D r⟩

/-- **As many marks are positive as negative**: the two triangles at an edge order it in opposite
ways. -/
theorem ncard_positive_marks : {p ∈ (D.dualSurface S τ).marks | p.positive = true}.ncard =
    {p ∈ (D.dualSurface S τ).marks | p.positive = false}.ncard := by
  classical
  have hi : Function.Injective (D.dualMark τ) := fun s s' h =>
    triangleLine_zero_injective (congrArg DGGPR.MarkedPoint.pt h)
  have hc (b : Bool) : {p ∈ (D.dualSurface S τ).marks | p.positive = b}.ncard =
      (Finset.univ.filter fun s => decide (τ.sign s = -1) = b).card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hi]
    congr 1
    ext p
    constructor
    · rintro ⟨⟨s, rfl⟩, hs⟩
      exact ⟨s, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩), rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, rfl⟩, (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2⟩
  have h0 : ∑ s, ((if decide (τ.sign s = -1) = false then 1 else 0 : ℤ) -
      if decide (τ.sign s = -1) = true then 1 else 0) = 0 :=
    (Finset.sum_congr rfl fun s _ => by
      rcases Int.units_eq_one_or (τ.sign s) with h | h <;> simp [h]).trans (sum_sign_triangles τ)
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, sub_eq_zero] at h0
  rw [hc, hc]
  exact (Nat.cast_injective h0).symm

/-- The line through the barycentre of a triangle `a < b < c` that frames its mark runs towards
`c` and away from `a`, as on the faces of the tetrahedral sphere. -/
theorem coordinates_triangleLine_sphere (s : SphereModel.surface.toTriangulation.Simplex 2) {u : ℝ}
    (hu : u ∈ Icc (-1 / 3 : ℝ) (1 / 3)) :
    coordinates SphereModel.surface.toTriangulation (triangleLine s u) (s.vertex 2) = 1 / 3 + u ∧
      coordinates SphereModel.surface.toTriangulation (triangleLine s u) (s.vertex 0) =
        1 / 3 - u := by
  have hcl : max (-1 / 3 : ℝ) (min (1 / 3) u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
  simp only [coordinates, triangleLine, TriangulationB.Simplex.toSingular, ContinuousMap.coe_mk,
    Homeomorph.symm_apply_apply, map_vertex_apply, hcl]
  simp

/-- The surface and the Lagrangian subspace are kept. -/
theorem toExtendedSurface_dualSurface : (D.dualSurface S τ).toExtendedSurface = S := rfl

/-- The dual surface of the empty surface is the empty decorated surface. -/
theorem dualSurface_empty (τ : OrderedTriangulation ExtendedSurface.empty.surface) :
    (D.dualSurface ExtendedSurface.empty τ) = DGGPR.DecoratedSurface.empty := by
  have h : (D.dualSurface ExtendedSurface.empty τ).marks = ∅ :=
    Set.eq_empty_of_forall_notMem fun p _ =>
      isEmptyElim (α := ExtendedSurface.empty.surface.carrier) p.pt
  simp only [SpecialOrbifoldDatum.dualSurface, DGGPR.DecoratedSurface.empty] at h ⊢
  congr

variable {W : BordismB S.surface S'.surface} {t : BordismTriangulation W τ τ'}
  {G : DGGPR.CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}

/-- A dual graph has one ribbon for each triangle. -/
theorem ribbons_eq_card (h : D.IsDualGraph t G) :
    G.diagram.graph.ribbons = Fintype.card (t.toTriangulation.Simplex 2) := by
  obtain ⟨r, -⟩ := h
  simpa using Fintype.card_congr r

/-- A dual graph has one coupon for each tetrahedron. -/
theorem coupons_eq_card (h : D.IsDualGraph t G) :
    G.diagram.graph.coupons = Fintype.card (t.toTriangulation.Simplex 3) := by
  obtain ⟨-, c, -⟩ := h
  simpa using Fintype.card_congr c

/-- Each coupon of a dual graph takes two lines in and gives two out. -/
theorem length_legs (h : D.IsDualGraph t G) (c : Fin G.diagram.graph.coupons) (top : Bool) :
    (G.diagram.graph.legs c top).length = 2 := by
  obtain ⟨r, e, o, -, -, -, hl, -⟩ := h
  have := congrArg List.length (hl c top).1
  simp only [List.length_map] at this
  rw [this, SpecialOrbifoldDatum.legFaces]
  split_ifs <;> rfl

/-- With a tetrahedron a dual graph is not empty, so it is embedded in the bordism. -/
theorem nonempty_nhd (h : D.IsDualGraph t G) (s : t.toTriangulation.Simplex 3) :
    G.nhd.Nonempty := by
  obtain ⟨-, e, -⟩ := h
  have hq : (0 : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  exact ⟨_, G.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨e.symm s, mem_image_of_mem _ hq⟩),
    G.diagram.plaque_mem_openCube _ _ hq⟩⟩

/-- **Inside every tetrahedron there is a coupon** of a dual graph, on none of its faces. -/
theorem exists_coupon_inside (h : D.IsDualGraph t G) (hn : G.nhd.Nonempty)
    (s : t.toTriangulation.Simplex 3) : ∃ c, ∀ q ∈ unitSquare,
      G.chart hn (G.diagram.plaque c q) ∈ t.toTriangulation.simplex s.1 ∧
        ∀ F : t.toTriangulation.Simplex 2,
          G.chart hn (G.diagram.plaque c q) ∉ t.toTriangulation.simplex F.1 := by
  obtain ⟨-, e, -, hc, -⟩ := exists_dual h hn
  exact ⟨e.symm s, by simpa using hc (e.symm s)⟩

/-- **Through every triangle there is a ribbon** of a dual graph: it meets no other triangle, and it
meets this one if it runs from a coupon to a coupon. -/
theorem exists_ribbon_through (h : D.IsDualGraph t G) (hn : G.nhd.Nonempty)
    (F : t.toTriangulation.Simplex 2) :
    let T := t.toTriangulation
    let P := G.diagram
    ∃ r, (∀ u ∈ Icc (0 : ℝ) 1, P.strand r u ∈ openCube → ∀ F' : T.Simplex 2,
        G.chart hn (P.strand r u) ∈ T.simplex F'.1 → F' = F) ∧
      ((∀ e, ∃ c top, (r, e) ∈ P.graph.legs c top) → ∃ u ∈ Icc (0 : ℝ) 1,
        G.chart hn (P.strand r u) ∈ T.simplex F.1) := by
  obtain ⟨e, -, -, -, hr, hm⟩ := exists_dual h hn
  refine ⟨e.symm F, by simpa using hr (e.symm F), fun hl => ?_⟩
  obtain ⟨c, top, hb⟩ := hl false
  obtain ⟨c', top', hb'⟩ := hl true
  simpa using hm _ _ _ _ _ hb hb'

/-- In a positive tetrahedron `0123` the lines `013` and `123` enter and `023`, `012` leave; in a
negative one they change places. -/
theorem legFaces_values :
    SpecialOrbifoldDatum.legFaces 1 false = [2, 0] ∧ SpecialOrbifoldDatum.legFaces 1 true = [1, 3] ∧
      SpecialOrbifoldDatum.legFaces (-1) false = [1, 3] ∧
      SpecialOrbifoldDatum.legFaces (-1) true = [2, 0] := by
  simp [SpecialOrbifoldDatum.legFaces]

/-- Without vertices the weights of the volumes multiply to `1`. -/
theorem volumeFactor_of_isEmpty (h : t.toTriangulation.numVertices = 0) :
    D.volumeFactor t = 1 := by
  have : IsEmpty (Fin t.toTriangulation.numVertices) := h ▸ Fin.isEmpty'
  simp [SpecialOrbifoldDatum.volumeFactor]

/-- A vertex of the incoming end carries `φ` once, so when all vertices are there the factor is
`φ` to the number of vertices. -/
theorem volumeFactor_of_forall_incoming (h : Function.Surjective t.inVertex) :
    D.volumeFactor t = (D.phi : k) ^ t.toTriangulation.numVertices := by
  classical
  have e : ∀ v, SpecialOrbifoldDatum.dualWeight t {v} = 1 := fun v => by
    obtain ⟨a, rfl⟩ := h v
    exact if_pos (Or.inl ⟨{a}, τ.toTriangulation.singleton_mem a, Finset.image_singleton _ _⟩)
  simp [SpecialOrbifoldDatum.volumeFactor, e]

/-- With disjoint ends the factor is `φ` to twice the inner vertices plus the vertices of the two
ends: `φ ^ (2 n + b)` for `n` vertices inside and `b` on the boundary. -/
theorem volumeFactor_eq {X Y : ClosedOrientedManifold 2} {W : BordismB X Y}
    {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')
    (hne : ∀ a b, t.inVertex a ≠ t.outVertex b) :
    ∃ n, t.toTriangulation.numVertices =
        n + (τ.toTriangulation.numVertices + τ'.toTriangulation.numVertices) ∧
      D.volumeFactor t =
        (D.phi : k) ^
          (2 * n + (τ.toTriangulation.numVertices + τ'.toTriangulation.numVertices)) := by
  classical
  let B := Finset.univ.image t.inVertex ∪ Finset.univ.image t.outVertex
  have hd : Disjoint (Finset.univ.image t.inVertex) (Finset.univ.image t.outVertex) := by
    refine Finset.disjoint_left.2 fun v ha hb => ?_
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hb
    exact hne a b hb.symm
  have hB : B.card = τ.toTriangulation.numVertices + τ'.toTriangulation.numVertices := by
    rw [Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ t.strictMono_inVertex.injective,
      Finset.card_image_of_injective _ t.strictMono_outVertex.injective]
    simp
  have hw : ∀ v, SpecialOrbifoldDatum.dualWeight t {v} = if v ∈ B then 1 else 2 := by
    intro v
    refine if_congr ⟨?_, fun hv => ?_⟩ rfl rfl
    · rintro (⟨s, -, hs⟩ | ⟨s, -, hs⟩) <;>
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hs ▸ Finset.mem_singleton_self v)
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
    · rcases Finset.mem_union.1 hv with hv | hv <;> obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
      · exact Or.inl ⟨{a}, τ.toTriangulation.singleton_mem a, Finset.image_singleton _ _⟩
      · exact Or.inr ⟨{a}, τ'.toTriangulation.singleton_mem a, Finset.image_singleton _ _⟩
  have hle : B.card ≤ t.toTriangulation.numVertices := by simpa using Finset.card_le_univ B
  refine ⟨t.toTriangulation.numVertices - B.card, by rw [← hB]; omega, ?_⟩
  have hsum : ∑ v, SpecialOrbifoldDatum.dualWeight t {v} =
      2 * (t.toTriangulation.numVertices - B.card) + B.card := by
    simp only [hw]
    rw [Finset.sum_ite, Finset.filter_univ_mem, Finset.filter_not, Finset.sum_const,
      Finset.sum_const, Finset.filter_univ_mem, Finset.card_univ_sdiff, Fintype.card_fin]
    simp; omega
  show ((D.phi ^ _ : kˣ) : k) = _
  rw [hsum, hB]
  simp

/-- In a bordism without points the graph without ribbons is dual to the triangulation. -/
theorem isDualGraph_of_isEmpty (hW : IsEmpty W.carrier)
    (hS : (D.dualSurface S τ).marks = ∅) (hS' : (D.dualSurface S' τ').marks = ∅) :
    D.IsDualGraph t (DGGPR.CobordismGraph.withoutRibbons hS hS' W) := by
  have he : ∀ d, IsEmpty (t.toTriangulation.Simplex d) := fun d => ⟨fun s =>
    hW.false (s.toSingular ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩)⟩
  have := he 1
  have := he 2
  have := he 3
  have : IsEmpty (Fin (DGGPR.CobordismGraph.withoutRibbons hS hS' W).diagram.graph.ribbons) :=
    ⟨fun x => x.elim0⟩
  have : IsEmpty (Fin (DGGPR.CobordismGraph.withoutRibbons hS hS' W).diagram.graph.coupons) :=
    ⟨fun x => x.elim0⟩
  exact ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, fun e => isEmptyElim e,
    fun e => isEmptyElim e, fun x => isEmptyElim x, fun x => isEmptyElim x,
    fun x => isEmptyElim x, fun h => absurd h Set.not_nonempty_empty,
    fun h => absurd h Set.not_nonempty_empty, fun h => absurd h Set.not_nonempty_empty⟩

/-- With a tetrahedron the graph without ribbons is not dual to the triangulation. -/
theorem not_isDualGraph_withoutRibbons (s : t.toTriangulation.Simplex 3)
    (hS : (D.dualSurface S τ).marks = ∅) (hS' : (D.dualSurface S' τ').marks = ∅) :
    ¬ D.IsDualGraph t (DGGPR.CobordismGraph.withoutRibbons hS hS' W) := fun h => by
  obtain ⟨-, e, -⟩ := h
  exact (e.symm s).elim0

/-- The flat coupon of width `1/10` through the centre. -/
def flatCoupon (ε : ℤˣ) (q : ℝ × ℝ) (j : Fin 4) : ℝ :=
  1 / 4 + (![-1, 1, 1, -1] j * (q.1 - 1 / 2) +
    ((ε : ℤ) : ℝ) * ![1, -1, 1, -1] j * (q.2 - 1 / 2)) / 20

/-- The flat coupon of width `1/10` through the centre lies across a tetrahedron of its sign. -/
theorem isAcrossTetrahedron_flatCoupon (ε : ℤˣ) :
    SpecialOrbifoldDatum.IsAcrossTetrahedron ε fun i q => flatCoupon ε q i := by
  unfold flatCoupon
  intro q hq
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ : (0 ≤ q.1 ∧ q.1 ≤ 1) ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := hq
  refine ⟨fun i => ?_, fun z hz => ?_⟩
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> simp <;> linarith
  · have hx : HasFDerivAt
      (fun q : ℝ × ℝ =>
        (1 / 4 + ((1) * (q.1 - 1 / 2) + ((ε : ℤ) : ℝ) * (-1) * (q.2 - 1 / 2)) / 20) +
          (1 / 4 + ((1) * (q.1 - 1 / 2) + ((ε : ℤ) : ℝ) * (1) * (q.2 - 1 / 2)) / 20))
        ((1 / 10 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
      refine HasFDerivAt.congr_of_eventuallyEq (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (p := q)).fun_const_smul (1 / 10 : ℝ)).const_add (9 / 20 : ℝ))
        (Filter.Eventually.of_forall fun a => ?_)
      simp; ring
    have hy : HasFDerivAt (fun q : ℝ × ℝ =>
      (1 / 4 + ((-1) * (q.1 - 1 / 2) + ((ε : ℤ) : ℝ) * (1) * (q.2 - 1 / 2)) / 20) +
          (1 / 4 + ((1) * (q.1 - 1 / 2) + ((ε : ℤ) : ℝ) * (1) * (q.2 - 1 / 2)) / 20))
        ((((ε : ℤ) : ℝ) / 10) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      refine HasFDerivAt.congr_of_eventuallyEq (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (p := q)).fun_const_smul (((ε : ℤ) : ℝ) / 10)).const_add
        (1 / 2 - ((ε : ℤ) : ℝ) / 20))
        (Filter.Eventually.of_forall fun a => ?_)
      simp; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hx.fderiv, hy.fderiv]
    have hpos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
      rcases eq_or_ne z.1 0 with h | h
      · have : z.2 ≠ 0 := fun h' => hz (Prod.ext h h')
        positivity
      · positivity
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> nlinarith

/-- The flat coupon of one sign does not lie across a tetrahedron of the other. -/
theorem not_isAcrossTetrahedron_flatCoupon_neg :
    ¬ SpecialOrbifoldDatum.IsAcrossTetrahedron (-1) fun i q =>
      1 / 4 + (![-1, 1, 1, -1] i * (q.1 - 1 / 2) +
        ![1, -1, 1, -1] i * (q.2 - 1 / 2)) / 20 := fun h => by
  have := (h (1 / 2, 1 / 2) ⟨by norm_num, by norm_num⟩).2 (0, 1) (by simp)
  have hy : HasFDerivAt
    (fun q : ℝ × ℝ => (1 / 4 + ((-1) * (q.1 - 1 / 2) + (1) * (q.2 - 1 / 2)) / 20) +
          (1 / 4 + ((1) * (q.1 - 1 / 2) + (1) * (q.2 - 1 / 2)) / 20))
      ((1 / 10 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1 / 2, 1 / 2) := by
    refine HasFDerivAt.congr_of_eventuallyEq (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (p := ((1 / 2 : ℝ), (1 / 2 : ℝ)))).fun_const_smul
      (1 / 10 : ℝ)).const_add (9 / 20 : ℝ))
      (Filter.Eventually.of_forall fun a => ?_)
    simp; ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
  rw [hy.fderiv] at this
  norm_num at this

/-- A flat coupon beyond the face opposite to the vertex `0` does not lie across the
tetrahedron. -/
theorem not_isAcrossTetrahedron_outside :
    ¬ SpecialOrbifoldDatum.IsAcrossTetrahedron 1 fun i q =>
      ![-1 / 4, 1 / 4, 1 / 4, 3 / 4] i + (![-1, 1, 1, -1] i * (q.1 - 1 / 2) +
        ![1, -1, 1, -1] i * (q.2 - 1 / 2)) / 20 := fun h => by
  have := (h (1 / 2, 1 / 2) ⟨by norm_num, by norm_num⟩).1 0
  norm_num at this

/-- A point of the line towards the face without the vertex `i` and the velocity of a straight
line through the coupon from below. -/
theorem isTowardsFace_straight (ε : ℤˣ) (i : Fin 4) :
    SpecialOrbifoldDatum.IsTowardsFace ε i (fun j => if j = i then 1 / 10 else 3 / 10)
      (((ε : ℤ) : ℝ) * (-1) ^ (i : ℕ) / 2) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;>
    norm_num [SpecialOrbifoldDatum.IsTowardsFace, Fin.rev, Fin.ext_iff]

/-- The centre is on no line towards a face. -/
theorem not_isTowardsFace_centre (ε : ℤˣ) (i : Fin 4) (v : ℝ) :
    ¬ SpecialOrbifoldDatum.IsTowardsFace ε i (fun _ => 1 / 4) v := fun h => by
  have := h.1
  norm_num at this

/-- A straight line upwards through a flat coupon, framed by the front, is framed by the sheets,
also where it touches the coupon; framed by the back it is not. -/
theorem isFramedBySheets_straight (ε : ℤˣ) (i : Fin 4) :
    SpecialOrbifoldDatum.IsFramedBySheets ε i True
        (-((ε : ℤ) : ℝ) / 2, ((ε : ℤ) : ℝ) / 2, -((ε : ℤ) : ℝ) / 2) (-1, 1, 1) ∧
      ¬ SpecialOrbifoldDatum.IsFramedBySheets ε i False
        (-((ε : ℤ) : ℝ) / 2, ((ε : ℤ) : ℝ) / 2, -((ε : ℤ) : ℝ) / 2) (1, -1, -1) := by
  have hr : ∀ i : Fin 4, ((i.insertNth (0 : ℝ) ![1, -2, 1] : Fin 4 → ℝ) 1,
      (i.insertNth (0 : ℝ) ![1, -2, 1] : Fin 4 → ℝ) 2,
      (i.insertNth (0 : ℝ) ![1, -2, 1] : Fin 4 → ℝ) 3) =
      (![(1, -2, 1), (0, -2, 1), (-2, 0, 1), (-2, 1, 0)] : Fin 4 → ℝ × ℝ × ℝ) i := by
    intro i
    fin_cases i <;> rfl
  simp only [SpecialOrbifoldDatum.IsFramedBySheets, hr]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> norm_num [det3]

/-- A straight line downwards through a flat coupon, framed by the back, is framed by the sheets,
but not where it touches the coupon: there the front has to be up. -/
theorem isFramedBySheets_downwards (ε : ℤˣ) (i : Fin 4) :
    SpecialOrbifoldDatum.IsFramedBySheets ε i False
        (((ε : ℤ) : ℝ) / 2, -((ε : ℤ) : ℝ) / 2, ((ε : ℤ) : ℝ) / 2) (1, -1, -1) ∧
      ¬ SpecialOrbifoldDatum.IsFramedBySheets ε i True
        (((ε : ℤ) : ℝ) / 2, -((ε : ℤ) : ℝ) / 2, ((ε : ℤ) : ℝ) / 2) (1, -1, -1) := by
  have hr : ∀ i : Fin 4, ((i.insertNth (0 : ℝ) ![1, -2, 1] : Fin 4 → ℝ) 1,
      (i.insertNth (0 : ℝ) ![1, -2, 1] : Fin 4 → ℝ) 2,
      (i.insertNth (0 : ℝ) ![1, -2, 1] : Fin 4 → ℝ) 3) =
      (![(1, -2, 1), (0, -2, 1), (-2, 0, 1), (-2, 1, 0)] : Fin 4 → ℝ × ℝ × ℝ) i := by
    intro i
    fin_cases i <;> rfl
  simp only [SpecialOrbifoldDatum.IsFramedBySheets, hr]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> norm_num [det3]

/-- Each of the two inequalities of the quarter of a face is needed. -/
theorem not_isTowardsFace_outside :
    ¬ SpecialOrbifoldDatum.IsTowardsFace 1 0 ![3 / 10, 3 / 10, 3 / 10, 1 / 10] 1 ∧
      ¬ SpecialOrbifoldDatum.IsTowardsFace 1 0 ![3 / 10, 3 / 10, 1 / 10, 3 / 10] 1 := by
  constructor <;> simp [SpecialOrbifoldDatum.IsTowardsFace, Fin.rev] <;> norm_num

/-- A line towards a face does not turn back: the coordinate at the face is strictly monotone along
it, so that a stretch of it inside a tetrahedron carries no knot. -/
theorem injOn_of_isTowardsFace {ε : ℤˣ} {i : Fin 4} {x : ℝ → Fin 4 → ℝ} {P : Set ℝ} {c a b : ℝ}
    (hP : Icc a b ⊆ P) (h : ∀ u ∈ Icc a b, SpecialOrbifoldDatum.IsTowardsFace ε i (x u)
      (c * derivWithin (fun u => x u i) P u)) : InjOn (fun u => x u i) (Icc a b) := by
  have hne : ∀ u ∈ Icc a b, derivWithin (fun u => x u i) P u ≠ 0 := fun u hu h0 => by
    have := (h u hu).2.2
    simp [h0] at this
  have hd : ∀ u ∈ Icc a b, HasDerivWithinAt (fun u => x u i)
      (derivWithin (fun u => x u i) P u) (Icc a b) u := fun u hu =>
    (differentiableWithinAt_of_derivWithin_ne_zero (hne u hu)).hasDerivWithinAt.mono hP
  have hmono : StrictMonoOn (fun u => (((ε : ℤ) : ℝ) * (-1) ^ (i : ℕ) * c) * x u i) (Icc a b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
      (fun u hu => ((hd u hu).continuousWithinAt.const_mul _))
      (fun u hu => ((hd u (interior_subset hu)).mono interior_subset).const_mul _) fun u hu => ?_
    have := (h u (interior_subset hu)).2.2
    linarith
  exact fun u hu v hv huv => hmono.injOn hu hv (congrArg (_ * ·) huv)

/-- The ribbons of a dual graph do not turn back: on a stretch inside a tetrahedron a ribbon never
has the same distance to the face that it goes to twice. -/
theorem exists_injOn_of_isDualGraph {t : BordismTriangulation W τ τ'}
    {G : DGGPR.CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
    (hG : D.IsDualGraph t G) :
    ∃ ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2,
      ∀ (h : G.nhd.Nonempty) (ρ) (s : t.toTriangulation.Simplex 3) (i : Fin 4),
        s.face i = ribbonAt ρ → ∀ a b : ℝ, (∀ u ∈ Icc a b, u ∈ Icc (0 : ℝ) 1 ∧
          G.diagram.strand ρ u ∈ openCube ∧
            G.chart h (G.diagram.strand ρ u) ∈ t.toTriangulation.simplex s.1) →
          InjOn (fun u => D.localCoord t G h s i (G.diagram.strand ρ u)) (Icc a b) := by
  obtain ⟨ribbonAt, _, _, -, -, -, -, -, -, hl⟩ := hG
  exact ⟨ribbonAt, fun h ρ s i hi a b hab => injOn_of_isTowardsFace
    (x := fun u j => D.localCoord t G h s j (G.diagram.strand ρ u)) hab
    fun u hu => (hl h ρ s i hi u (hab u hu)).1⟩

/-- All ribbons of all graphs dual to triangulations have one colour. -/
theorem ribbon_eq_of_isDualGraph {t t' : BordismTriangulation W τ τ'}
    {G G' : DGGPR.CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
    (hG : D.IsDualGraph t G) (hG' : D.IsDualGraph t' G') (ρ : Fin G.diagram.graph.ribbons)
    (ρ' : Fin G'.diagram.graph.ribbons) :
    G.diagram.colouring.ribbon ρ = G'.diagram.colouring.ribbon ρ' := by
  obtain ⟨_, _, _, -, h, -⟩ := hG
  obtain ⟨_, _, _, -, h', -⟩ := hG'
  rw [h, h']

/-- A ribbon of a dual graph does not pass in front of the coupon of a tetrahedron: when the coupon
runs through the centre, the ribbon avoids the point `(1/5, 1/5, 3/10, 3/10)` before it. -/
theorem exists_ne_of_isDualGraph {t : BordismTriangulation W τ τ'}
    {G : DGGPR.CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
    (hG : D.IsDualGraph t G) :
    ∃ (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
      (couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3),
      ∀ (h : G.nhd.Nonempty) (ρ) (c) (i : Fin 4), (couponAt c).face i = ribbonAt ρ →
        ∀ q ∈ unitSquare, (∀ j, D.localCoord t G h (couponAt c) j (G.diagram.plaque c q) = 1 / 4) →
          ∀ u ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ u ∈ openCube →
            G.chart h (G.diagram.strand ρ u) ∈ t.toTriangulation.simplex (couponAt c).1 →
            (fun j => D.localCoord t G h (couponAt c) j (G.diagram.strand ρ u)) ≠
              ![1 / 5, 1 / 5, 3 / 10, 3 / 10] := by
  obtain ⟨ribbonAt, couponAt, _, -, -, -, -, -, -, hl⟩ := hG
  refine ⟨ribbonAt, couponAt, fun h ρ c i hi q hq hm u hu ho hs hx => ?_⟩
  have key := (hl h ρ _ i hi u ⟨hu, ho, hs⟩).2.1 c rfl q hq
  have h0 : D.localCoord t G h (couponAt c) 0 (G.diagram.strand ρ u) = 1 / 5 := congrFun hx 0
  have h1 : D.localCoord t G h (couponAt c) 1 (G.diagram.strand ρ u) = 1 / 5 := congrFun hx 1
  have h2 : D.localCoord t G h (couponAt c) 2 (G.diagram.strand ρ u) = 3 / 10 := congrFun hx 2
  rw [key (by norm_num [h1, h2, hm]) (by norm_num [h0, h2, hm]), hm] at h0
  norm_num at h0

/-- The barycentre of a triangle may be on its line, a corner may not. -/
theorem isInStar_barycentre :
    SpecialOrbifoldDatum.IsInStar ({0, 1, 2} : Finset (Fin 4)) ![1 / 3, 1 / 3, 1 / 3, 0] ∧
      ¬ SpecialOrbifoldDatum.IsInStar ({0, 1, 2} : Finset (Fin 4)) ![1, 0, 0, 0] := by
  constructor
  · intro w hw
    fin_cases hw <;> simp
  · intro h
    have := h 1 (by simp)
    norm_num at this

/-- The point `(1/5, 1/5, 3/10, 3/10)` is straight in front of the centre, the point
`(1/5, 3/10, 3/10, 1/5)` is not. -/
theorem isBesideCoupon_values :
    ¬ SpecialOrbifoldDatum.IsBesideCoupon ![1 / 5, 1 / 5, 3 / 10, 3 / 10] (fun _ => 1 / 4) False ∧
      SpecialOrbifoldDatum.IsBesideCoupon ![1 / 5, 3 / 10, 3 / 10, 1 / 5]
        (fun _ => 1 / 4) False := by
  constructor
  · intro h
    exact h (by simp; norm_num) (by simp; norm_num)
  · intro h _
    simp at h
    norm_num at h

section Straight

/-- The straight line from the `k`-th leg on a base of the flat coupon to the barycentre of the
face without the vertex `i`. -/
def straightLeg (ε : ℤˣ) (top : Bool) (k : Fin 2) (i : Fin 4) (s : ℝ) (j : Fin 4) : ℝ :=
  (1 - s) * flatCoupon ε (![1 / 4, 3 / 4] k, if top then 1 else 0) j +
    s * if j = i then 0 else 1 / 3

variable (ε : ℤˣ) (top : Bool) (k : Fin 2) {i : Fin 4}
  (hi : (SpecialOrbifoldDatum.legFaces ε top)[(k : ℕ)]? = some i) {s : ℝ}

/-- Before its end a straight leg is inside the tetrahedron. -/
theorem isInStar_straightLeg (h : s ∈ Ico (0 : ℝ) 1) :
    SpecialOrbifoldDatum.IsInStar Finset.univ (straightLeg ε top k i s) := by
  intro w _
  refine add_pos_of_pos_of_nonneg (mul_pos (by linarith [h.2]) ?_)
    (mul_nonneg h.1 (by split_ifs <;> norm_num))
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases top with _ | _ <;> fin_cases k <;>
    fin_cases w <;> norm_num [flatCoupon]

include hi in
/-- A straight leg goes towards the face that the datum prescribes for it. -/
theorem isTowardsFace_straightLeg (h : s ∈ Ico (0 : ℝ) 1) :
    SpecialOrbifoldDatum.IsTowardsFace ε i (straightLeg ε top k i s)
      ((if top then 1 else -1) * ((0 : ℝ) - straightLeg ε top k i 0 i)) := by
  obtain ⟨h0, h1⟩ := h
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases top with _ | _ <;> fin_cases k <;>
    simp [SpecialOrbifoldDatum.legFaces] at hi <;> subst hi <;>
    simp (decide := true) only [SpecialOrbifoldDatum.IsTowardsFace, straightLeg, flatCoupon,
      show (0 : Fin 4).rev = 3 from rfl, show (1 : Fin 4).rev = 2 from rfl,
      show (2 : Fin 4).rev = 1 from rfl, show (3 : Fin 4).rev = 0 from rfl,
      show (0 : Fin 4) + 2 = 2 from rfl, show (1 : Fin 4) + 2 = 3 from rfl,
      show (2 : Fin 4) + 2 = 0 from rfl, show (3 : Fin 4) + 2 = 1 from rfl, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, if_true, if_false] <;>
    norm_num <;> (repeat' constructor) <;> linarith

include hi in
/-- A straight leg stands straight over the coupon only where it starts on it. -/
theorem isBesideCoupon_straightLeg (h : s ∈ Ico (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    SpecialOrbifoldDatum.IsBesideCoupon (straightLeg ε top k i s) (flatCoupon ε q)
      (straightLeg ε top k i s = flatCoupon ε q) := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ : (0 ≤ q.1 ∧ q.1 ≤ 1) ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := hq
  intro e1 e2
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases top with _ | _ <;> fin_cases k <;>
    simp [SpecialOrbifoldDatum.legFaces] at hi <;> subst hi <;>
    simp (decide := true) only [straightLeg, flatCoupon, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, if_true, if_false] at e1 e2 ⊢ <;>
    norm_num at e1 e2 ⊢ <;>
    (obtain rfl : s = 0 := by nlinarith) <;>
    funext j <;>
    (obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega) <;>
    simp (decide := true) only [straightLeg, flatCoupon, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, if_true, if_false] <;>
    norm_num <;> linarith

include hi in
/-- Running upwards, a straight leg framed by the front at its start and across its face at its
end is framed by the sheets. -/
theorem isFramedBySheets_straightLeg :
    let δ : Fin 4 → ℝ := fun j =>
      (if top then 1 else -1) * (straightLeg ε top k i 1 j - straightLeg ε top k i 0 j)
    let c : Fin 4 → ℝ := i.insertNth 0 ![-1, 0, 1]
    SpecialOrbifoldDatum.IsFramedBySheets ε i True (δ 1, δ 2, δ 3) (-1, 1, 1) ∧
      SpecialOrbifoldDatum.IsFramedBySheets ε i False (δ 1, δ 2, δ 3) (c 1, c 2, c 3) := by
  have hr : ∀ (i : Fin 4) (a b c : ℝ), ((i.insertNth (0 : ℝ) ![a, b, c] : Fin 4 → ℝ) 1,
      (i.insertNth (0 : ℝ) ![a, b, c] : Fin 4 → ℝ) 2,
      (i.insertNth (0 : ℝ) ![a, b, c] : Fin 4 → ℝ) 3) =
      (![(a, b, c), (0, b, c), (b, 0, c), (b, c, 0)] : Fin 4 → ℝ × ℝ × ℝ) i := by
    intro i _ _ _
    fin_cases i <;> rfl
  simp only [SpecialOrbifoldDatum.IsFramedBySheets, hr]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases top with _ | _ <;> fin_cases k <;>
    simp [SpecialOrbifoldDatum.legFaces] at hi <;> subst hi <;>
    simp (decide := true) only [det3, straightLeg, flatCoupon, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, if_true, if_false] <;>
    norm_num

end Straight

/-- Along linear coordinates the velocity is read off. -/
theorem coordVelocity_linear (p v : ℝ × ℝ × ℝ) :
    SpecialOrbifoldDatum.coordVelocity
      ![fun x => -x.1 - x.2.1 - x.2.2, fun x => x.1, fun x => x.2.1, fun x => x.2.2] p v = v := by
  have h1 : fderiv ℝ (fun x : ℝ × ℝ × ℝ => x.1) p = ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) :=
    fderiv_fst
  have h2 : fderiv ℝ (fun x : ℝ × ℝ × ℝ => x.2.1) p =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).fderiv
  have h3 : fderiv ℝ (fun x : ℝ × ℝ × ℝ => x.2.2) p =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).fderiv
  simp only [SpecialOrbifoldDatum.coordVelocity, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.cons_val_zero, h1, h2, h3]
  rfl

/-- The tetrahedra together carry the weight of every edge exactly once, whichever tetrahedron
around it owns it. -/
theorem sum_psiExponent (owner : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 3)
    (ho : ∀ e, e.1 ⊆ (owner e).1) :
    ∑ s : t.toTriangulation.Simplex 3,
      (SpecialOrbifoldDatum.psiExponent t owner s 0 1 (by decide) +
        SpecialOrbifoldDatum.psiExponent t owner s 0 2 (by decide) +
        SpecialOrbifoldDatum.psiExponent t owner s 0 3 (by decide) +
        SpecialOrbifoldDatum.psiExponent t owner s 1 2 (by decide) +
        SpecialOrbifoldDatum.psiExponent t owner s 1 3 (by decide) +
        SpecialOrbifoldDatum.psiExponent t owner s 2 3 (by decide)) =
      ∑ e : t.toTriangulation.Simplex 1, SpecialOrbifoldDatum.dualWeight t e.1 := by
  classical
  refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ owner
    (fun e => SpecialOrbifoldDatum.dualWeight t e.1))
  refine Finset.sum_congr rfl fun s _ => ?_
  let P := (Finset.univ : Finset {p : Fin 4 × Fin 4 // p.1 < p.2})
  trans ∑ p ∈ P, SpecialOrbifoldDatum.psiExponent t owner s p.1.1 p.1.2 p.2
  · have hP : P = {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
        ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by decide
    rw [hP]
    simp [Finset.sum_insert, add_assoc]
  simp only [SpecialOrbifoldDatum.psiExponent, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => s.edge p.1.1 p.1.2 p.2) (fun p hp => ?_) (fun p _ q _ h => ?_)
    (fun e he => ?_) fun _ _ => rfl
  · simpa [P] using hp
  · have h' : ({s.vertex p.1.1, s.vertex p.1.2} : Finset _) = {s.vertex q.1.1, s.vertex q.1.2} :=
      congrArg Subtype.val h
    have hp := s.vertex.strictMono p.2
    have hq := s.vertex.strictMono q.2
    have h1 : s.vertex p.1.1 = s.vertex q.1.1 ∧ s.vertex p.1.2 = s.vertex q.1.2 := by
      have a := h' ▸ (Finset.mem_insert_self (s.vertex p.1.1) {s.vertex p.1.2})
      have b : s.vertex p.1.2 ∈ ({s.vertex q.1.1, s.vertex q.1.2} : Finset _) := h' ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at a b
      rcases a with a | a <;> rcases b with b | b <;> omega
    exact Subtype.ext (Prod.ext (s.vertex.injective h1.1) (s.vertex.injective h1.2))
  · have hs : owner e = s := by simpa using he
    have hsub := hs ▸ ho e
    obtain ⟨a, b, hab, hab'⟩ := Finset.card_eq_two.1 e.2.2
    obtain ⟨i, hi⟩ : ∃ i, s.vertex i = a := by
      have : a ∈ s.1 := hsub (by rw [hab']; simp)
      simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using this
    obtain ⟨j, hj⟩ : ∃ j, s.vertex j = b := by
      have : b ∈ s.1 := hsub (by rw [hab']; simp)
      simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using this
    rcases lt_trichotomy i j with hij | hij | hij
    · have e' : s.edge i j hij = e := Subtype.ext (by
        show ({s.vertex i, s.vertex j} : Finset _) = e.1
        rw [hi, hj, hab'])
      exact ⟨⟨(i, j), hij⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [e', hs]⟩, e'⟩
    · exact absurd (hi.symm.trans (hij ▸ hj)) hab
    · have e' : s.edge j i hij = e := Subtype.ext (by
        show ({s.vertex j, s.vertex i} : Finset _) = e.1
        rw [hi, hj, hab', Finset.pair_comm])
      exact ⟨⟨(j, i), hij⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [e', hs]⟩, e'⟩

section Lines

open SpecialOrbifoldDatum FurtherTheory.Orbifold

/-- Powers of `ψ` compose. -/
theorem psiPow_comp (m n : ℕ) : D.psiPow m ≫ D.psiPow n = D.psiPow (m + n) := by
  rw [add_comm]
  exact (pow_add (End.of D.psi.hom) n m).symm

/-- The powers of `ψ` are maps of bimodules. -/
theorem isCentralEnd_psiPow (n : ℕ) : IsCentralEnd (D.psiPow n) := by
  induction n with
  | zero => exact isCentralEnd_id D
  | succ n ih =>
    rw [show D.psiPow (n + 1) = D.psi.hom ≫ D.psiPow n from pow_succ (End.of D.psi.hom) n]
    exact D.isCentralEnd_psi.comp ih

/-- The line to the face without the vertex `F` of a tetrahedron, with the power `n F i j` of `ψ` on
its sheet to the edge `ij`. -/
def lineWithPowers (n : Fin 4 → Fin 4 → Fin 4 → ℕ) (F : Fin 4) : D.T ⟶ D.T :=
  actLeftBy D.bimodule.actLeft (D.psiPow (n F (F.succAbove 0) (F.succAbove 2))) ≫
    actRightBy D.actFst (D.psiPow (n F (F.succAbove 0) (F.succAbove 1))) ≫
      actRightBy D.actSnd (D.psiPow (n F (F.succAbove 1) (F.succAbove 2)))

/-- The map `α` (`ε = 1`) or `ᾱ` (`ε = -1`) between the four lines with these powers. -/
def labelWithPowers (n : Fin 4 → Fin 4 → Fin 4 → ℕ) (ε : ℤˣ) : Arrow C :=
  if ε = 1 then Arrow.mk ((lineWithPowers D n 2 ⊗ₘ lineWithPowers D n 0) ≫ D.alpha ≫
    (lineWithPowers D n 1 ⊗ₘ lineWithPowers D n 3))
  else Arrow.mk ((lineWithPowers D n 1 ⊗ₘ lineWithPowers D n 3) ≫ D.alphaBar ≫
    (lineWithPowers D n 2 ⊗ₘ lineWithPowers D n 0))

/-- **A power of `ψ` may be put on any line.** Let the powers that the discs of a tetrahedron
leave at its coupon be split between the two lines there at which the disc ends, `n F i j` being
the part of the edge `ij` on the line to the face without the vertex `F`. Then the label is `α` or
`ᾱ` between the lines with these powers acting on them. -/
theorem tetrahedronLabel_eq_of_sum_eq
    (owner : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 3)
    (s : t.toTriangulation.Simplex 3) (n : Fin 4 → Fin 4 → Fin 4 → ℕ)
    (hn : ∀ i j (h : i < j), ∑ F ∈ {i, j}ᶜ, n F i j = psiExponent t owner s i j h) :
    D.tetrahedronLabel t owner s = labelWithPowers D n (t.sign s) := by
  have h01 : n 2 0 1 + n 3 0 1 = psiExponent t owner s 0 1 (by decide) := hn 0 1 (by decide)
  have h02 : n 1 0 2 + n 3 0 2 = psiExponent t owner s 0 2 (by decide) := hn 0 2 (by decide)
  have h03 : n 1 0 3 + n 2 0 3 = psiExponent t owner s 0 3 (by decide) := hn 0 3 (by decide)
  have h12 : n 0 1 2 + n 3 1 2 = psiExponent t owner s 1 2 (by decide) := hn 1 2 (by decide)
  have h13 : n 0 1 3 + n 2 1 3 = psiExponent t owner s 1 3 (by decide) := hn 1 3 (by decide)
  have h23 : n 0 2 3 + n 1 2 3 = psiExponent t owner s 2 3 (by decide) := hn 2 3 (by decide)
  let W (x y z : ℕ) : D.T ⟶ D.T := weightedLine D (D.psiPow x) (D.psiPow y) (D.psiPow z)
  have hW (x y z x' y' z' : ℕ) : W x y z ≫ W x' y' z' = W (x + x') (y + y') (z + z') := by
    refine (weightedLine_comp D (isCentralEnd_psiPow D _) (isCentralEnd_psiPow D _)
      (isCentralEnd_psiPow D _)).trans ?_
    simp only [psiPow_comp, W]
  have c := isCentralEnd_psiPow D
  have hα (x y z x' y' z' : ℕ) : (W x y z ⊗ₘ W x' y' z') ≫ D.alpha =
      (𝟙 D.T ⊗ₘ W (x' + z) 0 0) ≫ D.alpha ≫ (W x 0 z' ⊗ₘ W 0 y y') := by
    refine (weightedLine_alpha D (c x) (c y) (c z) (c y') (c z')).trans ?_
    rw [psiPow_comp]
    rfl
  have hα' (x y z x' y' z' : ℕ) : D.alpha ≫ (W x y z ⊗ₘ W x' y' z') =
      D.alpha ≫ (W x 0 z ⊗ₘ W (y + x') y' z') := by
    refine (alpha_weightedLine D (c x) (c y) (c z) (c x') (c y') (c z')).trans ?_
    rw [psiPow_comp]
    rfl
  have hβ (x y z x' y' z' : ℕ) : (W x y z ⊗ₘ W x' y' z') ≫ D.alphaBar =
      (𝟙 D.T ⊗ₘ W (x' + y) 0 0) ≫ D.alphaBar ≫ (W x y' 0 ⊗ₘ W 0 z' z) := by
    refine (weightedLine_alphaBar D (c x) (c y) (c z) (c y') (c z')).trans ?_
    rw [psiPow_comp]
    rfl
  have hβ' (x y z x' y' z' : ℕ) : D.alphaBar ≫ (W x y z ⊗ₘ W x' y' z') =
      D.alphaBar ≫ (W x y 0 ⊗ₘ W (z + x') y' z') := by
    refine (alphaBar_weightedLine D (c x) (c y) (c z) (c x') (c y') (c z')).trans ?_
    rw [psiPow_comp]
    rfl
  have hlow (x : ℕ) : D.T ◁ actLeftBy D.bimodule.actLeft (D.psiPow x) = 𝟙 D.T ⊗ₘ W x 0 0 := by
    rw [← (weightedLine_single D (D.psiPow x)).1, id_tensorHom]
    rfl
  have hhigh (x z : ℕ) : actLeftBy D.bimodule.actLeft (D.psiPow x) ≫
      actRightBy D.actSnd (D.psiPow z) = W x 0 z := by
    have h1 := isCentralEnd_id D
    rw [← (weightedLine_single D (D.psiPow x)).1, ← (weightedLine_single D (D.psiPow z)).2.2,
      weightedLine_comp D h1 h1 (c z)]
    simp only [Category.comp_id, Category.id_comp, W]
    rfl
  unfold tetrahedronLabel
  dsimp only
  rw [hlow, hhigh]
  refine if_congr Iff.rfl (congrArg Arrow.mk ?_) (congrArg Arrow.mk ?_)
  · show (𝟙 D.T ⊗ₘ W (psiExponent t owner s 1 3 (by decide)) 0 0) ≫ D.alpha ≫
        (W (psiExponent t owner s 0 3 (by decide)) 0 (psiExponent t owner s 2 3 (by decide)) ⊗ₘ
          W (psiExponent t owner s 0 2 (by decide)) (psiExponent t owner s 0 1 (by decide))
            (psiExponent t owner s 1 2 (by decide))) =
      (W (n 2 0 3) (n 2 0 1) (n 2 1 3) ⊗ₘ W (n 0 1 3) (n 0 1 2) (n 0 2 3)) ≫ D.alpha ≫
        (W (n 1 0 3) (n 1 0 2) (n 1 2 3) ⊗ₘ W (n 3 0 2) (n 3 0 1) (n 3 1 2))
    rw [← Category.assoc (W (n 2 0 3) _ _ ⊗ₘ _), hα]
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom, hW, hW, hα' _ (0 + n 1 0 2), ← h01, ← h02, ← h03, ← h12, ← h13,
      ← h23]
    simp [add_comm]
  · show (W (psiExponent t owner s 0 3 (by decide)) 0 (psiExponent t owner s 2 3 (by decide)) ⊗ₘ
          W (psiExponent t owner s 0 2 (by decide)) (psiExponent t owner s 0 1 (by decide))
            (psiExponent t owner s 1 2 (by decide))) ≫
        D.alphaBar ≫ (𝟙 D.T ⊗ₘ W (psiExponent t owner s 1 3 (by decide)) 0 0) =
      (W (n 1 0 3) (n 1 0 2) (n 1 2 3) ⊗ₘ W (n 3 0 2) (n 3 0 1) (n 3 1 2)) ≫ D.alphaBar ≫
        (W (n 2 0 3) (n 2 0 1) (n 2 1 3) ⊗ₘ W (n 0 1 3) (n 0 1 2) (n 0 2 3))
    rw [← Category.assoc (W _ _ _ ⊗ₘ _), hβ, ← Category.assoc (W (n 1 0 3) _ _ ⊗ₘ _), hβ]
    simp only [Category.assoc]
    have h1 : 𝟙 D.T = W 0 0 0 := by
      have h := (weightedLine_single D (𝟙 D.A)).1
      rw [actLeftBy_id D.bimodule.one_actLeft] at h
      exact h.symm
    rw [h1, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hW, hW, hW, hW,
      hβ' _ _ (0 + n 2 1 3), ← h01, ← h02, ← h03, ← h12, ← h13, ← h23]
    simp [add_comm]

/-- A tetrahedron at which no power of `ψ` is left has the label `α` or `ᾱ`. -/
theorem tetrahedronLabel_of_forall_ne
    {owner : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 3}
    {s : t.toTriangulation.Simplex 3} (h : ∀ e, owner e ≠ s) :
    D.tetrahedronLabel t owner s =
      if t.sign s = 1 then Arrow.mk D.alpha else Arrow.mk D.alphaBar := by
  refine (tetrahedronLabel_eq_of_sum_eq D owner s 0 fun i j hij => ?_).trans ?_
  · exact Finset.sum_eq_zero (fun _ _ => rfl) |>.trans (if_neg (h _)).symm
  · have h1 : weightedLine D (𝟙 D.A) (𝟙 D.A) (𝟙 D.A) = 𝟙 D.T :=
      (weightedLine_single D _).1.trans (actLeftBy_id D.bimodule.one_actLeft)
    have h2 (φ : D.T ⊗ D.T ⟶ D.T ⊗ D.T) :
        (weightedLine D (𝟙 D.A) (𝟙 D.A) (𝟙 D.A) ⊗ₘ weightedLine D (𝟙 D.A) (𝟙 D.A) (𝟙 D.A)) ≫ φ ≫
          (weightedLine D (𝟙 D.A) (𝟙 D.A) (𝟙 D.A) ⊗ₘ
            weightedLine D (𝟙 D.A) (𝟙 D.A) (𝟙 D.A)) = φ := by simp [h1]
    exact if_congr Iff.rfl (congrArg Arrow.mk (h2 _)) (congrArg Arrow.mk (h2 _))

end Lines

section Tetrahedron

/-- The segment through the barycentre of the face without the vertex `a` of the tetrahedron with
the vertices `(-1, -1, -1)`, `e₀`, `e₁`, `e₂`, in the direction from its first to its last
vertex. -/
def facePoint (a : Fin 4) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 3 - u) • Manifold.simplexVertex 2 (a.succAbove 0) +
    (1 / 3 : ℝ) • Manifold.simplexVertex 2 (a.succAbove 1) +
    (1 / 3 + u) • Manifold.simplexVertex 2 (a.succAbove 2)

/-- The line of a face of the tetrahedral sphere is this segment seen from the origin. -/
theorem coe_triangleLine_facet (a : Fin 4) {u : ℝ} (hu : u ∈ Icc (-1 / 3 : ℝ) (1 / 3)) :
    ((triangleLine (T := Manifold.sphereTriangulation 2)
      (TriangulationB.simplexBoundaryB.facet a) u :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) =
      ‖facePoint a u‖⁻¹ • facePoint a u := by
  have hcl : max (-1 / 3 : ℝ) (min (1 / 3) u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
  have hv : ((TriangulationB.simplexBoundaryB.facet a).vertex : Fin 3 → Fin 4) =
      a.succAbove := funext (TriangulationB.simplexBoundaryB.facet_vertex a)
  refine (Manifold.coe_simplexBoundaryHomeomorphSphere 2 _).trans ?_
  have key : ∀ (f : Fin 3 → Fin 4) (t : stdSimplex ℝ (Fin 3)),
      ∑ i, (stdSimplex.map f t : Fin 4 → ℝ) i • Manifold.simplexVertex 2 i =
        ∑ k, (t : Fin 3 → ℝ) k • Manifold.simplexVertex 2 (f k) := fun f t => by
    have h := SingularSimplex.affine_map (Manifold.simplexVertex 2) f t
    rwa [SingularSimplex.affine_apply, SingularSimplex.affine_apply] at h
  have e : ∀ (f : Fin 3 → Fin 4) (x : stdSimplex ℝ (Fin 3)), f = a.succAbove →
      x.1 = ![1 / 3 - max (-1 / 3) (min (1 / 3) u), 1 / 3,
        1 / 3 + max (-1 / 3) (min (1 / 3) u)] →
      ∑ i, (stdSimplex.map f x : Fin 4 → ℝ) i • Manifold.simplexVertex 2 i = facePoint a u := by
    rintro _ x rfl hx
    rw [key, Fin.sum_univ_three, show (x : Fin 3 → ℝ) = _ from hx, hcl]
    simp [facePoint]
  exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖⁻¹ • w) (e _ ⟨_, _⟩ hv rfl)

/-- The velocity of the segment seen from the origin. -/
theorem hasDerivAt_facePoint (a : Fin 4) :
    let w := facePoint a 0
    let d := Manifold.simplexVertex 2 (a.succAbove 2) - Manifold.simplexVertex 2 (a.succAbove 0)
    w ≠ 0 → HasDerivAt (fun u => ‖facePoint a u‖⁻¹ • facePoint a u)
      (‖w‖⁻¹ • d - (inner ℝ w d / ‖w‖ ^ 3) • w) 0 := by
  intro w d hw
  have hw' : HasDerivAt (facePoint a) d 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_sub (1 / 3)).smul_const
      (Manifold.simplexVertex 2 (a.succAbove 0))
    have h2 := ((hasDerivAt_id (0 : ℝ)).const_add (1 / 3)).smul_const
      (Manifold.simplexVertex 2 (a.succAbove 2))
    refine ((h1.add_const ((1 / 3 : ℝ) • Manifold.simplexVertex 2 (a.succAbove 1))).add
      h2).congr_deriv ?_
    simp only [d]
    module
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : HasDerivAt (fun u => ‖facePoint a u‖) (inner ℝ w d / ‖w‖) 0 := by
    have h := (hw'.norm_sq).sqrt (by positivity)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)).congr_deriv ?_
    · exact (Real.sqrt_sq (norm_nonneg _)).symm
    · show 2 * inner ℝ w d / (2 * √(‖w‖ ^ 2)) = _
      rw [Real.sqrt_sq hn.le]
      field_simp
  refine ((h1.inv hn.ne').smul hw').congr_deriv ?_
  show ‖w‖⁻¹ • d + (-(inner ℝ w d / ‖w‖) / ‖w‖ ^ 2) • w = _
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

/-- The 2-sphere as an extended surface. -/
def sphereSurface : ExtendedSurface :=
  ⟨ClosedOrientedManifold.sphere 2, ⊥,
    ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥⟩

/-- A marked point of the unit sphere in space: its place, its framing as a vector of space, its
sign and its colour. -/
def inSpace (p : DGGPR.MarkedPoint C sphereSurface.surface) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × Bool × C :=
  let val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := (↑)
  (val p.pt, mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) val p.pt p.vec, p.positive, p.colour)

/-- The mark of a face of the tetrahedral sphere in space. -/
theorem inSpace_dualMark (a : Fin 4) (hw : facePoint a 0 ≠ 0) :
    let w := facePoint a 0
    let d := Manifold.simplexVertex 2 (a.succAbove 2) - Manifold.simplexVertex 2 (a.succAbove 0)
    inSpace (D.dualMark SphereModel.surface (TriangulationB.simplexBoundaryB.facet a)) =
      (‖w‖⁻¹ • w, ‖w‖⁻¹ • d - (inner ℝ w d / ‖w‖ ^ 3) • w, decide (Odd (a : ℕ)), D.T) := by
  intro w d
  have hs : SphereModel.surface.sign (TriangulationB.simplexBoundaryB.facet a) =
      (-1) ^ (a : ℕ) := TriangulationB.simplexBoundaryB.orientation_sign_facet (n := 2) a
  have h0 : (0 : ℝ) ∈ Icc (-1 / 3 : ℝ) (1 / 3) := by norm_num
  let c : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    triangleLine (T := Manifold.sphereTriangulation 2) (TriangulationB.simplexBoundaryB.facet a)
  have hc' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) c 0 := by
    by_contra h
    refine mfderiv_triangleLine_ne_zero SphereModel.surface.isOfClass
      (TriangulationB.simplexBoundaryB.facet a) ?_
    have : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c 0 = 0 := mfderiv_zero_of_not_mdifferentiableAt h
    exact DFunLike.congr_fun this 1
  refine Prod.ext (coe_triangleLine_facet a h0) (Prod.ext ?_ (Prod.ext ?_ rfl))
  · have hc : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) (c 0) :=
      haveI := Manifold.fact_finrank_euclideanSpace_succ 2
      (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := 1) _).mdifferentiableAt
        one_ne_zero
    have e := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) hc hc') (1 : ℝ)
    refine e.symm.trans ?_
    rw [mfderiv_eq_fderiv]
    have hd := hasDerivAt_facePoint a hw
    have heq : (Subtype.val ∘ c : ℝ → EuclideanSpace ℝ (Fin 3)) =ᶠ[nhds 0]
        fun u => ‖facePoint a u‖⁻¹ • facePoint a u := by
      filter_upwards [Icc_mem_nhds (show (-1 / 3 : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 / 3 by norm_num)] with u hu
      exact coe_triangleLine_facet a hu
    exact (hd.congr_of_eventuallyEq heq).deriv
  · show decide (SphereModel.surface.sign (TriangulationB.simplexBoundaryB.facet a) = -1) = _
    rw [hs]
    exact (by decide : ∀ a : Fin 4, decide ((-1 : ℤˣ) ^ (a : ℕ) = -1) = decide (Odd (a : ℕ))) a

/-- The coordinates of the vertices of the tetrahedron. -/
theorem simplexVertex_apply (i : Fin 4) (j : Fin 3) :
    Manifold.simplexVertex 2 i j = (if i = j.succ then 1 else 0) - if i = 0 then 1 else 0 := by
  have h := Manifold.sum_smul_simplexVertex_apply 2 (Pi.single i 1) j
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)] at h
  simpa [Pi.single_apply, eq_comm] using h

/-- **The dual surface of the boundary of a tetrahedron.** For the tetrahedron with the vertices
`(-1, -1, -1)`, `e₀`, `e₁`, `e₂`, seen on the unit sphere, the dual surface has four marked points,
opposite to these vertices, with the following places, framings, signs and colours. -/
theorem dualSurface_tetrahedron :
    inSpace '' (D.dualSurface sphereSurface SphereModel.surface).marks =
      {((√3)⁻¹ • !₂[1, 1, 1], √3 • !₂[-1, 0, 1], false, D.T),
        (!₂[-1, 0, 0], !₂[0, 3, 6], true, D.T), (!₂[0, -1, 0], !₂[3, 0, 6], false, D.T),
        (!₂[0, 0, -1], !₂[3, 6, 0], true, D.T)} := by
  have hf : ∀ a, facePoint a 0 = ![!₂[1 / 3, 1 / 3, 1 / 3], !₂[-1 / 3, 0, 0], !₂[0, -1 / 3, 0],
      !₂[0, 0, -1 / 3]] a := by
    intro a
    ext j
    simp only [facePoint, PiLp.add_apply, PiLp.smul_apply, simplexVertex_apply]
    fin_cases a <;> fin_cases j <;> simp (decide := true) <;> norm_num
  have hd : ∀ a, Manifold.simplexVertex 2 (a.succAbove 2) -
      Manifold.simplexVertex 2 (a.succAbove 0) =
        ![!₂[-1, 0, 1], !₂[1, 1, 2], !₂[1, 1, 2], !₂[1, 2, 1]] a := by
    intro a
    ext j
    simp only [PiLp.sub_apply, simplexVertex_apply]
    fin_cases a <;> fin_cases j <;> simp (decide := true) <;> norm_num
  have h3 : (0 : ℝ) < √3 := by positivity
  have h3' : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hn : ∀ a, ‖facePoint a 0‖ = ![(√3)⁻¹, 1 / 3, 1 / 3, 1 / 3] a := by
    intro a
    rw [hf, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    fin_cases a
    · simp
      rw [← Real.sqrt_inv]
      congr 1
      norm_num
    all_goals
      simp
  have hi : ∀ a, inner ℝ (facePoint a 0) (Manifold.simplexVertex 2 (a.succAbove 2) -
      Manifold.simplexVertex 2 (a.succAbove 0)) = ![0, -1 / 3, -1 / 3, -1 / 3] a := by
    intro a
    rw [hf, hd]
    simp only [PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases a <;> simp
  have key : ∀ a, inSpace (D.dualMark SphereModel.surface
      (TriangulationB.simplexBoundaryB.facet a)) =
      ![((√3)⁻¹ • !₂[1, 1, 1], √3 • !₂[-1, 0, 1], false, D.T),
        (!₂[-1, 0, 0], !₂[0, 3, 6], true, D.T), (!₂[0, -1, 0], !₂[3, 0, 6], false, D.T),
        (!₂[0, 0, -1], !₂[3, 6, 0], true, D.T)] a := by
    intro a
    have hw : facePoint a 0 ≠ 0 := norm_pos_iff.1 (by rw [hn]; fin_cases a <;> simp)
    refine (inSpace_dualMark D a hw).trans ?_
    rw [hi, hn, hd, hf]
    fin_cases a
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (by simp [Nat.odd_iff]) rfl))
      · ext j
        fin_cases j <;> simp <;> field_simp <;> nlinarith
      · ext j
        fin_cases j <;> simp
    all_goals
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (by simp [Nat.odd_iff]) rfl)) <;> ext j <;>
        fin_cases j <;> simp <;> norm_num
  have hr : (D.dualSurface sphereSurface SphereModel.surface).marks =
      Set.range fun a => D.dualMark SphereModel.surface
        (TriangulationB.simplexBoundaryB.facet a) :=
    ((TriangulationB.simplexBoundaryB.facetEquiv 2).surjective.range_comp _).symm
  refine (congrArg (inSpace '' ·) hr).trans ((Set.range_comp _ _).symm.trans ?_)
  refine (congrArg Set.range (funext key)).trans ?_
  simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]

end Tetrahedron

section Line

attribute [local instance] FrobeniusObj.instTensorUnit

variable {G' : Type u} [AddCommGroup G'] {k' : Type v} [Field k'] (b : Bicharacter G' k')

/-- A vertex inside the bordism carries `φ² = c⁻²` for the datum on a line of weight `c`. -/
theorem volumeFactor_pointedDatum_inner (g : G') (c : k'ˣ)
    (hi : ∀ v, v ∉ Set.range t.inVertex) (ho : ∀ v, v ∉ Set.range t.outVertex) :
    (SpecialDatumSanity.pointedDatum b g c).volumeFactor t =
      ((c : k')⁻¹ ^ 2) ^ t.toTriangulation.numVertices := by
  classical
  have e : ∀ v, SpecialOrbifoldDatum.dualWeight t {v} = 2 := fun v => by
    refine if_neg ?_
    rintro (⟨s, -, hs⟩ | ⟨s, -, hs⟩)
    · exact hi v (by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hs ▸ Finset.mem_singleton_self v)
        exact ⟨a, ha⟩)
    · exact ho v (by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hs ▸ Finset.mem_singleton_self v)
        exact ⟨a, ha⟩)
  simp [SpecialOrbifoldDatum.volumeFactor, e, SpecialDatumSanity.pointedDatum, ← pow_mul,
    Nat.mul_comm]

/-- The colour of a coupon of the datum on the line `g` of weight `c`: `1 / (q c²)` in a positive
tetrahedron and `q / c²` in a negative one, times `c` to the weights of the six edges that the
tetrahedron owns. -/
theorem scalar_tetrahedronLabel (g : G') (c : k'ˣ)
    (owner : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 3)
    (s : t.toTriangulation.Simplex 3) :
    scalar ((SpecialDatumSanity.pointedDatum b g c).tetrahedronLabel t owner s).hom =
      (if t.sign s = 1 then (((b.toFun g g * c ^ 2)⁻¹ : k'ˣ) : k')
        else ((b.toFun g g * (c ^ 2)⁻¹ : k'ˣ) : k')) *
      (c : k') ^ (SpecialOrbifoldDatum.psiExponent t owner s 0 1 (by decide) +
        SpecialOrbifoldDatum.psiExponent t owner s 0 2 (by decide) +
        SpecialOrbifoldDatum.psiExponent t owner s 0 3 (by decide) +
        SpecialOrbifoldDatum.psiExponent t owner s 1 2 (by decide) +
        SpecialOrbifoldDatum.psiExponent t owner s 1 3 (by decide) +
        SpecialOrbifoldDatum.psiExponent t owner s 2 3 (by decide)) := by
  let D := SpecialDatumSanity.pointedDatum b g c
  have hpow : ∀ n, scalar (D.psiPow n) = (c : k') ^ n := by
    intro n
    induction n with
    | zero =>
      rw [SpecialOrbifoldDatum.psiPow, pow_zero, pow_zero]
      exact scalar_id _
    | succ n ih =>
      rw [SpecialOrbifoldDatum.psiPow, pow_succ', pow_succ, ← ih, SpecialOrbifoldDatum.psiPow]
      exact (scalar_comp _ _).trans rfl
  have hl : scalar D.bimodule.actLeft = (1 : k') := rfl
  have hr : scalar D.bimodule.actRight = (1 : k') := rfl
  have h1 : scalar η[D.A] = (1 : k') := rfl
  have hF : scalar D.actFst = (1 : k') := by
    simp [SpecialOrbifoldDatum.actFst, actFactorFst, h1, hr]
  have hS : scalar D.actSnd = (1 : k') := by
    simp [SpecialOrbifoldDatum.actSnd, actFactorSnd, h1, hr]
  have hα : scalar D.alpha = (((b.toFun g g * c ^ 2)⁻¹ : k'ˣ) : k') := rfl
  have hα' : scalar D.alphaBar = ((b.toFun g g * (c ^ 2)⁻¹ : k'ˣ) : k') := rfl
  simp only [D] at hpow hF hS hl h1 hα hα'
  unfold SpecialOrbifoldDatum.tetrahedronLabel
  by_cases h : t.sign s = 1
  on_goal 1 => erw [if_pos h, if_pos h]
  on_goal 2 => erw [if_neg h, if_neg h]
  all_goals
    simp only [Arrow.mk_hom, scalar_comp, scalar_tensorHom, scalar_whiskerLeft,
      scalar_whiskerRight, actLeftBy, actRightBy, scalar_leftUnitor_inv, scalar_rightUnitor_inv,
      hpow, hF, hS, hl, h1, hα, hα']
    ring

/-- For the datum on a line the choice of owners does not matter: the colours of all coupons
multiply to the same number for every choice. -/
theorem prod_scalar_tetrahedronLabel_eq (g : G') (c : k'ˣ)
    (owner owner' : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 3)
    (ho : ∀ e, e.1 ⊆ (owner e).1) (ho' : ∀ e, e.1 ⊆ (owner' e).1) :
    (∏ s, scalar ((SpecialDatumSanity.pointedDatum b g c).tetrahedronLabel t owner s).hom) =
      ∏ s, scalar ((SpecialDatumSanity.pointedDatum b g c).tetrahedronLabel t owner' s).hom := by
  simp only [scalar_tetrahedronLabel, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    sum_psiExponent owner ho, sum_psiExponent owner' ho']

end Line

section Spheres

attribute [local instance] FrobeniusObj.instTensorUnit

open TensorCat Pointed

/-- In the triangulation of the 3-sphere by the boundary of the 4-simplex each of the five
vertices carries `φ²`: for the datum of surface weight `2` the factor is `2⁻¹⁰`. -/
theorem volumeFactor_sphere :
    (SpecialDatumSanity.pointedDatum Bicharacter.twoPow (0 : ℤ)
      (Units.mk0 2 two_ne_zero)).volumeFactor
      SphereModel.bordism = (1 / 1024 : ℚ) := by
  refine (volumeFactor_pointedDatum_inner (S := ExtendedSurface.empty)
    (S' := ExtendedSurface.empty) (t := SphereModel.bordism) Bicharacter.twoPow (0 : ℤ) _
    (fun v ⟨a, _⟩ => a.elim0) fun v ⟨a, _⟩ => a.elim0).trans ?_
  show ((2 : ℚ)⁻¹ ^ 2) ^ 5 = 1 / 1024
  norm_num

/-- For `q = 2` and surface weight `1` the coupon of the positive tetrahedron opposite the vertex
`0` of the 4-simplex has the colour `1 / q`. -/
theorem scalar_tetrahedronLabel_sphere
    (owner : SphereModel.bordism.toTriangulation.Simplex 1 →
      SphereModel.bordism.toTriangulation.Simplex 3) :
    scalar ((SpecialDatumSanity.pointedDatum Bicharacter.twoPow (1 : ℤ) 1).tetrahedronLabel
      SphereModel.bordism owner (TriangulationB.simplexBoundaryB.facet 0)).hom = (1 / 2 : ℚ) := by
  have hs : SphereModel.bordism.sign (TriangulationB.simplexBoundaryB.facet 0) = 1 :=
    (TriangulationB.simplexBoundaryB.orientation_sign_facet (n := 3) 0).trans (pow_zero _)
  refine (scalar_tetrahedronLabel (S := ExtendedSurface.empty) (S' := ExtendedSurface.empty)
    (t := SphereModel.bordism) Bicharacter.twoPow (1 : ℤ) 1 owner _).trans ?_
  rw [if_pos hs]
  simp [Bicharacter.twoPow]

/-- On the boundary of the tetrahedron the mark of the triangle opposite the vertex `0`, whose
order agrees with the orientation, is negative. -/
theorem positive_dualMark_sphere :
    ((SpecialDatumSanity.pointedDatum Bicharacter.twoPow (0 : ℤ) 1).dualMark SphereModel.surface
      (TriangulationB.simplexBoundaryB.facet 0)).positive = false := by
  have hs : SphereModel.surface.sign (TriangulationB.simplexBoundaryB.facet 0) = 1 :=
    (TriangulationB.simplexBoundaryB.orientation_sign_facet (n := 2) 0).trans (pow_zero _)
  exact decide_eq_false (by rw [hs]; decide)

/-- For `q = 2` and surface weight `2` the coupon of the positive tetrahedron opposite the vertex
`0` has the colour `1 / 8` when the weights of all edges are put at other tetrahedra. -/
theorem scalar_tetrahedronLabel_sphere_of_ne
    (owner : SphereModel.bordism.toTriangulation.Simplex 1 →
      SphereModel.bordism.toTriangulation.Simplex 3)
    (h : ∀ e, owner e ≠ TriangulationB.simplexBoundaryB.facet 0) :
    scalar ((SpecialDatumSanity.pointedDatum Bicharacter.twoPow (1 : ℤ)
      (Units.mk0 2 two_ne_zero)).tetrahedronLabel SphereModel.bordism owner
        (TriangulationB.simplexBoundaryB.facet 0)).hom = (1 / 8 : ℚ) := by
  have hs : SphereModel.bordism.sign (TriangulationB.simplexBoundaryB.facet 0) = 1 :=
    (TriangulationB.simplexBoundaryB.orientation_sign_facet (n := 3) 0).trans (pow_zero _)
  refine (congrArg (fun f : Arrow _ => scalar f.hom) (tetrahedronLabel_of_forall_ne
    (S := ExtendedSurface.empty) (S' := ExtendedSurface.empty) (t := SphereModel.bordism) _
    h)).trans ?_
  rw [if_pos hs]
  have hα : scalar (SpecialDatumSanity.pointedDatum Bicharacter.twoPow (1 : ℤ)
      (Units.mk0 2 two_ne_zero)).alpha =
        (((Bicharacter.twoPow.toFun 1 1 * Units.mk0 2 two_ne_zero ^ 2)⁻¹ : ℚˣ) : ℚ) := rfl
  exact hα.trans (by norm_num [Bicharacter.twoPow])

/-- In the triangulation of the 3-sphere by the boundary of the 4-simplex, give every edge to the
tetrahedron around it that omits the least vertex. -/
def firstOwner (e : SphereModel.bordism.toTriangulation.Simplex 1) :
    SphereModel.bordism.toTriangulation.Simplex 3 :=
  let f : Finset (Fin 5) := e.1
  TriangulationB.simplexBoundaryB.facet (if 0 ∉ f then 0 else if 1 ∉ f then 1 else 2)

/-- The exponents of `ψ` at the tetrahedra for this choice. -/
theorem psiExponent_firstOwner (a : Fin 5) (i j : Fin 4) (h : i < j) :
    SpecialOrbifoldDatum.psiExponent SphereModel.bordism firstOwner
      (TriangulationB.simplexBoundaryB.facet a) i j h =
        if (if 0 ∉ ({a.succAbove i, a.succAbove j} : Finset (Fin 5)) then (0 : Fin 5) else
          if 1 ∉ ({a.succAbove i, a.succAbove j} : Finset (Fin 5)) then 1 else 2) = a then 2
        else 0 := by
  have he : ((TriangulationB.simplexBoundaryB.facet (n := 3) a).edge i j h).1 =
      ({a.succAbove i, a.succAbove j} : Finset (Fin 5)) := by
    show ({_, _} : Finset _) = _
    rw [TriangulationB.simplexBoundaryB.facet_vertex, TriangulationB.simplexBoundaryB.facet_vertex]
    rfl
  have hw : ∀ e, SpecialOrbifoldDatum.dualWeight SphereModel.bordism e = 2 := fun e => if_neg (by
    rintro (⟨s, hs, -⟩ | ⟨s, hs, -⟩) <;> exact hs.elim)
  have key : firstOwner ((TriangulationB.simplexBoundaryB.facet (n := 3) a).edge i j h) =
      TriangulationB.simplexBoundaryB.facet a ↔
        (if 0 ∉ ({a.succAbove i, a.succAbove j} : Finset (Fin 5)) then (0 : Fin 5) else
          if 1 ∉ ({a.succAbove i, a.succAbove j} : Finset (Fin 5)) then 1 else 2) = a := by
    rw [← he]
    exact (TriangulationB.simplexBoundaryB.facetEquiv 3).injective.eq_iff
  unfold SpecialOrbifoldDatum.psiExponent
  by_cases hc : (if 0 ∉ ({a.succAbove i, a.succAbove j} : Finset (Fin 5)) then (0 : Fin 5) else
      if 1 ∉ ({a.succAbove i, a.succAbove j} : Finset (Fin 5)) then 1 else 2) = a
  · rw [if_pos hc]
    exact (if_pos (key.2 hc)).trans (hw _)
  · rw [if_neg hc]
    exact if_neg (mt key.1 hc)

/-- For `q = 2` and surface weight `2` the five coupons of the 3-sphere have the colours `512`,
`32`, `1/2`, `1/2` and `1/8` when every edge belongs to the tetrahedron around it that omits the
least vertex. -/
theorem scalar_tetrahedronLabel_firstOwner (a : Fin 5) :
    scalar ((SpecialDatumSanity.pointedDatum Bicharacter.twoPow (1 : ℤ)
      (Units.mk0 2 two_ne_zero)).tetrahedronLabel SphereModel.bordism firstOwner
        (TriangulationB.simplexBoundaryB.facet a)).hom =
      (![512, 32, 1 / 2, 1 / 2, 1 / 8] a : ℚ) := by
  have hs : SphereModel.bordism.sign (TriangulationB.simplexBoundaryB.facet a) = (-1) ^ (a : ℕ) :=
    TriangulationB.simplexBoundaryB.orientation_sign_facet (n := 3) a
  have he := psiExponent_firstOwner a
  refine (scalar_tetrahedronLabel (S := ExtendedSurface.empty) (S' := ExtendedSurface.empty)
    (t := SphereModel.bordism) Bicharacter.twoPow (1 : ℤ) _ firstOwner _).trans ?_
  refine (congrArg₂ (· * ·) (if_congr (by rw [hs]) rfl rfl) (congrArg (_ ^ ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (he 0 1 _) (he 0 2 _)) (he 0 3 _)) (he 1 2 _)) (he 1 3 _))
        (he 2 3 _)))).trans ?_
  fin_cases a <;> simp (decide := true) [Bicharacter.twoPow] <;> norm_num

/-- The boundary of the 4-simplex has ten edges. -/
theorem card_edges_sphere : Fintype.card (SphereModel.bordism.toTriangulation.Simplex 1) = 10 := by
  have h : ∀ s : Finset (Fin 5), s.card = 2 → s.Nonempty ∧ s ≠ Finset.univ := by decide
  have e : SphereModel.bordism.toTriangulation.Simplex 1 ≃
      {s : Finset (Fin 5) // s ∈ Finset.univ.powersetCard 2} :=
    Equiv.subtypeEquivRight fun s => ⟨fun hs => Finset.mem_powersetCard_univ.2 hs.2,
      fun hs => ⟨h s (Finset.mem_powersetCard_univ.1 hs), Finset.mem_powersetCard_univ.1 hs⟩⟩
  refine (Fintype.card_congr e).trans ?_
  rw [Fintype.card_coe, Finset.card_powersetCard]
  rfl

/-- In the boundary of the 4-simplex the numbers on the coupons of a dual graph multiply to `c¹⁰`
for the datum on the unit line of surface weight `c`. -/
theorem prod_coupon_sphere (c : ℚˣ) {G : DGGPR.CobordismGraph
      (S := (SpecialDatumSanity.pointedDatum Bicharacter.twoPow (0 : ℤ) c).dualSurface
        ExtendedSurface.empty (EmptyModel.triangulation _))
      (S' := (SpecialDatumSanity.pointedDatum Bicharacter.twoPow (0 : ℤ) c).dualSurface
        ExtendedSurface.empty (EmptyModel.triangulation _)) (BordismB.sphere 2)}
    (hG : (SpecialDatumSanity.pointedDatum Bicharacter.twoPow (0 : ℤ) c).IsDualGraph
      (S := ExtendedSurface.empty) (S' := ExtendedSurface.empty) SphereModel.bordism G) :
    ∏ i, scalar (G.diagram.colouring.coupon i) = (c : ℚ) ^ 10 := by
  obtain ⟨-, e, owner, ho, -, hl, -⟩ := hG
  obtain ⟨n, hn, hs⟩ : ∃ n : SphereModel.bordism.toTriangulation.Simplex 3 → ℕ,
      (∀ s, scalar ((SpecialDatumSanity.pointedDatum Bicharacter.twoPow (0 : ℤ)
        c).tetrahedronLabel SphereModel.bordism owner s).hom = ((c : ℚ) ^ 2)⁻¹ * (c : ℚ) ^ n s) ∧
      ∑ s, n s = 20 := by
    refine ⟨_, fun s => (scalar_tetrahedronLabel (S := ExtendedSurface.empty)
      (S' := ExtendedSurface.empty) (t := SphereModel.bordism) Bicharacter.twoPow (0 : ℤ) c owner
        s).trans (congrArg (· * _) ?_), (sum_psiExponent
          (S := ExtendedSurface.empty) (S' := ExtendedSurface.empty) (t := SphereModel.bordism)
            owner ho).trans ?_⟩
    · simp [Bicharacter.twoPow]
    · have hw : ∀ e, SpecialOrbifoldDatum.dualWeight SphereModel.bordism e = 2 := fun e =>
        if_neg (by rintro (⟨s, hs, -⟩ | ⟨s, hs, -⟩) <;> exact hs.elim)
      exact (Finset.sum_congr rfl fun e _ => hw e.1).trans
        ((Finset.sum_const 2).trans (congrArg (· • 2) card_edges_sphere))
  have h3 : Fintype.card (SphereModel.bordism.toTriangulation.Simplex 3) = 5 :=
    (Fintype.card_congr (TriangulationB.simplexBoundaryB.facetEquiv 3)).symm
  refine (Finset.prod_congr rfl fun i _ => (congrArg (fun f : Arrow _ => scalar f.hom)
    (hl i)).trans (hn (e i))).trans
      ((e.prod_comp fun s => ((c : ℚ) ^ 2)⁻¹ * (c : ℚ) ^ n s).trans ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs, Finset.prod_const, Finset.card_univ,
    h3]
  have := c.ne_zero
  field_simp

end Spheres

section Ball

attribute [local instance] FrobeniusObj.instTensorUnit

open TensorCat Pointed FurtherTheory

variable (B : CGP.UnitBall.Model)

/-- In the closed ball, the cone over the boundary of a tetrahedron, a simplex of the boundary
sphere has the weight `1` and a simplex with the inner vertex has the weight `2`. -/
theorem dualWeight_ball {e : Finset (Fin 5)} (he : e ∈ DualBall.cone.faces) :
    SpecialOrbifoldDatum.dualWeight (DualBall.triangulation B) e = if 1 ∈ e then 2 else 1 := by
  by_cases h : 1 ∈ e
  · refine (if_neg ?_).trans (if_pos h).symm
    rintro (⟨s, hs, -⟩ | ⟨s, -, rfl⟩)
    · exact hs.elim
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      exact Fin.succAbove_ne 1 k hk
  · refine (if_pos (Or.inr ⟨e.preimage (1 : Fin 5).succAbove
      Fin.succAbove_right_injective.injOn, ?_, ?_⟩)).trans (if_neg h).symm
    · refine AbstractSimplicialComplex.mem_faces_simplexBoundary.2 ⟨?_, fun h' => he.2 ?_⟩
      · obtain ⟨v, hv⟩ := he.1
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_mem_of_not_mem hv h)
        exact ⟨k, Finset.mem_preimage.2 hv⟩
      · intro v hv
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hv)
        exact Finset.mem_preimage.1 (h' ▸ Finset.mem_univ k)
    · refine Finset.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hv
        exact Finset.mem_preimage.1 hk
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_mem_of_not_mem hv h)
        exact Finset.mem_image_of_mem _ (Finset.mem_preimage.2 hv)

/-- In the ball the surface dual to an edge of the boundary sphere gives `ψ` once to the tetrahedron
that owns the edge, and the surface of an edge inside gives `ψ²`. -/
theorem psiExponent_ball
    (owner : (DualBall.triangulation B).toTriangulation.Simplex 1 →
      (DualBall.triangulation B).toTriangulation.Simplex 3)
    (s : (DualBall.triangulation B).toTriangulation.Simplex 3) (i j : Fin 4) (h : i < j)
    (hs : owner (s.edge i j h) = s) :
    SpecialOrbifoldDatum.psiExponent (DualBall.triangulation B) owner s i j h =
      if (1 : Fin 5) ∈ ({s.vertex i, s.vertex j} : Finset (Fin 5)) then 2 else 1 :=
  (if_pos hs).trans (dualWeight_ball B (s.edge i j h).2.1)

/-- The ball has four edges inside and six on its boundary. -/
theorem sum_dualWeight_ball : ∑ e : (DualBall.triangulation B).toTriangulation.Simplex 1,
    SpecialOrbifoldDatum.dualWeight (DualBall.triangulation B) e.1 = 14 := by
  have h : ∀ s : Finset (Fin 5), s.card = 2 → s.Nonempty ∧ ¬ Finset.univ.erase 1 ⊆ s := by decide
  let f : (DualBall.triangulation B).toTriangulation.Simplex 1 ≃
      {s : Finset (Fin 5) // s ∈ Finset.univ.powersetCard 2} :=
    Equiv.subtypeEquivRight fun s => ⟨fun hs => Finset.mem_powersetCard_univ.2 hs.2,
      fun hs => ⟨h s (Finset.mem_powersetCard_univ.1 hs), Finset.mem_powersetCard_univ.1 hs⟩⟩
  refine (Finset.sum_congr rfl fun e _ => dualWeight_ball B e.2.1).trans ?_
  refine (f.sum_comp fun s => if 1 ∈ s.1 then 2 else 1).trans ?_
  exact (Finset.sum_coe_sort _ fun s : Finset (Fin 5) => if 1 ∈ s then 2 else 1).trans (by decide)

/-- The ball has four tetrahedra. -/
theorem card_tetrahedra_ball :
    Fintype.card ((DualBall.triangulation B).toTriangulation.Simplex 3) = 4 := by
  have h : ∀ s : Finset (Fin 5), (s.Nonempty ∧ ¬ Finset.univ.erase 1 ⊆ s) ∧ s.card = 4 ↔
      s ∈ (Finset.univ.powersetCard 4).erase (Finset.univ.erase 1) := by decide
  let f : (DualBall.triangulation B).toTriangulation.Simplex 3 ≃ {s : Finset (Fin 5) //
      s ∈ (Finset.univ.powersetCard 4).erase (Finset.univ.erase 1)} := Equiv.subtypeEquivRight h
  exact (Fintype.card_congr f).trans ((Fintype.card_coe _).trans rfl)

/-- For the datum on the unit line of surface weight `c` the colours of the four coupons of the
ball multiply to `c⁶`. -/
theorem prod_scalar_tetrahedronLabel_ball (c : ℚˣ)
    (owner : (DualBall.triangulation B).toTriangulation.Simplex 1 →
      (DualBall.triangulation B).toTriangulation.Simplex 3) (ho : ∀ e, e.1 ⊆ (owner e).1) :
    (∏ s, scalar ((SpecialDatumSanity.pointedDatum Bicharacter.twoPow (0 : ℤ) c).tetrahedronLabel
      (DualBall.triangulation B) owner s).hom) = (c : ℚ) ^ 6 := by
  refine (Finset.prod_congr rfl fun s _ => (scalar_tetrahedronLabel (S := ExtendedSurface.empty)
    (S' := sphereSurface) (t := DualBall.triangulation B) Bicharacter.twoPow (0 : ℤ) c owner
      s).trans (congrArg (· * _) (?_ : _ = ((c : ℚ) ^ 2)⁻¹))).trans ?_
  · simp [Bicharacter.twoPow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
    card_tetrahedra_ball]
  refine (congrArg (fun n => ((c : ℚ) ^ 2)⁻¹ ^ 4 * (c : ℚ) ^ n) ((sum_psiExponent
    (S := ExtendedSurface.empty) (S' := sphereSurface) (t := DualBall.triangulation B) owner
      ho).trans (sum_dualWeight_ball B))).trans ?_
  have := c.ne_zero
  field_simp

end Ball

section Twist

/-- The graph `T` with a full twist in the ribbon `r`: between the parameters `a` and `b` its
framing turns once around it. -/
def fullTwist {S S' : DGGPR.DecoratedSurface C} {W : BordismB S.surface S'.surface}
    (T : DGGPR.CobordismGraph W) (r : Fin T.diagram.graph.ribbons) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) (hr : T.diagram.graph.annular r = false) :
    DGGPR.CobordismGraph W :=
  let X := FurtherNotions.DualGraph.twistDiagram T.diagram r hr ha hab hb
  { T with
    diagram := { T.diagram with
      framing := Function.update T.diagram.framing r fun u =>
        let φ := 2 * Real.pi * Real.smoothTransition ((u - a) / (b - a))
        Real.cos φ • T.diagram.framing r u +
          Real.sin φ • TangleB.cross (deriv (T.diagram.strand r) u) (T.diagram.framing r u)
      framing_contDiff := X.framing_contDiff
      framing_independent := X.framing_independent
      annular_periodic := X.annular_periodic
      legs_attached := X.legs_attached
      free_end := X.free_end }
    support_subset_nhd := T.support_subset_nhd }

/-- **The framing counts**: every ribbon of a dual graph has a place where a full twist makes the
graph no dual graph. -/
theorem exists_not_isDualGraph_fullTwist (h : D.IsDualGraph t G)
    (r : Fin G.diagram.graph.ribbons) :
    ∃ a b ha hab hb hr, ¬ D.IsDualGraph t (fullTwist G r (a := a) (b := b) ha hab hb hr) :=
  FurtherNotions.DualGraph.exists_not_isDualGraph_twist h r

end Twist

section Example

open FurtherTheory.DualSphere TriangulationB.simplexBoundaryB

/-- The sign of the tetrahedron opposite to a vertex, as a number. -/
theorem sign_facet_sphere (m : Fin 5) :
    ((SphereModel.bordism.sign (facet m) : ℤ) : ℝ) = (-1) ^ (m : ℕ) := by
  rw [show SphereModel.bordism.sign (facet m) = (-1) ^ (m : ℕ) from
    orientation_sign_facet (n := 3) m]
  push_cast
  rfl

/-- The drawn coupons lie across their tetrahedra. -/
theorem isAcrossTetrahedron_square (m : Fin 5) :
    SpecialOrbifoldDatum.IsAcrossTetrahedron (SphereModel.bordism.sign (facet m))
      fun i q => corner m (draw (square m q)) i := fun q hq =>
  ⟨corner_square_pos m hq, fun z hz => by
    rw [sign_facet_sphere]
    exact fderiv_corner_square_pos m hq hz⟩

/-- The ribbons at a coupon are in the order of the faces of its tetrahedron. -/
theorem map_ridge_ports (m : Fin 5) (top : Bool) : (ports m top).map ridge =
    (SpecialOrbifoldDatum.legFaces (SphereModel.bordism.sign (facet m)) top).map
      (facet (n := 3) m).face := by
  refine List.map_injective_iff.2 Subtype.val_injective ?_
  have e : ∀ i, (Finset.univ.erase m).erase (m.succAbove i) = ((facet (n := 3) m).face i).1 :=
    fun i => congrArg (Finset.erase _) (facet_vertex (n := 3) m i).symm
  rw [show SphereModel.bordism.sign (facet m) = (-1) ^ (m : ℕ) from
    orientation_sign_facet (n := 3) m, List.map_map, List.map_map]
  exact ((by decide : ∀ m top, (ports m top).map (fun r => (Finset.univ.erase
    (ends r false)).erase (ends r true)) = (if top = decide ((-1 : ℤˣ) ^ (m : ℕ) = 1) then [1, 3]
      else [2, 0]).map fun i => (Finset.univ.erase m).erase (m.succAbove i)) m top).trans
        (List.map_congr_left fun i _ => e i)

/-- The ribbons run from a coupon to the next through their triangle. -/
theorem isTowardsFace_curve {r : Fin 10} {e : Bool} {i : Fin 4}
    (he : (ends r e).succAbove i = ends r (!e)) {u : ℝ} (hu : u ∈ part e) :
    SpecialOrbifoldDatum.IsTowardsFace (SphereModel.bordism.sign (facet (ends r e))) i
      (corner (ends r e) (draw (curve r u)))
      (derivWithin (fun u => corner (ends r e) (draw (curve r u)) i) (part e) u) := by
  obtain ⟨v, hv, -, hc, -⟩ := exists_of_mem_part r hu
  have hq := corner_leg_lt (m := ends r e) i hv
  rw [he, ← hc] at hq
  have hd := derivWithin_coord_curve r e hu
  rw [← neg_one_pow_ends he, ← he] at hd
  exact ⟨hq.1, hq.2, by rw [sign_facet_sphere]; exact hd⟩

/-- The ribbons pass neither over nor under a coupon. -/
theorem isBesideCoupon_curve {r : Fin 10} {e : Bool} {i : Fin 4}
    (he : (ends r e).succAbove i = ends r (!e)) {u : ℝ} (hu : u ∈ part e) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    SpecialOrbifoldDatum.IsBesideCoupon (corner (ends r e) (draw (curve r u)))
      (corner (ends r e) (draw (square (ends r e) q)))
      (draw (curve r u) = draw (square (ends r e) q)) := by
  obtain ⟨v, hv, -, hc, -⟩ := exists_of_mem_part r hu
  have key := draw_leg_eq_of_corner_eq (m := ends r e) i hv hq
  rw [he, ← hc] at key
  exact key

/-- The ribbons are framed by the sheets of the foam. -/
theorem isFramedBySheets_curve {r : Fin 10} {e : Bool} {i : Fin 4}
    (he : (ends r e).succAbove i = ends r (!e)) {u : ℝ} (hu : u ∈ part e)
    (hpos : 0 < corner (ends r e) (draw (curve r u)) i) :
    let d := SpecialOrbifoldDatum.coordVelocity (fun j p => corner (ends r e) p j)
      (draw (curve r u))
    SpecialOrbifoldDatum.IsFramedBySheets (SphereModel.bordism.sign (facet (ends r e))) i
      (∃ c, draw (curve r u) ∈ (fun q => draw (square c q)) '' unitSquare)
      (d (deriv (fun s => draw (curve r s)) u))
      (d (fderiv ℝ draw (curve r u) fun j => tilt (ends r false) (ends r true) j)) := by
  have key := det3_curve he hu hpos
  refine ⟨?_, fun hx => ?_⟩
  · rw [sign_facet_sphere]
    exact key.1
  · rw [sign_facet_sphere]
    exact key.2 hx

/-- **A dual graph.** For every datum the 3-sphere, triangulated by the boundary of the 4-simplex,
has a dual ribbon graph; its coupons have the colours of the five tetrahedra. -/
theorem exists_isDualGraph_sphere : ∃ G, D.IsDualGraph (S := ExtendedSurface.empty)
    (S' := ExtendedSurface.empty) SphereModel.bordism G ∧
      Set.range (fun c => Arrow.mk (G.diagram.colouring.coupon c)) =
        Set.range fun m => D.tetrahedronLabel SphereModel.bordism firstOwner (facet m) := by
  have hlabel : ∀ m, ∃ f : D.T ⊗ D.T ⟶ D.T ⊗ D.T, Arrow.mk f = D.tetrahedronLabel
      SphereModel.bordism firstOwner (facet m) := fun m => by
    unfold SpecialOrbifoldDatum.tetrahedronLabel
    by_cases h : SphereModel.bordism.sign (facet m) = 1
    · exact ⟨_, (if_pos h).symm⟩
    · exact ⟨_, (if_neg h).symm⟩
  choose f hf using hlabel
  have hE : ∀ τ : OrderedTriangulation ExtendedSurface.empty.surface,
      (D.dualSurface ExtendedSurface.empty τ).marks = ∅ := fun τ =>
    Set.eq_empty_of_forall_notMem fun p _ =>
      isEmptyElim (α := ExtendedSurface.empty.surface.carrier) p.pt
  let G := graphIn (hE (EmptyModel.triangulation _)) (hE (EmptyModel.triangulation _))
    (W := BordismB.sphere 2) (diagram D.T f) contMDiff_chart injective_chart preserves_chart
  have hl : ∀ h m, D.localCoord (S := ExtendedSurface.empty) (S' := ExtendedSurface.empty)
      SphereModel.bordism G h (facet m) = fun i p => corner m p i := fun h m =>
    funext fun i => funext fun p => congrArg
      (coordinates SphereModel.bordism.toTriangulation (chart p)) (facet_vertex (n := 3) m i)
  refine ⟨G, ⟨ridge, facetEquiv 3, firstOwner, fun e => (by decide : ∀ f : Finset (Fin 5),
    f.card = 2 → f ⊆ Finset.univ.erase (if 0 ∉ f then 0 else if 1 ∉ f then 1 else 2)) e.1 e.2.2,
    fun _ => rfl, fun m => (mk_coupon_diagram D.T f m).trans (hf m),
    fun m top => ⟨(List.map_map ..).trans (map_ridge_ports m top), fun b hb => ?_⟩,
    fun h m => ?_, fun _ r u hu _ => ⟨fun j hj => coord_curve_pos r hu fun e he => ?_, ?_⟩,
    fun h r s i hi => ?_⟩,
    congrArg Set.range (funext fun m => (mk_coupon_diagram D.T f m).trans (hf m))⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hb
    cases top <;> rfl
  · have key := isAcrossTetrahedron_square m
    exact Eq.mpr (congrArg (fun l : Fin 4 → ℝ × ℝ × ℝ → ℝ =>
      SpecialOrbifoldDatum.IsAcrossTetrahedron (SphereModel.bordism.sign (facet m))
        fun i q => l i (draw (square m q))) (hl h m)) key
  · exact (by decide : ∀ r e, ends r e ∉ (Finset.univ.erase (ends r false)).erase
      (ends r true)) r e (he ▸ hj)
  · obtain ⟨e, he⟩ : ∃ e, if e then 1 / 2 ≤ u else u ≤ 1 / 2 :=
      (le_total u (1 / 2)).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
    exact ⟨facet (ends r e), (by decide : ∀ r e, (Finset.univ.erase (ends r false)).erase
      (ends r true) ⊆ Finset.univ.erase (ends r e)) r e,
      mem_simplex_facet_iff.2 ((coord_curve_eq_zero_iff r e hu).2 he)⟩
  · obtain ⟨m, rfl⟩ := (facetEquiv 3).surjective s
    obtain ⟨e, rfl, he⟩ := (by decide : ∀ m i r, (Finset.univ.erase m).erase (m.succAbove i) =
      (Finset.univ.erase (ends r false)).erase (ends r true) → ∃ e, ends r e = m ∧
        m.succAbove i = ends r (!e)) m i r ((congrArg (Finset.erase _)
          (facet_vertex (n := 3) m i)).symm.trans (congrArg Subtype.val hi))
    intro P l u hu
    have hP : P = part e := setOf_mem_facet r e
    have hl' : l = fun j u => corner (ends r e) (draw (curve r u)) j :=
      congrArg (fun l : Fin 4 → ℝ × ℝ × ℝ → ℝ => fun j u => l j (draw (curve r u)))
        (hl h (ends r e))
    rw [hP] at hu ⊢
    refine ⟨?_, fun m hm q hq => ?_, fun hpos => ?_⟩
    · rw [hl']
      exact (_root_.one_mul (derivWithin (fun u => corner (ends r e) (draw (curve r u)) i)
        (part e) u)).symm ▸ isTowardsFace_curve he hu
    · obtain rfl := (facetEquiv 3).injective hm
      exact Eq.mpr (congrArg (fun l : Fin 4 → ℝ × ℝ × ℝ → ℝ => SpecialOrbifoldDatum.IsBesideCoupon
        (fun j => l j (draw (curve r u))) (fun j => l j (draw (square (ends r e) q)))
          (draw (curve r u) = draw (square (ends r e) q))) (hl h (ends r e)))
            (isBesideCoupon_curve he hu hq)
    · have hpos' : 0 < corner (ends r e) (draw (curve r u)) i :=
        (hpos i (Finset.mem_univ i)).trans_eq (congrFun (congrFun hl' i) u)
      have key := isFramedBySheets_curve he hu hpos'
      have e := congrArg (fun l : Fin 4 → ℝ × ℝ × ℝ → ℝ =>
        SpecialOrbifoldDatum.IsFramedBySheets (SphereModel.bordism.sign (facet (ends r e))) i
          (∃ c, draw (curve r u) ∈ (fun q => draw (square c q)) '' unitSquare)
          (outward true • SpecialOrbifoldDatum.coordVelocity l (draw (curve r u))
            (deriv (fun s => draw (curve r s)) u))
          (SpecialOrbifoldDatum.coordVelocity l (draw (curve r u))
            (fderiv ℝ draw (curve r u) fun j => tilt (ends r false) (ends r true) j)))
        (hl h (ends r e))
      refine Eq.mpr e ?_
      rw [outward, if_pos rfl, one_smul]
      exact key

attribute [local instance] FrobeniusObj.instTensorUnit

/-- For `q = 2` and surface weight `2` the 3-sphere has a dual graph with five coupons, of the
colours `512`, `32`, `1/2`, `1/2` and `1/8`. -/
theorem exists_isDualGraph_line : ∃ G, (SpecialDatumSanity.pointedDatum Bicharacter.twoPow (1 : ℤ)
    (Units.mk0 2 two_ne_zero)).IsDualGraph (S := ExtendedSurface.empty)
      (S' := ExtendedSurface.empty) SphereModel.bordism G ∧
        Set.range (fun c => scalar (G.diagram.colouring.coupon c)) = {512, 32, 1 / 2, 1 / 8} := by
  obtain ⟨G, hG, hc⟩ := exists_isDualGraph_sphere
    (SpecialDatumSanity.pointedDatum Bicharacter.twoPow (1 : ℤ) (Units.mk0 2 two_ne_zero))
  refine ⟨G, hG, ?_⟩
  have h := congrArg (fun A => (fun f : Arrow _ => scalar f.hom) '' A) hc
  simp only [← Set.range_comp] at h
  refine h.trans ((congrArg Set.range (funext scalar_tetrahedronLabel_firstOwner)).trans ?_)
  ext x
  simp
  tauto

/-- **The clauses of a dual graph on a flat coupon.** In one tetrahedron the flat coupon lies across
it; a line may pass beside the coupon; the velocity of a line is that of its coordinates.  All
clauses can be met at once: the 3-sphere has a dual graph. -/
theorem isDualGraph_straight_coupon :
    (∀ ε : ℤˣ, SpecialOrbifoldDatum.IsAcrossTetrahedron ε fun i q =>
      1 / 4 + (![-1, 1, 1, -1] i * (q.1 - 1 / 2) +
        ((ε : ℤ) : ℝ) * ![1, -1, 1, -1] i * (q.2 - 1 / 2)) / 20) ∧
    SpecialOrbifoldDatum.IsBesideCoupon ![1 / 5, 3 / 10, 3 / 10, 1 / 5] (fun _ => 1 / 4) False ∧
    (∀ p v : ℝ × ℝ × ℝ, SpecialOrbifoldDatum.coordVelocity
      ![fun x => -x.1 - x.2.1 - x.2.2, fun x => x.1, fun x => x.2.1, fun x => x.2.2] p v = v) ∧
    ∃ G, (SpecialDatumSanity.pointedDatum Bicharacter.twoPow (1 : ℤ)
      (Units.mk0 2 two_ne_zero)).IsDualGraph (S := ExtendedSurface.empty)
        (S' := ExtendedSurface.empty) SphereModel.bordism G :=
  ⟨isAcrossTetrahedron_flatCoupon, isBesideCoupon_values.2, coordVelocity_linear,
    exists_isDualGraph_line.imp fun _ h => h.1⟩

/-- **The clauses of a dual graph on straight lines.** In one tetrahedron the straight line towards
a face may pass the point with the coordinate `1/10` there, framed by the front of the coupon, and
not the point with `3/10`; the barycentre of a triangle may be on its line.  All clauses can be met
at once: the 3-sphere has a dual graph. -/
theorem isDualGraph_straight_line :
    (∀ (ε : ℤˣ) (i : Fin 4),
      SpecialOrbifoldDatum.IsTowardsFace ε i (fun j => if j = i then 1 / 10 else 3 / 10)
        (((ε : ℤ) : ℝ) * (-1) ^ (i : ℕ) / 2) ∧
      SpecialOrbifoldDatum.IsFramedBySheets ε i True
        (-((ε : ℤ) : ℝ) / 2, ((ε : ℤ) : ℝ) / 2, -((ε : ℤ) : ℝ) / 2) (-1, 1, 1)) ∧
    ¬ SpecialOrbifoldDatum.IsTowardsFace 1 0 ![3 / 10, 3 / 10, 3 / 10, 1 / 10] 1 ∧
    SpecialOrbifoldDatum.IsInStar ({0, 1, 2} : Finset (Fin 4)) ![1 / 3, 1 / 3, 1 / 3, 0] ∧
    ∃ G, (SpecialDatumSanity.pointedDatum Bicharacter.twoPow (1 : ℤ)
      (Units.mk0 2 two_ne_zero)).IsDualGraph (S := ExtendedSurface.empty)
        (S' := ExtendedSurface.empty) SphereModel.bordism G :=
  ⟨fun ε i => ⟨isTowardsFace_straight ε i, (isFramedBySheets_straight ε i).1⟩,
    not_isTowardsFace_outside.1, isInStar_barycentre.1,
    exists_isDualGraph_line.imp fun _ h => h.1⟩

end Example

end DefectTQFT.DualGraphSanity

end
