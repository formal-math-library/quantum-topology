import Canon.Bordism.PositivePoint
import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.DefectTQFT.Orbifold.EmptyTriangulation
import Canon.Lemmas.DefectTQFT.Orbifold.IntervalTriangulation
import Canon.Lemmas.DefectTQFT.Orbifold.PointTriangulation
import Canon.Lemmas.DefectTQFT.Orbifold.SphereTriangulation
import Canon.Lemmas.DefectTQFT.Orbifold.SquaredTriangulation
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# Tests of ordered triangulations

The positive point has an ordered triangulation, with positive sign, and the spheres of dimension
two and three have theirs by boundaries of simplices; in the interval the incoming end comes first.
The cylinder over the empty manifold has a triangulation as a bordism. The ordered simplices of the
two ends of a triangulated bordism are ordered simplices of the bordism. Squaring the tail sums of
barycentric coordinates, a homeomorphism of each simplex that stops at its first vertex, takes
one of these triangulations with an edge out of them.
-/

noncomputable section

namespace DefectTQFT.TriangulationSanity

open scoped Manifold ContDiff
open AbstractSimplicialComplex AlgebraicTopology Simplicial Opposite CategoryTheory Module
open PointModel

attribute [local instance] PointModel.uniquePointCarrier
attribute [local instance] PointModel.uniquePointVertex
attribute [local instance] PointModel.uniquePointSimplex

/-- With one vertex the positive point has its vertex positive. -/
theorem point_sign (s : point.toTriangulation.Simplex 0) : point.sign s = 1 :=
  rfl

/-- The negative sign on the vertex of the positive point is no fundamental cycle. -/
theorem not_isFundamentalCycle_point_neg :
    ¬ Manifold.IsFundamentalCycle BordismB.point.orientation
      (pointTriangulation.signedChain fun _ : pointTriangulation.Simplex 0 => -1) :=
  PointModel.not_isFundamentalCycle_point_neg

/-- The one vertex of the positive point has, as an ordered triangulation, the positive sign. -/
theorem exists_point_sign :
    ∃ τ : OrderedTriangulation BordismB.point,
      τ.toTriangulation = pointTriangulation ∧ ∀ s, τ.sign s = 1 :=
  ⟨point, rfl, fun _ => rfl⟩

/-- The boundary of the tetrahedron orders and triangulates the 2-sphere; the triangle opposite
the `a`th vertex has the sign that the boundary of the ordered tetrahedron induces. -/
theorem exists_sphere :
    ∃ τ : OrderedTriangulation (BordismB.ClosedOrientedManifold.sphere 2),
      ∃ h : τ.toTriangulation = Manifold.sphereTriangulation 2,
        τ.toTriangulation.numVertices = 4 ∧
          ∀ a, τ.sign (h ▸ TriangulationB.simplexBoundaryB.facet a) = (-1) ^ (a : ℕ) :=
  ⟨SphereModel.surface, rfl, rfl, TriangulationB.simplexBoundaryB.orientation_sign_facet⟩

/-- The boundary of the 4-simplex triangulates the 3-sphere as a bordism between empty
surfaces, with five vertices. -/
theorem exists_sphere_bordism :
    ∃ (τ₁ τ₂ : OrderedTriangulation (BordismB.ClosedOrientedManifold.empty 2))
      (t : BordismTriangulation (BordismB.sphere 2) τ₁ τ₂), t.toTriangulation.numVertices = 5 :=
  ⟨_, _, SphereModel.bordism, rfl⟩

/-- In the edge that triangulates the cylinder over the point the incoming point is the first
vertex, at the start of the interval. -/
theorem exists_interval_start :
    ∃ (τ : OrderedTriangulation BordismB.point)
      (t : BordismTriangulation (BordismB.cylinder BordismB.point) τ τ),
      τ.toTriangulation = pointTriangulation ∧
        t.toTriangulation = IntervalModel.intervalTriangulation ∧
          ∀ v, (t.inVertex v : ℕ) = 0 :=
  ⟨point, IntervalModel.interval, rfl, rfl, fun _ => rfl⟩

/-- A homeomorphism is not enough: with an edge, no ordered triangulation stays one when the tail
sums of its barycentric coordinates are squared. -/
theorem squared_ne {m : ℕ} {X : BordismB.ClosedOrientedManifold m} (τ τ' : OrderedTriangulation X)
    (s : τ.toTriangulation.Simplex 1) : τ'.toTriangulation ≠ squared τ.toTriangulation :=
  fun h => not_isOfClass_squared τ.isOfClass s (h ▸ τ'.isOfClass)

/-- The same holds for triangulated bordisms. -/
theorem bordism_squared_ne {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    (t t' : BordismTriangulation W τ₁ τ₂) (s : t.toTriangulation.Simplex 1) :
    t'.toTriangulation ≠ squared t.toTriangulation :=
  fun h => not_isOfClass_squared t.isOfClass s (h ▸ t'.isOfClass)

/-- The cylinder over the empty manifold of dimension zero is triangulated as a bordism. -/
theorem exists_bordismTriangulation_empty :
    ∃ τ : OrderedTriangulation (BordismB.ClosedOrientedManifold.empty 0),
      Nonempty (BordismTriangulation
        (BordismB.cylinder (BordismB.ClosedOrientedManifold.empty 0)) τ τ) :=
  ⟨_, ⟨EmptyModel.cylinder _⟩⟩

/-- A triangulated bordism keeps apart, and in their order, the vertices of either end: it has at
least as many as each of them. -/
theorem numVertices_le {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    (t : BordismTriangulation W τ₁ τ₂) :
    τ₁.toTriangulation.numVertices ≤ t.toTriangulation.numVertices ∧
      τ₂.toTriangulation.numVertices ≤ t.toTriangulation.numVertices :=
  ⟨by simpa using Fintype.card_le_of_injective _ t.strictMono_inVertex.injective,
    by simpa using Fintype.card_le_of_injective _ t.strictMono_outVertex.injective⟩

/-- A map of vertices that keeps the order and the simplices takes an ordered simplex to one with
the same barycentric coordinates. -/
theorem exists_simplex_image {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {T : TriangulationB A} {T' : TriangulationB B} {f : Fin T.numVertices → Fin T'.numVertices}
    (hf : StrictMono f) (hm : ∀ s ∈ T.faces, s.image f ∈ T'.faces) {k : ℕ} (s : T.Simplex k) :
    ∃ S : T'.Simplex k, ∀ x, ∃ (y : T.complex.stdRealization) (y' : T'.complex.stdRealization),
      T.toHomeomorph y = s.toSingular x ∧ T'.toHomeomorph y' = S.toSingular x ∧
        ∀ v, y'.1 (f v) = y.1 v := by
  classical
  let S : T'.Simplex k := ⟨s.1.image f, hm _ s.2.1,
    (Finset.card_image_of_injective _ hf.injective).trans s.2.2⟩
  have hS : (S.vertex : Fin (k + 1) → _) = f ∘ s.vertex :=
    (Finset.orderEmbOfFin_unique S.2.2 (fun i => Finset.mem_image_of_mem _
      (Finset.orderEmbOfFin_mem _ _ _)) (hf.comp s.vertex.strictMono)).symm
  refine ⟨S, fun x => ⟨_, _, rfl, rfl, fun v => ?_⟩⟩
  show (stdSimplex.map S.vertex x : _ → ℝ) (f v) = (stdSimplex.map s.vertex x : _ → ℝ) v
  simp [hS, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, hf.injective.eq_iff]

/-- **The two ends keep their order**: on the boundary their ordered simplices are ordered simplices
of the bordism. -/
theorem exists_toSingular_eq_collar {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m}
    {W : BordismB X Y} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    (t : BordismTriangulation W τ₁ τ₂) (k : ℕ) :
    (∀ s : τ₁.toTriangulation.Simplex k, ∃ S : t.toTriangulation.Simplex k,
      ∀ (x : stdSimplex ℝ (Fin (k + 1))) (r : EuclideanHalfSpace 1), r.1 0 = 0 →
        S.toSingular x = W.inCollar (r, s.toSingular x)) ∧
    ∀ s : τ₂.toTriangulation.Simplex k, ∃ S : t.toTriangulation.Simplex k,
      ∀ (x : stdSimplex ℝ (Fin (k + 1))) (r : EuclideanHalfSpace 1), r.1 0 = 0 →
        S.toSingular x = W.outCollar (r, s.toSingular x) := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · obtain ⟨S, hS⟩ := exists_simplex_image t.strictMono_inVertex t.inVertex_mem s
    refine ⟨S, fun x r hr => ?_⟩
    obtain ⟨y, y', h, h', hv⟩ := hS x
    rw [← h, ← h', t.inVertex_apply y y' r hr hv]
  · obtain ⟨S, hS⟩ := exists_simplex_image t.strictMono_outVertex t.outVertex_mem s
    refine ⟨S, fun x r hr => ?_⟩
    obtain ⟨y, y', h, h', hv⟩ := hS x
    rw [← h, ← h', t.outVertex_apply y y' r hr hv]

/-- One edge is a triangulation of the cylinder over the point between two copies of the point,
with its first vertex on the incoming end. -/
theorem exists_interval :
    ∃ t : BordismTriangulation (BordismB.cylinder BordismB.point) point point,
      t.toTriangulation.numVertices = 2 ∧ ∀ v, (t.inVertex v : ℕ) = 0 ∧ (t.outVertex v : ℕ) = 1 :=
  ⟨IntervalModel.interval, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- The vertices of the source need not come first: the edge numbered from the outgoing end of the
interval triangulates the cylinder over the point as well. -/
theorem exists_interval_flipped :
    ∃ (τ : OrderedTriangulation BordismB.point)
      (t : BordismTriangulation (BordismB.cylinder BordismB.point) τ τ),
      ∃ v w, t.outVertex w < t.inVertex v :=
  ⟨point, IntervalModel.flippedInterval, (0 : Fin 1), (0 : Fin 1), Nat.zero_lt_one⟩

/-- The edge with both ends of the interval at its second vertex is no triangulated bordism: the
incoming point lies at the start of the interval, not at its end. -/
theorem not_inVertex_one (t : BordismTriangulation (BordismB.cylinder BordismB.point) point point)
    (h : t.toTriangulation = IntervalModel.intervalTriangulation) :
    ∃ v, (t.inVertex v : ℕ) ≠ 1 := by
  by_contra hall
  push Not at hall
  obtain ⟨T, hc, sg, hF, fi, fo, hi, ho, hmi, hmo, hai, hao⟩ := t
  subst h
  let y : point.toTriangulation.complex.stdRealization :=
    point.toTriangulation.toHomeomorph.symm default
  let z : Fin 2 → ℝ := Pi.single 1 1
  have hz : z ∈ (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization := by
    rw [AbstractSimplicialComplex.realization_top]
    exact single_mem_stdSimplex ℝ 1
  have h0 := hai y ⟨z, hz⟩ (Manifold.halfLineMk 0)
    ((BordismB.halfLine_coord_eq_zero_iff _).2 rfl) fun v => by
    have hv : fi v = (1 : Fin 2) := Fin.ext (hall v)
    show z (fi v) = _
    rw [show z (fi v) = 1 by rw [hv]; simp [z], realization_subsingleton y]
  replace h0 := (IntervalModel.apply_eq ⟨z, hz⟩).symm.trans h0
  have h1 : z 1 = Set.projIcc (0 : ℝ) 1 zero_le_one
      (BordismB.collarProfile (Manifold.halfLineCoord (Manifold.halfLineMk 0))) :=
    congrArg (fun p : Set.Icc (0 : ℝ) 1 × BordismB.point.carrier => (p.1 : ℝ)) h0
  rw [IntervalModel.collar_eq ((BordismB.halfLine_coord_eq_zero_iff _).2 rfl),
    Set.projIcc_left] at h1
  simp [z] at h1

/-- Nor is it one with both ends of the interval at its first vertex: the outgoing point lies at the
end of the interval. -/
theorem not_outVertex_zero (τ : OrderedTriangulation BordismB.point)
    (hτ : τ.toTriangulation = pointTriangulation)
    (t : BordismTriangulation (BordismB.cylinder BordismB.point) τ τ)
    (h : t.toTriangulation = IntervalModel.intervalTriangulation) :
    ∃ v, (t.outVertex v : ℕ) ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨P, hP, sP, hF⟩ := τ
  obtain ⟨T, hT, sT, hF', fi, fo, hi, ho, hmi, hmo, hai, hao⟩ := t
  dsimp only at hτ h
  subst hτ h
  let y : pointTriangulation.complex.stdRealization :=
    pointTriangulation.toHomeomorph.symm default
  let z : Fin 2 → ℝ := Pi.single 0 1
  have hz : z ∈ (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization := by
    rw [AbstractSimplicialComplex.realization_top]
    exact single_mem_stdSimplex ℝ 0
  have ht : (Manifold.halfLineMk 0).1 0 = 0 := (BordismB.halfLine_coord_eq_zero_iff _).2 rfl
  have h0 := hao y ⟨z, hz⟩ (Manifold.halfLineMk 0) ht fun v => by
    have hv : fo v = (0 : Fin 2) := Fin.ext (hall v)
    show z (fo v) = _
    rw [show z (fo v) = 1 by rw [hv]; simp [z], realization_subsingleton y]
  replace h0 := (IntervalModel.apply_eq ⟨z, hz⟩).symm.trans h0
  have h1 : z 1 = Set.projIcc (0 : ℝ) 1 zero_le_one
      (1 - BordismB.collarProfile (Manifold.halfLineCoord (Manifold.halfLineMk 0))) :=
    congrArg (fun p : Set.Icc (0 : ℝ) 1 × BordismB.point.carrier => (p.1 : ℝ)) h0
  rw [IntervalModel.collar_eq ht, sub_zero, Set.projIcc_right] at h1
  simp [z] at h1

/-- Every ordered triangulation of the positive point by one vertex has the positive sign. -/
theorem point_sign_forced (τ : OrderedTriangulation BordismB.point)
    (h : τ.toTriangulation = pointTriangulation) : ∀ s, τ.sign s = 1 := by
  obtain ⟨T, hc, sg, hF⟩ := τ
  dsimp only at h
  subst h
  intro s
  rcases Int.units_eq_one_or (sg s) with hs | hs
  · exact hs
  · exact absurd ((funext fun t : pointTriangulation.Simplex 0 =>
      (congrArg sg (Subsingleton.elim t s)).trans hs : sg = fun _ => -1) ▸ hF)
        not_isFundamentalCycle_point_neg

/-- In positive dimension the signs are no choice: they alone make a fundamental cycle of the
ordered simplices, so reversing one orientation reverses all of them. -/
theorem sign_forced {d : ℕ} {X : BordismB.ClosedOrientedManifold (d + 1)}
    (τ : OrderedTriangulation X) (ε : τ.toTriangulation.Simplex (d + 1) → ℤˣ)
    (h : Manifold.IsFundamentalCycle X.orientation (τ.toTriangulation.signedChain ε)) :
    ε = τ.sign :=
  τ.isOfClass.signs_unique τ.isFundamentalCycle h

/-- The opposite signs are wrong as soon as there is a top simplex. -/
theorem not_isFundamentalCycle_neg {d : ℕ} {X : BordismB.ClosedOrientedManifold (d + 1)}
    (τ : OrderedTriangulation X) (s : τ.toTriangulation.Simplex (d + 1)) :
    ¬ Manifold.IsFundamentalCycle X.orientation
      (τ.toTriangulation.signedChain fun t => -τ.sign t) := fun h => by
  have := congrFun (sign_forced τ _ h) s
  rcases Int.units_eq_one_or (τ.sign s) with e | e <;> simp [e] at this

/-- The signs of a triangulated bordism are forced as well. -/
theorem bordism_sign_forced {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    (t : BordismTriangulation W τ₁ τ₂) (ε : t.toTriangulation.Simplex (m + 1) → ℤˣ)
    (h : Manifold.IsFundamentalCycle W.orientation (t.toTriangulation.signedChain ε)) :
    ε = t.sign :=
  t.isOfClass.signs_unique t.isFundamentalCycle h

/-- The triangulations of class `C¹` of a closed manifold of positive dimension are ordered
triangulations, whatever the numbering of their vertices, each with one family of signs. -/
theorem exists_of_isOfClass {d : ℕ} (X : BordismB.ClosedOrientedManifold (d + 1))
    (T : TriangulationB X.carrier) (hT : T.IsOfClass (𝓡 (d + 1)) 1) :
    ∃ τ : OrderedTriangulation X, τ.toTriangulation = T :=
  let ⟨ε, hε⟩ := hT.exists_signedChain_isFundamentalCycle X.orientation finrank_euclideanSpace_fin
  ⟨⟨T, hT, ε, hε⟩, rfl⟩

/-- So are the smooth triangulations. -/
theorem exists_of_smooth {d : ℕ} (X : BordismB.ClosedOrientedManifold (d + 1))
    (T : TriangulationB X.carrier) (hT : T.IsOfClass (𝓡 (d + 1)) ∞) :
    ∃ τ : OrderedTriangulation X, τ.toTriangulation = T :=
  exists_of_isOfClass X T ⟨le_rfl, fun s hs => by
    obtain ⟨g, hg, hC, hinj⟩ := hT.2 s hs
    exact ⟨g, hg, hC.of_le (by simp), hinj⟩⟩

/-- Between manifolds without points the triangulated bordisms are the triangulations of class
`C¹`. -/
theorem exists_bordism_of_isOfClass {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m}
    [IsEmpty X.carrier] [IsEmpty Y.carrier] (W : BordismB X Y) (T : TriangulationB W.carrier)
    (hT : T.IsOfClass (𝓡∂ (m + 1)) 1) :
    ∃ (τ₁ : OrderedTriangulation X) (τ₂ : OrderedTriangulation Y)
      (t : BordismTriangulation W τ₁ τ₂), t.toTriangulation = T := by
  obtain ⟨ε, hε⟩ :=
    hT.exists_signedChain_isFundamentalCycle W.orientation finrank_euclideanSpace_fin
  have hX (y) : False := isEmptyElim ((EmptyModel.triangulation X).toTriangulation.toHomeomorph y)
  have hY (y) : False := isEmptyElim ((EmptyModel.triangulation Y).toTriangulation.toHomeomorph y)
  exact ⟨EmptyModel.triangulation X, EmptyModel.triangulation Y,
    ⟨T, hT, ε, hε, Fin.elim0, Fin.elim0, fun v => v.elim0, fun v => v.elim0, fun _ hs => hs.elim,
      fun _ hs => hs.elim, fun y => (hX y).elim, fun y => (hY y).elim⟩, rfl⟩

/-- The tetrahedron's boundary in the order of its corners: the triangle opposite the first
corner is positive in every such ordered triangulation of the 2-sphere. -/
theorem sphere_sign_forced (τ : OrderedTriangulation (BordismB.ClosedOrientedManifold.sphere 2))
    (h : τ.toTriangulation = Manifold.sphereTriangulation 2) (a : Fin 4) :
    τ.sign (h ▸ TriangulationB.simplexBoundaryB.facet a) = (-1) ^ (a : ℕ) := by
  obtain ⟨T, hc, sg, hF⟩ := τ
  dsimp only at h
  subst h
  exact (congrFun (sign_forced SphereModel.surface sg hF) _).trans
    (TriangulationB.simplexBoundaryB.orientation_sign_facet a)

end DefectTQFT.TriangulationSanity

end
