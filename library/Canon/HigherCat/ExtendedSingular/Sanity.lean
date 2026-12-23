import Canon.HigherCat.ExtendedSingular
import Canon.Lemmas.HigherCat.ExtendedSingular
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for the cosimplicial space of extended simplices

The induced maps of extended simplices are the affine maps which send vertices to vertices as
the monotone map prescribes; cofaces are the inclusions of coordinate hyperplanes and a
codegeneracy adds two coordinates. The standard simplices of Mathlib form a cosimplicial
subspace; the extended simplices are path connected, the extended `0`-simplex is a point and
the extended `1`-simplex a whole line, which is not compact.

The continuous maps from the extended simplices to a space `X` form the simplicial set
`ContinuousMap.yonedaPresheaf extSimplexTop X`, the extended singular complex of `X`. Its
vertices are the points of `X`, the two ends of an edge are its values at the two vertices of
the extended `1`-simplex, and two points are the ends of an edge exactly when a path joins them.
The complex is a Kan complex, it is constant for a discrete space, a point for a one-point space
and empty for the empty space; the circle has a loop that is not degenerate. The construction is
a functor with a left adjoint, it commutes with products of two spaces, and restriction to
standard simplices maps it onto the singular simplicial set of Mathlib.
-/

namespace HigherCat.ExtendedSingularSanity

open CategoryTheory Simplicial Opposite HigherBord

universe u

/-- The value of a simplex of the extended singular complex at a point of the extended
simplex. -/
def value {X : Type u} [TopologicalSpace X] {n : ℕ}
    (σ : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋n⦌) (s : ExtSimplex n) :
    X :=
  (show C(ExtSimplex n, X) from σ) s

/-- The point of the extended `2`-simplex with the given barycentric coordinates. -/
def point₂ (a b c : ℝ) (h : a + b + c = 1) : ExtSimplex 2 :=
  ⟨![a, b, c], by simpa [Fin.sum_univ_three] using h⟩

/-! ### The cosimplicial space of extended simplices -/

/-- The space of the cosimplicial space of extended simplices at `⦋l⦌` is the extended simplex
of dimension `l`, with its topology as a subspace of `ℝ^(l+1)`. -/
theorem extSimplexTop_obj (l : ℕ) : extSimplexTop.obj ⦋l⦌ = TopCat.of (ExtSimplex l) :=
  rfl

/-- The topology of the extended simplices is that of a subspace: the inclusion of
`extSimplexTop.obj ⦋l⦌` in `ℝ^(l+1)` is a topological embedding, with image the hyperplane of
coordinate sum `1`. -/
theorem extSimplexTop_obj_isEmbedding (l : ℕ) :
    Topology.IsEmbedding
        (fun s : extSimplexTop.obj ⦋l⦌ => (s : ExtSimplex l).1 : _ → Fin (l + 1) → ℝ) ∧
      Set.range (fun s : extSimplexTop.obj ⦋l⦌ => (s : ExtSimplex l).1 : _ → Fin (l + 1) → ℝ) =
        {x | ∑ i, x i = 1} :=
  ⟨Topology.IsEmbedding.subtypeVal, Subtype.range_coe⟩

/-- The map induced by a monotone map `f` sends the `i`-th vertex to the `f i`-th vertex. -/
theorem extSimplexTop_map_vertex {m l : ℕ} (f : ⦋m⦌ ⟶ ⦋l⦌) (i : Fin (m + 1)) :
    extSimplexTop.map f (ExtSimplex.vertex i) = ExtSimplex.vertex (f.toOrderHom i) :=
  ExtSimplex.map_vertex _ i

/-- The induced maps are affine: they carry the point `t x + (1 - t) y` of the line through two
points `x` and `y` to the corresponding point of the line through their images. With the
values at the vertices this determines them. -/
theorem extSimplexTop_map_affine {m l : ℕ} (f : ⦋m⦌ ⟶ ⦋l⦌) (t : ℝ) (x y z : ExtSimplex m)
    (hz : z.1 = t • x.1 + (1 - t) • y.1) :
    (extSimplexTop.map f z : ExtSimplex l).1 =
      t • (extSimplexTop.map f x : ExtSimplex l).1 +
        (1 - t) • (extSimplexTop.map f y : ExtSimplex l).1 := by
  show ExtSimplex.pushforward _ z.1 =
    t • ExtSimplex.pushforward _ x.1 + (1 - t) • ExtSimplex.pushforward _ y.1
  rw [hz, map_add, map_smul, map_smul]

/-- The coface map of index `j` is the inclusion of the hyperplane on which the `j`-th
coordinate vanishes: it keeps the other coordinates, in their order. -/
theorem extSimplexTop_map_δ {l : ℕ} (j : Fin (l + 2)) (s : ExtSimplex l) :
    (extSimplexTop.map (SimplexCategory.δ j) s : ExtSimplex (l + 1)).1 j = 0 ∧
      ∀ i : Fin (l + 1),
        (extSimplexTop.map (SimplexCategory.δ j) s : ExtSimplex (l + 1)).1 (j.succAbove i) =
          s.1 i :=
  ⟨ExtSimplex.map_succAbove_val_self j s, ExtSimplex.map_succAbove_val_succAbove j s⟩

/-- The codegeneracy map of index `0` from the extended `2`-simplex to the extended `1`-simplex
adds the first two coordinates: the point `(a, b, c)` goes to `(a + b, c)`. -/
theorem extSimplexTop_map_σ_zero (a b c : ℝ) (h : a + b + c = 1) :
    (extSimplexTop.map (SimplexCategory.σ (0 : Fin 2)) (point₂ a b c h) : ExtSimplex 1).1 =
      ![a + b, c] := by
  show ExtSimplex.pushforward _ (point₂ a b c h).1 = _
  funext i
  rw [ExtSimplex.pushforward_apply]
  fin_cases i <;>
    simp [Finset.sum_filter, Fin.sum_univ_three, point₂, SimplexCategory.σ, Fin.predAbove]

/-- On the points of the standard simplex the induced maps are those of the cosimplicial space
of standard simplices of Mathlib: the standard simplices form a cosimplicial subspace. -/
theorem extSimplexTop_map_stdSimplex {m l : ℕ} (f : ⦋m⦌ ⟶ ⦋l⦌)
    (x : stdSimplex ℝ (Fin (m + 1))) :
    (extSimplexTop.map f (⟨x.1, x.2.2⟩ : ExtSimplex m) : ExtSimplex l).1 =
      (SimplexCategory.toTop₀.map f x : stdSimplex ℝ (Fin (l + 1))).1 :=
  congrArg Subtype.val (ExtSimplex.map_ofStdSimplex (⇑f.toOrderHom) x)

/-- The extended `0`-simplex is a point. -/
theorem extSimplexTop_obj_zero (s t : extSimplexTop.obj ⦋0⦌) : s = t :=
  (ExtSimplex.eq_vertex_zero s).trans (ExtSimplex.eq_vertex_zero t).symm

/-- The extended simplices are path connected: they are convex subsets of `ℝ^(l+1)`. -/
theorem extSimplexTop_obj_pathConnected (l : ℕ) : PathConnectedSpace (extSimplexTop.obj ⦋l⦌) :=
  ExtSimplex.pathConnectedSpace l

/-- The extended `1`-simplex is a line and not a segment: its second coordinate takes every
real value, while on the standard simplex it stays between `0` and `1`. -/
theorem extSimplexTop_obj_one_coordinate_surjective :
    Function.Surjective fun s : extSimplexTop.obj ⦋1⦌ => (s : ExtSimplex 1).1 1 := fun t =>
  ⟨ExtSimplex.edgePoint t, by simp [ExtSimplex.edgePoint]⟩

/-- The extended `1`-simplex is not compact: it is a line, while the standard `1`-simplex is a
segment. -/
theorem extSimplexTop_obj_one_not_compactSpace : ¬ CompactSpace (extSimplexTop.obj ⦋1⦌) := by
  intro h
  have hc : Continuous fun s : extSimplexTop.obj ⦋1⦌ => (s : ExtSimplex 1).1 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  have h1 : IsCompact (Set.univ : Set ℝ) := by
    rw [← extSimplexTop_obj_one_coordinate_surjective.range_eq]
    exact isCompact_range hc
  exact noncompact_univ ℝ h1

/-! ### Vertices, faces and degeneracies -/

/-- Evaluation at the only point of the extended `0`-simplex is a bijection from the vertices of
the extended singular complex of a space to the points of the space. -/
theorem vertex_value_bijective (X : Type u) [TopologicalSpace X] :
    Function.Bijective fun σ : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋0⦌ => value σ
        (ExtSimplex.vertex 0) :=
  (extSing.vertexEquiv X).bijective

/-- The face of index one of an edge is the vertex at which the edge starts: its value at the
vertex `0` of the extended `1`-simplex. -/
theorem face_one_edge (X : Type u) [TopologicalSpace X]
    (σ : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋1⦌)
    (s : ExtSimplex 0) :
    value (SimplicialObject.δ (ContinuousMap.yonedaPresheaf extSimplexTop X) (1 : Fin 2) σ) s =
        value σ (ExtSimplex.vertex 0) :=
  congrArg (fun τ : C(ExtSimplex 0, X) => τ s) (extSing_δ_one_edge σ)

/-- The face of index zero of an edge is the vertex at which the edge ends: its value at the
vertex `1` of the extended `1`-simplex. -/
theorem face_zero_edge (X : Type u) [TopologicalSpace X]
    (σ : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋1⦌)
    (s : ExtSimplex 0) :
    value (SimplicialObject.δ (ContinuousMap.yonedaPresheaf extSimplexTop X) (0 : Fin 2) σ) s =
        value σ (ExtSimplex.vertex 1) :=
  congrArg (fun τ : C(ExtSimplex 0, X) => τ s) (extSing_δ_zero_edge σ)

/-- The faces of a `2`-simplex are its restrictions to the three coordinate lines: the face of
index `j`, at the point with coordinates `(1 - t, t)`, is the value at the point whose `j`-th
coordinate vanishes and whose two other coordinates are `1 - t` and `t`, in this order. -/
theorem face_two_simplex (X : Type u) [TopologicalSpace X]
    (σ : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋2⦌) (t : ℝ) :
    value (SimplicialObject.δ (ContinuousMap.yonedaPresheaf extSimplexTop X) (0 : Fin 3) σ)
        (ExtSimplex.edgePoint t) =
        value σ (point₂ 0 (1 - t) t (by ring)) ∧
      value (SimplicialObject.δ (ContinuousMap.yonedaPresheaf extSimplexTop X) (1 : Fin 3) σ)
          (ExtSimplex.edgePoint t) =
        value σ (point₂ (1 - t) 0 t (by ring)) ∧
      value (SimplicialObject.δ (ContinuousMap.yonedaPresheaf extSimplexTop X) (2 : Fin 3) σ)
          (ExtSimplex.edgePoint t) =
        value σ (point₂ (1 - t) t 0 (by ring)) := by
  have key : ∀ (j : Fin 3) (p : ExtSimplex 2),
      (∀ i : Fin 3, (ExtSimplex.map j.succAbove (ExtSimplex.edgePoint t)).1 i = p.1 i) →
      value (SimplicialObject.δ (ContinuousMap.yonedaPresheaf extSimplexTop X) j σ)
          (ExtSimplex.edgePoint t) = value σ p := fun j p h =>
    congrArg (value σ) (ExtSimplex.ext (funext h))
  refine ⟨key 0 _ ?_, key 1 _ ?_, key 2 _ ?_⟩ <;>
  · intro i
    rw [ExtSimplex.map_val, ExtSimplex.pushforward_apply]
    fin_cases i <;>
      simp [Finset.sum_filter, Fin.sum_univ_two, Fin.succAbove, ExtSimplex.edgePoint, point₂,
        Fin.lt_def]

/-- The degenerate edge on a vertex is constant: its value at every point is the value of the
vertex. -/
theorem degeneracy_vertex (X : Type u) [TopologicalSpace X]
    (σ : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋0⦌)
    (s : ExtSimplex 1) :
    value (SimplicialObject.σ (ContinuousMap.yonedaPresheaf extSimplexTop X) (0 : Fin 1) σ) s =
        value σ (ExtSimplex.vertex 0) :=
  congrArg (value σ) (ExtSimplex.eq_vertex_zero _)

/-! ### Paths and the horn-filling property -/

/-- Two points of a space are the two ends of an edge of its extended singular complex exactly
when they are joined by a path. -/
theorem exists_edge_iff_joined (X : Type u) [TopologicalSpace X] (x y : X) :
    (∃ σ : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋1⦌, value σ (ExtSimplex.vertex 0) = x ∧
      value σ (ExtSimplex.vertex 1) = y) ↔ Joined x y :=
  extSing.exists_edge_iff_joined x y

/-- The extended singular complex of a space is a Kan complex. -/
theorem kanComplex (X : Type u) [TopologicalSpace X] : SSet.KanComplex
    (ContinuousMap.yonedaPresheaf extSimplexTop X) :=
  inferInstance

/-! ### Examples -/

/-- Every simplex of the extended singular complex of a discrete space is constant. -/
theorem value_eq_of_discrete (X : Type u) [TopologicalSpace X] [DiscreteTopology X] (n : ℕ)
    (σ : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋n⦌) (s t : ExtSimplex n) : value σ s =
        value σ t :=
  ExtSimplex.apply_eq_of_discrete (show C(ExtSimplex n, X) from σ) s t

/-- The real line has an edge from `0` to `1`, which is therefore not constant. -/
theorem real_edge :
    ∃ σ : (ContinuousMap.yonedaPresheaf extSimplexTop ℝ) _⦋1⦌, value σ (ExtSimplex.vertex 0) = 0 ∧
      value σ (ExtSimplex.vertex 1) = 1 :=
  (exists_edge_iff_joined ℝ 0 1).2 (PathConnectedSpace.joined 0 1)

/-- The extended singular complex of the two-point discrete space has no edge from one point to
the other. -/
theorem bool_no_edge :
    ¬ ∃ σ : (ContinuousMap.yonedaPresheaf extSimplexTop Bool) _⦋1⦌, value σ (ExtSimplex.vertex 0) =
        false ∧
      value σ (ExtSimplex.vertex 1) = true := by
  rintro ⟨σ, h0, h1⟩
  have h := value_eq_of_discrete Bool 1 σ (ExtSimplex.vertex 0) (ExtSimplex.vertex 1)
  rw [h0, h1] at h
  exact Bool.false_ne_true h

/-- The circle has a loop, an edge with both ends at the point `1`, which is not degenerate: at
the middle of the extended `1`-simplex its value is not `1`. -/
theorem circle_loop :
    ∃ σ : (ContinuousMap.yonedaPresheaf extSimplexTop Circle) _⦋1⦌, value σ (ExtSimplex.vertex 0) =
        1 ∧
      value σ (ExtSimplex.vertex 1) = 1 ∧ value σ (ExtSimplex.edgePoint (1 / 2)) ≠ 1 := by
  let σ : C(ExtSimplex 1, Circle) :=
    ⟨fun s => Circle.exp (2 * Real.pi * s.1 1),
      Circle.exp.continuous.comp
        (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩
  refine ⟨σ, ?_, ?_, ?_⟩
  · show Circle.exp (2 * Real.pi * (ExtSimplex.vertex (0 : Fin 2)).1 1) = 1
    simp [ExtSimplex.vertex]
  · show Circle.exp (2 * Real.pi * (ExtSimplex.vertex (1 : Fin 2)).1 1) = 1
    simp [ExtSimplex.vertex]
  · show Circle.exp (2 * Real.pi * (ExtSimplex.edgePoint (1 / 2)).1 1) ≠ 1
    rw [Ne, Circle.exp_eq_one]
    rintro ⟨n, hn⟩
    have h2 : (ExtSimplex.edgePoint (1 / 2)).1 1 = 1 / 2 := by simp [ExtSimplex.edgePoint]
    rw [h2] at hn
    have hpi := Real.pi_pos
    have h3 : (1 : ℝ) = 2 * n := by
      have : Real.pi * 1 = Real.pi * (2 * n) := by linarith
      exact mul_left_cancel₀ hpi.ne' this
    have h4 : (1 : ℤ) = 2 * n := by exact_mod_cast h3
    omega

/-- The extended singular complex of a one-point space has exactly one simplex in each
dimension. -/
theorem punit_simplex_unique (n : ℕ)
    (σ τ : (ContinuousMap.yonedaPresheaf extSimplexTop PUnit.{u + 1}) _⦋n⦌) : σ = τ :=
  ContinuousMap.ext fun _ => rfl

/-- The extended singular complex of the empty space has no simplices. -/
theorem pempty_simplex_isEmpty (n : ℕ) : IsEmpty
    ((ContinuousMap.yonedaPresheaf extSimplexTop PEmpty.{u + 1}) _⦋n⦌) :=
  ⟨fun σ => PEmpty.elim (value σ (ExtSimplex.vertex 0))⟩

/-! ### Functoriality and the singular simplicial set of Mathlib -/

/-- The map induced by a continuous map composes simplices with it. -/
theorem map_value {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    (σ : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋n⦌) (s : ExtSimplex n) :
    value ((extSing.map f).app (op ⦋n⦌) σ) s = f (value σ s) :=
  rfl

/-- The induced maps are functorial. -/
theorem map_id_comp {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    extSing.map (ContinuousMap.id X) = 𝟙 (ContinuousMap.yonedaPresheaf extSimplexTop X) ∧
      extSing.map (g.comp f) = extSing.map f ≫ extSing.map g :=
  ⟨extSing.map_id, extSing.map_comp f g⟩

/-- The functor of extended singular complexes has the extended singular complex as its value
on a space and the induced map as its value on a continuous map. -/
theorem functor_obj_map {X Y : TopCat.{u}} (f : X ⟶ Y) :
    extSing.functor.obj X = ContinuousMap.yonedaPresheaf extSimplexTop X ∧ extSing.functor.map f =
        extSing.map f.hom :=
  ⟨rfl, rfl⟩

/-- The functor of extended singular complexes has a left adjoint. -/
theorem functor_isRightAdjoint : extSing.functor.{u}.IsRightAdjoint :=
  inferInstance

/-- The extended singular complex commutes with products of two spaces: the map to the product
of the extended singular complexes of the factors induced by the two projections is an
isomorphism. -/
theorem prod_lift_isIso (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    IsIso (CartesianMonoidalCategory.lift
      (extSing.map (ContinuousMap.fst : C(X × Y, X)))
      (extSing.map (ContinuousMap.snd : C(X × Y, Y)))) :=
  (extSing.prodIso X Y).isIso_hom

/-- Restriction to the standard simplex is a map onto the singular simplicial set of Mathlib in
every dimension, and the restriction of a simplex has the same values on the standard simplex. -/
theorem toSing_surjective (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Function.Surjective ((extSing.toSing X).app (op ⦋n⦌)) ∧
      ∀ (σ : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋n⦌) (x : stdSimplex ℝ (Fin (n + 1))),
        (TopCat.of X).toSSetObjEquiv (op ⦋n⦌) ((extSing.toSing X).app (op ⦋n⦌) σ) x =
          value σ (ExtSimplex.ofStdSimplex x) :=
  ⟨extSing.toSing_app_surjective X (op ⦋n⦌), fun σ x => extSing.toSing_app_apply (op ⦋n⦌) σ x⟩

end HigherCat.ExtendedSingularSanity
