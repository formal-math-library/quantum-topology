/-
The flat colouring of a principal bundle over a triangulated space with points over the vertices.
-/
import Canon.FiniteGauge.StateSum
import Canon.Triangulation.FundamentalClass
import Canon.FiniteGauge.PrincipalBundle
import Canon.Lemmas.Covering.EdgeHolonomy
import Canon.Lemmas.Covering.SimplicialEdgeValue
import Canon.Lemmas.FiniteGauge.FramedCount

/-!
# The flat colouring of a framed principal bundle over a triangulated space

Let `T` be a triangulation of a space `X` and `P` a principal `Γ`-bundle over `X` with a chosen
point over every vertex of `T`.  Lifting the edges of `T` gives a flat `Γ`-colouring of `T`.

* `TriangulationB.Simplex.edge_vertex_zero`, `TriangulationB.Simplex.edge_vertex_one`: the
  vertices of an edge of a simplex; `TriangulationB.FlatColouring.instFinite`: finitely many flat
  colourings by a finite group; `TriangulationB.exists_joined_vertex`: every point can be joined
  to a vertex.
* `FiniteGauge.PrincipalBundleB.colouring`: the flat colouring of a bundle with chosen points
  over the vertices.
* `FiniteGauge.PrincipalBundleB.colouring_eq_of_hom`: morphisms of bundles that respect the
  chosen points preserve it.
* `FiniteGauge.PrincipalBundleB.exists_hom_of_colouring_eq`: two bundles with chosen points and
  the same colouring are related by a morphism respecting the chosen points.
* `FiniteGauge.PrincipalBundleB.exists_section_edgeValue_eq_colouring`: the colouring gives the
  edge values, on the simplices of `T`, of the path transport of the bundle relative to suitable
  points over all points of `X`.
-/

open CategoryTheory Simplicial Opposite MulOpposite

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The ordered vertices of a `1`-simplex with vertex set `{i, j}`, `i < j`, are `i` and `j`. -/
theorem Simplex.vertex_eq_of_eq_pair (e : T.Simplex 1) {i j : Fin T.numVertices} (hij : i < j)
    (he : e.1 = {i, j}) : e.vertex 0 = i ∧ e.vertex 1 = j := by
  have h := Finset.orderEmbOfFin_unique (s := e.1) e.2.2 (f := ![i, j])
    (fun x => by
      rw [he]
      fin_cases x
      · exact Finset.mem_insert_self i {j}
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    (fun a b hab => by
      fin_cases a <;> fin_cases b
      · exact absurd hab (by decide)
      · exact hij
      · exact absurd hab (by decide)
      · exact absurd hab (by decide))
  exact ⟨(congrFun h 0).symm, (congrFun h 1).symm⟩

/-- The first vertex of the edge of a simplex from its `i`-th to its `j`-th vertex. -/
theorem Simplex.edge_vertex_zero {d : ℕ} (s : T.Simplex d) (i j : Fin (d + 1)) (h : i < j) :
    (s.edge i j h).vertex 0 = s.vertex i :=
  ((s.edge i j h).vertex_eq_of_eq_pair (s.vertex.strictMono h) rfl).1

/-- The second vertex of the edge of a simplex from its `i`-th to its `j`-th vertex. -/
theorem Simplex.edge_vertex_one {d : ℕ} (s : T.Simplex d) (i j : Fin (d + 1)) (h : i < j) :
    (s.edge i j h).vertex 1 = s.vertex j :=
  ((s.edge i j h).vertex_eq_of_eq_pair (s.vertex.strictMono h) rfl).2

/-- On a triangle with vertices `a < b < c` the colours of a flat colouring satisfy
`g_ab * g_bc = g_ac`. -/
theorem FlatColouring.flat {G : Type*} [Group G] (g : T.FlatColouring G) (s : T.Simplex 2) :
    g (s.edge 0 1 (by decide)) * g (s.edge 1 2 (by decide)) = g (s.edge 0 2 (by decide)) :=
  g.2 s

/-- Two flat colourings with the same colours are equal. -/
theorem FlatColouring.ext' {G : Type*} [Group G] {g g' : T.FlatColouring G}
    (h : ∀ e, g e = g' e) : g = g' := by
  obtain ⟨f, _⟩ := g
  obtain ⟨f', _⟩ := g'
  have : f = f' := funext h
  subst this
  rfl

/-- A triangulation has finitely many flat colourings by a finite group. -/
instance FlatColouring.instFinite {G : Type*} [Group G] [Finite G] :
    Finite (T.FlatColouring G) :=
  Finite.of_injective (fun g : T.FlatColouring G => g.1) fun _ _ h =>
    FlatColouring.ext' (congrFun h)

/-- Every point of a triangulated space can be joined to a vertex of the triangulation. -/
theorem exists_joined_vertex (T : TriangulationB X) (x : X) :
    ∃ i, Joined (T.toHomeomorph (T.complex.vertex i)) x := by
  obtain ⟨i, hi⟩ := T.complex.exists_mem_openStar (T.toHomeomorph.symm x)
  refine ⟨i, ?_⟩
  have hx : T.toHomeomorph (T.toHomeomorph.symm x) = x := T.toHomeomorph.apply_symm_apply x
  rw [← hx]
  exact ⟨(T.complex.linePath (T.complex.vertex i) (T.toHomeomorph.symm x)
    (T.complex.lineMap_vertex_mem_realization' hi)).map T.toHomeomorph.continuous⟩

end TriangulationB

universe u v

namespace FiniteGauge

namespace PrincipalBundleB

open AbstractSimplicialComplex SingularSimplex

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] (T : TriangulationB X)

/-- A principal bundle over a triangulated space, read as a quotient covering map of the
realisation of the complex of the triangulation. -/
theorem isQuotientCoveringMap_realization (P : PrincipalBundleB Γ X) :
    IsQuotientCoveringMap (T.toHomeomorph.symm ∘ P.proj) Γᵐᵒᵖ :=
  P.isQuotientCoveringMap.homeomorph_comp T.toHomeomorph.symm

/-- Points of a bundle over the vertices of a triangulation, as points over the vertices of the
realisation. -/
def vertexFraming (P : PrincipalBundleB Γ X)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) (i : Fin T.numVertices) :
    (T.toHomeomorph.symm ∘ P.proj) ⁻¹' {T.complex.vertex i} :=
  ⟨t i, by
    have h : P.proj (t i) = T.toHomeomorph (T.complex.vertex i) := (t i).2
    change T.toHomeomorph.symm (P.proj (t i)) = T.complex.vertex i
    rw [h, Homeomorph.symm_apply_apply]⟩

/-- The flat colouring of a principal `Γ`-bundle over a triangulated space with chosen points
`t i` over the vertices: the colour of the edge from `i` to `j`, `i < j`, is the element `g` of
`Γ` such that the lift of the edge starting at `t i` ends at `t j` moved by `g`, the group
acting on the right. -/
noncomputable def colouring (P : PrincipalBundleB Γ X)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) : T.FlatColouring Γ where
  val e := (unop (T.complex.edgeHolonomy (P.isQuotientCoveringMap_realization T)
    (P.vertexFraming T t) (e.vertex 0) (e.vertex 1)))⁻¹
  property s := by
    beta_reduce
    rw [s.edge_vertex_zero, s.edge_vertex_one, s.edge_vertex_zero, s.edge_vertex_one,
      s.edge_vertex_zero, s.edge_vertex_one]
    have h := T.complex.edgeHolonomy_mul (P.isQuotientCoveringMap_realization T)
      (P.vertexFraming T t) s.2.1 (Finset.orderEmbOfFin_mem s.1 s.2.2 0)
      (Finset.orderEmbOfFin_mem s.1 s.2.2 1) (Finset.orderEmbOfFin_mem s.1 s.2.2 2)
    change _ = (unop (T.complex.edgeHolonomy (P.isQuotientCoveringMap_realization T)
      (P.vertexFraming T t) (s.vertex 0) (s.vertex 2)))⁻¹
    change T.complex.edgeHolonomy _ _ (s.vertex 0) (s.vertex 1) *
      T.complex.edgeHolonomy _ _ (s.vertex 1) (s.vertex 2) =
        T.complex.edgeHolonomy _ _ (s.vertex 0) (s.vertex 2) at h
    rw [← h, unop_mul, mul_inv_rev]

/-- The colour of an edge, in terms of its two vertices. -/
theorem colouring_apply (P : PrincipalBundleB Γ X)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) (e : T.Simplex 1) :
    P.colouring T t e = (unop (T.complex.edgeHolonomy (P.isQuotientCoveringMap_realization T)
      (P.vertexFraming T t) (e.vertex 0) (e.vertex 1)))⁻¹ :=
  rfl

/-- A morphism of principal bundles that carries chosen points over the vertices to chosen
points preserves the flat colouring. -/
theorem colouring_eq_of_hom {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)})
    (t' : ∀ i, Q.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)})
    (h : ∀ i, f.toFun (t i) = t' i) : Q.colouring T t' = P.colouring T t := by
  refine TriangulationB.FlatColouring.ext' fun e => ?_
  rw [colouring_apply, colouring_apply,
    T.complex.edgeHolonomy_eq_of_map (P.isQuotientCoveringMap_realization T)
      (Q.isQuotientCoveringMap_realization T) f.continuous_toFun
      (fun a => congrArg T.toHomeomorph.symm (f.proj_toFun a)) f.map_smul'
      (P.vertexFraming T t) (Q.vertexFraming T t') h]

/-- Two principal bundles over a triangulated space with chosen points over the vertices and
the same flat colouring are related by a morphism that carries the chosen points to the chosen
points. -/
theorem exists_hom_of_colouring_eq (P Q : PrincipalBundleB Γ X)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)})
    (t' : ∀ i, Q.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)})
    (h : P.colouring T t = Q.colouring T t') : ∃ f : P ⟶ Q, ∀ i, f.toFun (t i) = t' i := by
  obtain ⟨φ, hφ, hφp, hφG, hφs⟩ := T.complex.exists_isHomeomorph_of_edgeHolonomy_eq_of_lt
    (P.isQuotientCoveringMap_realization T) (Q.isQuotientCoveringMap_realization T)
    (P.vertexFraming T t) (Q.vertexFraming T t') (by
      intro i j hij hface
      let e : T.Simplex 1 := ⟨{i, j}, hface, Finset.card_pair hij.ne⟩
      obtain ⟨h0, h1⟩ := e.vertex_eq_of_eq_pair hij rfl
      have he := congrArg (fun g : T.FlatColouring Γ => g e) h
      simp only [colouring_apply, h0, h1, inv_inj] at he
      exact unop_injective he)
  exact ⟨⟨φ, hφ.continuous, hφG, fun a => T.toHomeomorph.symm.injective (hφp a)⟩, hφs⟩

/-- For a principal bundle over a triangulated space with chosen points over the vertices,
there are points over all points of the base, extending the chosen ones, whose path transport,
read in `Γ`, takes on the edges of every simplex of the triangulation the colours of the flat
colouring. -/
theorem exists_section_edgeValue_eq_colouring (P : PrincipalBundleB Γ X)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :
    ∃ S : ∀ x, P.proj ⁻¹' {x},
      (∀ i, (S (T.toHomeomorph (T.complex.vertex i)) : P.TotalSpace) = t i) ∧
      ∀ {d : ℕ} (s : T.Simplex d) (a b : Fin (d + 1)) (hab : a < b),
        ((P.isQuotientCoveringMap.pathTransport S).map
            (MulEquiv.inv' Γ).symm.toMonoidHom).edgeValue s.toSSet a b =
          P.colouring T t (s.edge a b hab) := by
  obtain ⟨S, hS, hval⟩ := T.complex.exists_section_edgeValue_eq_edgeHolonomy
    P.isQuotientCoveringMap T.toHomeomorph.symm (P.vertexFraming T t)
  refine ⟨S, hS, fun {d} s a b hab => ?_⟩
  rw [PathTransport.edgeValue_map, colouring_apply, s.edge_vertex_zero, s.edge_vertex_one,
    hval s.vertex s.toSSet (fun z => ?_) a b]
  · rfl
  · change ((T.toHomeomorph.symm (toMap (ofMap s.toSingular) z) : T.complex.stdRealization) :
      Fin T.numVertices → ℝ) = _
    rw [toMap_ofMap]
    change ((T.toHomeomorph.symm (T.toHomeomorph _) : T.complex.stdRealization) :
      Fin T.numVertices → ℝ) = _
    rw [Homeomorph.symm_apply_apply]

end PrincipalBundleB

end FiniteGauge
