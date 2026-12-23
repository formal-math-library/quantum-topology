/-
Edge values of the path transport of a covering of a simplicial complex on affine simplices.
-/
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.Covering.SimplicialUniqueness

/-!
# Edge values on affine simplices of a simplicial complex

For a quotient covering map of the realisation of a finite simplicial complex with chosen points
over the vertices, the path transport relative to points over all points that extend the chosen
ones takes, on the edges of an affine singular simplex whose vertices are vertices of the
complex, the edge holonomies of the chosen points.  Hence the singular `3`-cochain of the
transport and a function `ω` of three group elements takes on such a simplex the value of `ω`
at the edge holonomies `01`, `12`, `23`.

* `SingularSimplex.coe_map_stdVertexPath`: straight paths between vertices of the standard
  simplex go to straight segments.
* `AbstractSimplicialComplex.edgeValue_pathTransport_sectionOfVertices`: edge values are edge
  holonomies.
* `AbstractSimplicialComplex.cochain₃_pathTransport_sectionOfVertices`: the value of the
  `3`-cochain on an affine simplex.
* `IsQuotientCoveringMap.pathTransport_homeomorph_comp`: composing a covering with a
  homeomorphism of the base does not change path transports.
* `AbstractSimplicialComplex.exists_section_edgeValue_eq_edgeHolonomy`: the same for a covering
  of a space triangulated by the complex.
-/

open CategoryTheory Simplicial Opposite Set unitInterval

universe u

namespace SingularSimplex

/-- The coordinates of a point of the unit interval read in the standard `1`-simplex. -/
theorem coe_stdSimplexHomeomorphUnitInterval_symm (t : I) :
    ((stdSimplexHomeomorphUnitInterval.symm t : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) =
      (1 - (t : ℝ)) • Pi.single 0 1 + (t : ℝ) • Pi.single 1 1 := by
  funext k
  fin_cases k
  · change 1 - (t : ℝ) = _
    simp
  · change (t : ℝ) = _
    simp

/-- The image of the straight path between two vertices of the standard simplex under the map
of standard simplices induced by a map of vertices is the straight segment between the images
of the two vertices. -/
theorem coe_map_stdVertexPath {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Fin (n + 1) → ι) (a b : Fin (n + 1)) (t : I) :
    ((stdSimplex.map e (stdVertexPath a b t) : stdSimplex ℝ ι) : ι → ℝ) =
      (1 - (t : ℝ)) • Pi.single (e a) 1 + (t : ℝ) • Pi.single (e b) 1 := by
  change ((stdSimplex.map e (stdSimplex.map ![a, b] (stdSimplexHomeomorphUnitInterval.symm t)) :
    stdSimplex ℝ ι) : ι → ℝ) = _
  rw [stdSimplex.map_comp_apply, stdSimplex.map_coe, coe_stdSimplexHomeomorphUnitInterval_symm,
    map_add, map_smul, map_smul, FunOnFinite.linearMap_piSingle, FunOnFinite.linearMap_piSingle]
  rfl

end SingularSimplex

namespace AbstractSimplicialComplex

open SingularSimplex

variable {ι : Type u} [Fintype ι] (K : AbstractSimplicialComplex ι) {G : Type*} [Group G]
  {E : Type*} [TopologicalSpace E] [MulAction G E] {p : E → K.stdRealization}

/-- A singular simplex of the realisation that is affine with vertices at the vertices `e a` of
the complex has its own vertices there. -/
theorem toMap_vertex_eq_vertex {n : ℕ} (e : Fin (n + 1) → ι)
    (c : (TopCat.toSSet.obj (TopCat.of K.stdRealization)) _⦋n⦌)
    (hc : ∀ z, (toMap c z : ι → ℝ) = stdSimplex.map e z) (a : Fin (n + 1)) :
    toMap c (stdSimplex.vertex a) = K.vertex (e a) := by
  classical
  refine Subtype.ext ?_
  rw [hc, stdSimplex.map_vertex, coe_vertex]
  rfl

/-- The edge values of the path transport of a quotient covering map of the realisation,
relative to points over all points that extend chosen points over the vertices, on an affine
singular simplex with vertices at vertices of the complex: they are the edge holonomies of the
chosen points. -/
theorem edgeValue_pathTransport_sectionOfVertices (hp : IsQuotientCoveringMap p G)
    (s : ∀ i, p ⁻¹' {K.vertex i}) (v : K.stdRealization → ι) (hv : ∀ x, x ∈ K.openStarB (v x))
    {n : ℕ} (e : Fin (n + 1) → ι) (c : (TopCat.toSSet.obj (TopCat.of K.stdRealization)) _⦋n⦌)
    (hc : ∀ z, (toMap c z : ι → ℝ) = stdSimplex.map e z) (a b : Fin (n + 1)) :
    (hp.pathTransport (K.sectionOfVertices hp s v hv)).edgeValue c a b =
      K.edgeHolonomy hp s (e a) (e b) := by
  classical
  set S := K.sectionOfVertices hp s v hv with hS
  have hSv : ∀ i, S (K.vertex i) = s i := K.sectionOfVertices_vertex hp s v hv
  have hpt : ∀ t : I, (toMap c (stdVertexPath a b t) : ι → ℝ) =
      (1 - (t : ℝ)) • (K.vertex (e a) : ι → ℝ) + (t : ℝ) • (K.vertex (e b) : ι → ℝ) := by
    intro t
    rw [hc, coe_map_stdVertexPath, coe_vertex, coe_vertex]
  have hseg : ∀ t : I, (1 - (t : ℝ)) • (K.vertex (e a) : ι → ℝ) +
      (t : ℝ) • (K.vertex (e b) : ι → ℝ) ∈ K.stdRealization := fun t => by
    rw [← hpt t]
    exact (toMap c (stdVertexPath a b t)).2
  have hpath : vertexPath c a b =
      (K.linePath (K.vertex (e a)) (K.vertex (e b)) hseg).cast
        (K.toMap_vertex_eq_vertex e c hc a) (K.toMap_vertex_eq_vertex e c hc b) := by
    ext t : 2
    exact Subtype.ext (hpt t)
  rw [PathTransport.edgeValue, hpath, PathTransport.map_cast]
  change hp.fiberEquivGroup (S (K.vertex (e b)))
    (hp.isCoveringMap.monodromy _ (S (K.vertex (e a)))) = _
  rw [hSv (e b), hSv (e a), edgeHolonomy, dif_pos hseg]

/-- The singular `3`-cochain of the path transport of a quotient covering map of the
realisation, relative to points over all points that extend chosen points over the vertices,
takes on an affine singular `3`-simplex with vertices at vertices of the complex the value of
`ω` at the edge holonomies `01`, `12` and `23` of the chosen points. -/
theorem cochain₃_pathTransport_sectionOfVertices {A : Type*} (ω : G → G → G → A)
    (hp : IsQuotientCoveringMap p G) (s : ∀ i, p ⁻¹' {K.vertex i}) (v : K.stdRealization → ι)
    (hv : ∀ x, x ∈ K.openStarB (v x)) (e : Fin 4 → ι)
    (c : (TopCat.toSSet.obj (TopCat.of K.stdRealization)) _⦋3⦌)
    (hc : ∀ z, (toMap c z : ι → ℝ) = stdSimplex.map e z) :
    (hp.pathTransport (K.sectionOfVertices hp s v hv)).cochain₃ ω c =
      Additive.ofMul (ω (K.edgeHolonomy hp s (e 0) (e 1)) (K.edgeHolonomy hp s (e 1) (e 2))
        (K.edgeHolonomy hp s (e 2) (e 3))) := by
  rw [PathTransport.cochain₃_apply, K.edgeValue_pathTransport_sectionOfVertices hp s v hv e c hc,
    K.edgeValue_pathTransport_sectionOfVertices hp s v hv e c hc,
    K.edgeValue_pathTransport_sectionOfVertices hp s v hv e c hc]

end AbstractSimplicialComplex

namespace IsQuotientCoveringMap

open SingularSimplex

variable {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
  {p : E → X} {G : Type*} [Group G] [MulAction G E]

/-- Composing a quotient covering map with a homeomorphism of the base does not change
monodromy: the monodromy of the composite along the image of a path is the monodromy of the
covering along the path. -/
theorem monodromy_homeomorph_comp (hp : IsQuotientCoveringMap p G) (φ : X ≃ₜ Y) {x x' : X}
    (γ : Path x x') (e : p ⁻¹' {x}) :
    ((hp.homeomorph_comp φ).isCoveringMap.monodromy
        (Path.Homotopic.Quotient.mk (γ.map φ.continuous))
        (⟨e, congrArg φ e.2⟩ : (φ ∘ p) ⁻¹' {φ x}) : E) =
      hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) e := by
  have h0 : (γ : C(I, X)) 0 = p e := by simpa using e.2.symm
  set Γ := hp.isCoveringMap.liftPath γ e h0 with hΓ
  have hlift : ∀ t, p (Γ t) = γ t := fun t =>
    congr_fun (hp.isCoveringMap.liftPath_lifts γ e h0) t
  have hzero : Γ 0 = e := hp.isCoveringMap.liftPath_zero γ e h0
  rw [hp.isCoveringMap.monodromy_mk_eq_of_lift γ e Γ.continuous hlift hzero,
    (hp.homeomorph_comp φ).isCoveringMap.monodromy_mk_eq_of_lift (γ.map φ.continuous)
      (⟨e, congrArg φ e.2⟩ : (φ ∘ p) ⁻¹' {φ x}) Γ.continuous
      (fun t => congrArg φ (hlift t)) hzero]

/-- Composing a quotient covering map with a homeomorphism `φ` of the base does not change
path transports: the transport of the composite, relative to chosen points in its fibres, along
the image of a path is the transport of the covering along the path, relative to the same
points. -/
theorem pathTransport_homeomorph_comp (hp : IsQuotientCoveringMap p G) (φ : X ≃ₜ Y)
    (S' : ∀ y, (φ ∘ p) ⁻¹' {y}) {x x' : X} (γ : Path x x') :
    (hp.pathTransport fun x => (⟨S' (φ x), φ.injective (S' (φ x)).2⟩ : p ⁻¹' {x})).toFun γ =
      ((hp.homeomorph_comp φ).pathTransport S').toFun (γ.map φ.continuous) := by
  change hp.fiberEquivGroup _ _ = _
  rw [hp.fiberEquivGroup_eq_iff]
  have h := (hp.homeomorph_comp φ).pathTransport_smul S' (γ.map φ.continuous)
  rw [h]
  exact (hp.monodromy_homeomorph_comp φ γ ⟨S' (φ x), φ.injective (S' (φ x)).2⟩).symm

/-- The edge values of the path transport of a quotient covering map on a singular simplex are
those of its composite with a homeomorphism `φ` of the base on the image simplex. -/
theorem edgeValue_pathTransport_homeomorph_comp {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {p : E → X} (hp : IsQuotientCoveringMap p G) (φ : X ≃ₜ Y)
    (S' : ∀ y, (φ ∘ p) ⁻¹' {y}) {n : ℕ} (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (c' : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) (h : ∀ z, toMap c' z = φ (toMap c z))
    (a b : Fin (n + 1)) :
    (hp.pathTransport fun x => (⟨S' (φ x), φ.injective (S' (φ x)).2⟩ : p ⁻¹' {x})).edgeValue
        c a b =
      ((hp.homeomorph_comp φ).pathTransport S').edgeValue c' a b := by
  have hpath : vertexPath c' a b =
      ((vertexPath c a b).map φ.continuous).cast (h _) (h _) := by
    ext t
    exact h _
  rw [PathTransport.edgeValue, PathTransport.edgeValue, hpath, PathTransport.map_cast,
    pathTransport_homeomorph_comp]

end IsQuotientCoveringMap

namespace AbstractSimplicialComplex

open SingularSimplex

variable {ι : Type*} [Fintype ι] (K : AbstractSimplicialComplex ι) {G : Type*} [Group G]
  {E : Type*} [TopologicalSpace E] [MulAction G E] {X : Type*} [TopologicalSpace X] {p : E → X}

/-- For a quotient covering map of a space `X` identified with the realisation of a simplicial
complex by a homeomorphism `φ`, and chosen points over the vertices, there are points over all
points of `X`, extending the chosen ones, whose path transport takes on the edges of every
singular simplex of `X` that is affine in the complex, with vertices `e a`, the edge holonomies
of the chosen points. -/
theorem exists_section_edgeValue_eq_edgeHolonomy (hp : IsQuotientCoveringMap p G)
    (φ : X ≃ₜ K.stdRealization) (s : ∀ i, (φ ∘ p) ⁻¹' {K.vertex i}) :
    ∃ S : ∀ x, p ⁻¹' {x}, (∀ i, (S (φ.symm (K.vertex i)) : E) = s i) ∧
      ∀ {n : ℕ} (e : Fin (n + 1) → ι) (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌),
        (∀ z, (φ (toMap c z) : ι → ℝ) = stdSimplex.map e z) → ∀ a b : Fin (n + 1),
          (hp.pathTransport S).edgeValue c a b =
            K.edgeHolonomy (hp.homeomorph_comp φ) s (e a) (e b) := by
  choose v hv using K.exists_mem_openStar
  set S' := K.sectionOfVertices (hp.homeomorph_comp φ) s v hv with hS'
  refine ⟨fun x => ⟨S' (φ x), φ.injective (S' (φ x)).2⟩, fun i => ?_, ?_⟩
  · have hcongr : ∀ y y' : K.stdRealization, y = y' → (S' y : E) = S' y' := by
      rintro _ _ rfl
      rfl
    change (S' (φ (φ.symm (K.vertex i))) : E) = s i
    rw [hcongr _ _ (φ.apply_symm_apply (K.vertex i)), hS',
      K.sectionOfVertices_vertex (hp.homeomorph_comp φ) s v hv i]
  · intro n e c hc a b
    let c' : (TopCat.toSSet.obj (TopCat.of K.stdRealization)) _⦋n⦌ :=
      ofMap ⟨fun z => φ (toMap c z), φ.continuous.comp (toMap c).continuous⟩
    have hc' : ∀ z, toMap c' z = φ (toMap c z) := fun z => by
      change toMap (ofMap _) z = _
      rw [toMap_ofMap]
      rfl
    rw [hp.edgeValue_pathTransport_homeomorph_comp φ S' c c' hc' a b]
    exact K.edgeValue_pathTransport_sectionOfVertices (hp.homeomorph_comp φ) s v hv e c'
      (fun z => by rw [hc' z, hc z]) a b

end AbstractSimplicialComplex
