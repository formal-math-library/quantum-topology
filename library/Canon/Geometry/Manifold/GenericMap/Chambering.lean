/-
Chambering graphs and chambering foams for planar and spatial graphics.
-/
import Canon.Geometry.Manifold.GenericMap.Graphic

/-!
# Chambering graphs and foams

A chambering graph is a compact graph in the plane with univalent and trivalent vertices, in
general position to a planar graphic, whose edges are monotone in height.  A chambering foam is
the analogue in `ℝ² × I`.  Their local shapes are products of a Euclidean space with open cones
on filtered spaces.

## Main definitions

* `Stratified.FilteredSpace d`: a space with a closed filtration that ends at the level `d`.
* `Stratified.ConeProduct n`: the data of a model `ℝᵏ × CP₀ × ⋯ × CPₘ` of dimension `n`, with
  its filtration and the relation `IsModelAt` of being the shape of a filtered space at a point.
* `GenericMap.chamberingGraphModels`, `GenericMap.chamberingFoamModels`: the permitted shapes.
* `GenericMap.ChamberingGraph`, `GenericMap.ChamberingFoam`: chambering graphs and foams, with
  their chambers and the relation of being subordinate to a cover.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u

def PointedOpenCone.setoid (X : Type u) : Setoid (Unit ⊕ X × Ico (0 : ℝ) 1) where
  r a b := a = b ∨ (a.elim (fun _ => True) (fun p => (p.2 : ℝ) = 0) ∧
    b.elim (fun _ => True) (fun p => (p.2 : ℝ) = 0))
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.2, h.1⟩,
    fun h h' => by
      rcases h with rfl | ⟨h1, h2⟩
      · exact h'
      · rcases h' with rfl | ⟨_, h3⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h3⟩⟩

def PointedOpenCone (X : Type u) : Type u := Quotient (PointedOpenCone.setoid X)

instance (X : Type u) [TopologicalSpace X] : TopologicalSpace (PointedOpenCone X) :=
  inferInstanceAs (TopologicalSpace (Quotient (PointedOpenCone.setoid X)))

namespace PointedOpenCone

def apex {X : Type u} : PointedOpenCone X := Quotient.mk _ (Sum.inl ())

def skeleton {X : Type u} (s : ℕ → Set X) (j : ℕ) : Set (PointedOpenCone X) :=
  Quotient.mk _ '' {a | a.elim (fun _ => True) fun p => (p.2 : ℝ) = 0 ∨ ∃ i, i + 1 = j ∧ p.1 ∈ s i}

end PointedOpenCone

namespace Stratified

/-- A space with an increasing filtration by closed subsets that is everything from `d` on. -/
def FilteredSpace (d : ℕ) : Type (u + 1) :=
  (X : Type u) × (_ : TopologicalSpace X) ×
    { s : ℕ → Set X // (∀ j, IsClosed (s j)) ∧ Monotone s ∧ s d = univ }

namespace FilteredSpace

variable {d : ℕ} (P : FilteredSpace.{u} d)

/-- The underlying space. -/
def carrier : Type u := P.1

instance : TopologicalSpace P.carrier := P.2.1

/-- The members of the filtration. -/
def skel : ℕ → Set P.carrier := P.2.2.1

theorem isClosed_skel : ∀ j, IsClosed (P.skel j) := P.2.2.2.1

theorem monotone_skel : Monotone P.skel := P.2.2.2.2.1

theorem skel_dim : P.skel d = univ := P.2.2.2.2.2

end FilteredSpace

/-- The data of a model `ℝᵏ × CP₀ × ⋯ × CPₘ₋₁` of dimension `n`: the number `k`, filtered
spaces `Pᵢ` and their dimensions. -/
def ConeProduct (n : ℕ) : Type (u + 1) :=
  (k : ℕ) × (m : ℕ) × (dim : Fin m → ℕ) ×
    { _link : (i : Fin m) → FilteredSpace.{u} (dim i) // k + ∑ i, (dim i + 1) = n }

namespace ConeProduct

/-- The dimension of the Euclidean factor. -/
abbrev k {n : ℕ} (M : ConeProduct.{u} n) : ℕ := M.1

/-- The number of cone factors. -/
abbrev m {n : ℕ} (M : ConeProduct.{u} n) : ℕ := M.2.1

/-- The dimensions of the bases of the cones. -/
abbrev dim {n : ℕ} (M : ConeProduct.{u} n) : Fin M.m → ℕ := M.2.2.1

/-- The bases of the cones. -/
abbrev link {n : ℕ} (M : ConeProduct.{u} n) : (i : Fin M.m) → FilteredSpace.{u} (M.dim i) :=
  M.2.2.2.1

theorem dim_eq {n : ℕ} (M : ConeProduct.{u} n) : M.k + ∑ i, (M.dim i + 1) = n := M.2.2.2.2

/-- The space `ℝᵏ × ∏ CPᵢ`. -/
abbrev Carrier {n : ℕ} (M : ConeProduct.{u} n) : Type u :=
  (Fin M.k → ℝ) × ((i : Fin M.m) → PointedOpenCone (M.link i).carrier)

/-- The product filtration of a model. -/
def skeleton {n : ℕ} (M : ConeProduct.{u} n) (j : ℕ) : Set M.Carrier :=
  {z | ∃ d : Fin M.m → ℕ, M.k + ∑ i, d i ≤ j ∧
    ∀ i, z.2 i ∈ PointedOpenCone.skeleton (M.link i).skel (d i)}

/-- The point of a model made of the origin and the cone points. -/
def origin {n : ℕ} (M : ConeProduct.{u} n) : M.Carrier := (0, fun _ => PointedOpenCone.apex)

/-- The filtered set `s n`, near its point `x`, is the model `M`: an open set about `x` meets it
in a copy of `M`, by a homeomorphism that sends `x` to the origin and keeps the filtration. -/
def IsModelAt {n : ℕ} (M : ConeProduct.{u} n) {E : Type u} [TopologicalSpace E] (s : ℕ → Set E)
    (x : E) : Prop :=
  ∃ V : Set E, IsOpen V ∧ ∃ e : ↥(V ∩ s n) ≃ₜ M.Carrier, (e.symm M.origin : E) = x ∧
    ∀ j (v : ↥(V ∩ s n)), (v : E) ∈ s j ↔ e v ∈ M.skeleton j

end ConeProduct

namespace LocalModel

/-- The model `ℝⁿ`, without cone factors. -/
def euclidean (n : ℕ) : ConeProduct.{u} n :=
  ⟨n, 0, Fin.elim0, fun i => i.elim0, by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]⟩

/-- The model `CP`, the open cone on `P`. -/
def cone {d : ℕ} (P : FilteredSpace.{u} d) : ConeProduct.{u} (d + 1) :=
  ⟨0, 1, fun _ => d, fun _ => P, by
    simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, smul_eq_mul, one_mul,
      zero_add]⟩

/-- The model `ℝ × M`. -/
def prodReal {n : ℕ} (M : ConeProduct.{u} n) : ConeProduct.{u} (n + 1) :=
  ⟨M.k + 1, M.m, M.dim, M.link, by have := M.dim_eq; omega⟩

end LocalModel

/-- At each of its points in `W` the filtered set `s n` has the shape of `ℝⁿ` or of a member
of `U`. -/
def IsLocallyConicalOn {n : ℕ} {E : Type u} [TopologicalSpace E] (U : Set (ConeProduct.{u} n))
    (s : ℕ → Set E) (W : Set E) : Prop :=
  ∀ x ∈ s n ∩ W, ∃ M ∈ insert (LocalModel.euclidean n) U, M.IsModelAt s x

/-- The discrete space with `r` points, as a space of dimension zero. -/
def Link.finDiscrete (r : ℕ) : FilteredSpace.{0} 0 :=
  ⟨Fin r, inferInstance, fun _ => univ, fun _ => isClosed_univ, monotone_const, rfl⟩

/-- The graph in `ℝ³` made of straight segments, with the vertices `verts`. -/
def FilteredSpace.ofSegments {N : ℕ} (pos : Fin N → Fin 3 → ℝ) (edges : List (Fin N × Fin N))
    (verts : Finset (Fin N)) : FilteredSpace.{0} 1 :=
  ⟨↥(⋃ e ∈ edges, segment ℝ (pos e.1) (pos e.2)), inferInstance,
    fun j => if j = 0 then Subtype.val ⁻¹' (pos '' verts) else univ,
    fun j => by
      dsimp only
      split_ifs
      exacts [(verts.finite_toSet.image pos).isClosed.preimage continuous_subtype_val,
        isClosed_univ],
    fun i j h => by
      dsimp only
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp only [hi, hj, ↓reduceIte, le_refl, subset_univ, univ_subset_iff, preimage_eq_univ_iff,
          Subtype.range_coe_subtype, ofPred_mem_eq]
      all_goals omega,
    by simp only [one_ne_zero, ↓reduceIte]⟩

end Stratified

namespace GenericMap
open Stratified

/-- The segments of the graph `P`: a loop at a trivalent vertex, and a leg. -/
def pGraphEdges : List (Fin 4 × Fin 4) := [(0, 1), (1, 2), (2, 0), (0, 3)]

/-- The segments of the complete graph on four vertices. -/
def k4Edges : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The graph `P`, with one trivalent and one univalent vertex. -/
def pGraph : FilteredSpace.{0} 1 :=
  FilteredSpace.ofSegments ![0, ![1, 0, 0], ![0, 1, 0], ![-1, 0, 0]] pGraphEdges {0, 3}

/-- The complete graph on four vertices. -/
def completeGraphFour : FilteredSpace.{0} 1 :=
  FilteredSpace.ofSegments ![0, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] k4Edges Finset.univ

/-- The three local models of chambering graphs: the line `ℝ`, without a vertex, and the open
cones `C₁` and `C₃` on one and on three points, whose cone point is the vertex.

See more: standard textbooks
See more: schommer-pries-thesis-2d-extended-tqft p.95
Convention: as in Definition 1.41 a model is given by `k` and the bases of its cone factors; its stratified space is `ℝᵏ × ∏ CPᵢ` with the product filtration (`ConeProduct.Carrier`, `ConeProduct.skeleton`). -/
def chamberingGraphModels : Set (ConeProduct.{0} 1) :=
  {LocalModel.euclidean 1, LocalModel.cone (Link.finDiscrete 1),
    LocalModel.cone (Link.finDiscrete 3)}

/-- The shapes of a chambering foam: those of a chambering graph times `ℝ`, and `CP`, `CK₄`. -/
def chamberingFoamModels : Set (ConeProduct.{0} 2) :=
  LocalModel.prodReal '' chamberingGraphModels ∪
    {LocalModel.cone pGraph, LocalModel.cone completeGraphFour}

/-- The points of `S` at which the time coordinate is critical on `S`. -/
def timeCritical (S : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  {p ∈ S | ∀ v ∈ tangentConeAt ℝ S p, v 2 = 0}

/-- The exceptional meetings of a foam with the side wall over the frontier of the region `X`: the
points at which an edge passes through the wall, and those at which the slice of a face is tangent
to it.  At the time of such a point the slice of the foam has a vertex on the frontier of `X`, or an
edge that is not transverse to it. -/
def _root_.ComplementaryLemmas.foamSideEvents (X : Set (Fin 2 → ℝ)) (s : ℕ → Set (Fin 3 → ℝ)) :
    Set (Fin 3 → ℝ) :=
  s 1 ∩ prism (frontier X) univ ∪ {p ∈ (s 2 \ s 1) ∩ prism (frontier X) univ |
    ∀ v ∈ tangentConeAt ℝ (s 2 \ s 1) p, v 2 = 0 → v ∈ tangentConeAt ℝ (prism (frontier X) univ) p}

/-- The points whose times are excluded from the slices of a chambering foam: the points and the
exceptional crossings of the graphic, the vertices of the foam, the points at which the time is
critical on an edge, the exceptional meetings of the foam with the side wall, and those with the
graphic. -/
def chamberingEvents {X : Set (Fin 2 → ℝ)} (Ψ : Graphic3D X) (s : ℕ → Set (Fin 3 → ℝ)) :
    Set (Fin 3 → ℝ) :=
  ↑Ψ.point ∪ multijetEvents Ψ.sheet Ψ.arc ∪ s 0 ∪ timeCritical (s 1 \ s 0) ∪
    ComplementaryLemmas.foamSideEvents X s ∪ s 2 ∩ (⋃ a, Ψ.arc a) ∪
    ⋃ σ, (timeCritical ((s 2 \ s 1) ∩ Ψ.sheet σ) ∪ s 1 ∩ Ψ.sheet σ ∪
      s 2 ∩ Ψ.sheet σ ∩ {p | ∃ g g', IsLocalBranchAt Ψ.sheet p g ∧ IsLocalBranchAt Ψ.sheet p g' ∧
        fderiv ℝ g (p 1, p 2) ≠ fderiv ℝ g' (p 1, p 2)} ∪
      ⋃ (σ') (_ : σ ≠ σ'), s 2 ∩ Ψ.sheet σ ∩ Ψ.sheet σ')

/-- The set `S` has, arbitrarily close to `p`, points of later and points of earlier time. -/
def LeavesBothWaysInTime (S : Set (Fin 3 → ℝ)) (p : Fin 3 → ℝ) : Prop :=
  (∃ᶠ q in 𝓝[S] p, p 2 < q 2) ∧ ∃ᶠ q in 𝓝[S] p, q 2 < p 2

/-- A chambering graph `Γ` for a planar graphic `Ψ` in a region `X` of the plane: compact sets
`Γ_0 ⊆ Γ_1` of `X`, the vertices and the graph, such that in the interior of `X` the graph is
locally a line or the open cone on one or three points with the vertices at the cone points;
each edge is smooth with the height as a coordinate; vertices avoid `Ψ` and the frontier of `X`,
edges avoid the points and crossings of `Ψ` and cross its arcs and the frontier transversely;
and at every trivalent vertex an edge goes up and an edge goes down.

See more: standard textbooks
Convention: the graphic lives in a region `X` of the plane, the whole plane being `X = univ`, as for `Graphic2D`; the filtration is `skeleton 0 ⊆ skeleton 1 = skeleton 2 = ⋯`, so compactness of every member says that the vertex set and the whole graph are compact. -/
structure ChamberingGraph {X : Set (Fin 2 → ℝ)} (Ψ : Graphic2D X) where
  skeleton : ℕ → Set (Fin 2 → ℝ)
  monotone_skeleton : Monotone skeleton
  skeleton_succ : ∀ j, skeleton (j + 1) = skeleton 1
  subset : skeleton 1 ⊆ X
  locallyConical : IsLocallyConicalOn chamberingGraphModels skeleton (interior X)
  edge_isLocalGraph : ∀ p ∈ skeleton 1 \ skeleton 0, ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g (p 1) ∧
    ∃ U ∈ 𝓝 p, (skeleton 1 \ skeleton 0) ∩ U = {q | q 0 = g (q 1)} ∩ U ∩ X
  disjoint_vertex : Disjoint (skeleton 0) ((⋃ c, Ψ.curve c) ∪ ↑Ψ.morse ∪ ↑Ψ.cusp)
  disjoint_edge : Disjoint (skeleton 1) (↑Ψ.morse ∪ ↑Ψ.cusp)
  disjoint_crossing : ∀ c c', c ≠ c' → Disjoint (skeleton 1) (Ψ.curve c ∩ Ψ.curve c')
  transverse : ∀ c, ∀ p ∈ (skeleton 1 \ skeleton 0) ∩ Ψ.curve c,
    tangentConeAt ℝ (skeleton 1 \ skeleton 0) p ≠ tangentConeAt ℝ (Ψ.curve c) p
  disjoint_vertex_frontier : Disjoint (skeleton 0) (frontier X)
  transverse_frontier : ∀ p ∈ (skeleton 1 \ skeleton 0) ∩ frontier X,
    ¬ tangentConeAt ℝ (skeleton 1 \ skeleton 0) p ⊆ tangentConeAt ℝ (frontier X) p
  trivalent : ∀ p, (LocalModel.cone (Link.finDiscrete 3)).IsModelAt skeleton p →
    (∃ᶠ q in 𝓝[skeleton 1] p, p 1 < q 1) ∧ ∃ᶠ q in 𝓝[skeleton 1] p, q 1 < p 1
  /-- Compact type: the vertices and the graph form compact sets. -/
  isCompact_skeleton : ∀ j, IsCompact (skeleton j)

/-- A chambering foam for a spatial graphic `Ψ` in the prism `X × [0, 1]` over a region `X` of the
plane: compact sets `Γ_0 ⊆ Γ_1 ⊆ Γ_2` of the prism, the vertices, the edges and the foam.

* Inside the prism the foam has the shape of a plane, of a chambering graph times a line, or of the
  open cone on the graph `P` or on the complete graph with four vertices.
* It is in general position to `Ψ` and to the boundary of the prism; edges may pass through the side
  wall over the frontier of `X`.
* Faces are graphs over the height and the time, edges over one of them.
* Except at the times of finitely many events (`chamberingEvents`), the slice of `Ψ` is a planar
  graphic and the slice of the foam a chambering graph for it.
* At a vertex of the second kind edges go to later and to earlier times, at one of the first kind
  the two edges go the same way.

See more: schommer-pries-thesis-2d-extended-tqft p.97
Convention: the source's ambient space is `ℝ² × I`, the case `X = univ`, which has no side wall; over a region with frontier, passing an edge through the side wall is an event like passing a vertex, and such events do not happen at the two ends. -/
structure ChamberingFoam {X : Set (Fin 2 → ℝ)} (Ψ : Graphic3D X) where
  skeleton : ℕ → Set (Fin 3 → ℝ)
  monotone_skeleton : Monotone skeleton
  skeleton_add_two : ∀ j, skeleton (j + 2) = skeleton 2
  subset : skeleton 2 ⊆ prism X (Icc 0 1)
  locallyConical : IsLocallyConicalOn chamberingFoamModels skeleton (prism (interior X) (Ioo 0 1))
  disjoint_vertex : Disjoint (skeleton 0) ((⋃ σ, Ψ.sheet σ) ∪ (⋃ a, Ψ.arc a) ∪ ↑Ψ.point)
  disjoint_edge : Disjoint (skeleton 1) ((⋃ a, Ψ.arc a) ∪ ↑Ψ.point ∪ multijetEvents Ψ.sheet Ψ.arc)
  disjoint_face : Disjoint (skeleton 2) (↑Ψ.point ∪ multijetEvents Ψ.sheet Ψ.arc)
  disjoint_crossing : ∀ p ∈ skeleton 1, ∀ g g', IsLocalBranchAt Ψ.sheet p g →
    IsLocalBranchAt Ψ.sheet p g' → fderiv ℝ g (p 1, p 2) = fderiv ℝ g' (p 1, p 2)
  transverse_edge : ∀ σ, ∀ p ∈ (skeleton 1 \ skeleton 0) ∩ Ψ.sheet σ,
    ¬ tangentConeAt ℝ (skeleton 1 \ skeleton 0) p ⊆ tangentConeAt ℝ (Ψ.sheet σ) p
  transverse_arc : ∀ a, ∀ p ∈ (skeleton 2 \ skeleton 1) ∩ Ψ.arc a,
    ¬ tangentConeAt ℝ (Ψ.arc a) p ⊆ tangentConeAt ℝ (skeleton 2 \ skeleton 1) p
  transverse_sheet : ∀ σ, ∀ p ∈ (skeleton 2 \ skeleton 1) ∩ Ψ.sheet σ,
    tangentConeAt ℝ (skeleton 2 \ skeleton 1) p ≠ tangentConeAt ℝ (Ψ.sheet σ) p
  edge_isLocalGraph : ∀ p ∈ skeleton 1 \ skeleton 0, ∃ i : Fin 3, i ≠ 0 ∧ ∃ g : ℝ → Fin 3 → ℝ,
    ContDiffAt ℝ ∞ g (p i) ∧ (∀ s, g s i = s) ∧
    ∃ U ∈ 𝓝 p, (skeleton 1 \ skeleton 0) ∩ U = {q | q = g (q i)} ∩ U ∩ prism X (Icc 0 1)
  face_isLocalGraph : ∀ p ∈ skeleton 2 \ skeleton 1, ∃ g : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ g (p 1, p 2) ∧
    ∃ U ∈ 𝓝 p, (skeleton 2 \ skeleton 1) ∩ U = {q | q 0 = g (q 1, q 2)} ∩ U ∩ prism X (Icc 0 1)
  disjoint_vertex_boundary : Disjoint (skeleton 0) (prism (frontier X) univ ∪ prism univ {0, 1})
  transverse_edge_side : ∀ p ∈ (skeleton 1 \ skeleton 0) ∩ prism (frontier X) univ,
    ¬ tangentConeAt ℝ (skeleton 1 \ skeleton 0) p ⊆ tangentConeAt ℝ (prism (frontier X) univ) p
  transverse_edge_end : ∀ p ∈ (skeleton 1 \ skeleton 0) ∩ prism univ {0, 1},
    ¬ tangentConeAt ℝ (skeleton 1 \ skeleton 0) p ⊆ tangentConeAt ℝ (prism univ {0, 1}) p
  transverse_face_side : ∀ p ∈ (skeleton 2 \ skeleton 1) ∩ prism (frontier X) univ,
    ¬ tangentConeAt ℝ (skeleton 2 \ skeleton 1) p ⊆ tangentConeAt ℝ (prism (frontier X) univ) p
  transverse_face_end : ∀ p ∈ (skeleton 2 \ skeleton 1) ∩ prism univ {0, 1},
    ¬ tangentConeAt ℝ (skeleton 2 \ skeleton 1) p ⊆ tangentConeAt ℝ (prism univ {0, 1}) p
  /-- The foam meets the side wall exceptionally only between the two ends. -/
  foamSideEvents_subset : ComplementaryLemmas.foamSideEvents X skeleton ⊆ prism univ (Ioo 0 1)
  locallyFinite_events : ∀ x : Fin 3 → ℝ, ∃ U ∈ 𝓝 x, (chamberingEvents Ψ skeleton ∩ U).Finite
  slice : ∀ t ∈ Icc (0 : ℝ) 1, (∀ p ∈ chamberingEvents Ψ skeleton, p 2 ≠ t) →
    ∃ G : Graphic2D X, (⋃ c, G.curve c) = {y | ![y 0, y 1, t] ∈ ⋃ σ, Ψ.sheet σ} ∧
      (↑G.morse ∪ ↑G.cusp : Set (Fin 2 → ℝ)) = {y | ![y 0, y 1, t] ∈ ⋃ a, Ψ.arc a} ∧
      ∃ C : ChamberingGraph G, ∀ j, C.skeleton j = {y | ![y 0, y 1, t] ∈ skeleton (j + 1)}
  ck4 : ∀ p, (LocalModel.cone completeGraphFour).IsModelAt skeleton p →
    LeavesBothWaysInTime (skeleton 1 \ skeleton 0) p
  cp : ∀ p, (LocalModel.cone pGraph).IsModelAt skeleton p →
    ¬ LeavesBothWaysInTime (skeleton 1 \ skeleton 0) p
  /-- Compact type: all members of the filtration are compact. -/
  isCompact_skeleton : ∀ j, IsCompact (skeleton j)

variable {X : Set (Fin 2 → ℝ)}

def ChamberingGraph.chambers {Ψ : Graphic2D X} (Γ : ChamberingGraph Ψ) : Set (Set (Fin 2 → ℝ)) :=
  let K := X \ (Γ.skeleton 1 ∪ (⋃ c, Ψ.curve c) ∪ ↑Ψ.morse ∪ ↑Ψ.cusp)
  connectedComponentIn K '' K

def ChamberingGraph.IsSubordinate {Ψ : Graphic2D X} (Γ : ChamberingGraph Ψ) {ι : Type*}
    (𝒰 : ι → Set (Fin 2 → ℝ)) : Prop :=
  ∀ C ∈ Γ.chambers, ∃ i, C ⊆ 𝒰 i

def ChamberingFoam.chambers {Ψ : Graphic3D X} (Γ : ChamberingFoam Ψ) : Set (Set (Fin 3 → ℝ)) :=
  let K := prism X (Icc 0 1) \ (Γ.skeleton 2 ∪ (⋃ σ, Ψ.sheet σ) ∪ (⋃ a, Ψ.arc a) ∪ ↑Ψ.point)
  connectedComponentIn K '' K

def ChamberingFoam.IsSubordinate {Ψ : Graphic3D X} (Γ : ChamberingFoam Ψ) {ι : Type*}
    (𝒰 : ι → Set (Fin 3 → ℝ)) : Prop :=
  ∀ C ∈ Γ.chambers, ∃ i, C ⊆ 𝒰 i

end GenericMap

end
