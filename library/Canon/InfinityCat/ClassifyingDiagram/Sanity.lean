import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.Equivalence.Sanity
import Canon.Lemmas.InfinityCat.MappingVertices
import Canon.Lemmas.InfinityCat.NerveMapping
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Core

/-!
# Tests for the core and the classifying diagram

The core of a simplicial set contains every vertex and exactly the invertible edges; a simplex
lies in it when its edges between different vertices are invertible.  The core of a Kan complex
is the whole complex, and the core of a simplicial set contains every Kan complex that the
simplicial set contains.  In the nerve of a category the edges of the core are the isomorphisms:
the edge from `0` to `1` of the nerve of `{0 < 1}` is not in the core, nor is an arrow of
pointed finite sets that only has a retraction, while the arrow between the two objects of the
category with one arrow between any two objects is; the core of the nerve is the nerve of the
core of the category in Mathlib.

The vertices of the space in degree `m` of the classifying diagram of `C` are the `m`-simplices
of `C`, and the structure maps act on them as those of `C` do.  So an edge with different end
points gives an arrow whose source and target differ, and the classifying diagram is then not
a constant simplicial space.  The space of objects is the core of `C`.  For the nerve of a
partially ordered set it has no edge between different objects, and for a Kan complex every
space is a whole simplicial set of maps.

For the nerve of a small category `D` the space in degree `m` is that of Rezk's classifying
diagram: its vertices are the functors from `{0 < ⋯ < m}` to `D`, its edges are exactly the
natural isomorphisms between them, and a map from `Δ[m] ⊗ Δ[n]` to the nerve is one of its
simplices exactly when it gives an isomorphism of `D` at each vertex of `Δ[m]` along each edge
of `Δ[n]`; for a groupoid nothing is discarded.  On vertices, the arrows with given source and
target are the morphisms between the two objects, and a composable pair of morphisms is the
pair of outer faces of exactly one vertex of the space in degree `2`, whose inner face is the
composite.
-/

namespace InfinityCat

namespace ClassifyingDiagramSanity

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

variable {X : SSet.{u}}

/-! ### The core -/

/-- The edge of a simplex along a constant map is degenerate, so it is invertible. -/
theorem isInvertibleEdge_map_of_const {n : ℕ} (s : X _⦋n⦌) (e : ⦋1⦌ ⟶ ⦋n⦌)
    (h : e.toOrderHom 0 = e.toOrderHom 1) : IsInvertibleEdge (Edge.mk' (X.map e.op s)) := by
  have he : e = SimplexCategory.σ 0 ≫ (SimplexCategory.const ⦋0⦌ ⦋n⦌ (e.toOrderHom 0)) := by
    ext i
    fin_cases i
    · rfl
    · exact congrArg Fin.val h.symm
  have hs : (Edge.id (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (e.toOrderHom 0)).op s)).edge =
      X.map e.op s := by
    rw [Edge.id_edge, he, op_comp, Functor.map_comp_apply]
    rfl
  exact EquivalenceSanity.isInvertibleEdge_of_edge_eq hs (EquivalenceSanity.isInvertibleEdge_id _)

/-- Every vertex of a simplicial set lies in its core. -/
theorem core_obj_zero (X : SSet.{u}) : (core X).obj (op ⦋0⦌) = ⊤ := by
  refine Set.eq_univ_of_forall fun s e => isInvertibleEdge_map_of_const s e (Fin.ext ?_)
  have h0 := (e.toOrderHom 0).isLt
  have h1 := (e.toOrderHom 1).isLt
  simp only [SimplexCategory.len_mk] at h0 h1
  omega

/-- An edge of a simplicial set lies in its core exactly when it is invertible. -/
theorem mem_core_obj_one_iff (X : SSet.{u}) (s : X _⦋1⦌) :
    s ∈ (core X).obj (op ⦋1⦌) ↔ IsInvertibleEdge (Edge.mk' s) := by
  constructor
  · intro h
    have h1 := h (𝟙 ⦋1⦌)
    exact EquivalenceSanity.isInvertibleEdge_of_edge_eq
      (by rw [Edge.mk'_edge, Edge.mk'_edge, op_id, Functor.map_id_apply]) h1
  · intro h e
    by_cases he : e.toOrderHom 0 = e.toOrderHom 1
    · exact isInvertibleEdge_map_of_const s e he
    · have h01 : e.toOrderHom 0 ≤ e.toOrderHom 1 := e.toOrderHom.monotone (by decide)
      have hne : (e.toOrderHom 0 : ℕ) ≠ (e.toOrderHom 1 : ℕ) := fun h => he (Fin.ext h)
      have hle : (e.toOrderHom 0 : ℕ) ≤ (e.toOrderHom 1 : ℕ) := h01
      have hlt := (e.toOrderHom 1).isLt
      simp only [SimplexCategory.len_mk] at hlt
      have hid : e = 𝟙 ⦋1⦌ := by
        ext i
        fin_cases i
        · show (e.toOrderHom 0 : ℕ) = 0
          omega
        · show (e.toOrderHom 1 : ℕ) = 1
          omega
      exact EquivalenceSanity.isInvertibleEdge_of_edge_eq
        (by rw [Edge.mk'_edge, Edge.mk'_edge, hid, op_id, Functor.map_id_apply]) h

/-- A simplex lies in the core exactly when each of its edges between two different vertices
is invertible. -/
theorem mem_core_obj_iff (X : SSet.{u}) {n : ℕ} (s : X _⦋n⦌) :
    s ∈ (core X).obj (op ⦋n⦌) ↔ ∀ e : ⦋1⦌ ⟶ ⦋n⦌, e.toOrderHom 0 ≠ e.toOrderHom 1 →
      IsInvertibleEdge (Edge.mk' (X.map e.op s)) := by
  constructor
  · exact fun h e _ => h e
  · intro h e
    by_cases he : e.toOrderHom 0 = e.toOrderHom 1
    · exact isInvertibleEdge_map_of_const s e he
    · exact h e he

/-- The core of a Kan complex is the whole complex: a Kan complex is an infinity-groupoid. -/
theorem core_eq_top_of_kanComplex (X : SSet.{u}) [KanComplex X] : core X = ⊤ := by
  ext Δ s
  simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
  exact fun e => EquivalenceSanity.isInvertibleEdge_of_kanComplex _

/-- The core contains every Kan complex that the simplicial set contains: a simplicial subset
that is a Kan complex lies in the core. -/
theorem le_core_of_kanComplex (A : X.Subcomplex) [KanComplex (A : SSet.{u})] : A ≤ core X := by
  intro Δ s hs e
  have h : IsInvertibleEdge (Edge.mk' ((A : SSet.{u}).map e.op ⟨s, hs⟩)) :=
    EquivalenceSanity.isInvertibleEdge_of_kanComplex _
  exact EquivalenceSanity.isInvertibleEdge_of_edge_eq rfl (h.map A.ι)

/-- In the nerve of a category, the edge of a morphism lies in the core exactly when the
morphism is an isomorphism. -/
theorem edgeMk_mem_core_nerve_iff {D : Type u} [Category.{v} D] {x y : D} (f : x ⟶ y) :
    (nerve.edgeMk f).edge ∈ (core (nerve D)).obj (op ⦋1⦌) ↔ IsIso f := by
  rw [mem_core_obj_one_iff, ← EquivalenceSanity.isInvertibleEdge_nerve_iff]
  exact ⟨EquivalenceSanity.isInvertibleEdge_of_edge_eq (Edge.mk'_edge _),
    EquivalenceSanity.isInvertibleEdge_of_edge_eq (Edge.mk'_edge _).symm⟩

/-- The edge from `0` to `1` of the nerve of the ordered set `{0 < 1}` is not in the core. -/
theorem not_mem_core_nerve_fin_two :
    (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).edge ∉
      (core (nerve (Fin 2))).obj (op ⦋1⦌) := by
  rw [mem_core_obj_one_iff]
  exact fun h => EquivalenceSanity.not_isInvertibleEdge_zero_one
    (EquivalenceSanity.isInvertibleEdge_of_edge_eq (Edge.mk'_edge _) h)

/-- In the nerve of the category of pointed finite sets, the edge from `{*}` to `{*, 1}` is not
in the core, although it has a retraction. -/
theorem not_mem_core_nerve_finPtd :
    (nerve.edgeMk (show FinPtd.of.{0} 0 ⟶ FinPtd.of 1 from fun i => i.elim0)).edge ∉
      (core (nerve FinPtd.{0})).obj (op ⦋1⦌) := by
  rw [mem_core_obj_one_iff]
  exact fun h => EquivalenceSanity.not_isInvertibleEdge_zero_to_one
    (EquivalenceSanity.isInvertibleEdge_of_edge_eq (Edge.mk'_edge _) h)

/-- In the nerve of the category with two objects and exactly one arrow between any two of
them, the edge from one object to the other lies in the core, and its end points are
different: the core has edges that are not degenerate. -/
theorem mem_core_nerve_codiscrete_bool :
    (nerve.edgeMk (default : (⟨false⟩ : Codiscrete Bool) ⟶ ⟨true⟩)).edge ∈
        (core (nerve (Codiscrete Bool))).obj (op ⦋1⦌) ∧
      (nerveEquiv.symm (⟨false⟩ : Codiscrete Bool) : (nerve (Codiscrete Bool)) _⦋0⦌) ≠
        nerveEquiv.symm ⟨true⟩ := by
  refine ⟨(edgeMk_mem_core_nerve_iff _).2 ⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun h => ?_⟩
  exact absurd (congrArg Codiscrete.as (nerveEquiv.symm.injective h)) (by decide)

/-- An edge of the nerve of a category is invertible exactly when its morphism is an
isomorphism. -/
theorem isInvertibleEdge_mk'_iff {D : Type u} [Category.{v} D] (t : ComposableArrows D 1) :
    IsInvertibleEdge (Edge.mk' (X := nerve D) t) ↔ IsIso t.hom := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective t
  refine Iff.trans ⟨EquivalenceSanity.isInvertibleEdge_of_edge_eq ?_,
    EquivalenceSanity.isInvertibleEdge_of_edge_eq ?_⟩ (EquivalenceSanity.isInvertibleEdge_nerve_iff f)
  · exact (Edge.mk'_edge _)
  · exact (Edge.mk'_edge _).symm

/-- A simplex of the nerve of a category lies in the core exactly when all its morphisms are
isomorphisms. -/
theorem mem_core_nerve_iff {D : Type u} [Category.{v} D] {n : ℕ} (s : ComposableArrows D n) :
    s ∈ (core (nerve D)).obj (op ⦋n⦌) ↔
      ∀ (i j : Fin (n + 1)) (h : i ≤ j), IsIso (s.map (homOfLE h)) :=
  ⟨fun h i j hij => (isInvertibleEdge_mk'_iff _).1 (h (SimplexCategory.mkOfLe i j hij)),
    fun h e => (isInvertibleEdge_mk'_iff _).2 (h _ _ (e.toOrderHom.monotone (by decide)))⟩

/-- The core of the nerve of a category is the nerve of its core in Mathlib's sense: the nerve of
the inclusion is injective, and its image is the core. -/
theorem range_nerveMap_coreInclusion (D : Type u) [Category.{v} D] :
    (∀ n, Function.Injective ((nerveMap (Core.inclusion D)).app (op ⦋n⦌))) ∧
      Subcomplex.range (nerveMap (Core.inclusion D)) = core (nerve D) := by
  constructor
  · intro n (s : ComposableArrows (Core D) n) (t : ComposableArrows (Core D) n) h
    have hF : s ⋙ Core.inclusion D = t ⋙ Core.inclusion D := h
    refine CategoryTheory.Functor.ext (fun i => congrArg Core.mk (Functor.congr_obj hF i))
      fun i j f => (Core.inclusion D).map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom hF f
  · ext ⟨n⟩ s
    induction n using SimplexCategory.rec with | _ n
    refine Iff.trans ⟨?_, fun h => ?_⟩ (mem_core_nerve_iff s).symm
    · rintro ⟨t, rfl⟩ i j h
      exact inferInstanceAs (IsIso ((Core.inclusion D).map _))
    · let F : ComposableArrows (Core D) n :=
        { obj := fun i => ⟨s.obj i⟩
          map := fun {i j} f => ⟨@asIso _ _ _ _ (s.map f) (h i j f.le)⟩
          map_id := fun i => Core.hom_ext (s.map_id i)
          map_comp := fun f g => Core.hom_ext (s.map_comp f g) }
      exact ⟨F, rfl⟩

/-! ### The classifying diagram -/

/-- The vertices of the space in degree `m` of the classifying diagram of `C` are the
`m`-simplices of `C`. -/
noncomputable def vertexEquiv (C : SSet.{u}) (m : ℕ) :
    ((classifyingDiagram C).obj (op ⦋m⦌)) _⦋0⦌ ≃ C _⦋m⦌ :=
  (show ((classifyingDiagram C).obj (op ⦋m⦌)) _⦋0⦌ ≃ ((ihom Δ[m]).obj C) _⦋0⦌ from
    { toFun := fun v => v.1
      invFun := fun x => ⟨x, by rw [core_obj_zero]; trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans ((ihomVertexEquiv Δ[m] C).trans yonedaEquiv)

/-- The structure maps of the classifying diagram act on vertices as the structure maps of
`C` act on simplices. -/
theorem vertexEquiv_map (C : SSet.{u}) {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌)
    (v : ((classifyingDiagram C).obj (op ⦋m⦌)) _⦋0⦌) :
    vertexEquiv C m' (((classifyingDiagram C).map θ.op).app _ v) =
      C.map θ.op (vertexEquiv C m v) := by
  show SSet.yonedaEquiv (ihomVertexEquiv Δ[m'] C
      (((MonoidalClosed.pre (SSet.stdSimplex.map θ)).app C).app _ v.1)) =
    C.map θ.op (SSet.yonedaEquiv (ihomVertexEquiv Δ[m] C v.1))
  rw [ihomVertexEquiv_pre, yonedaEquiv_naturality]

/-- An edge of `C` gives an arrow of the classifying diagram with that source and target: its
two faces are the vertices of the end points of the edge. -/
theorem vertexEquiv_δ (C : SSet.{u}) (s : C _⦋1⦌) (i : Fin 2) :
    vertexEquiv C 0 (((classifyingDiagram C).δ i).app _ ((vertexEquiv C 1).symm s)) =
      C.δ i s := by
  have h := vertexEquiv_map C (SimplexCategory.δ i) ((vertexEquiv C 1).symm s)
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- When `C` has an edge with two different end points, the two face maps from the space of
arrows of its classifying diagram to the space of objects are different. -/
theorem δ_one_ne_δ_zero (C : SSet.{u}) (s : C _⦋1⦌) (hs : C.δ 1 s ≠ C.δ 0 s) :
    (classifyingDiagram C).δ (1 : Fin 2) ≠ (classifyingDiagram C).δ (0 : Fin 2) := by
  intro h
  apply hs
  rw [← vertexEquiv_δ C s 1, ← vertexEquiv_δ C s 0, h]

/-- When `C` has an edge with two different end points, its classifying diagram is not
isomorphic to a constant simplicial space. -/
theorem isEmpty_iso_const (C : SSet.{u}) (s : C _⦋1⦌) (hs : C.δ 1 s ≠ C.δ 0 s) (K : SSet.{u}) :
    IsEmpty (classifyingDiagram C ≅ (SimplicialObject.const SSet.{u}).obj K) := by
  refine ⟨fun φ => δ_one_ne_δ_zero C s hs ?_⟩
  have h1 := φ.hom.naturality (SimplexCategory.δ (1 : Fin 2)).op
  have h0 := φ.hom.naturality (SimplexCategory.δ (0 : Fin 2)).op
  have : IsIso (φ.hom.app (op ⦋0⦌)) := inferInstance
  rw [← cancel_mono (φ.hom.app (op ⦋0⦌))]
  exact h1.trans h0.symm

/-- In the classifying diagram of the nerve of a partially ordered set, every edge of the space
of objects joins a vertex to itself: the only isomorphisms are identities. -/
theorem δ_one_eq_δ_zero_obj_zero_nerve (P : Type u) [PartialOrder P]
    (t : ((classifyingDiagram (nerve P)).obj (op ⦋0⦌)) _⦋1⦌) :
    ((classifyingDiagram (nerve P)).obj (op ⦋0⦌)).δ (1 : Fin 2) t =
      ((classifyingDiagram (nerve P)).obj (op ⦋0⦌)).δ (0 : Fin 2) t := by
  have hinv : IsInvertibleEdge (Edge.mk' t.1) := by
    have h := t.2 (𝟙 ⦋1⦌)
    exact EquivalenceSanity.isInvertibleEdge_of_edge_eq
      (by rw [Edge.mk'_edge, Edge.mk'_edge, op_id, Functor.map_id_apply]) h
  have hmap := EquivalenceSanity.isInvertibleEdge_map hinv (evAt unitToPoint.{u} (nerve P))
  have h1 := EquivalenceSanity.le_of_isInvertibleEdge hmap
  have h2 := leOfHom (nerve.homEquiv ((Edge.mk' t.1).map (evAt unitToPoint.{u} (nerve P))))
  have h3 := nerveEquiv.injective (le_antisymm h2 h1)
  exact Subtype.ext (evAt_unitToPoint_injective (nerve P) h3)

/-- In the classifying diagram of the nerve of the ordered set `{0 < 1}`, every edge of the
space of objects joins a vertex to itself: there is no edge from `0` to `1`. -/
theorem δ_one_eq_δ_zero_obj_zero_nerve_fin_two
    (t : ((classifyingDiagram (nerve (Fin 2))).obj (op ⦋0⦌)) _⦋1⦌) :
    ((classifyingDiagram (nerve (Fin 2))).obj (op ⦋0⦌)).δ (1 : Fin 2) t =
      ((classifyingDiagram (nerve (Fin 2))).obj (op ⦋0⦌)).δ (0 : Fin 2) t :=
  δ_one_eq_δ_zero_obj_zero_nerve (Fin 2) t

/-- The end points of the edge from `0` to `1` of the nerve of `{0 < 1}` are different. -/
theorem δ_one_ne_δ_zero_edge_nerve_fin_two :
    (nerve (Fin 2)).δ (1 : Fin 2) (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).edge ≠
      (nerve (Fin 2)).δ (0 : Fin 2)
        (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).edge := by
  intro h
  have h1 := (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).src_eq
  have h0 := (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).tgt_eq
  exact absurd (nerveEquiv.symm.injective ((h1.symm.trans h).trans h0)) (by decide)

/-- The classifying diagram of the nerve of `{0 < 1}` has an arrow, the one of the edge from
`0` to `1`, whose source and target are different objects: its two face maps from the space of
arrows to the space of objects are different. -/
theorem δ_one_ne_δ_zero_nerve_fin_two :
    (classifyingDiagram (nerve (Fin 2))).δ (1 : Fin 2) ≠
      (classifyingDiagram (nerve (Fin 2))).δ (0 : Fin 2) :=
  δ_one_ne_δ_zero _ _ δ_one_ne_δ_zero_edge_nerve_fin_two

/-- The classifying diagram of the nerve of `{0 < 1}` is not isomorphic to a constant
simplicial space. -/
theorem isEmpty_iso_const_nerve_fin_two (K : SSet.{0}) :
    IsEmpty (classifyingDiagram (nerve (Fin 2)) ≅ (SimplicialObject.const SSet.{0}).obj K) :=
  isEmpty_iso_const _ _ δ_one_ne_δ_zero_edge_nerve_fin_two K

/-- The space of objects of the classifying diagram of `C` is the core of `C`: evaluation at
the vertex of the point is an isomorphism between them. -/
noncomputable def objZeroIso (C : SSet.{u}) :
    (classifyingDiagram C).obj (op ⦋0⦌) ≅ (core C : SSet.{u}) where
  hom := coreMap (evAt unitToPoint.{u} C)
  inv := coreMap (constPoint C)
  hom_inv_id := (coreMap_comp _ _).symm.trans
    ((congrArg coreMap (evAt_constPoint C)).trans (coreMap_id _))
  inv_hom_id := (coreMap_comp _ _).symm.trans
    ((congrArg coreMap (constPoint_evAt C)).trans (coreMap_id _))

/-- On vertices, the bijection with the vertices of `C` is evaluation at the vertex of the
point. -/
theorem vertexEquiv_zero (C : SSet.{u}) (v : ((classifyingDiagram C).obj (op ⦋0⦌)) _⦋0⦌) :
    vertexEquiv C 0 v = (evAt unitToPoint.{u} C).app _ v.1 := by
  rw [evAt_app_zero]
  show (ihomVertexEquiv Δ[0] C v.1).app _ (yonedaEquiv (𝟙 Δ[0])) =
    (ihomVertexEquiv Δ[0] C v.1).app _ (unitToPoint.{u}.app _ PUnit.unit)
  exact congrArg _ (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))

/-- The objects of the classifying diagram of the nerve of a category are the objects of the
category. -/
noncomputable def vertexEquivNerve (D : Type u) [Category.{v} D] :
    ((classifyingDiagram (nerve D)).obj (op ⦋0⦌)) _⦋0⦌ ≃ D :=
  (vertexEquiv (nerve D) 0).trans nerveEquiv

/-- In the classifying diagram of the nerve of a category, the edges of the space of objects
are the isomorphisms: a morphism is the value of such an edge exactly when it is an
isomorphism. -/
theorem exists_edge_obj_zero_nerve_iff {D : Type u} [Category.{v} D] {x y : D} (f : x ⟶ y) :
    (∃ t : ((classifyingDiagram (nerve D)).obj (op ⦋0⦌)) _⦋1⦌,
        (evAt unitToPoint.{max u v} (nerve D)).app _ t.1 = (nerve.edgeMk f).edge) ↔ IsIso f := by
  rw [← edgeMk_mem_core_nerve_iff]
  constructor
  · rintro ⟨t, ht⟩
    rw [← ht]
    exact ((objZeroIso (nerve D)).hom.app _ t).2
  · intro h
    refine ⟨(objZeroIso (nerve D)).inv.app _ ⟨_, h⟩, ?_⟩
    have h1 := congrArg (fun φ => (φ.app (op ⦋1⦌) ⟨_, h⟩).1) (objZeroIso (nerve D)).inv_hom_id
    exact h1

/-- The classifying diagram of a Kan complex `K` has in degree `m` the whole simplicial set of
maps from the `m`-simplex to `K`. -/
theorem core_ihom_eq_top_of_kanComplex (K : SSet.{u}) [KanComplex K] (m : ℕ) :
    core ((ihom Δ[m]).obj K) = ⊤ :=
  core_eq_top_of_kanComplex _

/-! ### The spaces in positive degrees -/

section Levels

variable {D : Type u} [Category.{u} D] {m : ℕ}

/-- In the nerve of a category an edge is invertible exactly when its morphism is an
isomorphism. -/
theorem isInvertibleEdge_iff_isIso_homEquiv {x y : (nerve D) _⦋0⦌} (E : Edge x y) :
    IsInvertibleEdge E ↔ IsIso (nerve.homEquiv E) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective E
  rw [nerve.homEquiv_edgeMk]
  exact EquivalenceSanity.isInvertibleEdge_nerve_iff f

/-- The simplices of the space in degree `m` of the classifying diagram of the nerve of a
category `D`: a map `G` from `Δ[m] ⊗ Δ[n]` to the nerve of `D` is an `n`-simplex of that space
exactly when, at each vertex of `Δ[m]` and along each edge of `Δ[n]`, it gives an isomorphism
of `D`. -/
theorem exists_simplex_obj_nerve_iff {n : ℕ} (G : Δ[m] ⊗ Δ[n] ⟶ nerve D) :
    (∃ t : ((classifyingDiagram (nerve D)).obj (op ⦋m⦌)) _⦋n⦌,
        t.1 = yonedaEquiv (MonoidalClosed.curry G)) ↔
      ∀ (k : (Δ[m] : SSet.{u}) _⦋0⦌) (e : ⦋1⦌ ⟶ ⦋n⦌), IsIso (nerve.homEquiv
        (Edge.mk' (yonedaEquiv (lift (const k) (SSet.stdSimplex.map e) ≫ G)))) := by
  have h1 : (∃ t : ((classifyingDiagram (nerve D)).obj (op ⦋m⦌)) _⦋n⦌,
      t.1 = yonedaEquiv (MonoidalClosed.curry G)) ↔
      ∀ e : ⦋1⦌ ⟶ ⦋n⦌, IsInvertibleEdge (Edge.mk'
        (((ihom Δ[m]).obj (nerve D)).map e.op (mapSimplex G))) :=
    ⟨fun ⟨t, ht⟩ e => by
      have h := t.2 e
      rw [ht] at h
      exact h, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  rw [h1, forall_comm]
  refine forall_congr' fun e => ?_
  have h2 := isInvertibleEdge_mapSimplex_iff_of_iso (stdSimplex.isoNerve.{u} m)
    (Δ[m] ◁ SSet.stdSimplex.map e ≫ G)
  rw [← map_mapSimplex] at h2
  rw [h2]
  refine forall_congr' fun k => ?_
  have h3 : lift (const k) (𝟙 Δ[1]) ≫ Δ[m] ◁ SSet.stdSimplex.map e ≫ G =
      lift (const k) (SSet.stdSimplex.map e) ≫ G := by
    rw [← Category.assoc]
    congr 1
  rw [h3]
  exact isInvertibleEdge_iff_isIso_homEquiv _

/-- When `D` is a groupoid, every simplex of the simplicial set of maps from the `m`-simplex to
the nerve of `D` lies in the space in degree `m` of the classifying diagram: nothing is
discarded. -/
theorem exists_simplex_obj_nerve_of_isGroupoid [IsGroupoid D] {n : ℕ}
    (s : ((ihom Δ[m]).obj (nerve D)) _⦋n⦌) :
    ∃ t : ((classifyingDiagram (nerve D)).obj (op ⦋m⦌)) _⦋n⦌, t.1 = s := by
  obtain ⟨G, rfl⟩ := mapSimplex_surjective s
  exact (exists_simplex_obj_nerve_iff G).2 fun _ _ => inferInstance

/-- The map from `Δ[m] ⊗ Δ[1]` to the nerve of `D` given by a natural transformation between
two functors from the ordered set `{0 < ⋯ < m}` to `D`, seen as an edge of the simplicial set
of maps from the `m`-simplex to the nerve of `D`, lies in the space in degree `m` of the
classifying diagram exactly when the transformation is a natural isomorphism. -/
theorem exists_edge_obj_nerve_iff {F F' : ULift.{u} (Fin (m + 1)) ⥤ D} (α : F ⟶ F') :
    (∃ t : ((classifyingDiagram (nerve D)).obj (op ⦋m⦌)) _⦋1⦌,
        t.1 = yonedaEquiv (MonoidalClosed.curry
          ((stdSimplex.isoNerve.{u} m).hom ▷ Δ[1] ≫ nerveHomotopy α))) ↔ IsIso α := by
  have h1 : (∃ t : ((classifyingDiagram (nerve D)).obj (op ⦋m⦌)) _⦋1⦌,
      t.1 = yonedaEquiv (MonoidalClosed.curry
        ((stdSimplex.isoNerve.{u} m).hom ▷ Δ[1] ≫ nerveHomotopy α))) ↔
      mapSimplex ((stdSimplex.isoNerve.{u} m).hom ▷ Δ[1] ≫ nerveHomotopy α) ∈
        (core ((ihom Δ[m]).obj (nerve D))).obj (op ⦋1⦌) :=
    ⟨fun ⟨t, ht⟩ => by
      have h := t.2
      rw [ht] at h
      exact h, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  rw [h1, mem_core_obj_one_iff, isInvertibleEdge_mapSimplex_whiskerRight_iff,
    isInvertibleEdge_mapSimplex_nerveHomotopy_iff]

/-- The edge of the space in degree `m` of the classifying diagram of the nerve of `D` given by
a natural isomorphism between two functors from the ordered set `{0 < ⋯ < m}` to `D`. -/
noncomputable def natIsoEdge {F F' : ULift.{u} (Fin (m + 1)) ⥤ D} (α : F ≅ F') :
    ((classifyingDiagram (nerve D)).obj (op ⦋m⦌)) _⦋1⦌ :=
  ⟨yonedaEquiv (MonoidalClosed.curry
      ((stdSimplex.isoNerve.{u} m).hom ▷ Δ[1] ≫ nerveHomotopy α.hom)),
    by
      obtain ⟨t, ht⟩ := (exists_edge_obj_nerve_iff α.hom).2 inferInstance
      exact ht ▸ t.2⟩

/-- Every edge of the space in degree `m` of the classifying diagram of the nerve of `D` is the
edge of a natural isomorphism between two functors from `{0 < ⋯ < m}` to `D`. -/
theorem exists_eq_natIsoEdge (t : ((classifyingDiagram (nerve D)).obj (op ⦋m⦌)) _⦋1⦌) :
    ∃ (F F' : ULift.{u} (Fin (m + 1)) ⥤ D) (α : F ≅ F'), t = natIsoEdge α := by
  obtain ⟨H, hH⟩ := mapSimplex_surjective t.1
  obtain ⟨F, F', α, hα⟩ := exists_eq_nerveHomotopy ((stdSimplex.isoNerve.{u} m).inv ▷ Δ[1] ≫ H)
  have e : H = (stdSimplex.isoNerve.{u} m).hom ▷ Δ[1] ≫ nerveHomotopy α := by
    rw [← hα, ← Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
  have hiso : IsIso α := (exists_edge_obj_nerve_iff α).1 ⟨t, hH.symm.trans (congrArg mapSimplex e)⟩
  exact ⟨F, F', asIso α, Subtype.ext (hH.symm.trans (congrArg mapSimplex e))⟩

/-- Two natural isomorphisms between the same functors that give the same edge are equal. -/
theorem natIsoEdge_injective {F F' : ULift.{u} (Fin (m + 1)) ⥤ D} :
    Function.Injective (natIsoEdge (D := D) (F := F) (F' := F')) := by
  intro α β h
  have h1 : mapSimplex ((stdSimplex.isoNerve.{u} m).hom ▷ Δ[1] ≫ nerveHomotopy α.hom) =
      mapSimplex ((stdSimplex.isoNerve.{u} m).hom ▷ Δ[1] ≫ nerveHomotopy β.hom) :=
    congrArg Subtype.val h
  have h2 := mapSimplex_injective h1
  rw [cancel_epi] at h2
  exact Iso.ext (nerveHomotopy_injective h2)


/-- The vertex of the space in degree `m` given by a map from the `m`-simplex corresponds to
the simplex of that map. -/
theorem vertexEquiv_mk_mapVertex (C : SSet.{u}) (G : Δ[m] ⟶ C)
    (v : ((classifyingDiagram C).obj (op ⦋m⦌)) _⦋0⦌) (hv : v.1 = mapVertex G) :
    vertexEquiv C m v = yonedaEquiv G := by
  show yonedaEquiv (ihomVertexEquiv Δ[m] C v.1) = yonedaEquiv G
  rw [hv, ihomVertexEquiv_mapVertex]

/-- The edge of a natural isomorphism from `F` to `F'` starts at the vertex of `F`: the
`m`-simplex of the nerve of `D` that is the chain of `F`. -/
theorem vertexEquiv_δ_one_natIsoEdge {F F' : ULift.{u} (Fin (m + 1)) ⥤ D} (α : F ≅ F') :
    vertexEquiv (nerve D) m (((classifyingDiagram (nerve D)).obj (op ⦋m⦌)).δ 1 (natIsoEdge α)) =
      yonedaEquiv ((stdSimplex.isoNerve.{u} m).hom ≫ nerveMap F) := by
  refine vertexEquiv_mk_mapVertex _ _ _ ?_
  refine (δ_one_mapSimplex _).trans (congrArg mapVertex ?_)
  rw [← ι₀_nerveHomotopy α.hom, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The edge of a natural isomorphism from `F` to `F'` ends at the vertex of `F'`. -/
theorem vertexEquiv_δ_zero_natIsoEdge {F F' : ULift.{u} (Fin (m + 1)) ⥤ D} (α : F ≅ F') :
    vertexEquiv (nerve D) m (((classifyingDiagram (nerve D)).obj (op ⦋m⦌)).δ 0 (natIsoEdge α)) =
      yonedaEquiv ((stdSimplex.isoNerve.{u} m).hom ≫ nerveMap F') := by
  refine vertexEquiv_mk_mapVertex _ _ _ ?_
  refine (δ_zero_mapSimplex _).trans (congrArg mapVertex ?_)
  rw [← ι₁_nerveHomotopy α.hom, ← Category.assoc, ← Category.assoc]
  congr 1


/-! ### Arrows, composition and the fibres of source and target -/

/-- The vertex of the space of arrows of the classifying diagram of the nerve of `D` given by a
morphism of `D`. -/
noncomputable def arrowVertex {x y : D} (f : x ⟶ y) :
    ((classifyingDiagram (nerve D)).obj (op ⦋1⦌)) _⦋0⦌ :=
  (vertexEquiv (nerve D) 1).symm (nerve.edgeMk f).edge

/-- The vertex of a morphism corresponds to the edge of the morphism in the nerve. -/
theorem vertexEquiv_arrowVertex {x y : D} (f : x ⟶ y) :
    vertexEquiv (nerve D) 1 (arrowVertex f) = (nerve.edgeMk f).edge :=
  Equiv.apply_symm_apply _ _

/-- The face maps of the classifying diagram act on the vertices of its spaces as the face
maps of `C` act on simplices. -/
theorem vertexEquiv_δ_app (C : SSet.{u}) {k : ℕ} (i : Fin (k + 2))
    (v : ((classifyingDiagram C).obj (op ⦋k + 1⦌)) _⦋0⦌) :
    vertexEquiv C k (((classifyingDiagram C).δ i).app _ v) = C.δ i (vertexEquiv C (k + 1) v) :=
  vertexEquiv_map C (SimplexCategory.δ i) v

/-- The source of the vertex of a morphism from `x` to `y` is the object `x`. -/
theorem vertexEquivNerve_δ_one_arrowVertex {x y : D} (f : x ⟶ y) :
    vertexEquivNerve D (((classifyingDiagram (nerve D)).δ 1).app _ (arrowVertex f)) = x := by
  have h : vertexEquiv (nerve D) 0 (((classifyingDiagram (nerve D)).δ 1).app _ (arrowVertex f)) =
      nerveEquiv.symm x :=
    (vertexEquiv_δ_app (nerve D) 1 (arrowVertex f)).trans
      ((congrArg ((nerve D).δ 1) (vertexEquiv_arrowVertex f)).trans (nerve.edgeMk f).src_eq)
  exact (congrArg nerveEquiv h).trans (Equiv.apply_symm_apply _ _)

/-- The target of the vertex of a morphism from `x` to `y` is the object `y`. -/
theorem vertexEquivNerve_δ_zero_arrowVertex {x y : D} (f : x ⟶ y) :
    vertexEquivNerve D (((classifyingDiagram (nerve D)).δ 0).app _ (arrowVertex f)) = y := by
  have h : vertexEquiv (nerve D) 0 (((classifyingDiagram (nerve D)).δ 0).app _ (arrowVertex f)) =
      nerveEquiv.symm y :=
    (vertexEquiv_δ_app (nerve D) 0 (arrowVertex f)).trans
      ((congrArg ((nerve D).δ 0) (vertexEquiv_arrowVertex f)).trans (nerve.edgeMk f).tgt_eq)
  exact (congrArg nerveEquiv h).trans (Equiv.apply_symm_apply _ _)

/-- The fibre of source and target over a pair of objects: a vertex of the space of arrows of
the classifying diagram of the nerve of `D` with source `x` and target `y` is the vertex of
exactly one morphism from `x` to `y`. -/
theorem existsUnique_arrowVertex_eq {x y : D}
    (v : ((classifyingDiagram (nerve D)).obj (op ⦋1⦌)) _⦋0⦌)
    (hx : vertexEquivNerve D (((classifyingDiagram (nerve D)).δ 1).app _ v) = x)
    (hy : vertexEquivNerve D (((classifyingDiagram (nerve D)).δ 0).app _ v) = y) :
    ∃! f : x ⟶ y, arrowVertex f = v := by
  have h₁ : (nerve D).δ 1 (vertexEquiv (nerve D) 1 v) = nerveEquiv.symm x :=
    (vertexEquiv_δ_app (nerve D) 1 v).symm.trans ((Equiv.symm_apply_eq nerveEquiv).2 hx.symm).symm
  have h₀ : (nerve D).δ 0 (vertexEquiv (nerve D) 1 v) = nerveEquiv.symm y :=
    (vertexEquiv_δ_app (nerve D) 0 v).symm.trans ((Equiv.symm_apply_eq nerveEquiv).2 hy.symm).symm
  obtain ⟨f, hf⟩ := exists_eq_mk₁ _ h₁ h₀
  refine ⟨f, (Equiv.symm_apply_eq _).2 hf.symm, fun g hg => mk₁_injective ?_⟩
  exact (vertexEquiv_arrowVertex g).symm.trans ((congrArg _ hg).trans hf)

/-- The Segal condition on vertices, in degree `2`: a composable pair of morphisms of `D` is the
pair of outer faces of exactly one vertex of the space in degree `2` of the classifying diagram
of the nerve of `D`, and the inner face of that vertex is the vertex of the composite. -/
theorem existsUnique_vertex_obj_two {x y z : D} (f : x ⟶ y) (g : y ⟶ z) :
    ∃! v : ((classifyingDiagram (nerve D)).obj (op ⦋2⦌)) _⦋0⦌,
      ((classifyingDiagram (nerve D)).δ 2).app _ v = arrowVertex f ∧
        ((classifyingDiagram (nerve D)).δ 0).app _ v = arrowVertex g ∧
        ((classifyingDiagram (nerve D)).δ 1).app _ v = arrowVertex (f ≫ g) := by
  have key : ∀ (i : Fin 3) {a b : D} (h : a ⟶ b),
      (nerve D).δ i (ComposableArrows.mk₂ f g) = (nerve.edgeMk h).edge →
      ((classifyingDiagram (nerve D)).δ i).app _
        ((vertexEquiv (nerve D) 2).symm (ComposableArrows.mk₂ f g)) = arrowVertex h := by
    intro i a b h hi
    apply (vertexEquiv (nerve D) 1).injective
    refine (vertexEquiv_δ_app (nerve D) i _).trans ?_
    refine (congrArg ((nerve D).δ i) (Equiv.apply_symm_apply (vertexEquiv (nerve D) 2) _)).trans ?_
    exact hi.trans (vertexEquiv_arrowVertex h).symm
  refine ⟨(vertexEquiv (nerve D) 2).symm (ComposableArrows.mk₂ f g),
    ⟨key 2 f (nerve.δ₂_mk₂_eq f g), key 0 g (nerve.δ₀_mk₂_eq f g),
      key 1 (f ≫ g) (nerve.δ₁_mk₂_eq f g)⟩, ?_⟩
  rintro w ⟨h₂, h₀, -⟩
  refine (Equiv.eq_symm_apply _).2 (eq_of_δ_two_of_δ_zero ?_ ?_)
  · exact (vertexEquiv_δ_app (nerve D) 2 w).symm.trans ((congrArg _ h₂).trans
      ((vertexEquiv_arrowVertex f).trans (nerve.δ₂_mk₂_eq f g).symm))
  · exact (vertexEquiv_δ_app (nerve D) 0 w).symm.trans ((congrArg _ h₀).trans
      ((vertexEquiv_arrowVertex g).trans (nerve.δ₀_mk₂_eq f g).symm))

end Levels

end ClassifyingDiagramSanity

end InfinityCat
