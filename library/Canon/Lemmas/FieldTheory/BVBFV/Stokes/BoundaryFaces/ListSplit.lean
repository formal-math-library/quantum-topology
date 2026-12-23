/-
Insertions of graphs on a part of a list of variables.
-/
import Canon.FieldTheory.BVBFV.FeynmanState

/-!
# Splitting a list of variables

When a list of variables is split into two parts kept in their order, its boundary vertices are
those of the parts, and with a splitting of the bulk vertices so are the insertions of a graph.

## Main definitions

* `BVBFV.VariableEmbedding S l`: the variables of `S` among those of `l`, in their order.
* `BVBFV.VariableEmbedding.vertex`, `BVBFV.VariableEmbedding.insertion`: the induced maps of
  boundary vertices and of insertions.
* `BVBFV.ListSplit S R l`: the splitting of `l` into `S` and `R`.
* `BVBFV.ListSplit.vertexEquiv`, `BVBFV.ListSplit.insertionEquiv`: vertices and insertions split.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

/-- The variables of `S` found among those of `l`, in their order. -/
structure VariableEmbedding {W : GradedSpace} (S l : List W.Point) where
  /-- The position in `l` of a variable of `S`. -/
  position : Fin S.length → Fin l.length
  /-- The order is kept. -/
  strictMono : StrictMono position
  /-- The variable is the same. -/
  get_position : ∀ a, l.get (position a) = S.get a

namespace VariableEmbedding

variable {S l : List (G.variables ι).Point} (f : VariableEmbedding S l)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A boundary vertex of the part is one of the list. -/
theorem position_mem (b : Fin (boundaryCount G S)) :
    f.position ((boundaryPositions G S).get b) ∈ boundaryPositions G l := by
  have h : (boundaryPositions G S).get b ∈
      (List.finRange S.length).filter fun a => (CompositeIndex.block? (S.get a).1).isSome :=
    List.get_mem (boundaryPositions G S) b
  rw [List.mem_filter] at h
  refine List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩
  rw [f.get_position]
  exact h.2

/-- The boundary vertex of the list at a boundary vertex of the part. -/
def vertex (b : Fin (boundaryCount G S)) : Fin (boundaryCount G l) :=
  ⟨(boundaryPositions G l).idxOf (f.position ((boundaryPositions G S).get b)),
    List.idxOf_lt_length_iff.2 (f.position_mem b)⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The position of the vertex. -/
theorem get_vertex (b : Fin (boundaryCount G S)) :
    (boundaryPositions G l).get (f.vertex b) = f.position ((boundaryPositions G S).get b) := by
  unfold vertex
  exact List.idxOf_get (List.idxOf_lt_length_iff.2 (f.position_mem b))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The order of the vertices is kept. -/
theorem strictMono_vertex : StrictMono f.vertex := by
  intro b b' h
  have hs : ∀ (L : List (G.variables ι).Point),
      StrictMono (boundaryPositions G L).get := fun L =>
    ((List.pairwise_lt_finRange _).filter _).sortedLT.strictMono_get
  have := f.strictMono (hs S h)
  rw [← f.get_vertex, ← f.get_vertex] at this
  exact (hs l).lt_iff_lt.1 this

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The word of a vertex. -/
theorem blockAt_vertex (b : Fin (boundaryCount G S)) :
    blockAt G l (f.vertex b) = blockAt G S b := by
  unfold blockAt
  rw [f.get_vertex, f.get_position]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The number of fields of a vertex. -/
theorem length_blockAt_vertex (b : Fin (boundaryCount G S)) :
    (blockAt G l (f.vertex b)).2.length = (blockAt G S b).2.length := by
  rw [f.blockAt_vertex]

variable {a K : ℕ} {τ : Fin K → V.Monomial}

/-- The insertion among all of an insertion of the part. -/
def insertion (ev : Fin a → Fin K) :
    HalfEdge V G (fun i => τ (ev i)) S → HalfEdge V G τ l
  | Sum.inl h => Sum.inl ⟨ev h.1, h.2⟩
  | Sum.inr h => Sum.inr ⟨f.vertex h.1, Fin.cast (f.length_blockAt_vertex h.1).symm h.2⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The field of an insertion. -/
@[simp]
theorem field_insertion (ev : Fin a → Fin K) (g : HalfEdge V G (fun i => τ (ev i)) S) :
    (f.insertion ev g).field = g.field := by
  rcases g with g | ⟨b, p⟩
  · rfl
  · show (if _ then _ else _) = (if _ then _ else _)
    have key : ∀ (z z' : Bool × List ι) (ez : z' = z) (h : z'.2.length = z.2.length)
        (q : Fin z.2.length),
        (if z'.1 then Sum.inr (z'.2.get (Fin.cast h.symm q))
          else Sum.inl (z'.2.get (Fin.cast h.symm q)) : ι ⊕ ι) =
          if z.1 then Sum.inr (z.2.get q) else Sum.inl (z.2.get q) := by
      intro z z' ez h q
      subst ez
      rfl
    exact key _ _ (f.blockAt_vertex b) (f.length_blockAt_vertex b) p

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Different insertions of the part are different. -/
theorem injective_insertion {ev : Fin a → Fin K} (hev : Function.Injective ev) :
    Function.Injective (f.insertion (V := V) (τ := τ) ev) := by
  rintro (⟨v, p⟩ | ⟨b, p⟩) (⟨v', p'⟩ | ⟨b', p'⟩) h
  · simp only [insertion, Sum.inl.injEq, Sigma.mk.injEq] at h
    obtain rfl := hev h.1
    simp [eq_of_heq h.2]
  · simp [insertion] at h
  · simp [insertion] at h
  · simp only [insertion, Sum.inr.injEq, Sigma.mk.injEq] at h
    obtain rfl := f.strictMono_vertex.injective h.1
    obtain rfl := Fin.cast_injective _ (eq_of_heq h.2)
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Insertions of the part may be joined as in the list. -/
theorem canJoin_insertion {ev : Fin a → Fin K} (hev : Function.Injective ev)
    (g g' : HalfEdge V G (fun i => τ (ev i)) S) :
    (f.insertion ev g).CanJoin (f.insertion ev g') ↔ g.CanJoin g' := by
  simp only [HalfEdge.CanJoin, field_insertion]
  refine and_congr_right fun _ => ⟨fun H u u' hu hu' e => ?_, fun H u u' hu hu' e => ?_⟩
  · subst hu hu'
    exact H _ _ rfl rfl (congrArg ev e)
  · rcases g with g | g <;> rcases g' with g' | g' <;>
      simp only [insertion, reduceCtorEq, Sum.inl.injEq] at hu hu'
    subst hu hu'
    exact H g g' rfl rfl (hev e)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The point of an insertion. -/
theorem point_insertion (ev : Fin a → Fin K) (g : HalfEdge V G (fun i => τ (ev i)) S)
    (x : Fin K → M) (y : Fin (boundaryCount G l) → N) :
    (f.insertion ev g).point x y = g.point (x ∘ ev) (y ∘ f.vertex) := by
  rcases g with g | g <;> rfl

/-- The tangent vectors of the part of a configuration. -/
def restrict (ev : Fin a → Fin K) :
    ConfigurationVector n K (boundaryCount G l) →L[ℝ]
      ConfigurationVector n a (boundaryCount G S) :=
  (ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => EuclideanSpace ℝ (Fin (n + 1)))
        (ev i)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.pi fun b =>
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (boundaryCount G l) => EuclideanSpace ℝ (Fin n)) (f.vertex b)).comp
          (ContinuousLinearMap.snd ℝ _ _))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The differential of the point of an insertion. -/
theorem pointDeriv_insertion (ev : Fin a → Fin K) (g : HalfEdge V G (fun i => τ (ev i)) S)
    (y : Fin (boundaryCount G l) → N) :
    (f.insertion ev g).pointDeriv y = (g.pointDeriv (y ∘ f.vertex)).comp (f.restrict ev) := by
  rcases g with g | g <;> rfl

end VariableEmbedding

/-- A splitting of the list `l` into the parts `S` and `R`, each in its order. -/
structure ListSplit {W : GradedSpace} (S R l : List W.Point) where
  /-- The first part. -/
  inner : VariableEmbedding S l
  /-- The second part. -/
  outer : VariableEmbedding R l
  /-- Every variable lies in exactly one part. -/
  bijective : Function.Bijective (Sum.elim inner.position outer.position)

namespace ListSplit

variable {S R l : List (G.variables ι).Point} (L : ListSplit S R l)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Every boundary vertex lies in exactly one part. -/
theorem bijective_vertex : Function.Bijective (Sum.elim L.inner.vertex L.outer.vertex) := by
  refine ⟨L.inner.strictMono_vertex.injective.sumElim L.outer.strictMono_vertex.injective
    fun b b' h => ?_, fun b => ?_⟩
  · have e := congrArg (boundaryPositions G l).get h
    rw [L.inner.get_vertex, L.outer.get_vertex] at e
    exact Sum.inl_ne_inr (L.bijective.1 (a₁ := Sum.inl _) (a₂ := Sum.inr _) e)
  · have hb : (boundaryPositions G l).get b ∈
        (List.finRange l.length).filter fun a => (CompositeIndex.block? (l.get a).1).isSome :=
      List.get_mem (boundaryPositions G l) b
    have hget : Function.Injective (boundaryPositions G l).get :=
      List.nodup_iff_injective_get.1 ((List.nodup_finRange _).filter _)
    obtain ⟨a | a, ha⟩ := L.bijective.2 ((boundaryPositions G l).get b)
    · have hm : a ∈ boundaryPositions G S := by
        refine List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩
        rw [← L.inner.get_position a, show L.inner.position a = _ from ha]
        exact (List.mem_filter.1 hb).2
      obtain ⟨c, hc⟩ := List.get_of_mem hm
      exact ⟨Sum.inl c, hget ((L.inner.get_vertex c).trans (by rw [hc]; exact ha))⟩
    · have hm : a ∈ boundaryPositions G R := by
        refine List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩
        rw [← L.outer.get_position a, show L.outer.position a = _ from ha]
        exact (List.mem_filter.1 hb).2
      obtain ⟨c, hc⟩ := List.get_of_mem hm
      exact ⟨Sum.inr c, hget ((L.outer.get_vertex c).trans (by rw [hc]; exact ha))⟩

/-- The boundary vertices of the two parts are those of the list. -/
def vertexEquiv :
    Fin (boundaryCount G S) ⊕ Fin (boundaryCount G R) ≃ Fin (boundaryCount G l) :=
  Equiv.ofBijective _ L.bijective_vertex

variable {a o K : ℕ} (e : Fin a ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Every insertion lies on one side, and in one way. -/
theorem bijective_insertion :
    Function.Bijective (Sum.elim (L.inner.insertion (V := V) (τ := τ) (e ∘ Sum.inl))
      (L.outer.insertion (V := V) (τ := τ) (e ∘ Sum.inr))) := by
  refine ⟨(L.inner.injective_insertion (e.injective.comp Sum.inl_injective)).sumElim
    (L.outer.injective_insertion (e.injective.comp Sum.inr_injective)) ?_, fun h => ?_⟩
  · rintro (⟨v, p⟩ | ⟨b, p⟩) (⟨v', p'⟩ | ⟨b', p'⟩) h
    · simp only [VariableEmbedding.insertion, Sum.inl.injEq, Sigma.mk.injEq] at h
      exact absurd (e.injective h.1) (by simp)
    · simp [VariableEmbedding.insertion] at h
    · simp [VariableEmbedding.insertion] at h
    · simp only [VariableEmbedding.insertion, Sum.inr.injEq, Sigma.mk.injEq] at h
      exact Sum.inl_ne_inr (L.bijective_vertex.1 (a₁ := Sum.inl b) (a₂ := Sum.inr b') h.1)
  · rcases h with ⟨v, p⟩ | ⟨b, p⟩
    · obtain ⟨i | i, rfl⟩ := e.surjective v
      · exact ⟨Sum.inl (Sum.inl ⟨i, p⟩), rfl⟩
      · exact ⟨Sum.inr (Sum.inl ⟨i, p⟩), rfl⟩
    · obtain ⟨c | c, rfl⟩ := L.bijective_vertex.2 b
      · exact ⟨Sum.inl (Sum.inr ⟨c, Fin.cast (L.inner.length_blockAt_vertex c) p⟩), rfl⟩
      · exact ⟨Sum.inr (Sum.inr ⟨c, Fin.cast (L.outer.length_blockAt_vertex c) p⟩), rfl⟩

/-- The insertions of the two parts are those of the list. -/
def insertionEquiv :
    HalfEdge V G (fun i => τ ((e ∘ Sum.inl) i)) S ⊕ HalfEdge V G (fun i => τ ((e ∘ Sum.inr) i)) R ≃
      HalfEdge V G τ l :=
  Equiv.ofBijective _ (L.bijective_insertion e)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Bulk insertions on different sides lie at different vertices. -/
theorem canJoin_cross (g : HalfEdge V G (fun i => τ ((e ∘ Sum.inl) i)) S)
    (g' : HalfEdge V G (fun i => τ ((e ∘ Sum.inr) i)) R) :
    (L.inner.insertion (e ∘ Sum.inl) g).CanJoin (L.outer.insertion (e ∘ Sum.inr) g') ↔
      ((∃ i, g.field = Sum.inl i ∧ g'.field = Sum.inr i) ∨
        ∃ i, g.field = Sum.inr i ∧ g'.field = Sum.inl i) := by
  simp only [HalfEdge.CanJoin, VariableEmbedding.field_insertion, and_iff_left_iff_imp]
  intro _ u u' hu hu' h
  rcases g with g | g <;> rcases g' with g' | g' <;>
    simp only [VariableEmbedding.insertion, reduceCtorEq, Sum.inl.injEq] at hu hu'
  subst hu hu'
  exact absurd (e.injective h) (by simp)

end ListSplit

section Constructions

variable {W : GradedSpace}

/-- A list of positions of `l` in increasing order gives its variables. -/
def VariableEmbedding.ofPositions (l : List W.Point) (P : List (Fin l.length))
    (hP : P.Pairwise (· < ·)) : VariableEmbedding (P.map l.get) l where
  position a := P.get (Fin.cast (List.length_map _) a)
  strictMono a b h := hP.sortedLT.strictMono_get h
  get_position a := by simp

/-- The splitting of `l` along a set `A` of its positions. -/
def ListSplit.ofFinset (l : List W.Point) (A : Finset (Fin l.length)) :
    ListSplit (((List.finRange l.length).filter fun a => a ∈ A).map l.get)
      (((List.finRange l.length).filter fun a => a ∉ A).map l.get) l where
  inner := VariableEmbedding.ofPositions l _ ((List.pairwise_lt_finRange _).filter _)
  outer := VariableEmbedding.ofPositions l _ ((List.pairwise_lt_finRange _).filter _)
  bijective := by
    refine ⟨(VariableEmbedding.ofPositions l _ _).strictMono.injective.sumElim
      (VariableEmbedding.ofPositions l _ _).strictMono.injective fun a b h => ?_, fun x => ?_⟩
    · have ha := List.get_mem ((List.finRange l.length).filter fun a => a ∈ A)
        (Fin.cast (List.length_map _) a)
      have hb := List.get_mem ((List.finRange l.length).filter fun a => a ∉ A)
        (Fin.cast (List.length_map _) b)
      simp only [VariableEmbedding.ofPositions] at h
      rw [h] at ha
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      exact hb.2 ha.2
    · by_cases hx : x ∈ A
      · obtain ⟨i, hi⟩ := List.get_of_mem
          (show x ∈ (List.finRange l.length).filter fun a => a ∈ A by simp [hx])
        exact ⟨Sum.inl (Fin.cast (List.length_map _).symm i), hi⟩
      · obtain ⟨i, hi⟩ := List.get_of_mem
          (show x ∈ (List.finRange l.length).filter fun a => a ∉ A by simp [hx])
        exact ⟨Sum.inr (Fin.cast (List.length_map _).symm i), hi⟩

/-- The splitting of a list into its first variable and the others. -/
def ListSplit.cons (x : W.Point) (R : List W.Point) : ListSplit [x] R (x :: R) where
  inner :=
    { position := fun _ => ⟨0, Nat.succ_pos _⟩
      strictMono := fun a b h => absurd h (not_lt_of_ge (Fin.le_def.2 (by
        have := a.isLt
        have := b.isLt
        simp only [List.length_singleton] at *
        omega)))
      get_position := fun a => by fin_cases a; rfl }
  outer :=
    { position := Fin.succ
      strictMono := Fin.strictMono_succ
      get_position := fun _ => rfl }
  bijective := by
    refine ⟨Function.Injective.sumElim (fun a b _ => Subsingleton.elim (α := Fin 1) a b)
      (Fin.succ_injective _) fun a b h => Fin.succ_ne_zero b h.symm, fun y => ?_⟩
    obtain rfl | ⟨z, rfl⟩ := Fin.eq_zero_or_eq_succ (n := R.length) y
    · exact ⟨Sum.inl ⟨0, Nat.one_pos⟩, rfl⟩
    · exact ⟨Sum.inr z, rfl⟩

end Constructions

end BVBFV
