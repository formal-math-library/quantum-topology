import Canon.Jacobi.Sum
import Canon.Jacobi.TangleDiagram
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-!
# Operations on uni-trivalent diagrams

Renaming of legs, connectedness, replacement of a trivalent vertex by a diagram with three legs, and
the connected sum along two half-edges.
-/

namespace Jacobi

namespace Diagram

variable {V W W' U L M : Type*}

/-- The bijection of half-edges induced by a bijection of the legs. -/
def legEquiv (V : Type*) (e : L ≃ M) : HalfEdge V L ≃ HalfEdge V M :=
  Equiv.sumCongr (Equiv.refl (V × Fin 3)) e

/-- Renaming the legs of a diagram along a bijection: the leg `l` becomes the leg `e l`. -/
def relabelLegs (e : L ≃ M) (D : Diagram V L) : Diagram V M := D.map (legEquiv V e)

/-- A diagram is connected when it has a vertex or a leg and any two of its vertices and legs are
joined by a chain of edges, that is, when its underlying graph is connected.

See more: standard textbooks
Convention: the diagram without vertices and legs is not connected. -/
def Connected (D : Diagram V L) : Prop :=
  Nonempty (V ⊕ L) ∧ ∀ a b : V ⊕ L, D.Linked a b

/-- Every leg is joined by its edge to a trivalent vertex: no edge joins two legs. -/
def LegsOnVertices (D : Diagram V L) : Prop :=
  ∀ l : L, ∃ p : V × Fin 3, D.pair (Sum.inr l) = Sum.inl p

/-- The half-edges of a diagram whose vertices are of two kinds, with those at the vertices of
the first kind split off. -/
def splitEquiv (W U L : Type*) : HalfEdge (W ⊕ U) L ≃ (W × Fin 3) ⊕ HalfEdge U L where
  toFun
    | Sum.inl (Sum.inl w, i) => Sum.inl (w, i)
    | Sum.inl (Sum.inr u, k) => Sum.inr (Sum.inl (u, k))
    | Sum.inr m => Sum.inr (Sum.inr m)
  invFun
    | Sum.inl (w, i) => Sum.inl (Sum.inl w, i)
    | Sum.inr (Sum.inl (u, k)) => Sum.inl (Sum.inr u, k)
    | Sum.inr (Sum.inr m) => Sum.inr m
  left_inv x := by rcases x with ⟨w | u, i⟩ | m <;> rfl
  right_inv x := by rcases x with ⟨w, i⟩ | ⟨u, k⟩ | m <;> rfl

/-- The bijection between the half-edges of two diagrams with a common part `U`, `L` that is
induced by a bijection `g` of the half-edges at the other vertices. -/
def partEquiv (U L : Type*) (g : W × Fin 3 ≃ W' × Fin 3) :
    HalfEdge (W ⊕ U) L ≃ HalfEdge (W' ⊕ U) L :=
  (splitEquiv W U L).trans ((Equiv.sumCongr g (Equiv.refl _)).trans (splitEquiv W' U L).symm)

@[simp]
theorem partEquiv_inl_inl (g : W × Fin 3 ≃ W' × Fin 3) (w : W) (i : Fin 3) :
    partEquiv U L g (Sum.inl (Sum.inl w, i)) = Sum.inl (Sum.inl (g (w, i)).1, (g (w, i)).2) := rfl

@[simp]
theorem partEquiv_inl_inr (g : W × Fin 3 ≃ W' × Fin 3) (u : U) (k : Fin 3) :
    partEquiv U L g (Sum.inl (Sum.inr u, k)) = Sum.inl (Sum.inr u, k) := rfl

@[simp]
theorem partEquiv_inr (g : W × Fin 3 ≃ W' × Fin 3) (m : L) :
    partEquiv U L g (Sum.inr m) = Sum.inr m := rfl

theorem partEquiv_prodCongr (f : W ≃ W') :
    partEquiv U L (Equiv.prodCongr f (Equiv.refl (Fin 3))) =
      vertexEquiv L (Equiv.sumCongr f (Equiv.refl U)) := by
  ext x; rcases x with ⟨w | u, i⟩ | m <;> rfl

theorem partEquiv_swap [DecidableEq W] [DecidableEq U] [DecidableEq L] (a b : W × Fin 3) :
    partEquiv U L (Equiv.swap a b) =
      Equiv.swap (Sum.inl (Sum.inl a.1, a.2)) (Sum.inl (Sum.inl b.1, b.2)) := by
  have h := Equiv.symm_trans_swap_trans (Sum.inl a) (Sum.inl b) (splitEquiv W U L).symm
  rw [Equiv.symm_symm] at h
  have h2 : Equiv.sumCongr (Equiv.swap a b) (Equiv.refl (HalfEdge U L)) =
      Equiv.swap (Sum.inl a) (Sum.inl b) := Equiv.Perm.sumCongr_swap_refl a b
  rw [partEquiv, h2, ← Equiv.trans_assoc, h]
  rfl

theorem LegsOnVertices.map {E : Diagram W M} (hE : E.LegsOnVertices) (g : W × Fin 3 ≃ W' × Fin 3) :
    (E.map (Equiv.sumCongr g (Equiv.refl M))).LegsOnVertices := by
  intro l
  obtain ⟨p, hp⟩ := hE l
  exact ⟨g p, by simp [hp]⟩

theorem legsOnVertices_map_iff {E : Diagram W M} (g : W × Fin 3 ≃ W' × Fin 3) :
    (E.map (Equiv.sumCongr g (Equiv.refl M))).LegsOnVertices ↔ E.LegsOnVertices := by
  refine ⟨fun h => ?_, fun h => h.map g⟩
  have := h.map g.symm
  rwa [map_map, Equiv.sumCongr_trans, Equiv.self_trans_symm, Equiv.trans_refl,
    Equiv.sumCongr_refl, map_refl] at this

section replaceVertex

variable [DecidableEq V]

/-- Where an edge of `D` ends once the vertex `v` is replaced by the diagram `E` with three legs:
at the same half-edge `y`, unless `y` is the half-edge `(v, k)`, in which case the edge goes on
through the leg `k` of `E` to the half-edge of `E` that this leg is paired with. If that is again
a leg of `E`, the value `x` is returned. -/
def replaceVertexEnd (v : V) (E : Diagram W (Fin 3)) (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L) :
    HalfEdge V L → HalfEdge (W ⊕ {u : V // u ≠ v}) L
  | Sum.inl (u, k) =>
    if h : u = v then
      match E.pair (Sum.inr k) with
      | Sum.inl (w, i) => Sum.inl (Sum.inl w, i)
      | Sum.inr _ => x
    else Sum.inl (Sum.inr ⟨u, h⟩, k)
  | Sum.inr m => Sum.inr m

/-- The pairing of the diagram obtained from `D` by replacing the trivalent vertex `v` by the
diagram `E` with three legs, the leg `l` of `E` taking the place of the half-edge `(v, l)`. An
edge of `E` that ends at the leg `l` goes on along the edge of `D` at `(v, l)`; an edge of `D`
that ends at `(v, k)` goes on along the edge of `E` at the leg `k`. -/
def replaceVertexFun (D : Diagram V L) (v : V) (E : Diagram W (Fin 3)) :
    HalfEdge (W ⊕ {u : V // u ≠ v}) L → HalfEdge (W ⊕ {u : V // u ≠ v}) L
  | Sum.inl (Sum.inl w, i) =>
    match E.pair (Sum.inl (w, i)) with
    | Sum.inl (w', i') => Sum.inl (Sum.inl w', i')
    | Sum.inr l => replaceVertexEnd v E (Sum.inl (Sum.inl w, i)) (D.pair (Sum.inl (v, l)))
  | Sum.inl (Sum.inr u, k) => replaceVertexEnd v E (Sum.inl (Sum.inr u, k)) (D.pair (Sum.inl (u.1, k)))
  | Sum.inr m => replaceVertexEnd v E (Sum.inr m) (D.pair (Sum.inr m))

theorem replaceVertexEnd_of_ne (v : V) (E : Diagram W (Fin 3)) (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L)
    {u : V} (h : u ≠ v) (k : Fin 3) :
    replaceVertexEnd v E x (Sum.inl (u, k)) = Sum.inl (Sum.inr ⟨u, h⟩, k) := by
  simp [replaceVertexEnd, h]

theorem replaceVertexEnd_self (v : V) (E : Diagram W (Fin 3)) (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L)
    {k : Fin 3} {w : W} {i : Fin 3} (h : E.pair (Sum.inr k) = Sum.inl (w, i)) :
    replaceVertexEnd v E x (Sum.inl (v, k)) = Sum.inl (Sum.inl w, i) := by
  simp [replaceVertexEnd, h]

@[simp]
theorem replaceVertexEnd_inr (v : V) (E : Diagram W (Fin 3)) (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L)
    (m : L) : replaceVertexEnd v E x (Sum.inr m) = Sum.inr m := rfl

theorem replaceVertexEnd_congr (v : V) {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices)
    (x x' : HalfEdge (W ⊕ {u : V // u ≠ v}) L) (y : HalfEdge V L) :
    replaceVertexEnd v E x y = replaceVertexEnd v E x' y := by
  rcases y with ⟨u, k⟩ | m
  · by_cases h : u = v
    · subst h
      obtain ⟨⟨w, i⟩, hp⟩ := hE k
      rw [replaceVertexEnd_self _ _ _ hp, replaceVertexEnd_self _ _ _ hp]
    · rw [replaceVertexEnd_of_ne _ _ _ h, replaceVertexEnd_of_ne _ _ _ h]
  · rfl

theorem replaceVertexEnd_injective (v : V) {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices)
    (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L) :
    Function.Injective (replaceVertexEnd (L := L) v E x) := by
  intro y y' hyy
  rcases y with ⟨u, k⟩ | m <;> rcases y' with ⟨u', k'⟩ | m'
  · by_cases h : u = v <;> by_cases h' : u' = v
    · subst h; subst h'
      obtain ⟨⟨w, i⟩, hp⟩ := hE k
      obtain ⟨⟨w', i'⟩, hp'⟩ := hE k'
      rw [replaceVertexEnd_self _ _ _ hp, replaceVertexEnd_self _ _ _ hp'] at hyy
      have : E.pair (Sum.inr k) = E.pair (Sum.inr k') := by
        rw [hp, hp']; simpa using hyy
      have := E.pair.injective this
      simp_all
    · subst h
      obtain ⟨⟨w, i⟩, hp⟩ := hE k
      rw [replaceVertexEnd_self _ _ _ hp, replaceVertexEnd_of_ne _ _ _ h'] at hyy
      simp at hyy
    · subst h'
      obtain ⟨⟨w', i'⟩, hp'⟩ := hE k'
      rw [replaceVertexEnd_of_ne _ _ _ h, replaceVertexEnd_self _ _ _ hp'] at hyy
      simp at hyy
    · rw [replaceVertexEnd_of_ne _ _ _ h, replaceVertexEnd_of_ne _ _ _ h'] at hyy
      simp at hyy
      simp [hyy.1, hyy.2]
  · by_cases h : u = v
    · subst h
      obtain ⟨⟨w, i⟩, hp⟩ := hE k
      rw [replaceVertexEnd_self _ _ _ hp] at hyy
      simp at hyy
    · rw [replaceVertexEnd_of_ne _ _ _ h] at hyy
      simp at hyy
  · by_cases h' : u' = v
    · subst h'
      obtain ⟨⟨w', i'⟩, hp'⟩ := hE k'
      rw [replaceVertexEnd_self _ _ _ hp'] at hyy
      simp at hyy
    · rw [replaceVertexEnd_of_ne _ _ _ h'] at hyy
      simp at hyy
  · simpa using hyy

theorem replaceVertexFun_of_vertex (D : Diagram V L) (v : V) (E : Diagram W (Fin 3)) {w w' : W}
    {i i' : Fin 3} (h : E.pair (Sum.inl (w, i)) = Sum.inl (w', i')) :
    D.replaceVertexFun v E (Sum.inl (Sum.inl w, i)) = Sum.inl (Sum.inl w', i') := by
  simp [replaceVertexFun, h]

theorem replaceVertexFun_of_leg (D : Diagram V L) (v : V) (E : Diagram W (Fin 3)) {w : W}
    {i l : Fin 3} (h : E.pair (Sum.inl (w, i)) = Sum.inr l) :
    D.replaceVertexFun v E (Sum.inl (Sum.inl w, i)) =
      replaceVertexEnd v E (Sum.inl (Sum.inl w, i)) (D.pair (Sum.inl (v, l))) := by
  simp [replaceVertexFun, h]

/-- Following an edge of `D` from the end of `y` in the new diagram leads to the end of its
partner. -/
theorem replaceVertexFun_replaceVertexEnd (D : Diagram V L) (v : V) {E : Diagram W (Fin 3)}
    (hE : E.LegsOnVertices) (x x' : HalfEdge (W ⊕ {u : V // u ≠ v}) L) (y : HalfEdge V L) :
    D.replaceVertexFun v E (replaceVertexEnd v E x y) = replaceVertexEnd v E x' (D.pair y) := by
  rcases y with ⟨u, k⟩ | m
  · by_cases h : u = v
    · subst h
      obtain ⟨⟨w, i⟩, hp⟩ := hE k
      rw [replaceVertexEnd_self _ _ _ hp, replaceVertexFun_of_leg D u E ((E.pair_eq_iff).mp hp).symm]
      exact replaceVertexEnd_congr _ hE _ _ _
    · rw [replaceVertexEnd_of_ne _ _ _ h]
      exact replaceVertexEnd_congr _ hE _ _ _
  · exact replaceVertexEnd_congr _ hE _ _ _

/-- Every half-edge of the new diagram is the end of a half-edge of `D`, or lies on an edge of `E`
that joins two trivalent vertices. -/
theorem exists_replaceVertexEnd_or (v : V) (E : Diagram W (Fin 3))
    (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L) :
    (∃ y : HalfEdge V L, replaceVertexEnd v E x y = x) ∨
      ∃ w i w' i', x = Sum.inl (Sum.inl w, i) ∧ E.pair (Sum.inl (w, i)) = Sum.inl (w', i') := by
  rcases x with ⟨w | u, i⟩ | m
  · rcases h : E.pair (Sum.inl (w, i)) with ⟨w', i'⟩ | l
    · exact Or.inr ⟨w, i, w', i', rfl, h⟩
    · exact Or.inl ⟨Sum.inl (v, l), replaceVertexEnd_self _ _ _ ((E.pair_eq_iff).mp h).symm⟩
  · exact Or.inl ⟨Sum.inl (u.1, i), replaceVertexEnd_of_ne _ _ _ u.2 _⟩
  · exact Or.inl ⟨Sum.inr m, rfl⟩

theorem replaceVertexFun_involutive (D : Diagram V L) (v : V) {E : Diagram W (Fin 3)}
    (hE : E.LegsOnVertices) : Function.Involutive (D.replaceVertexFun v E) := by
  intro x
  rcases exists_replaceVertexEnd_or v E x with ⟨y, hy⟩ | ⟨w, i, w', i', rfl, h⟩
  · rw [← hy, replaceVertexFun_replaceVertexEnd D v hE x x, replaceVertexFun_replaceVertexEnd D v hE x x, D.pair_pair]
  · rw [replaceVertexFun_of_vertex D v E h, replaceVertexFun_of_vertex D v E ((E.pair_eq_iff).mp h).symm]

theorem replaceVertexFun_ne (D : Diagram V L) (v : V) {E : Diagram W (Fin 3)}
    (hE : E.LegsOnVertices) (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L) :
    D.replaceVertexFun v E x ≠ x := by
  rcases exists_replaceVertexEnd_or v E x with ⟨y, hy⟩ | ⟨w, i, w', i', rfl, h⟩
  · intro hx
    rw [← hy, replaceVertexFun_replaceVertexEnd D v hE x x] at hx
    exact D.pair_ne y (replaceVertexEnd_injective v hE x hx)
  · rw [replaceVertexFun_of_vertex D v E h]
    intro hx
    have : (w', i') = (w, i) := by simpa using hx
    exact E.pair_ne (Sum.inl (w, i)) (by rw [h, this])


/-- The diagram obtained from `D` by cutting out its trivalent vertex `v` and filling the gap
with a diagram `E` with three numbered legs, the leg `l` of `E` continuing along the edge of `D`
that left `v` by the half-edge `(v, l)`, for `l = 0, 1, 2`.  The cyclic order `0, 1, 2` at `v` is
thereby that of the legs of `E`, and every vertex of `E` and every other vertex of `D` keeps its
own cyclic order.

No edge of `E` may join two of its legs; this holds for connected `E`.  The insertion of classes
modulo AS and IHX, `Jacobi.Diagram.insertAt`, is its linear extension. -/
def replaceVertex (D : Diagram V L) (v : V) (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices) :
    Diagram (W ⊕ {u : V // u ≠ v}) L where
  pair := (D.replaceVertexFun_involutive v hE).toPerm
  pair_pair := D.replaceVertexFun_involutive v hE
  pair_ne := D.replaceVertexFun_ne v hE
  finite_vertices :=
    haveI := D.finite_vertices
    haveI := E.finite_vertices
    inferInstance
  finite_legs := D.finite_legs

@[simp]
theorem replaceVertex_pair (D : Diagram V L) (v : V) (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices)
    (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L) :
    (D.replaceVertex v E hE).pair x = D.replaceVertexFun v E x := rfl

theorem partEquiv_replaceVertexEnd (v : V) {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices)
    (g : W × Fin 3 ≃ W' × Fin 3) (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L)
    (x' : HalfEdge (W' ⊕ {u : V // u ≠ v}) L) (y : HalfEdge V L) :
    partEquiv _ L g (replaceVertexEnd v E x y) =
      replaceVertexEnd v (E.map (Equiv.sumCongr g (Equiv.refl (Fin 3)))) x' y := by
  rcases y with ⟨u, k⟩ | m
  · by_cases h : u = v
    · subst h
      obtain ⟨⟨w, i⟩, hp⟩ := hE k
      have hp' : (E.map (Equiv.sumCongr g (Equiv.refl (Fin 3)))).pair (Sum.inr k) =
          Sum.inl ((g (w, i)).1, (g (w, i)).2) := by simp [hp]
      rw [replaceVertexEnd_self _ _ _ hp, replaceVertexEnd_self _ _ _ hp']
      rfl
    · rw [replaceVertexEnd_of_ne _ _ _ h, replaceVertexEnd_of_ne _ _ _ h]
      rfl
  · rfl

/-- Insertion is natural in the inserted diagram: a bijection of the half-edges at its vertices
acts on the result. -/
theorem replaceVertex_map (D : Diagram V L) (v : V) {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices)
    (g : W × Fin 3 ≃ W' × Fin 3) :
    D.replaceVertex v (E.map (Equiv.sumCongr g (Equiv.refl (Fin 3)))) (hE.map g) =
      (D.replaceVertex v E hE).map (partEquiv _ L g) := by
  ext x
  obtain ⟨z, rfl⟩ := (partEquiv {u : V // u ≠ v} L g).surjective x
  rw [map_pair_apply, replaceVertex_pair, replaceVertex_pair]
  rcases exists_replaceVertexEnd_or v E z with ⟨y, hy⟩ | ⟨w, i, w', i', rfl, h⟩
  · rw [← hy, replaceVertexFun_replaceVertexEnd D v hE z z,
      partEquiv_replaceVertexEnd v hE g z (partEquiv _ L g z), partEquiv_replaceVertexEnd v hE g z (partEquiv _ L g z),
      replaceVertexFun_replaceVertexEnd D v (hE.map g)]
  · rw [replaceVertexFun_of_vertex D v E h, partEquiv_inl_inl, partEquiv_inl_inl]
    exact replaceVertexFun_of_vertex D v _ (by simp [h])

end replaceVertex

section connSum

variable [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M]

/-- The connected sum of two diagrams along a half-edge `x` of the first and a half-edge `y` of
the second: in the disjoint union the two half-edges exchange their partners, so that the edges
of `x` and of `y` are cut and joined crosswise: `x` to the former partner of `y`, and `y` to the
former partner of `x`.

See more: cdm-vassiliev-book p.208 ; cdm-vassiliev-book p.209 ; ohtsuki-problems-invariants p.147
Convention: of the two ways of joining the cut edges this one joins `x` to the partner of `y`; the other way is the sum along `x` and the partner of `y`. -/
def connSum (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L) (y : HalfEdge W M) :
    Diagram (V ⊕ W) (L ⊕ M) :=
  (D.sum E).conj (Equiv.swap (sumEquiv V W L M (Sum.inl x)) (sumEquiv V W L M (Sum.inr y)))

end connSum

/-- The pairing of the tripod. -/
def tripodFun : HalfEdge (Fin 1) (Fin 3) → HalfEdge (Fin 1) (Fin 3)
  | Sum.inl (_, i) => Sum.inr i
  | Sum.inr i => Sum.inl (0, i)

theorem tripodFun_involutive : Function.Involutive tripodFun := by
  intro x; revert x; decide

/-- The tripod: one trivalent vertex, whose half-edge `i` is joined to the leg `i`. -/
def tripod : Diagram (Fin 1) (Fin 3) where
  pair := tripodFun_involutive.toPerm
  pair_pair := tripodFun_involutive
  pair_ne := by decide

/-- The pairing of the theta graph. -/
def thetaFun : HalfEdge (Fin 2) Empty → HalfEdge (Fin 2) Empty
  | Sum.inl (v, i) => Sum.inl (v + 1, -i)
  | Sum.inr e => Sum.inr e

theorem thetaFun_involutive : Function.Involutive thetaFun := by
  intro x; revert x; decide

/-- The theta graph: two trivalent vertices joined by three edges, drawn in the plane with both
vertices oriented counterclockwise: the half-edge `i` of one vertex is joined to the half-edge
`-i` of the other. -/
def theta : Diagram (Fin 2) Empty where
  pair := thetaFun_involutive.toPerm
  pair_pair := thetaFun_involutive
  pair_ne := by decide

end Diagram

end Jacobi
