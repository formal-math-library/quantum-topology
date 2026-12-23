/-
Diagrams of one and the same oriented uni-trivalent graph.
-/
import Canon.Jacobi.DiagramIsomorphism
import Canon.Jacobi.TangleDiagram
import Canon.Lemmas.Checks.JacobiKontsevich.UniTrivalentGraph

/-!
# Diagrams of one uni-trivalent graph

Every finite oriented uni-trivalent graph is given by a `Jacobi.Diagram`, after its vertices have
been named and the half-edges at each trivalent vertex numbered along the cyclic order.  Two
diagrams give the same graph exactly when they differ by these choices: by the names of the vertices
and by rotations of the numbers at the trivalent vertices.

## Main results

* `Checks.UniTrivalentGraph.exists_isSame_iff`: the diagrams of a given graph.
-/

namespace Checks.UniTrivalentGraph

open Jacobi Equiv.Perm

variable {V W L M : Type*}

/-- Rotating `k` times at a trivalent vertex adds `k` to the number of a half-edge. -/
theorem rotate_pow_inl (v : V) : ∀ i k : Fin 3,
    (rotate ^ (k : ℕ)) (Sum.inl (v, i) : HalfEdge V L) = Sum.inl (v, i + k)
  | i, 0 => congrArg (fun j => Sum.inl (v, j)) (add_zero i).symm
  | _, 1 => rfl
  | i, 2 => congrArg (fun j => Sum.inl (v, j))
      ((by decide : ∀ i : Fin 3, i + 1 + 1 = i + 2) i)

/-- The half-edges at a trivalent vertex are its three numbered half-edges. -/
theorem setOf_vertexOf_inl (v : V) :
    {h : HalfEdge V L | Diagram.vertexOf h = Sum.inl v} =
      Set.range fun i : Fin 3 => Sum.inl (v, i) := by
  ext h
  rcases h with ⟨w, i⟩ | l
  · simp [Diagram.vertexOf, eq_comm]
  · simp [Diagram.vertexOf]

/-- There are three half-edges at a trivalent vertex. -/
theorem ncard_setOf_vertexOf_inl (v : V) :
    {h : HalfEdge V L | Diagram.vertexOf h = Sum.inl v}.ncard = 3 := by
  rw [setOf_vertexOf_inl, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  exact fun i j h => by simpa using h

/-- At a leg there is one half-edge. -/
theorem setOf_vertexOf_inr (l : L) :
    {h : HalfEdge V L | Diagram.vertexOf h = Sum.inr l} = {Sum.inr l} := by
  ext h
  rcases h with ⟨w, i⟩ | l <;> simp [Diagram.vertexOf]

/-- The rotation runs through the half-edges at a vertex in one cycle. -/
theorem isCycleOn_rotate (n : V ⊕ L) :
    rotate.IsCycleOn {h : HalfEdge V L | Diagram.vertexOf h = n} := by
  rcases n with v | l
  · rw [setOf_vertexOf_inl]
    refine ⟨⟨?_, rotate.injective.injOn, ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨i + 1, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inl (v, i - 1), ⟨i - 1, rfl⟩, by simp [rotate]⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      refine ⟨((j - i : Fin 3) : ℕ), ?_⟩
      rw [zpow_natCast, rotate_pow_inl]
      simp
  · rw [setOf_vertexOf_inr, isCycleOn_singleton]
    rfl

/-- A bijection of the half-edges that respects the vertices and the cyclic orders is given by
bijections of the trivalent vertices and of the legs and a rotation at each trivalent vertex. -/
theorem exists_eq_map_of_rotate {ν : V ⊕ L ≃ W ⊕ M} {η : HalfEdge V L ≃ HalfEdge W M}
    (hν : ∀ x, Diagram.vertexOf (η x) = ν (Diagram.vertexOf x))
    (hrotate : ∀ x, rotate (η x) = η (rotate x)) :
    ∃ (f : V ≃ W) (g : L ≃ M) (r : V → Fin 3),
      ∀ x, η x = Sum.map (fun p : V × Fin 3 => (f p.1, p.2 + r p.1)) g x := by
  have hV : ∀ v : V, ∃ (w : W) (i : Fin 3), η (Sum.inl (v, 0)) = Sum.inl (w, i) := by
    intro v
    rcases h : η (Sum.inl (v, 0)) with ⟨w, i⟩ | m
    · exact ⟨w, i, rfl⟩
    · have h1 := hrotate (Sum.inl (v, 0))
      rw [h] at h1
      have h2 : (Sum.inl (v, 0) : HalfEdge V L) = Sum.inl (v, 0 + 1) :=
        η.injective (h.trans h1)
      simp at h2
  have hL : ∀ l : L, ∃ m : M, η (Sum.inr l) = Sum.inr m := by
    intro l
    rcases h : η (Sum.inr l) with ⟨w, i⟩ | m
    · have h1 := hrotate (Sum.inr l)
      rw [h] at h1
      have h2 : (Sum.inl (w, i + 1) : HalfEdge W M) = Sum.inl (w, i) := h1.trans h
      simp at h2
    · exact ⟨m, rfl⟩
  choose f r hf using hV
  choose g hg using hL
  have hη : ∀ (v : V) (j : Fin 3), η (Sum.inl (v, j)) = Sum.inl (f v, j + r v) := by
    intro v j
    have h1 : η (Sum.inl (v, 1)) = Sum.inl (f v, r v + 1) :=
      (hrotate (Sum.inl (v, 0))).symm.trans (congrArg rotate (hf v))
    match j with
    | 0 => rw [hf, zero_add]
    | 1 => rw [h1, add_comm]
    | 2 =>
      refine ((hrotate (Sum.inl (v, 1))).symm.trans (congrArg rotate h1)).trans ?_
      exact congrArg (fun i => Sum.inl (f v, i))
        ((by decide : ∀ i : Fin 3, i + 1 + 1 = 2 + i) (r v))
  have hνV : ∀ v, ν (Sum.inl v) = Sum.inl (f v) := fun v =>
    (hν (Sum.inl (v, 0))).symm.trans (congrArg Diagram.vertexOf (hf v))
  have hνL : ∀ l, ν (Sum.inr l) = Sum.inr (g l) := fun l =>
    (hν (Sum.inr l)).symm.trans (congrArg Diagram.vertexOf (hg l))
  have hfb : Function.Bijective f := by
    refine ⟨fun v v' h => Sum.inl_injective (ν.injective ?_), fun w => ?_⟩
    · rw [hνV, hνV, h]
    · obtain ⟨v | l, h⟩ := ν.surjective (Sum.inl w)
      · exact ⟨v, Sum.inl_injective ((hνV v).symm.trans h)⟩
      · exact absurd ((hνL l).symm.trans h) Sum.inr_ne_inl
  have hgb : Function.Bijective g := by
    refine ⟨fun l l' h => Sum.inr_injective (ν.injective ?_), fun m => ?_⟩
    · rw [hνL, hνL, h]
    · obtain ⟨v | l, h⟩ := ν.surjective (Sum.inr m)
      · exact absurd ((hνV v).symm.trans h) Sum.inl_ne_inr
      · exact ⟨l, Sum.inr_injective ((hνL l).symm.trans h)⟩
  refine ⟨Equiv.ofBijective f hfb, Equiv.ofBijective g hgb, r, ?_⟩
  rintro (⟨v, j⟩ | l)
  · exact hη v j
  · exact hg l

/-- The two functions that give the vertex of a half-edge agree. -/
theorem vertexOf_eq (x : HalfEdge V L) : vertexOf x = Diagram.vertexOf x := by
  rcases x with ⟨v, i⟩ | l <;> rfl

section IsSame

variable {P E : Type*} {G : OrientedGraph P E} {D : Jacobi.Diagram V L} {D' : Jacobi.Diagram W M}
  {f : P ≃ V ⊕ L} {e : E × Fin 2 ≃ HalfEdge V L}

/-- If the diagram `D` gives the graph `G`, the two halves of an edge of `G` are paired in `D`. -/
theorem IsSame.pair_apply (h : IsSame G D f e) (a : E) (i : Fin 2) :
    D.pair (e (a, i)) = e (a, 1 - i) := by
  match i with
  | 0 => exact h.pair a
  | 1 => exact (congrArg D.pair (h.pair a)).symm.trans (D.pair_pair _)

/-- Let the diagram `D` give the graph `G`.  Then `D'` gives `G` too exactly when, after the legs of
`D` have been renamed, a bijection of the trivalent vertices and a rotation of the half-edges at
each of them carry `D` to `D'`. -/
theorem exists_isSame_iff (h : IsSame G D f e) : (∃ f' e', IsSame G D' f' e') ↔
    ∃ g : L ≃ M, (D.map (Equiv.sumCongr (Equiv.refl _) g)).IsIsomorphicTo D' := by
  constructor
  · rintro ⟨f', e', h'⟩
    obtain ⟨u, g, r, hη⟩ := exists_eq_map_of_rotate (ν := f.symm.trans f') (η := e.symm.trans e')
      (fun x => by
        obtain ⟨y, rfl⟩ := e.surjective x
        simp [← vertexOf_eq, ← h.vertex, ← h'.vertex])
      fun x => by
        obtain ⟨y, rfl⟩ := e.surjective x
        simp [← h.next, ← h'.next]
    refine ⟨g, u, r, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := (Equiv.sumCongr (Equiv.refl _) g).surjective x
    have hx : ∀ y : HalfEdge V L, Sum.map (fun p : V × Fin 3 => (u p.1, p.2 + r p.1)) id
        (Equiv.sumCongr (Equiv.refl _) g y) = e' (e.symm y) := by
      rintro (⟨v, j⟩ | l)
      · exact (hη (Sum.inl (v, j))).symm
      · exact (hη (Sum.inr l)).symm
    rw [Jacobi.Diagram.map_pair_apply, hx, hx]
    obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective y
    rw [h.pair_apply, e.symm_apply_apply, e.symm_apply_apply, h'.pair_apply]
  · rintro ⟨g, u, r, hu⟩
    have hx : ∀ y : HalfEdge V L, Sum.map (fun p : V × Fin 3 => (u p.1, p.2 + r p.1)) id
        (Equiv.sumCongr (Equiv.refl _) g y) =
        Equiv.sumCongr (Equiv.prodShear u fun v => Equiv.addRight (r v)) g y := by
      rintro (⟨v, j⟩ | l) <;> rfl
    refine ⟨f.trans (Equiv.sumCongr u g),
      e.trans (Equiv.sumCongr (Equiv.prodShear u fun v => Equiv.addRight (r v)) g), ?_, ?_, ?_⟩
    · intro x
      change Equiv.sumCongr u g (f (G.vertex x)) = _
      rw [h.vertex]
      change _ = vertexOf (Equiv.sumCongr (Equiv.prodShear u fun v => Equiv.addRight (r v)) g (e x))
      rcases e x with ⟨v, j⟩ | l <;> rfl
    · intro a
      have := hu (Equiv.sumCongr (Equiv.refl _) g (e (a, 0)))
      rw [Jacobi.Diagram.map_pair_apply, hx, hx, h.pair] at this
      exact this
    · intro x
      change Equiv.sumCongr (Equiv.prodShear u fun v => Equiv.addRight (r v)) g (e (G.next x)) =
        rotate (Equiv.sumCongr (Equiv.prodShear u fun v => Equiv.addRight (r v)) g (e x))
      rw [h.next]
      rcases e x with ⟨v, j⟩ | l
      · exact congrArg (fun i => Sum.inl (u v, i)) (add_right_comm j 1 (r v))
      · rfl

end IsSame

end Checks.UniTrivalentGraph
