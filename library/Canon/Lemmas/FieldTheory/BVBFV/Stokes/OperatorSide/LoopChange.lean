/-
Short loops at one bulk vertex and the change of the monomial there.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutGraphs

/-!
# Short loops and changes of their vertex

A short loop at the bulk vertex `v` may be moved to every monomial with the same remaining fields.
These changes form a groupoid; a function whose sums over the changes to each configuration vanish
has sum zero over all configurations.

## Main definitions

* `BVBFV.LoopConfiguration V l v`: a cuttable edge with both ends at `v`.
* `BVBFV.VertexChange x y`: a correspondence of the fields of two configurations off their loops.

## Main results

* `BVBFV.LoopConfiguration.sum_eq_zero`: averaging over the changes.
* `BVBFV.sum_cuttableEdges_loop`: the cuttable edges which are short loops, by their vertices.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N} {k : ℕ}

/-- Joins with a short loop at the bulk vertex `v` and otherwise those of a graph. -/
structure LoopConfiguration (V : Interaction n M ι) (l : List (G.variables ι).Point)
    (v : Fin k) where
  /-- The monomials at the vertices. -/
  monomial : Fin k → V.Monomial
  /-- The component of the loop. -/
  component : ι
  /-- The `A`-end of the loop. -/
  start : Fin (V.arity (monomial v))
  /-- The `B`-end of the loop. -/
  finish : Fin (V.arity (monomial v))
  /-- The joins. -/
  joins : HalfEdge V G monomial l → HalfEdge V G monomial l ⊕ Fin l.length
  /-- The loop may be cut. -/
  cuttable : IsCuttable joins (Sum.inl ⟨v, start⟩) (Sum.inl ⟨v, finish⟩) component

variable {V : Interaction n M ι} {l : List (G.variables ι).Point}

/-- A correspondence of the insertions given vertex by vertex. -/
def vertexwiseInsertion {τ τ' : Fin k → V.Monomial}
    (e : ∀ u, Fin (V.arity (τ u)) ≃ Fin (V.arity (τ' u))) :
    HalfEdge V G τ l ≃ HalfEdge V G τ' l :=
  Equiv.sumCongr (Equiv.sigmaCongrRight e) (Equiv.refl _)

variable {v : Fin k}

/-- A correspondence of two loop configurations: the same monomials off `v`, the loops on one
another, and the same fields and joins otherwise. -/
@[ext]
structure VertexChange (x y : LoopConfiguration V l v) where
  /-- The fields at each vertex. -/
  equiv : ∀ u, Fin (V.arity (x.monomial u)) ≃ Fin (V.arity (y.monomial u))
  /-- Off the vertex the monomials agree. -/
  monomial_eq : ∀ u, u ≠ v → x.monomial u = y.monomial u
  /-- Off the vertex the fields keep their places. -/
  val_eq : ∀ u, u ≠ v → ∀ p, (equiv u p).1 = p.1
  /-- The `A`-ends correspond. -/
  map_start : equiv v x.start = y.start
  /-- The `B`-ends correspond. -/
  map_finish : equiv v x.finish = y.finish
  /-- The other fields at the vertex are equal. -/
  field_eq : ∀ p, p ≠ x.start → p ≠ x.finish →
    V.field (y.monomial v) (equiv v p) = V.field (x.monomial v) p
  /-- The joins correspond. -/
  joins_eq : ∀ h, y.joins (vertexwiseInsertion equiv h) =
    Sum.map (vertexwiseInsertion equiv) id (x.joins h)

namespace VertexChange

variable {x y z : LoopConfiguration V l v}

/-- The identical change. -/
def refl (x : LoopConfiguration V l v) : VertexChange x x where
  equiv _ := Equiv.refl _
  monomial_eq _ _ := rfl
  val_eq _ _ _ := rfl
  map_start := rfl
  map_finish := rfl
  field_eq _ _ _ := rfl
  joins_eq h := by
    have e : ⇑(vertexwiseInsertion (G := G) (l := l) fun u =>
        Equiv.refl (Fin (V.arity (x.monomial u)))) = id := by
      funext h
      rcases h with h | h <;> rfl
    rw [e, Sum.map_id_id]
    rfl

/-- The change undone. -/
def symm (c : VertexChange x y) : VertexChange y x where
  equiv u := (c.equiv u).symm
  monomial_eq u hu := (c.monomial_eq u hu).symm
  val_eq u hu p := by rw [← c.val_eq u hu, Equiv.apply_symm_apply]
  map_start := (c.equiv v).symm_apply_eq.mpr c.map_start.symm
  map_finish := (c.equiv v).symm_apply_eq.mpr c.map_finish.symm
  field_eq p h₁ h₂ := by
    have e := c.field_eq ((c.equiv v).symm p)
      (fun he => h₁ (by rw [← c.map_start, ← he, Equiv.apply_symm_apply]))
      fun he => h₂ (by rw [← c.map_finish, ← he, Equiv.apply_symm_apply])
    rw [Equiv.apply_symm_apply] at e
    exact e.symm
  joins_eq h := by
    have hinv : ∀ g, vertexwiseInsertion (G := G) (l := l) c.equiv
        (vertexwiseInsertion (fun u => (c.equiv u).symm) g) = g := fun g => by
      rcases g with ⟨u, p⟩ | g <;> simp [vertexwiseInsertion]
    have e := c.joins_eq (vertexwiseInsertion (fun u => (c.equiv u).symm) h)
    rw [hinv] at e
    rw [e]
    rcases x.joins (vertexwiseInsertion (fun u => (c.equiv u).symm) h) with g | g
    · simp only [Sum.map_inl, Sum.inl.injEq]
      rcases g with ⟨u, p⟩ | g <;> simp [vertexwiseInsertion]
    · rfl

/-- Two changes one after the other. -/
def trans (c : VertexChange x y) (d : VertexChange y z) : VertexChange x z where
  equiv u := (c.equiv u).trans (d.equiv u)
  monomial_eq u hu := (c.monomial_eq u hu).trans (d.monomial_eq u hu)
  val_eq u hu p := (d.val_eq u hu _).trans (c.val_eq u hu p)
  map_start := (congrArg (d.equiv v) c.map_start).trans d.map_start
  map_finish := (congrArg (d.equiv v) c.map_finish).trans d.map_finish
  field_eq p h₁ h₂ := (d.field_eq _ (fun he => h₁ ((c.equiv v).injective (he.trans c.map_start.symm)))
    fun he => h₂ ((c.equiv v).injective (he.trans c.map_finish.symm))).trans (c.field_eq p h₁ h₂)
  joins_eq h := by
    have hcomp : ∀ g, vertexwiseInsertion (G := G) (l := l)
        (fun u => (c.equiv u).trans (d.equiv u)) g =
          vertexwiseInsertion d.equiv (vertexwiseInsertion c.equiv g) := fun g => by
      rcases g with g | g <;> rfl
    rw [hcomp, d.joins_eq, c.joins_eq]
    rcases x.joins h with g | g
    · simp [hcomp]
    · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A change may be cancelled on the left. -/
theorem trans_left_injective (c : VertexChange x y) :
    Function.Injective (trans c (z := z)) := fun d d' e => by
  refine VertexChange.ext (funext fun u => Equiv.ext fun p => ?_)
  have := congrArg (fun t : VertexChange x z => t.equiv u ((c.equiv u).symm p)) e
  simpa [trans] using this

end VertexChange

namespace LoopConfiguration

instance finite : Finite (LoopConfiguration V l v) := by
  refine Finite.of_injective
    (fun x : LoopConfiguration V l v =>
      (⟨x.monomial, (x.start, x.finish, x.joins)⟩ : Σ τ : Fin k → V.Monomial,
        Fin (V.arity (τ v)) × Fin (V.arity (τ v)) ×
          (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length))) fun x y e => ?_
  obtain ⟨τ, i, a, b, P, hc⟩ := x
  obtain ⟨τ', i', a', b', P', hc'⟩ := y
  cases e
  obtain rfl : i = i' := Sum.inl.inj (hc.field_left.symm.trans hc'.field_left)
  rfl

instance finite_change (x y : LoopConfiguration V l v) : Finite (VertexChange x y) :=
  Finite.of_injective VertexChange.equiv fun _ _ e => VertexChange.ext e

instance fintype : Fintype (LoopConfiguration V l v) :=
  Fintype.ofFinite _

instance fintype_change (x y : LoopConfiguration V l v) : Fintype (VertexChange x y) :=
  Fintype.ofFinite _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Configurations related by a change have equally many changes. -/
theorem card_changes_eq {x y : LoopConfiguration V l v} (c : VertexChange x y) :
    Fintype.card (Σ z, VertexChange x z) = Fintype.card (Σ z, VertexChange y z) := by
  refine le_antisymm ?_ ?_ <;>
    [refine Fintype.card_le_of_injective (fun t => ⟨t.1, c.symm.trans t.2⟩) ?_;
      refine Fintype.card_le_of_injective (fun t => ⟨t.1, c.trans t.2⟩) ?_] <;>
    · rintro ⟨z, d⟩ ⟨z', d'⟩ e
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp e
      exact congrArg (Sigma.mk _) (VertexChange.trans_left_injective _ (eq_of_heq h))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Averaging over the changes**: if for every configuration the sum over the changes to it
vanishes, the sum over all configurations does. -/
theorem sum_eq_zero {A : Type*} [AddCommGroup A] [Module ℂ A]
    (F : LoopConfiguration V l v → A)
    (h : ∀ y, ∑ t : Σ x, VertexChange x y, F t.1 = 0) : ∑ x, F x = 0 := by
  classical
  set S : LoopConfiguration V l v → ℂ := fun x => Fintype.card (Σ z, VertexChange x z)
  have hS : ∀ x, S x ≠ 0 := fun x => by
    have : Nonempty (Σ z, VertexChange x z) := ⟨⟨x, VertexChange.refl x⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc ∑ x, F x = ∑ x, ∑ t : Σ z, VertexChange x z, (S x)⁻¹ • F x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          mul_inv_cancel₀ (hS x), one_smul]
    _ = ∑ y, (S y)⁻¹ • ∑ t : Σ x, VertexChange x y, F t.1 := by
        simp only [Finset.smul_sum, Fintype.sum_sigma]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun c _ => ?_
        simp only [S, card_changes_eq c]
    _ = 0 := by simp [h]

end LoopConfiguration

open Classical in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The short loops**, by their vertices. -/
theorem sum_cuttableEdges_loop [Fintype ι] {A : Type*} [AddCommMonoid A]
    (W : (τ : Fin k → V.Monomial) → ι → (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) ×
      HalfEdge V G τ l × HalfEdge V G τ l → A) :
    ∑ τ : Fin k → V.Monomial, ∑ j : ι,
        ∑ t ∈ (cuttableEdges V τ l j).filter (fun t => ¬IsGraph V G τ l t.1), W τ j t =
      ∑ v : Fin k, ∑ x : LoopConfiguration V l v,
        W x.monomial x.component (x.joins, Sum.inl ⟨v, x.start⟩, Sum.inl ⟨v, x.finish⟩) := by
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun a _ => ⟨⟨a.2.monomial, a.2.component⟩,
    (a.2.joins, Sum.inl ⟨a.1, a.2.start⟩, Sum.inl ⟨a.1, a.2.finish⟩)⟩) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨v, x⟩ -
    refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.cuttable⟩, ?_⟩⟩
    rw [x.cuttable.isGraph_or_loop, not_not]
    exact ⟨_, _, rfl, rfl, rfl⟩
  · rintro ⟨v, τ, i, a, b, P, hc⟩ - ⟨v', τ', i', a', b', P', hc'⟩ - e
    cases e
    rfl
  · rintro ⟨⟨τ, j⟩, P, g, g'⟩ ht
    change HalfEdge V G τ l at g g'
    change HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length at P
    obtain ⟨hc, hno⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp ht).2
    have hc := (Finset.mem_filter.mp hc).2
    rw [hc.isGraph_or_loop, not_not] at hno
    obtain ⟨⟨v, a⟩, ⟨v', b⟩, e₁, e₂, hv⟩ := hno
    dsimp only at e₁ e₂ hv hc a b
    subst hv e₁ e₂
    exact ⟨⟨v, τ, j, a, b, P, hc⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩

end BVBFV
