import Canon.Bordism.Higher.TangentSpace
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Stages
import Canon.Topology.InfiniteGrassmannian
import Mathlib.CategoryTheory.Category.Basic

/-!
# The cobordism category of embedded manifolds with a tangential structure

For a map `θ : B → BO(d)` the category `C_θ` of Galatius, Madsen, Tillmann and Weiss has as objects
the closed `(d-1)`-dimensional submanifolds of `ℝ^{d-1+∞}` at a time `a`, and as morphisms the
identities and the compact `d`-dimensional submanifolds `W` of `[a₀, a₁] × ℝ^{d-1+∞}`, `a₀ < a₁`,
that are products near the two walls. All of them carry `θ`-structures, that is, lifts of their
Gauss maps through `θ`. Composition is union. This file has the category of sets; the topology of
its objects and morphisms comes on top of it.

The space `ℝ × ℝ^{d-1+∞}` is the space `ℝ^∞` of finitely supported sequences, the time being
coordinate `0`, and a manifold with its `θ`-structure is recorded by the graph of the lift in
`ℝ^∞ × B`, so that the union of two of them is the union of their graphs.

## Main definitions

* `ComparisonTheorems.CobordismCategory.Obj θ`: the objects.
* `ComparisonTheorems.CobordismCategory.Cobordism x y`: the morphisms that are no identities.
* `ComparisonTheorems.CobordismCategory.Hom x y`: the morphisms.
* `ComparisonTheorems.CobordismCategory.underlyingCategory`: the category, in which composition is union.
-/

open CategoryTheory Set HigherBord

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}

/-- The point `(t, v)` of `ℝ × ℝ^∞`, as a sequence: the time `t` comes first. -/
def atTime (t : ℝ) (v : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  Finsupp.single 0 t + Finsupp.lmapDomain ℝ ℝ Nat.succ v

/-- Coordinate `0` of `(t, v)` is the time `t`. -/
theorem atTime_zero (t : ℝ) (v : ℕ →₀ ℝ) : atTime t v 0 = t := by
  have h : Finsupp.mapDomain Nat.succ v 0 = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ ↦ Nat.succ_ne_zero i hi
  simp [atTime, h]

/-- Coordinate `i + 1` of `(t, v)` is coordinate `i` of `v`. -/
theorem atTime_succ (t : ℝ) (v : ℕ →₀ ℝ) (i : ℕ) : atTime t v (i + 1) = v i := by
  simp [atTime, Finsupp.mapDomain_apply Nat.succ_injective]

/-- At a fixed time, different points of `ℝ^∞` give different sequences. -/
theorem atTime_injective (t : ℝ) : Function.Injective (atTime t) := fun v w h ↦
  Finsupp.ext fun i ↦ by simpa only [atTime_succ] using DFunLike.congr_fun h (i + 1)

/-- A point of `ℝ^{N+1}` is determined by its time and its other coordinates. -/
theorem atTime_forgetTime {N : ℕ} {t : ℝ} {p : EuclideanSpace ℝ (Fin (N + 1))} (h : p 0 = t) :
    atTime t (TopCat.finiteCoordinates N (forgetTime N p)) =
      TopCat.finiteCoordinates (N + 1) p := by
  rw [finiteCoordinates_succ, h, atTime]

variable (θ) in
/-- An **object of the cobordism category `C_θ`**: a real number `time` and a closed submanifold `M`
of dimension `d - 1` of `ℝ^{d-1+∞}`, with a `θ`-structure on the product `ℝ × M` at this time. The
latter is a continuous map `l : M → B` for which the plane `θ (l p)` is the tangent space of `ℝ × M`
at `p`, the sum of the line of the times and the tangent space of `M`. The manifold lies in the
space `ℝ^N` of the first `N` coordinates for some `N`, and is recorded with its structure by the
graph of `l` over `{time} × M`. If `d = 0`, it is empty.

See more: gmtw-homotopy-type-cobordism p.5
See more: gmtw-homotopy-type-cobordism p.20
See more: gmtw-homotopy-type-cobordism p.21
Convention: ℝ × ℝ^{d-1+∞} is the space ℝ^∞ of finitely supported sequences, the time being coordinate 0; θ is any continuous map, for the source a Serre fibration. -/
@[ext]
structure Obj where
  /-- The time of the object. -/
  time : ℝ
  /-- The graph of the `θ`-structure over `{time} × M`. -/
  graph : Set ((ℕ →₀ ℝ) × B)
  /-- It is the graph of a lift of the tangent spaces of `ℝ × M` on a closed manifold `M`. -/
  exists_lift : ∃ (N : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))) (l : C(M, B)),
    IsCompact M ∧ IsSubmanifold (d - 1) M ∧ (d = 0 → M = ∅) ∧
    (∀ p : M, (θ (l p)).1 = Submodule.span ℝ {Finsupp.single 0 1} ⊔ (tangentSpace M p.1).map
      (Finsupp.lmapDomain ℝ ℝ Nat.succ ∘ₗ TopCat.finiteCoordinates N)) ∧
    graph = range fun p : M ↦ (atTime time (TopCat.finiteCoordinates N p), l p)

/-- The subset `W` of `[a₀, a₁] × ℝ^∞` is a product over the times at a distance less than `ε` from
one of the walls: there it consists of the points that lie in `W` when they are moved to the
wall. -/
def HasCollars (a₀ a₁ ε : ℝ) (W : Set (ℕ →₀ ℝ)) : Prop :=
  ∀ v, (∀ t ∈ Ico a₀ (a₀ + ε), atTime t v ∈ W ↔ atTime a₀ v ∈ W) ∧
    ∀ t ∈ Ioc (a₁ - ε) a₁, atTime t v ∈ W ↔ atTime a₁ v ∈ W

/-- A **morphism of the cobordism category `C_θ`** from `x = (M₀, a₀)` to `y = (M₁, a₁)` that is no
identity: `a₀ < a₁`, and a compact subset `W` of `[a₀, a₁] × ℝ^{d-1+∞}` with a `θ`-structure, a
continuous map `l : W → B` for which `θ (l p)` is the tangent space of `W` at each point `p`.
Between the walls `W` is a submanifold of dimension `d`, and for some `ε > 0` it is
`[a₀, a₀ + ε) × M₀` and `(a₁ - ε, a₁] × M₁` near them. So `W` is a manifold whose boundary is its
part in the walls. There `l` restricts to the structures of `M₀` and `M₁`, which lift the tangent
spaces of `W` as well; near the walls no other condition is put on `l`. The manifold lies in
finitely many coordinates and is recorded with its structure by the graph of `l`.

See more: gmtw-homotopy-type-cobordism p.5
See more: gmtw-homotopy-type-cobordism p.20
Convention: ℝ × ℝ^{d-1+∞} is the space ℝ^∞ of finitely supported sequences, the time being coordinate 0; θ is any continuous map, for the source a Serre fibration. -/
@[ext]
structure Cobordism (x y : Obj θ) where
  /-- The graph of the `θ`-structure of `W`. -/
  graph : Set ((ℕ →₀ ℝ) × B)
  /-- The walls are distinct, the incoming one comes first. -/
  time_lt : x.time < y.time
  /-- It is the graph of a lift of the tangent spaces on a compact manifold between the walls. -/
  exists_lift : ∃ (N : ℕ) (W : Set (EuclideanSpace ℝ (Fin (N + 1)))) (l : C(W, B)),
    IsCompact W ∧ (∀ p ∈ W, p 0 ∈ Icc x.time y.time) ∧
    IsSubmanifold d (W ∩ {p | p 0 ∈ Ioo x.time y.time}) ∧
    (∀ p : W, p.1 0 ∈ Ioo x.time y.time →
      (θ (l p)).1 = (tangentSpace W p.1).map (TopCat.finiteCoordinates (N + 1))) ∧
    graph = range fun p : W ↦ (TopCat.finiteCoordinates (N + 1) p, l p)
  /-- The part in the incoming wall is the source. -/
  graph_source : graph ∩ {q | q.1 0 = x.time} = x.graph
  /-- The part in the outgoing wall is the target. -/
  graph_target : graph ∩ {q | q.1 0 = y.time} = y.graph
  /-- Near the walls the manifold is a product. -/
  exists_collars : ∃ ε > 0, HasCollars x.time y.time ε (Prod.fst '' graph)

variable {x y z : Obj θ}

/-! ### Objects and cobordisms in many coordinates -/

namespace Obj

/-- All points of an object lie at its time. -/
theorem time_eq (x : Obj θ) {q : (ℕ →₀ ℝ) × B} (hq : q ∈ x.graph) : q.1 0 = x.time := by
  obtain ⟨N, M, l, -, -, -, -, hG⟩ := x.exists_lift
  obtain ⟨p, rfl⟩ := hG.le hq
  exact atTime_zero _ _

/-- The `θ`-structure of an object has one value at each point. -/
theorem eq_of_mem (x : Obj θ) {p : ℕ →₀ ℝ} {b b' : B} (hb : (p, b) ∈ x.graph)
    (hb' : (p, b') ∈ x.graph) : b = b' := by
  obtain ⟨N, M, l, -, -, -, -, hG⟩ := x.exists_lift
  obtain ⟨q, hq⟩ := hG.le hb
  obtain ⟨q', hq'⟩ := hG.le hb'
  obtain rfl : q = q' := Subtype.ext (TopCat.finiteCoordinates_injective N
    (atTime_injective _ ((congrArg Prod.fst hq).trans (congrArg Prod.fst hq').symm)))
  exact (congrArg Prod.snd hq).symm.trans (congrArg Prod.snd hq')

/-- An object `M` lies in `ℝ^N` for every large `N`, and its structure lifts the tangent spaces of
`ℝ × M`. -/
theorem exists_stage (x : Obj θ) : ∃ N₀, ∀ N ≥ N₀,
    ∃ (M : Set (EuclideanSpace ℝ (Fin N))) (l : C(M, B)),
      (∀ p (h : forgetTime N p ∈ M), IsSubmersiveOnAt d (forgetTime N ⁻¹' M)
        (TopCat.finiteCoordinates (N + 1)) (θ (l ⟨_, h⟩)).1 p) ∧
      x.graph = range fun p : M ↦ (atTime x.time (TopCat.finiteCoordinates N p), l p) := by
  obtain ⟨N₀, M₀, l₀, hM₀, hs, hd, hl, hG⟩ := x.exists_lift
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨M, l, -, hr, h⟩ := exists_lift_of_le hN hM₀ l₀
  have hpt : ∀ p : M, ∃ p₀ : M₀, TopCat.finiteCoordinates N p = TopCat.finiteCoordinates N₀ p₀ ∧
      l p = l₀ p₀ := fun p ↦ by
    obtain ⟨p₀, hp₀⟩ := hr.le ⟨p, rfl⟩
    exact ⟨p₀, (congrArg Prod.fst hp₀).symm, (congrArg Prod.snd hp₀).symm⟩
  have hsub : ∀ (p : M) (p₀ : M₀),
      TopCat.finiteCoordinates N p = TopCat.finiteCoordinates N₀ p₀ →
      IsSubmersiveOnAt (d - 1) M (TopCat.finiteCoordinates N)
        ((tangentSpace M₀ p₀.1).map (TopCat.finiteCoordinates N₀)) p.1 := fun p p₀ hp ↦ by
    obtain ⟨c, F, hc, hF⟩ := hs p₀ p₀.2
    exact h _ _ p₀ p hp ((isSubmersiveOnAt_iff_map_tangentSpace p₀.2).2 ⟨⟨c, F, hc, hF⟩, rfl⟩)
  refine ⟨M, l, fun p hp ↦ ?_, ?_⟩
  · obtain ⟨p₀, hp₀, hl₀⟩ := hpt ⟨_, hp⟩
    have hM : IsSubmanifold (d - 1) M := fun q hq ↦ by
      obtain ⟨q₀, hq₀, -⟩ := hpt ⟨q, hq⟩
      exact ((isSubmersiveOnAt_iff_map_tangentSpace hq).1 (hsub ⟨q, hq⟩ q₀ hq₀)).1
    have h₁ := isSubmersiveOnAt_cylinder hM (fun h' ↦ (hd h').le p₀.2) hp
    rwa [Submodule.map_comp,
      ((isSubmersiveOnAt_iff_map_tangentSpace hp).1 (hsub ⟨_, hp⟩ p₀ hp₀)).2,
      ← Submodule.map_comp, ← hl p₀, ← hl₀] at h₁
  · have h := congrArg (image (Prod.map (atTime x.time) id)) hr
    rw [← range_comp, ← range_comp] at h
    exact hG.trans h.symm

end Obj

namespace Cobordism

/-- The points of a cobordism lie at times between those of its ends. -/
theorem time_mem (f : Cobordism x y) {q : (ℕ →₀ ℝ) × B} (hq : q ∈ f.graph) :
    q.1 0 ∈ Icc x.time y.time := by
  obtain ⟨N, W, l, -, hW, -, -, hG⟩ := f.exists_lift
  obtain ⟨p, rfl⟩ := hG.le hq
  exact (finiteCoordinates_succ_zero p.1).symm ▸ hW p p.2

/-- The `θ`-structure of a cobordism has one value at each point. -/
theorem eq_of_mem (f : Cobordism x y) {p : ℕ →₀ ℝ} {b b' : B} (hb : (p, b) ∈ f.graph)
    (hb' : (p, b') ∈ f.graph) : b = b' := by
  obtain ⟨N, W, l, -, -, -, -, hG⟩ := f.exists_lift
  obtain ⟨q, hq⟩ := hG.le hb
  obtain ⟨q', hq'⟩ := hG.le hb'
  obtain rfl : q = q' := Subtype.ext (TopCat.finiteCoordinates_injective (N + 1)
    ((congrArg Prod.fst hq).trans (congrArg Prod.fst hq').symm))
  exact (congrArg Prod.snd hq).symm.trans (congrArg Prod.snd hq')

/-- The points of a cobordism in the incoming wall are those of its source. -/
theorem mem_source_iff (f : Cobordism x y) (v : ℕ →₀ ℝ) :
    atTime x.time v ∈ Prod.fst '' f.graph ↔ atTime x.time v ∈ Prod.fst '' x.graph := by
  rw [← f.graph_source]
  exact ⟨fun ⟨q, hq, hv⟩ ↦ ⟨q, ⟨hq, (DFunLike.congr_fun hv 0).trans (atTime_zero _ _)⟩, hv⟩,
    fun ⟨q, hq, hv⟩ ↦ ⟨q, hq.1, hv⟩⟩

/-- The points of a cobordism in the outgoing wall are those of its target. -/
theorem mem_target_iff (f : Cobordism x y) (v : ℕ →₀ ℝ) :
    atTime y.time v ∈ Prod.fst '' f.graph ↔ atTime y.time v ∈ Prod.fst '' y.graph := by
  rw [← f.graph_target]
  exact ⟨fun ⟨q, hq, hv⟩ ↦ ⟨q, ⟨hq, (DFunLike.congr_fun hv 0).trans (atTime_zero _ _)⟩, hv⟩,
    fun ⟨q, hq, hv⟩ ↦ ⟨q, hq.1, hv⟩⟩

/-- A cobordism lies in `ℝ × ℝ^N` for every large `N`. -/
theorem exists_stage (f : Cobordism x y) : ∃ N₀, ∀ N ≥ N₀,
    ∃ (W : Set (EuclideanSpace ℝ (Fin (N + 1)))) (l : C(W, B)), IsCompact W ∧
      (∀ p : W, p.1 0 ∈ Ioo x.time y.time →
        IsSubmersiveOnAt d W (TopCat.finiteCoordinates (N + 1)) (θ (l p)).1 p.1) ∧
      f.graph = range fun p : W ↦ (TopCat.finiteCoordinates (N + 1) p, l p) := by
  obtain ⟨N₀, W₀, l₀, hW₀, -, hs, hl, hG⟩ := f.exists_lift
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨W, l, hW, hr, h⟩ := exists_lift_of_le (Nat.succ_le_succ hN) hW₀ l₀
  refine ⟨W, l, hW, fun p hp ↦ ?_, hG.trans hr.symm⟩
  obtain ⟨p₀, hp₀⟩ := hr.le ⟨p, rfl⟩
  have h₁ : TopCat.finiteCoordinates (N₀ + 1) p₀ = TopCat.finiteCoordinates (N + 1) p :=
    congrArg Prod.fst hp₀
  have h₂ : l₀ p₀ = l p := congrArg Prod.snd hp₀
  have hO : IsOpen {p : EuclideanSpace ℝ (Fin (N₀ + 1)) | p 0 ∈ Ioo x.time y.time} :=
    isOpen_Ioo.preimage (by fun_prop)
  rw [← h₂]
  refine h _ _ p₀ p h₁.symm ((isSubmanifold_and_tangentSpace_iff hO).1 ⟨hs, hl⟩ p₀ ?_)
  have h₃ := DFunLike.congr_fun h₁ 0
  rw [finiteCoordinates_succ_zero, finiteCoordinates_succ_zero] at h₃
  exact (h₃ ▸ hp : p₀.1 0 ∈ Ioo x.time y.time)

/-! ### Composition -/

/-- The union of two cobordisms is a manifold with a `θ`-structure between the outer walls: near the
middle wall both are the product with the middle manifold. -/
theorem exists_lift_union (f : Cobordism x y) (g : Cobordism y z) :
    ∃ (N : ℕ) (W : Set (EuclideanSpace ℝ (Fin (N + 1)))) (l : C(W, B)),
    IsCompact W ∧ (∀ p ∈ W, p 0 ∈ Icc x.time z.time) ∧
    IsSubmanifold d (W ∩ {p | p 0 ∈ Ioo x.time z.time}) ∧
    (∀ p : W, p.1 0 ∈ Ioo x.time z.time →
      (θ (l p)).1 = (tangentSpace W p.1).map (TopCat.finiteCoordinates (N + 1))) ∧
    f.graph ∪ g.graph = range fun p : W ↦ (TopCat.finiteCoordinates (N + 1) p, l p) := by
  obtain ⟨N₁, h₁⟩ := f.exists_stage
  obtain ⟨N₂, h₂⟩ := g.exists_stage
  obtain ⟨N₀, h₀⟩ := y.exists_stage
  let N := N₁ + N₂ + N₀
  obtain ⟨W₁, l₁, hW₁, hs₁, hG₁⟩ := h₁ N (by omega)
  obtain ⟨W₂, l₂, hW₂, hs₂, hG₂⟩ := h₂ N (by omega)
  obtain ⟨M, l₀, hM, hG₀⟩ := h₀ N (by omega)
  have hf : ∀ p (h : p ∈ W₁), (TopCat.finiteCoordinates (N + 1) p, l₁ ⟨p, h⟩) ∈ f.graph :=
    fun p h ↦ hG₁.ge ⟨⟨p, h⟩, rfl⟩
  have hg : ∀ p (h : p ∈ W₂), (TopCat.finiteCoordinates (N + 1) p, l₂ ⟨p, h⟩) ∈ g.graph :=
    fun p h ↦ hG₂.ge ⟨⟨p, h⟩, rfl⟩
  have ht₁ : ∀ p ∈ W₁, p 0 ∈ Icc x.time y.time := fun p h ↦
    finiteCoordinates_succ_zero p ▸ f.time_mem (hf p h)
  have ht₂ : ∀ p ∈ W₂, p 0 ∈ Icc y.time z.time := fun p h ↦
    finiteCoordinates_succ_zero p ▸ g.time_mem (hg p h)
  have hy₁ : ∀ p (h : p ∈ W₁), p 0 = y.time →
      (TopCat.finiteCoordinates (N + 1) p, l₁ ⟨p, h⟩) ∈ y.graph := fun p h hp ↦
    f.graph_target.le ⟨hf p h, (finiteCoordinates_succ_zero p).trans hp⟩
  have hy₂ : ∀ p (h : p ∈ W₂), p 0 = y.time →
      (TopCat.finiteCoordinates (N + 1) p, l₂ ⟨p, h⟩) ∈ y.graph := fun p h hp ↦
    g.graph_source.le ⟨hg p h, (finiteCoordinates_succ_zero p).trans hp⟩
  obtain ⟨l, hl₁, hl₂⟩ := exists_union_lift hW₁ hW₂ l₁ l₂ fun p h h' ↦ by
    have hp : p 0 = y.time := le_antisymm (ht₁ p h).2 (ht₂ p h').1
    exact y.eq_of_mem (hy₁ p h hp) (hy₂ p h' hp)
  have hcyl : ∃ ε > 0, ∀ r : EuclideanSpace ℝ (Fin (N + 1)),
      r 0 ∈ Ioo (y.time - ε) (y.time + ε) → (r ∈ W₁ ∪ W₂ ↔ forgetTime N r ∈ M) := by
    have hM₀ : ∀ v, atTime y.time (TopCat.finiteCoordinates N v) ∈ Prod.fst '' y.graph ↔ v ∈ M :=
      fun v ↦ by
        rw [hG₀, ← range_comp]
        exact ⟨fun ⟨q, hq⟩ ↦ TopCat.finiteCoordinates_injective N (atTime_injective _ hq) ▸ q.2,
          fun h ↦ ⟨⟨v, h⟩, rfl⟩⟩
    have hW₁' : ∀ p, TopCat.finiteCoordinates (N + 1) p ∈ Prod.fst '' f.graph ↔ p ∈ W₁ :=
      fun p ↦ by
        rw [hG₁, ← range_comp]
        exact ⟨fun ⟨q, hq⟩ ↦ TopCat.finiteCoordinates_injective _ hq ▸ q.2,
          fun h ↦ ⟨⟨p, h⟩, rfl⟩⟩
    have hW₂' : ∀ p, TopCat.finiteCoordinates (N + 1) p ∈ Prod.fst '' g.graph ↔ p ∈ W₂ :=
      fun p ↦ by
        rw [hG₂, ← range_comp]
        exact ⟨fun ⟨q, hq⟩ ↦ TopCat.finiteCoordinates_injective _ hq ▸ q.2,
          fun h ↦ ⟨⟨p, h⟩, rfl⟩⟩
    obtain ⟨ε₁, hε₁, hc₁⟩ := f.exists_collars
    obtain ⟨ε₂, hε₂, hc₂⟩ := g.exists_collars
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun r hr ↦ ?_⟩
    have h₁ : r 0 ≤ y.time → (r ∈ W₁ ↔ forgetTime N r ∈ M) := fun h ↦ by
      rw [← hW₁', ← atTime_forgetTime rfl, (hc₁ _).2 _ ⟨?_, h⟩, f.mem_target_iff, hM₀]
      linarith [hr.1, min_le_left ε₁ ε₂]
    have h₂ : y.time ≤ r 0 → (r ∈ W₂ ↔ forgetTime N r ∈ M) := fun h ↦ by
      rw [← hW₂', ← atTime_forgetTime rfl, (hc₂ _).1 _ ⟨h, ?_⟩, g.mem_source_iff, hM₀]
      linarith [hr.2, min_le_right ε₁ ε₂]
    exact ⟨fun h ↦ h.elim (fun h ↦ (h₁ (ht₁ r h).2).1 h) fun h ↦ (h₂ (ht₂ r h).1).1 h,
      fun h ↦ (le_total (r 0) y.time).imp (fun h' ↦ (h₁ h').2 h) fun h' ↦ (h₂ h').2 h⟩
  have key : ∀ p : ↥(W₁ ∪ W₂), p.1 ∈ {p | p 0 ∈ Ioo x.time z.time} →
      IsSubmersiveOnAt d (W₁ ∪ W₂) (TopCat.finiteCoordinates (N + 1)) (θ (l p)).1 p.1 := by
    rintro ⟨p, hp⟩ hpt
    rcases lt_trichotomy (p 0) y.time with h | h | h
    · have hp₁ : p ∈ W₁ := hp.resolve_right fun h' ↦ (ht₂ p h').1.not_gt h
      rw [hl₁ ⟨p, hp₁⟩]
      refine (hs₁ ⟨p, hp₁⟩ ⟨hpt.1, h⟩).congr_inter (W := {p | p 0 < y.time})
        (isOpen_lt (by fun_prop) continuous_const) h ?_
      rw [union_inter_distrib_right]
      exact (union_eq_left.2 fun q hq ↦ absurd hq.2 (ht₂ q hq.1).1.not_gt).symm
    · obtain ⟨q, hq⟩ : (TopCat.finiteCoordinates (N + 1) p, l ⟨p, hp⟩) ∈ range _ := hG₀.le <|
        hp.elim (fun h' ↦ hl₁ ⟨p, h'⟩ ▸ hy₁ p h' h) fun h' ↦ hl₂ ⟨p, h'⟩ ▸ hy₂ p h' h
      have hqp : forgetTime N p = q := TopCat.finiteCoordinates_injective N (atTime_injective _
        ((atTime_forgetTime h).trans (congrArg Prod.fst hq).symm))
      have hpM : forgetTime N p ∈ M := hqp ▸ q.2
      obtain ⟨ε, hε, hc⟩ := hcyl
      rw [← show l₀ ⟨_, hpM⟩ = l ⟨p, hp⟩ from
        (congrArg l₀ (Subtype.ext hqp)).trans (congrArg Prod.snd hq)]
      refine (hM p hpM).congr_inter (W := {p | p 0 ∈ Ioo (y.time - ε) (y.time + ε)})
        (isOpen_Ioo.preimage (by fun_prop)) ⟨by linarith, by linarith⟩ ?_
      exact Set.ext fun r ↦ and_congr_left fun hr ↦ (hc r hr).symm
    · have hp₂ : p ∈ W₂ := hp.resolve_left fun h' ↦ (ht₁ p h').2.not_gt h
      rw [hl₂ ⟨p, hp₂⟩]
      refine (hs₂ ⟨p, hp₂⟩ ⟨h, hpt.2⟩).congr_inter (W := {p | y.time < p 0})
        (isOpen_lt continuous_const (by fun_prop)) h ?_
      rw [union_inter_distrib_right]
      exact (union_eq_right.2 fun q hq ↦ absurd hq.2 (ht₁ q hq.1).2.not_gt).symm
  have h := (isSubmanifold_and_tangentSpace_iff (isOpen_Ioo.preimage (by fun_prop))).2 key
  refine ⟨N, W₁ ∪ W₂, l, hW₁.union hW₂, fun p hp ↦ ?_, h.1, h.2, ?_⟩
  · exact hp.elim (fun h ↦ ⟨(ht₁ p h).1, (ht₁ p h).2.trans g.time_lt.le⟩)
      fun h ↦ ⟨f.time_lt.le.trans (ht₂ p h).1, (ht₂ p h).2⟩
  · rw [hG₁, hG₂]
    ext q
    constructor
    · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
      · exact ⟨⟨p, .inl p.2⟩, Prod.ext rfl (hl₁ p)⟩
      · exact ⟨⟨p, .inr p.2⟩, Prod.ext rfl (hl₂ p)⟩
    · rintro ⟨⟨p, hp | hp⟩, rfl⟩
      · exact .inl ⟨⟨p, hp⟩, Prod.ext rfl (hl₁ ⟨p, hp⟩).symm⟩
      · exact .inr ⟨⟨p, hp⟩, Prod.ext rfl (hl₂ ⟨p, hp⟩).symm⟩

/-- The composite of two cobordisms is their union. -/
def comp (f : Cobordism x y) (g : Cobordism y z) : Cobordism x z where
  graph := f.graph ∪ g.graph
  time_lt := f.time_lt.trans g.time_lt
  exists_lift := f.exists_lift_union g
  graph_source := by
    rw [union_inter_distrib_right, f.graph_source]
    exact union_eq_left.2 fun q hq ↦ absurd hq.2 (f.time_lt.trans_le (g.time_mem hq.1).1).ne'
  graph_target := by
    rw [union_inter_distrib_right, g.graph_target]
    exact union_eq_right.2 fun q hq ↦ absurd hq.2 ((f.time_mem hq.1).2.trans_lt g.time_lt).ne
  exists_collars := by
    obtain ⟨ε, hε, h⟩ := f.exists_collars
    obtain ⟨ε', hε', h'⟩ := g.exists_collars
    have h₁ : ∀ t v, t < y.time →
        (atTime t v ∈ Prod.fst '' (f.graph ∪ g.graph) ↔ atTime t v ∈ Prod.fst '' f.graph) :=
      fun t v ht ↦ by
        rw [image_union]
        refine or_iff_left ?_
        rintro ⟨q, hq, hv⟩
        exact ht.not_ge (atTime_zero t v ▸ hv ▸ (g.time_mem hq).1)
    have h₂ : ∀ t v, y.time < t →
        (atTime t v ∈ Prod.fst '' (f.graph ∪ g.graph) ↔ atTime t v ∈ Prod.fst '' g.graph) :=
      fun t v ht ↦ by
        rw [image_union]
        refine or_iff_right ?_
        rintro ⟨q, hq, hv⟩
        exact ht.not_ge (atTime_zero t v ▸ hv ▸ (f.time_mem hq).2)
    refine ⟨min (min ε (y.time - x.time)) (min ε' (z.time - y.time)), lt_min
      (lt_min hε (sub_pos.2 f.time_lt)) (lt_min hε' (sub_pos.2 g.time_lt)), fun v ↦
      ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
    · have ht' := lt_min_iff.1 ((sub_lt_iff_lt_add'.2 ht.2).trans_le (min_le_left _ _))
      rw [h₁ _ _ (by linarith [ht'.2]), h₁ _ _ f.time_lt]
      exact (h v).1 t ⟨ht.1, by linarith [ht'.1]⟩
    · have ht' := lt_min_iff.1 ((sub_lt_comm.1 ht.1).trans_le (min_le_right _ _))
      rw [h₂ _ _ (by linarith [ht'.2]), h₂ _ _ g.time_lt]
      exact (h' v).2 t ⟨by linarith [ht'.1], ht.2⟩

end Cobordism

/-- The **morphisms of the cobordism category `C_θ`**: the cobordisms, and an identity for each
object.

See more: gmtw-homotopy-type-cobordism p.5
See more: gmtw-homotopy-type-cobordism p.20
Convention: θ is any continuous map, for the source a Serre fibration. -/
inductive Hom : Obj θ → Obj θ → Type where
  /-- The identity of an object. -/
  | id (x : Obj θ) : Hom x x
  /-- A cobordism. -/
  | cobordism {x y : Obj θ} (f : Cobordism x y) : Hom x y

/-- Composition of morphisms: the union of cobordisms, identities being neutral. -/
def Hom.comp : ∀ {x y z : Obj θ}, Hom x y → Hom y z → Hom x z
  | _, _, _, .id _, g => g
  | _, _, _, .cobordism f, .id _ => .cobordism f
  | _, _, _, .cobordism f, .cobordism g => .cobordism (f.comp g)

/-- The **underlying category of the topological category `C_θ`**. Its objects are the closed
manifolds with a `θ`-structure at a time, its morphisms are the cobordisms between them and the
identities, and the composite of two cobordisms is their union.

See more: gmtw-homotopy-type-cobordism p.5
See more: gmtw-homotopy-type-cobordism p.20
Convention: this is C_θ as a category of sets, which the source defines before it describes the topology of the objects and morphisms; that topology is left out here and added by `arrowTopology`; θ is any continuous map, for the source a Serre fibration. -/
instance underlyingCategory : Category (Obj θ) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by
    cases f with
    | id => rfl
    | cobordism f =>
      cases g with
      | id => rfl
      | cobordism g =>
        cases h with
        | id => rfl
        | cobordism h => exact congrArg Hom.cobordism (Cobordism.ext (union_assoc _ _ _))

end ComparisonTheorems.CobordismCategory
