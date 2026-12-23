/-
Flows and potentials on one connected component of a finite bipartite multigraph.
-/
import Canon.Lemmas.Combinatorics.BipartiteFlow

/-!
# Flows on one component of a bipartite multigraph

Let a finite bipartite multigraph have edges `E`, each edge `e` joining `s e` in `V` to `t e` in
`V'`, and let `κ : V ⊕ V' → P` name its connected components, as in
`Canon.Lemmas.Combinatorics.BipartiteFlow`.  Fix a name `p` that occurs.  The vertices and edges
over `p` form a connected bipartite multigraph, and the rank formulas of that file for it read,
in terms of weightings of all the edges that vanish off the edges over `p`:

* `BipartiteFlow.finrank_ker_add_of_fibre`: the weightings supported over `p` all of whose
  vertex sums vanish have rank `|E_p| + 1 - |V_p| - |V'_p|`;
* `BipartiteFlow.finrank_range_add_of_fibre`: the weightings supported over `p` of the form
  `e ↦ f (s e) - f' (t e)` have rank `|V_p| + |V'_p| - 1`;
* `BipartiteFlow.finrank_supported`: the weightings that vanish off a set of edges have rank the
  number of edges in the set.

The weightings that vanish off a set of edges are the extensions by zero
(`BipartiteFlow.extendZero`) of the weightings of the edges in the set.
-/

open scoped BigOperators

namespace BipartiteFlow

open Module

section Extend

variable {E : Type*}

/-- Extension by zero: a weighting of the edges that satisfy `q`, as a weighting of all edges. -/
def extendZero (q : E → Prop) [DecidablePred q] : ({e // q e} → ℤ) →ₗ[ℤ] (E → ℤ) where
  toFun d e := if h : q e then d ⟨e, h⟩ else 0
  map_add' d d' := by
    funext e
    by_cases h : q e <;> simp [h]
  map_smul' c d := by
    funext e
    by_cases h : q e <;> simp [h]

/-- The extension by zero at an edge that satisfies `q`. -/
theorem extendZero_apply_of_pos (q : E → Prop) [DecidablePred q] (d : {e // q e} → ℤ) {e : E}
    (h : q e) : extendZero q d e = d ⟨e, h⟩ :=
  dif_pos h

/-- The extension by zero vanishes at an edge that does not satisfy `q`. -/
theorem extendZero_apply_of_neg (q : E → Prop) [DecidablePred q] (d : {e // q e} → ℤ) {e : E}
    (h : ¬ q e) : extendZero q d e = 0 :=
  dif_neg h

/-- The extension by zero restricts to the given weighting. -/
theorem extendZero_apply_coe (q : E → Prop) [DecidablePred q] (d : {e // q e} → ℤ)
    (e : {e // q e}) : extendZero q d e = d e :=
  extendZero_apply_of_pos q d e.2

/-- Extension by zero is injective. -/
theorem extendZero_injective (q : E → Prop) [DecidablePred q] :
    Function.Injective (extendZero q) := by
  intro d d' h
  funext e
  rw [← extendZero_apply_coe q d e, ← extendZero_apply_coe q d' e, h]

/-- A weighting that vanishes off `q` is the extension by zero of its restriction. -/
theorem extendZero_restrict (q : E → Prop) [DecidablePred q] {d : E → ℤ}
    (hd : ∀ e, ¬ q e → d e = 0) : extendZero q (fun e => d e) = d := by
  funext e
  by_cases h : q e
  · rw [extendZero_apply_of_pos q _ h]
  · rw [extendZero_apply_of_neg q _ h, hd e h]

/-- A sum of an extension by zero over the edges with a property is the sum of the weighting
over the edges of its domain with that property. -/
theorem sum_filter_extendZero [Fintype E] (q : E → Prop) [DecidablePred q] (d : {e // q e} → ℤ)
    (r : E → Prop) [DecidablePred r] :
    ∑ e with r e, extendZero q d e = ∑ e : {e // q e} with r e.1, d e := by
  rw [Finset.sum_filter, Finset.sum_filter,
    ← Fintype.sum_subtype_add_sum_subtype q (fun e => if r e then extendZero q d e else 0)]
  have h2 : ∑ e : {e // ¬ q e}, (if r e.1 then extendZero q d e.1 else 0) = 0 :=
    Finset.sum_eq_zero fun e _ => by rw [extendZero_apply_of_neg q d e.2, ite_self]
  have h1 : ∀ e : {e // q e},
      (if r e.1 then extendZero q d e.1 else 0) = if r e.1 then d e else 0 :=
    fun e => by rw [extendZero_apply_coe]
  rw [h2, add_zero]
  exact Finset.sum_congr rfl fun e _ => h1 e

variable [Fintype E]

/-- **The rank of the weightings supported on a set of edges.** The integer weightings of the
edges that vanish off the edges satisfying `q` form a module whose rank is the number of edges
satisfying `q`. -/
theorem finrank_supported (q : E → Prop) [DecidablePred q] (S : Submodule ℤ (E → ℤ))
    (hS : ∀ d, d ∈ S ↔ ∀ e, ¬ q e → d e = 0) :
    Module.finrank ℤ S = Fintype.card {e // q e} := by
  have hSr : S = LinearMap.range (extendZero q) := by
    ext d
    rw [hS, LinearMap.mem_range]
    exact ⟨fun h => ⟨fun e => d e, extendZero_restrict q h⟩,
      fun ⟨d', h⟩ e he => by rw [← h, extendZero_apply_of_neg q d' he]⟩
  rw [hSr, LinearMap.finrank_range_of_inj (extendZero_injective q),
    Module.finrank_fintype_fun_eq_card]

end Extend

section Fibre

variable {V V' E P : Type*}

/-- The source of an edge over `p`, as a vertex over `p`. -/
def fibreSource (s : E → V) (κ : V ⊕ V' → P) (p : P) :
    {e // κ (Sum.inl (s e)) = p} → {v // κ (Sum.inl v) = p} :=
  fun e => ⟨s e, e.2⟩

/-- The target of an edge over `p`, as a vertex over `p`. -/
def fibreTarget (s : E → V) (t : E → V') (κ : V ⊕ V' → P)
    (hκ : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e))) (p : P) :
    {e // κ (Sum.inl (s e)) = p} → {v' // κ (Sum.inr v') = p} :=
  fun e => ⟨t e, (hκ e).symm.trans e.2⟩

/-- A vertex over `p`, as a vertex of the multigraph over `p`. -/
def fibreVertex (κ : V ⊕ V' → P) (p : P) :
    (x : V ⊕ V') → κ x = p → {v // κ (Sum.inl v) = p} ⊕ {v' // κ (Sum.inr v') = p}
  | Sum.inl v, h => Sum.inl ⟨v, h⟩
  | Sum.inr v', h => Sum.inr ⟨v', h⟩

/-- Two vertices joined by a chain of edges have the same name, when `κ` is constant along the
edges. -/
theorem kappa_eq_of_eqvGen (s : E → V) (t : E → V') (κ : V ⊕ V' → P)
    (hκ : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e))) {a b : V ⊕ V'}
    (h : Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b) :
    κ a = κ b := by
  induction h with
  | rel a b h =>
    obtain ⟨e, rfl, rfl⟩ := h
    exact hκ e
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A chain of edges between two vertices over `p` is a chain of edges over `p`. -/
theorem eqvGen_fibreVertex (s : E → V) (t : E → V') (κ : V ⊕ V' → P)
    (hκ : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e))) (p : P) {a b : V ⊕ V'}
    (h : Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b) :
    ∀ (ha : κ a = p) (hb : κ b = p),
      Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (fibreSource s κ p e) ∧
        b = Sum.inr (fibreTarget s t κ hκ p e)) (fibreVertex κ p a ha) (fibreVertex κ p b hb) := by
  induction h with
  | rel a b h =>
    obtain ⟨e, rfl, rfl⟩ := h
    intro ha hb
    exact Relation.EqvGen.rel _ _ ⟨⟨e, ha⟩, rfl, rfl⟩
  | refl a =>
    intro ha hb
    exact Relation.EqvGen.refl _
  | symm a b _ ih =>
    intro ha hb
    exact Relation.EqvGen.symm _ _ (ih hb ha)
  | trans a b c hab _ ih₁ ih₂ =>
    intro ha hc
    have hb : κ b = p := (kappa_eq_of_eqvGen s t κ hκ hab).symm.trans ha
    exact Relation.EqvGen.trans _ _ _ (ih₁ ha hb) (ih₂ hb hc)

/-- The multigraph over a name `p` that occurs is connected: any two of its vertices are joined
by a chain of its edges. -/
theorem eqvGen_fibre (s : E → V) (t : E → V') (κ : V ⊕ V' → P)
    (hκ : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e)))
    (hconn : ∀ a b : V ⊕ V', κ a = κ b →
      Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b)
    (p : P) (a b : {v // κ (Sum.inl v) = p} ⊕ {v' // κ (Sum.inr v') = p}) :
    Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (fibreSource s κ p e) ∧
      b = Sum.inr (fibreTarget s t κ hκ p e)) a b := by
  have key : ∀ a : {v // κ (Sum.inl v) = p} ⊕ {v' // κ (Sum.inr v') = p},
      ∃ (x : V ⊕ V') (hx : κ x = p), fibreVertex κ p x hx = a := by
    rintro (⟨v, hv⟩ | ⟨v', hv'⟩)
    · exact ⟨Sum.inl v, hv, rfl⟩
    · exact ⟨Sum.inr v', hv', rfl⟩
  obtain ⟨x, hx, rfl⟩ := key a
  obtain ⟨y, hy, rfl⟩ := key b
  exact eqvGen_fibreVertex s t κ hκ p (hconn x y (hx.trans hy.symm)) hx hy

variable [Fintype V] [Fintype V'] [Fintype E] [DecidableEq V] [DecidableEq V'] [DecidableEq P]

/-- **The rank of the closed weightings over one component.** On a bipartite multigraph whose
connected components are the fibres of `κ`, the integer weightings of the edges that vanish off
the edges over a name `p` that occurs and all of whose vertex sums vanish form a module `D` with
`rank D + |V_p| + |V'_p| = |E_p| + 1`. -/
theorem finrank_ker_add_of_fibre (s : E → V) (t : E → V') (κ : V ⊕ V' → P)
    (hκ : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e)))
    (hconn : ∀ a b : V ⊕ V', κ a = κ b →
      Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b)
    (p : P) (hp : ∃ a, κ a = p) (D : Submodule ℤ (E → ℤ))
    (hD : ∀ d, d ∈ D ↔ (∀ e, κ (Sum.inl (s e)) ≠ p → d e = 0) ∧
      (∀ v, ∑ e with s e = v, d e = 0) ∧ ∀ v', ∑ e with t e = v', d e = 0) :
    Module.finrank ℤ D + Fintype.card {v // κ (Sum.inl v) = p} +
        Fintype.card {v' // κ (Sum.inr v') = p} =
      Fintype.card {e // κ (Sum.inl (s e)) = p} + 1 := by
  obtain ⟨a₀, ha₀⟩ := hp
  have hsurj : Function.Surjective
      (fun _ : {v // κ (Sum.inl v) = p} ⊕ {v' // κ (Sum.inr v') = p} => ()) :=
    fun _ => ⟨fibreVertex κ p a₀ ha₀, rfl⟩
  have h := finrank_ker_add (fibreSource s κ p) (fibreTarget s t κ hκ p) (fun _ => ())
    (fun _ => rfl) hsurj (fun a b _ => eqvGen_fibre s t κ hκ hconn p a b)
    (LinearMap.ker (vertexSums (fibreSource s κ p) (fibreTarget s t κ hκ p)))
    (fun d => by
      rw [LinearMap.mem_ker]
      exact ⟨fun h => ⟨fun v => congrFun (congrArg Prod.fst h) v,
        fun v' => congrFun (congrArg Prod.snd h) v'⟩,
        fun h => Prod.ext (funext h.1) (funext h.2)⟩)
  have hD' : D = (LinearMap.ker (vertexSums (fibreSource s κ p)
      (fibreTarget s t κ hκ p))).map (extendZero fun e => κ (Sum.inl (s e)) = p) := by
    ext d
    rw [hD, Submodule.mem_map]
    constructor
    · rintro ⟨hsupp, hs, ht⟩
      refine ⟨fun e => d e, ?_, extendZero_restrict _ hsupp⟩
      rw [LinearMap.mem_ker]
      refine Prod.ext (funext fun v => ?_) (funext fun v' => ?_)
      · have h1 := sum_filter_extendZero (fun e => κ (Sum.inl (s e)) = p) (fun e => d e)
          (fun e => s e = v.1)
        rw [extendZero_restrict _ hsupp, hs v.1] at h1
        show ∑ e with fibreSource s κ p e = v, d e = 0
        rw [Finset.filter_congr (fun e _ => Subtype.ext_iff)]
        exact h1.symm
      · have h1 := sum_filter_extendZero (fun e => κ (Sum.inl (s e)) = p) (fun e => d e)
          (fun e => t e = v'.1)
        rw [extendZero_restrict _ hsupp, ht v'.1] at h1
        show ∑ e with fibreTarget s t κ hκ p e = v', d e = 0
        rw [Finset.filter_congr (fun e _ => Subtype.ext_iff)]
        exact h1.symm
    · rintro ⟨d', hd', rfl⟩
      rw [LinearMap.mem_ker] at hd'
      refine ⟨fun e he => extendZero_apply_of_neg _ d' he, fun v => ?_, fun v' => ?_⟩
      · rw [sum_filter_extendZero (fun e => κ (Sum.inl (s e)) = p) d' (fun e => s e = v)]
        by_cases hv : κ (Sum.inl v) = p
        · have h1 : ∑ e with fibreSource s κ p e = ⟨v, hv⟩, d' e = 0 :=
            congrFun (congrArg Prod.fst hd') ⟨v, hv⟩
          rw [Finset.filter_congr (fun e _ => Subtype.ext_iff)] at h1
          exact h1
        · refine Finset.sum_eq_zero fun e he => ?_
          exact absurd ((Finset.mem_filter.1 he).2 ▸ e.2) hv
      · rw [sum_filter_extendZero (fun e => κ (Sum.inl (s e)) = p) d' (fun e => t e = v')]
        by_cases hv' : κ (Sum.inr v') = p
        · have h1 : ∑ e with fibreTarget s t κ hκ p e = ⟨v', hv'⟩, d' e = 0 :=
            congrFun (congrArg Prod.snd hd') ⟨v', hv'⟩
          rw [Finset.filter_congr (fun e _ => Subtype.ext_iff)] at h1
          exact h1
        · refine Finset.sum_eq_zero fun e he => ?_
          exact absurd ((Finset.mem_filter.1 he).2 ▸ (hκ e.1).symm.trans e.2) hv'
  rw [hD', ← (Submodule.equivMapOfInjective _ (extendZero_injective _) _).finrank_eq]
  simpa using h

omit [Fintype E] [DecidableEq V] [DecidableEq V'] in
/-- **The rank of the coboundaries over one component.** On a bipartite multigraph whose
connected components are the fibres of `κ`, the integer weightings of the edges that vanish off
the edges over a name `p` that occurs and are of the form `e ↦ f (s e) - f' (t e)` form a module
`R` with `rank R + 1 = |V_p| + |V'_p|`. -/
theorem finrank_range_add_of_fibre (s : E → V) (t : E → V') (κ : V ⊕ V' → P)
    (hκ : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e)))
    (hconn : ∀ a b : V ⊕ V', κ a = κ b →
      Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b)
    (p : P) (hp : ∃ a, κ a = p) (R : Submodule ℤ (E → ℤ))
    (hR : ∀ d, d ∈ R ↔ (∀ e, κ (Sum.inl (s e)) ≠ p → d e = 0) ∧
      ∃ (f : V → ℤ) (f' : V' → ℤ), ∀ e, d e = f (s e) - f' (t e)) :
    Module.finrank ℤ R + 1 =
      Fintype.card {v // κ (Sum.inl v) = p} + Fintype.card {v' // κ (Sum.inr v') = p} := by
  obtain ⟨a₀, ha₀⟩ := hp
  have hsurj : Function.Surjective
      (fun _ : {v // κ (Sum.inl v) = p} ⊕ {v' // κ (Sum.inr v') = p} => ()) :=
    fun _ => ⟨fibreVertex κ p a₀ ha₀, rfl⟩
  have h := finrank_range_add (fibreSource s κ p) (fibreTarget s t κ hκ p) (fun _ => ())
    (fun _ => rfl) hsurj (fun a b _ => eqvGen_fibre s t κ hκ hconn p a b)
    (LinearMap.range (coboundary (fibreSource s κ p) (fibreTarget s t κ hκ p)))
    (fun d => by
      rw [LinearMap.mem_range]
      exact ⟨fun ⟨z, h⟩ => ⟨z.1, z.2, fun e => (congrFun h e).symm⟩,
        fun ⟨f, f', h⟩ => ⟨(f, f'), funext fun e => (h e).symm⟩⟩)
  have hR' : R = (LinearMap.range (coboundary (fibreSource s κ p)
      (fibreTarget s t κ hκ p))).map (extendZero fun e => κ (Sum.inl (s e)) = p) := by
    ext d
    rw [hR, Submodule.mem_map]
    constructor
    · rintro ⟨hsupp, f, f', hff⟩
      exact ⟨fun e => d e, ⟨(fun v => f v, fun v' => f' v'), funext fun e => (hff e).symm⟩,
        extendZero_restrict _ hsupp⟩
    · rintro ⟨d', ⟨z, rfl⟩, rfl⟩
      refine ⟨fun e he => extendZero_apply_of_neg _ _ he,
        fun v => if h : κ (Sum.inl v) = p then z.1 ⟨v, h⟩ else 0,
        fun v' => if h : κ (Sum.inr v') = p then z.2 ⟨v', h⟩ else 0, fun e => ?_⟩
      by_cases he : κ (Sum.inl (s e)) = p
      · have he' : κ (Sum.inr (t e)) = p := (hκ e).symm.trans he
        rw [extendZero_apply_of_pos (fun e => κ (Sum.inl (s e)) = p) _ he]
        show _ = (if h : κ (Sum.inl (s e)) = p then z.1 ⟨s e, h⟩ else 0) -
          (if h : κ (Sum.inr (t e)) = p then z.2 ⟨t e, h⟩ else 0)
        rw [dif_pos he, dif_pos he']
        rfl
      · have he' : ¬ κ (Sum.inr (t e)) = p := fun h => he ((hκ e).trans h)
        rw [extendZero_apply_of_neg (fun e => κ (Sum.inl (s e)) = p) _ he]
        show _ = (if h : κ (Sum.inl (s e)) = p then z.1 ⟨s e, h⟩ else 0) -
          (if h : κ (Sum.inr (t e)) = p then z.2 ⟨t e, h⟩ else 0)
        rw [dif_neg he, dif_neg he', sub_zero]
  rw [hR', ← (Submodule.equivMapOfInjective _ (extendZero_injective _) _).finrank_eq]
  simpa using h

end Fibre

end BipartiteFlow
