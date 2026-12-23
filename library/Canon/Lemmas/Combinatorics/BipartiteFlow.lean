/-
Flows and potentials on a finite bipartite multigraph, over the integers.
-/
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Flows on a bipartite multigraph

A finite bipartite multigraph is given by its edges `E`, each edge `e` joining a vertex `s e` of
one side `V` to a vertex `t e` of the other side `V'`. A map `κ : V ⊕ V' → P` names its connected
components: it is constant along the edges, and two vertices with the same name are joined by a
chain of edges. Over the integers:

* `BipartiteFlow.exists_flow`: a pair of functions on the two sides is the pair of vertex sums
  of a weighting of the edges, as soon as its totals over the two sides of each component agree;
* `BipartiteFlow.finrank_ker_add`: the weightings all of whose vertex sums vanish have rank
  `|E| + |P| - |V| - |V'|`;
* `BipartiteFlow.finrank_range_add`: the weightings `e ↦ f (s e) - f' (t e)` have rank
  `|V| + |V'| - |P|`.

The proofs compare four linear maps: the vertex sums `BipartiteFlow.vertexSums` of a weighting,
the signed totals `BipartiteFlow.fibreTotals` over the components, and their transposes
`BipartiteFlow.coboundary` and `BipartiteFlow.pullback`.
-/

namespace BipartiteFlow

open Module

universe u

/-- Rank–nullity for a linear map out of a finite module, over a ring with rank–nullity: the
ranks of the range and of the kernel add up to the rank of the source. -/
theorem finrank_range_add_finrank_ker {R : Type*} {M : Type u} {N : Type*} [Ring R]
    [StrongRankCondition R] [HasRankNullity.{u} R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    finrank R (LinearMap.range f) + finrank R (LinearMap.ker f) = finrank R M := by
  rw [← f.quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank]

variable {V V' E P : Type*}

section VertexSums

variable [Fintype E] [DecidableEq V] [DecidableEq V']

/-- The vertex sums of a weighting `d` of the edges: the pair of functions sending a vertex of
either side to the sum of `d` over the edges at that vertex. -/
def vertexSums (s : E → V) (t : E → V') : (E → ℤ) →ₗ[ℤ] (V → ℤ) × (V' → ℤ) where
  toFun d := (fun v => ∑ e with s e = v, d e, fun v' => ∑ e with t e = v', d e)
  map_add' d d' := by
    refine Prod.ext (funext fun v => ?_) (funext fun v' => ?_) <;>
      simp [Finset.sum_add_distrib]
  map_smul' c d := by
    refine Prod.ext (funext fun v => ?_) (funext fun v' => ?_) <;>
      simp [Finset.mul_sum]

/-- The signed unit vector of a vertex: `1` at a vertex of `V`, and `-1` at a vertex of `V'`. -/
def signedUnit : V ⊕ V' → (V → ℤ) × (V' → ℤ)
  | Sum.inl v => (Pi.single v 1, 0)
  | Sum.inr v' => (0, -Pi.single v' 1)

/-- The vertex sums of the weighting `1` on one edge: the difference of the signed unit vectors
of its two ends. -/
theorem vertexSums_single [DecidableEq E] (s : E → V) (t : E → V') (e : E) :
    vertexSums s t (Pi.single e 1) =
      signedUnit (Sum.inl (s e)) - signedUnit (Sum.inr (t e)) := by
  refine Prod.ext (funext fun v => ?_) (funext fun v' => ?_)
  · simp [vertexSums, signedUnit, Pi.single_apply, eq_comm]
  · simp [vertexSums, signedUnit, Pi.single_apply, eq_comm]

/-- The difference of the signed unit vectors of two vertices joined by a chain of edges is the
pair of vertex sums of a weighting. -/
theorem signedUnit_sub_mem_range (s : E → V) (t : E → V') {a b : V ⊕ V'}
    (h : Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b) :
    signedUnit a - signedUnit b ∈ LinearMap.range (vertexSums s t) := by
  classical
  induction h with
  | rel a b h =>
    obtain ⟨e, rfl, rfl⟩ := h
    exact ⟨Pi.single e 1, vertexSums_single s t e⟩
  | refl a => simp
  | symm a b _ ih => simpa using neg_mem ih
  | trans a b c _ _ ih₁ ih₂ => simpa using add_mem ih₁ ih₂

variable [Fintype V] [Fintype V']

omit [Fintype E] in
/-- A pair of functions on the two sides is the combination of the signed unit vectors with
coefficients its values, those on `V'` with the opposite sign. -/
theorem eq_sum_smul_signedUnit (x : V → ℤ) (x' : V' → ℤ) :
    (x, x') = ∑ w : V ⊕ V', Sum.elim x (fun v' => -x' v') w • signedUnit w := by
  rw [Fintype.sum_sum_type]
  refine Prod.ext (funext fun v => ?_) (funext fun v' => ?_)
  · simp [signedUnit, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [signedUnit, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

variable [DecidableEq P]

/-- **Flows with given vertex sums.** On a bipartite multigraph in which the vertices with the
same name under `κ` are joined by chains of edges, a pair of integer functions `x` on `V` and
`x'` on `V'` whose totals over each fibre of `κ` agree is the pair of vertex sums of an integer
weighting of the edges. -/
theorem exists_flow [Fintype P] (s : E → V) (t : E → V') (κ : V ⊕ V' → P)
    (hconn : ∀ a b : V ⊕ V', κ a = κ b →
      Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b)
    (x : V → ℤ) (x' : V' → ℤ)
    (hx : ∀ p, ∑ v with κ (Sum.inl v) = p, x v = ∑ v' with κ (Sum.inr v') = p, x' v') :
    ∃ d : E → ℤ, (∀ v, ∑ e with s e = v, d e = x v) ∧ ∀ v', ∑ e with t e = v', d e = x' v' := by
  set c : V ⊕ V' → ℤ := Sum.elim x (fun v' => -x' v') with hc
  have hsum : ∀ p, ∑ w with κ w = p, c w = 0 := by
    intro p
    rw [Finset.sum_filter, Fintype.sum_sum_type, ← Finset.sum_filter, ← Finset.sum_filter]
    simp [hc, hx p]
  have hfibre : ∀ p, ∑ w with κ w = p, c w • signedUnit w ∈
      LinearMap.range (vertexSums s t) := by
    intro p
    rcases (Finset.univ.filter fun w => κ w = p).eq_empty_or_nonempty with h | ⟨w₀, hw₀⟩
    · rw [h, Finset.sum_empty]
      exact zero_mem _
    · have h : ∑ w with κ w = p, c w • signedUnit w =
          ∑ w with κ w = p, c w • (signedUnit w - signedUnit w₀) := by
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        simp only [smul_sub, sub_sub_cancel, ← Finset.sum_smul, hsum p, zero_smul]
      rw [h]
      refine Submodule.sum_mem _ fun w hw =>
        Submodule.smul_mem _ _ (signedUnit_sub_mem_range s t (hconn _ _ ?_))
      rw [(Finset.mem_filter.1 hw).2, (Finset.mem_filter.1 hw₀).2]
  have hmem : (x, x') ∈ LinearMap.range (vertexSums s t) := by
    rw [eq_sum_smul_signedUnit, ← Finset.sum_fiberwise _ κ]
    exact Submodule.sum_mem _ fun p _ => hfibre p
  obtain ⟨d, hd⟩ := hmem
  exact ⟨d, fun v => congrFun (congrArg Prod.fst hd) v,
    fun v' => congrFun (congrArg Prod.snd hd) v'⟩

/-- The signed totals of a pair of functions over the fibres of `κ`: the sum over the vertices
of `V` in a fibre, minus the sum over the vertices of `V'` in it. -/
def fibreTotals (κ : V ⊕ V' → P) : (V → ℤ) × (V' → ℤ) →ₗ[ℤ] (P → ℤ) where
  toFun z p := ∑ v with κ (Sum.inl v) = p, z.1 v - ∑ v' with κ (Sum.inr v') = p, z.2 v'
  map_add' z z' := by
    funext p
    simp [Finset.sum_add_distrib]
    ring
  map_smul' c z := by
    funext p
    simp [Finset.mul_sum, mul_sub]

omit [Fintype E] in
/-- The signed totals of a signed unit vector: `1` on the fibre of the vertex. -/
theorem fibreTotals_signedUnit (κ : V ⊕ V' → P) (w : V ⊕ V') :
    fibreTotals κ (signedUnit w) = Pi.single (κ w) 1 := by
  funext p
  cases w <;> simp [fibreTotals, signedUnit, Pi.single_apply, eq_comm]

/-- The signed totals of the vertex sums of a weighting vanish, when `κ` is constant along the
edges. -/
theorem fibreTotals_vertexSums (s : E → V) (t : E → V') (κ : V ⊕ V' → P)
    (hκ : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e))) (d : E → ℤ) :
    fibreTotals κ (vertexSums s t d) = 0 := by
  funext p
  simp only [fibreTotals, vertexSums, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  rw [Finset.sum_fiberwise_eq_sum_filter, Finset.sum_fiberwise_eq_sum_filter]
  simp [hκ]

/-- **The rank of the closed weightings.** On a bipartite multigraph whose connected components
are the fibres of a surjection `κ` onto `P`, the integer weightings of the edges all of whose
vertex sums vanish form a module `D` with `rank D + |V| + |V'| = |E| + |P|`. -/
theorem finrank_ker_add [Fintype P] (s : E → V) (t : E → V') (κ : V ⊕ V' → P)
    (hκ : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e))) (hsurj : Function.Surjective κ)
    (hconn : ∀ a b : V ⊕ V', κ a = κ b →
      Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b)
    (D : Submodule ℤ (E → ℤ))
    (hD : ∀ d, d ∈ D ↔ (∀ v, ∑ e with s e = v, d e = 0) ∧ ∀ v', ∑ e with t e = v', d e = 0) :
    Module.finrank ℤ D + Fintype.card V + Fintype.card V' =
      Fintype.card E + Fintype.card P := by
  have hDker : D = LinearMap.ker (vertexSums s t) := by
    ext d
    rw [hD, LinearMap.mem_ker]
    exact ⟨fun h => Prod.ext (funext h.1) (funext h.2),
      fun h => ⟨fun v => congrFun (congrArg Prod.fst h) v,
        fun v' => congrFun (congrArg Prod.snd h) v'⟩⟩
  have hrange : LinearMap.range (vertexSums s t) = LinearMap.ker (fibreTotals κ) := by
    ext z
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨d, rfl⟩
      exact fibreTotals_vertexSums s t κ hκ d
    · intro h
      obtain ⟨d, hd, hd'⟩ := exists_flow s t κ hconn z.1 z.2
        fun p => sub_eq_zero.1 (congrFun h p)
      exact ⟨d, Prod.ext (funext hd) (funext hd')⟩
  have htop : LinearMap.range (fibreTotals κ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨∑ p, y p • signedUnit (Function.surjInv hsurj p), ?_⟩
    rw [map_sum]
    simp_rw [map_smul, fibreTotals_signedUnit, Function.surjInv_eq hsurj]
    funext p
    simp [Finset.sum_apply, Pi.single_apply]
  have h₁ := finrank_range_add_finrank_ker (vertexSums s t)
  have h₂ := finrank_range_add_finrank_ker (fibreTotals (V := V) (V' := V') κ)
  rw [htop, finrank_top, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h₂
  rw [hrange, ← hDker, Module.finrank_fintype_fun_eq_card] at h₁
  omega

end VertexSums

/-- The coboundary of a pair of functions on the two sides: the weighting of the edges by the
difference of the values at the two ends. -/
def coboundary (s : E → V) (t : E → V') : (V → ℤ) × (V' → ℤ) →ₗ[ℤ] (E → ℤ) where
  toFun z e := z.1 (s e) - z.2 (t e)
  map_add' z z' := by
    funext e
    simp
    ring
  map_smul' c z := by
    funext e
    simp [mul_sub]

/-- The pair of functions on the two sides got from a function on `P` by composing with `κ`. -/
def pullback (κ : V ⊕ V' → P) : (P → ℤ) →ₗ[ℤ] (V → ℤ) × (V' → ℤ) where
  toFun y := (fun v => y (κ (Sum.inl v)), fun v' => y (κ (Sum.inr v')))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The rank of the coboundaries.** On a bipartite multigraph whose connected components are
the fibres of a surjection `κ` onto `P`, the integer weightings of the edges of the form
`e ↦ f (s e) - f' (t e)` form a module `R` with `rank R + |P| = |V| + |V'|`. -/
theorem finrank_range_add [Fintype V] [Fintype V'] [Fintype P] (s : E → V) (t : E → V')
    (κ : V ⊕ V' → P) (hκ : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e)))
    (hsurj : Function.Surjective κ)
    (hconn : ∀ a b : V ⊕ V', κ a = κ b →
      Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b)
    (R : Submodule ℤ (E → ℤ))
    (hR : ∀ d, d ∈ R ↔ ∃ (f : V → ℤ) (f' : V' → ℤ), ∀ e, d e = f (s e) - f' (t e)) :
    Module.finrank ℤ R + Fintype.card P = Fintype.card V + Fintype.card V' := by
  have hRrange : R = LinearMap.range (coboundary s t) := by
    ext d
    rw [hR, LinearMap.mem_range]
    exact ⟨fun ⟨f, f', h⟩ => ⟨(f, f'), funext fun e => (h e).symm⟩,
      fun ⟨z, h⟩ => ⟨z.1, z.2, fun e => (congrFun h e).symm⟩⟩
  have hker : LinearMap.ker (coboundary s t) = LinearMap.range (pullback κ) := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      have hz : ∀ a b, Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e))
          a b → Sum.elim z.1 z.2 a = Sum.elim z.1 z.2 b := by
        intro a b hab
        induction hab with
        | rel a b h' =>
          obtain ⟨e, rfl, rfl⟩ := h'
          exact sub_eq_zero.1 (congrFun h e)
        | refl a => rfl
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      refine ⟨fun p => Sum.elim z.1 z.2 (Function.surjInv hsurj p), ?_⟩
      exact Prod.ext
        (funext fun v => hz _ _ (hconn _ _ (Function.surjInv_eq hsurj _)))
        (funext fun v' => hz _ _ (hconn _ _ (Function.surjInv_eq hsurj _)))
    · rintro ⟨y, rfl⟩
      funext e
      simp [coboundary, pullback, hκ]
  have hinj : Function.Injective (pullback (V := V) (V' := V') κ) := by
    intro y y' h
    funext p
    obtain ⟨w, rfl⟩ := hsurj p
    cases w with
    | inl v => exact congrFun (congrArg Prod.fst h) v
    | inr v' => exact congrFun (congrArg Prod.snd h) v'
  have h₁ := finrank_range_add_finrank_ker (coboundary s t)
  rw [hker, LinearMap.finrank_range_of_inj hinj, ← hRrange, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at h₁
  exact h₁

end BipartiteFlow
