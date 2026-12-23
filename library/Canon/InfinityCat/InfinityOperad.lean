import Canon.InfinityCat.LaxSymmetricMonoidalFunctor

/-!
# ∞-operads

An ∞-operad is an ∞-category `O` with a map `p : O ⟶ N(Fin_*)` to the nerve of the category of
pointed finite sets such that inert maps have `p`-coCartesian lifts, an object over
`{*, 1, …, n}` is the product, relative to `p`, of its images under the maps `ρ^i`, and every
finite family of objects over `{*, 1}` arises in this way.

## Main definitions

* `InfinityCat.IsRelativeProduct`: a family of edges with a common source exhibits the source as
  a product of their targets relative to a map of simplicial sets.
* `InfinityCat.IsInfinityOperad`: a map to `N(Fin_*)` is an ∞-operad.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {O S : SSet.{u}}

/-- The edges `e i`, for `i` in a finite set of `n` elements, exhibit the vertex `x` as a
*product of their targets relative to `p : O ⟶ S`*: the cone with apex `x` that they form is a
`p`-limit diagram. Spelled out as a lifting property, for every `k`:

* take a map `ω₀` from the boundary of the `(k + 1)`-simplex to `O` whose last vertex is `x`,
  and for each `i` a map `σ i` from the horn `Λ[k + 2, k + 2]` to `O` whose last edge (from the
  vertex `k + 1` to the vertex `k + 2`) is `e i` and whose restriction to the face opposite to
  the last vertex is `ω₀`;
* take simplices `τ₀` and `τ i` of `S` that these maps lie over, the face of each `τ i` opposite
  to the last vertex being `τ₀`;
* then `ω₀` extends to a `(k + 1)`-simplex `ω` of `O` over `τ₀`, and each `σ i` extends to a
  `(k + 2)`-simplex of `O` over `τ i` whose face opposite to the last vertex is `ω`.

The edges `e i` are not asked here to start at `x`; the lifting problems only exist when they
do. -/
def IsRelativeProduct (p : O ⟶ S) (x : O _⦋0⦌) {n : ℕ} (e : Fin n → O _⦋1⦌) : Prop :=
  ∀ (k : ℕ) (ω₀ : (∂Δ[k + 1] : SSet.{u}) ⟶ O)
    (σ : Fin n → ((Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) ⟶ O)) (τ₀ : Δ[k + 1] ⟶ S)
    (τ : Fin n → (Δ[k + 2] ⟶ S)),
    (∀ v : (∂Δ[k + 1] : SSet.{u}) _⦋0⦌,
      v.1 = stdSimplex.obj₀Equiv.symm (Fin.last (k + 1)) → ω₀.app _ v = x) →
    (∀ i, (σ i).app _ (horn.edge (k + 2) (Fin.last (k + 2)) (Fin.last (k + 1)).castSucc
      (Fin.last (k + 2)) (Fin.le_last _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        exact Finset.card_le_two.trans (by omega))) = e i) →
    (∀ i m (s : (∂Δ[k + 1] : SSet.{u}).obj m) (t : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}).obj m),
      t.1 = (stdSimplex.δ (Fin.last (k + 2))).app m s.1 → (σ i).app m t = ω₀.app m s) →
    ∂Δ[k + 1].ι ≫ τ₀ = ω₀ ≫ p → (∀ i, Λ[k + 2, Fin.last (k + 2)].ι ≫ τ i = σ i ≫ p) →
    (∀ i, stdSimplex.δ (Fin.last (k + 2)) ≫ τ i = τ₀) →
    ∃ ω : Δ[k + 1] ⟶ O, ∂Δ[k + 1].ι ≫ ω = ω₀ ∧ ω ≫ p = τ₀ ∧ ∀ i, ∃ σ' : Δ[k + 2] ⟶ O,
      Λ[k + 2, Fin.last (k + 2)].ι ≫ σ' = σ i ∧ σ' ≫ p = τ i ∧
        stdSimplex.δ (Fin.last (k + 2)) ≫ σ' = ω

/-- A map `p : O ⟶ N(Fin_*)` of simplicial sets is an *∞-operad* if `O` is an ∞-category (a
quasi-category) and

1. every inert edge of `N(Fin_*)` whose source is the image of a vertex `x` of `O` is the image
   of a `p`-coCartesian edge of `O` with source `x`;
2. if a vertex `x` over `{*, 1, …, n}` is the source of `p`-coCartesian edges `e i` lying over
   the maps `ρ^i` from `{*, 1, …, n}` to `{*, 1}`, for `1 ≤ i ≤ n`, then these edges exhibit `x`
   as a product of their targets relative to `p`;
3. for every family of `n` vertices `c i` of `O` over `{*, 1}` there are a vertex `x` over
   `{*, 1, …, n}` and `p`-coCartesian edges from `x` to the `c i` lying over the maps `ρ^i`.

See more: lurie-ha p.174
See more: ayala-francis-tanaka-stratified p.10
See more: lurie-ha p.174
Convention: condition 2 is stated as a lifting property: the coCartesian edges from C' to the C'_i form a p-limit diagram, which holds exactly when each map from Map^f(C, C') to the product of the Map^{ρ^i ∘ f}(C, C'_i) is an equivalence (Lurie, Higher Algebra, proof of Proposition 2.1.1.27). -/
def IsInfinityOperad (p : O ⟶ NFin.{u}) : Prop :=
  Quasicategory O ∧
  (∀ (x : O _⦋0⦌) (g : NFin.{u} _⦋1⦌), NFin.IsInertEdge g → NFin.δ 1 g = p.app _ x →
    ∃ e : O _⦋1⦌, O.δ 1 e = x ∧ p.app _ e = g ∧ IsCoCartesianEdge p e) ∧
  (∀ (n : ℕ) (x : O _⦋0⦌) (e : Fin n → O _⦋1⦌), p.app _ x = NFin.pt n →
    (∀ i, O.δ 1 (e i) = x ∧ p.app _ (e i) = (NFin.rho n i).edge ∧ IsCoCartesianEdge p (e i)) →
      IsRelativeProduct p x e) ∧
  ∀ (n : ℕ) (c : Fin n → O _⦋0⦌), (∀ i, p.app _ (c i) = NFin.pt 1) →
    ∃ (x : O _⦋0⦌) (e : Fin n → O _⦋1⦌), p.app _ x = NFin.pt n ∧ ∀ i, O.δ 1 (e i) = x ∧
      O.δ 0 (e i) = c i ∧ p.app _ (e i) = (NFin.rho n i).edge ∧ IsCoCartesianEdge p (e i)

end InfinityCat
