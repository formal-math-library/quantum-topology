/-
The two cap products with a cocycle of degree one.
-/
import Canon.Lemmas.AlgebraicTopology.CapReversal
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique

/-!
# Cap products with cocycles of degree one

The cap product with a cocycle `α` of degree one weighs the back face of a simplex with the value of
`α` on the first edge, or the front face with the value on the last edge.  The homotopy between the
two weighs the simplex with the value of `α` on the edge from the first vertex to the last: this
value is that on the first edge and on the last edge of the remaining face, and also the other way
round, while the inner faces have the same long edge as the simplex.

## Main results

* `AlgebraicTopology.singularChainBoundary_longEdgeChain`: the homotopy.
* `AlgebraicTopology.homologousRel_capChain_frontCapChain`: on a chain with boundary in a subset the
  two cap products are homologous relative to the subset, up to sign.
-/

open CategoryTheory Simplicial Opposite SingularSimplex

universe u

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The edge from the vertex `a` to the vertex `b` of a singular simplex. -/
private noncomputable def edge {n : ℕ} (a b : ℕ) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
  pull 1 (fun k => if k = 0 then a else b) s

/-- The simplices of a chain, each with the value of a cochain of degree one on the edge from the
first vertex to the last. -/
noncomputable def longEdgeChain (α : singularCochain X ℤ 1) (n : ℕ) :
    singularChain X n →ₗ[ℤ] singularChain X n :=
  Finsupp.linearCombination ℤ fun s => Finsupp.single s (α (edge 0 n s))

/-- The values of a cocycle on the edges of a triangle. -/
private theorem apply_edge {α : singularCochain X ℤ 1} (hα : singularCoboundary ℤ X ℤ 1 α = 0)
    {n : ℕ} (a b c : ℕ) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    α (edge a c s) = α (edge a b s) + α (edge b c s) := by
  have h := congrFun hα (pull 2 (fun k => if k = 0 then a else if k = 1 then b else c) s)
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three] at h
  simp only [δ_eq_pull] at h
  have key : ∀ (i x y : ℕ), (∀ k ≤ 1, (if skip i k = 0 then a else if skip i k = 1 then b else c) =
      if k = 0 then x else y) → pull 1 (skip i)
        (pull 2 (fun k => if k = 0 then a else if k = 1 then b else c) s) = edge x y s := by
    intro i x y h
    rw [pull_pull fun k hk => by simp only [skip]; split_ifs <;> omega]
    exact pull_congr h s
  erw [key 0 b c fun k hk => by interval_cases k <;> simp [skip],
    key 1 a c fun k hk => by interval_cases k <;> simp [skip],
    key 2 a b fun k hk => by interval_cases k <;> simp [skip]] at h
  norm_num at h
  linarith

/-- **The homotopy between the two cap products** with a cocycle of degree one. -/
theorem singularChainBoundary_longEdgeChain {α : singularCochain X ℤ 1}
    (hα : singularCoboundary ℤ X ℤ 1 α = 0) (n : ℕ) (μ : singularChain X (n + 1)) :
    singularChainBoundary X (n + 1) (longEdgeChain α (n + 1) μ) =
      longEdgeChain α n (singularChainBoundary X (n + 1) μ) + frontCapChain 1 n (n + 1) α μ +
        (-1 : ℤ) ^ (n + 1) • capChain n 1 (n + 1) α μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, hf, hg, smul_add]
    abel
  | single s k =>
    have hQ : ∀ (m : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌),
        longEdgeChain α m (Finsupp.single σ k) = Finsupp.single σ (k * α (edge 0 m σ)) := by
      intro m σ
      rw [longEdgeChain, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]
    have hδ : ∀ i : Fin (n + 2), edge 0 n ((TopCat.toSSet.obj (TopCat.of X)).δ i s) =
        edge (skip i 0) (skip i n) s := fun i => by
      rw [δ_eq_pull, edge, edge, pull_pull fun k _ => by split_ifs <;> omega]
      exact pull_congr (fun k _ => by simp only [Function.comp_apply]; split_ifs <;> rfl) s
    have hf : frontCapChain 1 n (n + 1) α (Finsupp.single s k) = Finsupp.single
        ((TopCat.toSSet.obj (TopCat.of X)).δ 0 s) (k * α (edge 0 1 s)) := by
      rw [frontCapChain, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
        map_frontFace_eq_pull, map_backFace_eq_pull, δ_eq_pull]
      exact congrArg₂ Finsupp.single (pull_congr (fun j hj => by simp [skip]; omega) s)
        (congrArg (k * α ·) (pull_congr (fun j hj => by interval_cases j <;> simp) s))
    have hb : capChain n 1 (n + 1) α (Finsupp.single s k) = Finsupp.single
        ((TopCat.toSSet.obj (TopCat.of X)).δ (Fin.last (n + 1)) s) (k * α (edge n (n + 1) s)) := by
      rw [capChain, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
        map_frontFace_eq_pull, map_backFace_eq_pull, δ_eq_pull]
      exact congrArg₂ Finsupp.single (pull_congr (fun j hj => by simp [skip]; omega) s)
        (congrArg (k * α ·) (pull_congr (fun j hj => by interval_cases j <;> simp) s))
    rw [hf, hb, hQ, singularChainBoundary_single_succ, singularChainBoundary_single_succ, map_sum,
      add_assoc, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    simp only [map_zsmul, hQ, hδ, ← smul_sub, ← Finsupp.single_sub, ← mul_sub]
    rw [Fintype.sum_eq_add 0 (Fin.last (n + 1)) (Fin.last_pos).ne fun i hi => ?_]
    · have e1 : skip (0 : Fin (n + 2)) 0 = 1 := rfl
      have e2 : skip (0 : Fin (n + 2)) n = n + 1 := rfl
      have e3 : skip (Fin.last (n + 1)) 0 = 0 := by simp [skip]
      have e4 : skip (Fin.last (n + 1)) n = n := by simp [skip]
      rw [e1, e2, e3, e4, sub_eq_of_eq_add (apply_edge hα 0 1 (n + 1) s),
        sub_eq_of_eq_add' (apply_edge hα 0 n (n + 1) s)]
      simp
    · have e1 : skip i 0 = 0 := if_pos (Nat.pos_of_ne_zero fun h => hi.1 (Fin.ext h))
      have e2 : skip i n = n + 1 := if_neg fun h => hi.2 (Fin.ext (by
        rw [Fin.val_last]
        omega))
      rw [e1, e2, sub_self, mul_zero, Finsupp.single_zero, smul_zero]

/-- The simplices of a chain in a subset stay in the subset. -/
private theorem longEdgeChain_mem {A : Set X} (α : singularCochain X ℤ 1) {n : ℕ}
    {μ : singularChain X n} (hμ : μ ∈ singularChainsIn X A n) :
    longEdgeChain α n μ ∈ singularChainsIn X A n := by
  rw [longEdgeChain, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _
    (single_mem_singularChainsIn_of_forall_mem _ ((mem_singularChainsIn_iff _).1 hμ s hs) _)

/-- **The two cap products with a cocycle of degree one** of a chain are homologous relative to a
subset `A`, up to sign, if the boundary of the chain is the sum of a chain in `A` and a chain in a
set on which the cocycle vanishes. -/
theorem homologousRel_capChain_frontCapChain_of_sup {A B : Set X} {α : singularCochain X ℤ 1}
    (hα : singularCoboundary ℤ X ℤ 1 α = 0) (hB : ∀ σ, (∀ t, toMap σ t ∈ B) → α σ = 0) {n : ℕ}
    {μ : singularChain X (n + 1)} (hμ : singularChainBoundary X (n + 1) μ ∈
      singularChainsIn X A n ⊔ singularChainsIn X B n) :
    HomologousRel A ((-1 : ℤ) ^ n • capChain n 1 (n + 1) α μ) (frontCapChain 1 n (n + 1) α μ) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hμ
  have hb0 : longEdgeChain α n b = 0 := by
    rw [longEdgeChain, Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun s hs => ?_
    have h : α (edge 0 n s) = 0 := hB _ fun t => by
      rw [edge, pull, reindex, toMap_ofMap]
      exact (mem_singularChainsIn_iff _).1 hb s hs _
    change b s • Finsupp.single s (α (edge 0 n s)) = 0
    rw [h, Finsupp.single_zero, smul_zero]
  refine ⟨longEdgeChain α (n + 1) μ, -longEdgeChain α n (singularChainBoundary X (n + 1) μ), ?_, ?_⟩
  · rw [← hab, map_add, hb0, add_zero]
    exact neg_mem (longEdgeChain_mem α ha)
  · rw [singularChainBoundary_longEdgeChain hα, pow_succ]
    module

/-- The two cap products with a cocycle of degree one of a chain with boundary in a subset are
homologous relative to the subset, up to sign. -/
theorem homologousRel_capChain_frontCapChain {A : Set X} {α : singularCochain X ℤ 1}
    (hα : singularCoboundary ℤ X ℤ 1 α = 0) {n : ℕ} {μ : singularChain X (n + 1)}
    (hμ : singularChainBoundary X (n + 1) μ ∈ singularChainsIn X A n) :
    HomologousRel A ((-1 : ℤ) ^ n • capChain n 1 (n + 1) α μ) (frontCapChain 1 n (n + 1) α μ) :=
  homologousRel_capChain_frontCapChain_of_sup hα (B := ∅)
    (fun _ h => (h (stdSimplex.vertex 0)).elim) (Submodule.mem_sup_left hμ)

/-- The cap product with a cocycle of degree one has its boundary in a subset `A` if the boundary of
the chain is the sum of a chain in `A` and a chain in a set on which the cocycle vanishes. -/
theorem singularChainBoundary_frontCapChain_mem_of_sup {A B : Set X} {α : singularCochain X ℤ 1}
    (hα : singularCoboundary ℤ X ℤ 1 α = 0) (hB : ∀ σ, (∀ t, toMap σ t ∈ B) → α σ = 0) {n : ℕ}
    {μ : singularChain X (n + 2)} (hμ : singularChainBoundary X (n + 2) μ ∈
      singularChainsIn X A (n + 1) ⊔ singularChainsIn X B (n + 1)) :
    singularChainBoundary X (n + 1) (frontCapChain 1 (n + 1) (n + 2) α μ) ∈
      singularChainsIn X A n := by
  obtain ⟨w, u, hu, hw⟩ := homologousRel_capChain_frontCapChain_of_sup hα hB hμ
  have h1 : capChain n 1 (n + 1) α (singularChainBoundary X (n + 2) μ) ∈
      singularChainsIn X A n := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hμ
    have hb0 : capChain n 1 (n + 1) α b = 0 := by
      rw [capChain, Finsupp.linearCombination_apply]
      refine Finset.sum_eq_zero fun s hs => ?_
      have h := hB ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 1 (n + 1)).op s) fun t => by
        rw [map_eq_reindex, reindex, toMap_ofMap]
        exact (mem_singularChainsIn_iff _).1 hb s hs _
      change b s • Finsupp.single _ (α _) = 0
      rw [h, Finsupp.single_zero, smul_zero]
    rw [← hab, map_add, hb0, add_zero, capChain, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _
      (single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) _)
    rw [map_eq_reindex, reindex, toMap_ofMap]
    exact (mem_singularChainsIn_iff _).1 ha s hs _
  let d : singularChain X (n + 1) →ₗ[ℤ] singularChain X n := singularChainBoundary X (n + 1)
  have h2 : d (frontCapChain 1 (n + 1) (n + 2) α μ) =
      (-1 : ℤ) ^ (n + 1) • d (capChain (n + 1) 1 (n + 2) α μ) + d u := by
    have h3 : d (singularChainBoundary X (n + 2) w) = 0 :=
      singularChainBoundary_singularChainBoundary n w
    rwa [hw, map_sub, map_sub, map_zsmul, sub_sub, sub_eq_zero] at h3
  have h4 : d (capChain (n + 1) 1 (n + 2) α μ) ∈ singularChainsIn X A n :=
    (capChain_singularChainBoundary n 1 (n + 2) rfl α hα μ) ▸ h1
  change d _ ∈ _
  rw [h2]
  exact add_mem (zsmul_mem h4 _) (singularChainBoundary_mem_singularChainsIn (n := n + 1) hu)

/-- On a chain with boundary in a subset the cap product with a cocycle of degree one has its
boundary in the subset. -/
theorem singularChainBoundary_frontCapChain_mem {A : Set X} {α : singularCochain X ℤ 1}
    (hα : singularCoboundary ℤ X ℤ 1 α = 0) {n : ℕ} {μ : singularChain X (n + 2)}
    (hμ : singularChainBoundary X (n + 2) μ ∈ singularChainsIn X A (n + 1)) :
    singularChainBoundary X (n + 1) (frontCapChain 1 (n + 1) (n + 2) α μ) ∈
      singularChainsIn X A n :=
  singularChainBoundary_frontCapChain_mem_of_sup hα (B := ∅)
    (fun _ h => (h (stdSimplex.vertex 0)).elim) (Submodule.mem_sup_left hμ)

end AlgebraicTopology
