/-
Singular chains weighted by the values of a function at the first vertices.
-/
import Canon.Lemmas.AlgebraicTopology.CapEdge
import Canon.Lemmas.AlgebraicTopology.RelativeValues
import Canon.Lemmas.RelativeCohomology.Basic

/-!
# Weighted chains

A function on a space weights the simplices of a singular chain by its values at their first
vertices.  The boundary of the weighted chain is the weighted boundary less the cap product with
the coboundary of the function.  On a chain in a subset on which the function is constant along
paths, the weights do not depend on the vertices chosen.

## Main definition

* `AlgebraicTopology.weightChain e n`: the `n`-chains weighted by `e`.

## Main results

* `AlgebraicTopology.singularChainBoundary_weightChain`: the boundary.
* `AlgebraicTopology.weightChain_mem_sdiff`: the weighted chain misses the zeros of `e`.
* `AlgebraicTopology.mem_relativeCoboundaries_one_iff`: relative coboundaries of degree one.
-/

open CategoryTheory Simplicial Opposite SingularSimplex

universe u

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The chains with the simplices weighted by the value of the function `e` at the first vertex. -/
def weightChain (e : X → ℤ) (n : ℕ) : singularChain X n →ₗ[ℤ] singularChain X n :=
  Finsupp.linearCombination ℤ fun s => Finsupp.single s (e (toMap s (stdSimplex.vertex 0)))

/-- The weight of a single simplex. -/
theorem weightChain_single (e : X → ℤ) {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (k : ℤ) : weightChain e n (Finsupp.single s k) =
      Finsupp.single s (k * e (toMap s (stdSimplex.vertex 0))) := by
  rw [weightChain, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

/-- Weights add up. -/
theorem weightChain_sub_const (e : X → ℤ) (a : ℤ) {n : ℕ} (c : singularChain X n) :
    weightChain (fun x => e x - a) n c = weightChain e n c - a • c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg]
    module
  | single s k =>
    rw [weightChain_single, weightChain_single, Finsupp.smul_single, ← Finsupp.single_sub]
    congr 1
    rw [smul_eq_mul]
    ring

/-- A weighted chain stays in a subset which carries the chain. -/
theorem weightChain_mem (e : X → ℤ) {A : Set X} {n : ℕ} {c : singularChain X n}
    (hc : c ∈ singularChainsIn X A n) : weightChain e n c ∈ singularChainsIn X A n := by
  rw [weightChain, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _
    (single_mem_singularChainsIn_of_forall_mem _ ((mem_singularChainsIn_iff _).1 hc s hs) _)

/-- A constant weight multiplies the chain. -/
theorem weightChain_eq_zsmul {e : X → ℤ} {A : Set X} {a : ℤ} (h : ∀ x ∈ A, e x = a) {n : ℕ}
    {c : singularChain X n} (hc : c ∈ singularChainsIn X A n) : weightChain e n c = a • c := by
  conv_rhs => rw [← Finsupp.sum_single c]
  rw [weightChain, Finsupp.linearCombination_apply, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun s hs => ?_
  rw [h _ ((mem_singularChainsIn_iff _).1 hc s hs _), Finsupp.smul_single, Finsupp.smul_single,
    smul_eq_mul, smul_eq_mul, mul_comm]

/-- The vertices of a singular simplex with other vertices. -/
theorem toMap_reindex_vertex {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i : Fin (m + 1)) :
    toMap (reindex f s) (stdSimplex.vertex i) = toMap s (stdSimplex.vertex (f i)) := by
  rw [reindex, toMap_ofMap]
  exact congrArg (toMap s) (stdSimplex.map_vertex _ _)

/-- The coboundary of a function on an edge. -/
theorem singularCoboundary_functionCochain_apply {A : Type*} [AddCommGroup A] (e : X → A)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    singularCoboundary ℤ X A 0 (functionCochain A e) s =
      e (toMap s (stdSimplex.vertex 1)) - e (toMap s (stdSimplex.vertex 0)) := by
  conv_lhs => rw [← ofPath_edgePath s]
  rw [singularCoboundary_zero_ofPath, functionCochain_vertexAt, functionCochain_vertexAt]

/-- **The boundary of a weighted chain** is the weighted boundary less the cap product with the
coboundary of the function. -/
theorem singularChainBoundary_weightChain (e : X → ℤ) {n : ℕ} (μ : singularChain X (n + 1)) :
    singularChainBoundary X (n + 1) (weightChain e (n + 1) μ) =
      weightChain e n (singularChainBoundary X (n + 1) μ) -
        frontCapChain 1 n (n + 1) (singularCoboundary ℤ X ℤ 0 (functionCochain ℤ e)) μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, hf, hg]
    abel
  | single s k =>
    have hf : frontCapChain 1 n (n + 1) (singularCoboundary ℤ X ℤ 0 (functionCochain ℤ e))
        (Finsupp.single s k) = Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ 0 s)
          (k * (e (toMap s (stdSimplex.vertex 1)) - e (toMap s (stdSimplex.vertex 0)))) := by
      have h1 : ∀ i : Fin 2, toMap (pull 1 id s) (stdSimplex.vertex i) =
          toMap s (stdSimplex.vertex (clamp 1 (n + 1) id i)) := toMap_reindex_vertex _ s
      rw [frontCapChain, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
        singularCoboundary_functionCochain_apply, map_frontFace_eq_pull, map_backFace_eq_pull,
        δ_eq_pull, h1, h1]
      refine congrArg₂ Finsupp.single (pull_congr (fun j hj => by simp [skip]; omega) s) ?_
      congr 5
    rw [hf, weightChain_single, singularChainBoundary_single_succ,
      singularChainBoundary_single_succ, map_sum, eq_sub_iff_add_eq', ← eq_sub_iff_add_eq,
      ← Finset.sum_sub_distrib]
    simp only [map_zsmul, weightChain_single, δ_eq_reindex, toMap_reindex_vertex, ← smul_sub,
      ← Finsupp.single_sub, ← mul_sub]
    rw [Fintype.sum_eq_single 0 fun i hi => ?_]
    · simp
    · rw [Fin.succAbove_ne_zero_zero hi, sub_self, mul_zero, Finsupp.single_zero, smul_zero]

/-- A weighted chain misses a point at which the weight is zero, if the weight is constant along
the paths of a subset which carries the chain. -/
theorem weightChain_mem_sdiff {e : X → ℤ} {A : Set X} (he : ∀ x y, JoinedIn A x y → e x = e y)
    {n : ℕ} {c : singularChain X n} (hc : c ∈ singularChainsIn X A n) {y : X} (hy : e y = 0) :
    weightChain e n c ∈ singularChainsIn X (A \ {y}) n := by
  rw [weightChain, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
  have hA := (mem_singularChainsIn_iff _).1 hc s hs
  by_cases h : ∃ t, toMap s t = y
  · obtain ⟨t, rfl⟩ := h
    have : PathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_stdSimplex ℝ (Fin (n + 1))).isPathConnected
          ⟨_, (stdSimplex.vertex (0 : Fin (n + 1))).2⟩)
    obtain ⟨p⟩ := PathConnectedSpace.joined (stdSimplex.vertex 0) t
    have h1 : JoinedIn A (toMap s (stdSimplex.vertex 0)) (toMap s t) :=
      ⟨p.map (toMap s).continuous, fun _ => hA _⟩
    rw [he _ _ h1, hy, Finsupp.single_zero]
    exact Submodule.zero_mem _
  · exact single_mem_singularChainsIn_of_forall_mem (S := A \ {y}) _
      (fun t => ⟨hA t, fun ht => h ⟨t, ht⟩⟩) _

/-- The cap product with the coboundary of a function, for a chain whose boundary has two parts, is
the weighted first part relative to the second. -/
theorem homologousRel_frontCapChain_functionCochain {V : Set X} {n : ℕ} {r v : singularChain X n}
    (hv : v ∈ singularChainsIn X V n) {μ : singularChain X (n + 1)}
    (hμ : singularChainBoundary X (n + 1) μ = r + v) (e : X → ℤ) :
    HomologousRel V (frontCapChain 1 n (n + 1)
      (singularCoboundary ℤ X ℤ 0 (functionCochain ℤ e)) μ) (weightChain e n r) :=
  ⟨weightChain e (n + 1) μ, -weightChain e n v, neg_mem (weightChain_mem e hv), by
    rw [singularChainBoundary_weightChain, hμ, map_add]
    abel⟩

/-- The cap product with a difference of cochains. -/
theorem frontCapChain_sub {k p n : ℕ} (α α' : singularCochain X ℤ k) (c : singularChain X n) :
    frontCapChain k p n (α - α') c = frontCapChain k p n α c - frontCapChain k p n α' c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, hf, hg]
    abel
  | single s k =>
    simp only [frontCapChain, Finsupp.linearCombination_single, Pi.sub_apply, Finsupp.single_sub,
      smul_sub]

/-- The values of the coboundary of a function on paths. -/
theorem singularCoboundary_functionCochain_ofPath (e : X → ℤ) {x y : X} (γ : Path x y) :
    singularCoboundary ℤ X ℤ 0 (functionCochain ℤ e) (ofPath γ) = e y - e x := by
  rw [singularCoboundary_zero_ofPath, functionCochain_vertexAt, functionCochain_vertexAt]

/-- A relative cocycle of degree one is a coboundary exactly when it vanishes on loops and on the
paths between points of the subset. -/
theorem mem_relativeCoboundaries_one_iff {R : Set X} {φ : singularCochain X ℤ 1}
    (hφ : φ ∈ relativeCocycles ℤ X ℤ R 1) :
    φ ∈ relativeCoboundaries ℤ X ℤ R 1 ↔ (∀ x (γ : Path x x), φ (ofPath γ) = 0) ∧
      ∀ x ∈ R, ∀ y ∈ R, ∀ γ : Path x y, φ (ofPath γ) = 0 := by
  constructor
  · rintro ⟨η, hη, rfl⟩
    have h1 : ∀ x ∈ R, η (vertexAt x) = 0 := fun x hx =>
      mem_relativeCochains_iff_forall.1 hη _ fun t => by rwa [vertexAt, toMap_ofMap]
    exact ⟨fun x γ => by rw [singularCoboundary_zero_ofPath, sub_self], fun x hx y hy γ => by
      rw [singularCoboundary_zero_ofPath, h1 x hx, h1 y hy, sub_self]⟩
  · rintro ⟨h1, h2⟩
    have h := relativeCohomology.eq_zero_of_evalLoop_of_evalPath (R := ℤ) R
      (Submodule.Quotient.mk ⟨φ, hφ⟩ : relativeCohomology ℤ X ℤ R 1) (fun x γ => h1 x γ)
      fun x y hx hy γ => h2 x hx y hy γ
    rw [Submodule.Quotient.mk_eq_zero] at h
    exact h

end AlgebraicTopology
