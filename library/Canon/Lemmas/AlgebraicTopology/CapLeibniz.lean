import Canon.Lemmas.AlgebraicTopology.CapChain

/-!
# The Leibniz rule for the cap product of a cochain with a chain

For an integral singular `q`-cochain `α` and a singular chain `μ` of a space, the boundary of the
cap product `α ∩ μ` is `α ∩ ∂μ + (-1) ^ (p + 1) • δα ∩ μ`, where `p + 1` is the degree of
`α ∩ μ`.  So the cap product of a cocycle with a cycle is a cycle, the cap product of a cocycle
with a boundary is a boundary, and the cap product of a coboundary with a cycle is a boundary.

## Main results

* `AlgebraicTopology.singularChainBoundary_capChain`: the Leibniz rule.
* `AlgebraicTopology.singularChainBoundary_capChain_eq_zero`: the cap product of a cocycle with
  a cycle is a cycle.
* `AlgebraicTopology.capChain_singularChainBoundary`: the cap product of a cocycle with a
  boundary is the boundary of a cap product.
* `AlgebraicTopology.capChain_singularCoboundary`: the cap product of a coboundary with a cycle
  is, up to sign, the boundary of a cap product.
* `AlgebraicTopology.exists_singularChainBoundary_eq_capChain_sub_left`,
  `AlgebraicTopology.exists_singularChainBoundary_eq_capChain_sub_right`: the cap product of
  cohomologous cochains with a cycle, and of a cocycle with homologous chains, are homologous.
* `AlgebraicTopology.capChain_const_one`: the cap product with the constant `0`-cochain `1` is
  the identity.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The cap product with the zero cochain is zero. -/
theorem capChain_zero_left (p q n : ℕ) (μ : singularChain X n) :
    capChain p q n (0 : singularCochain X ℤ q) μ = 0 := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, add_zero]
  | single s k => simp [capChain, Finsupp.linearCombination_single]

/-- The cap product is additive in the cochain. -/
theorem capChain_add_left (p q n : ℕ) (α β : singularCochain X ℤ q) (μ : singularChain X n) :
    capChain p q n (α + β) μ = capChain p q n α μ + capChain p q n β μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]; abel
  | single s k => simp [capChain, Finsupp.linearCombination_single, Finsupp.single_add]

/-- The cap product with the negative of a cochain. -/
theorem capChain_neg_left (p q n : ℕ) (α : singularCochain X ℤ q) (μ : singularChain X n) :
    capChain p q n (-α) μ = -capChain p q n α μ := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← capChain_add_left, neg_add_cancel, capChain_zero_left]

/-- The cap product with a difference of cochains. -/
theorem capChain_sub_left (p q n : ℕ) (α β : singularCochain X ℤ q) (μ : singularChain X n) :
    capChain p q n (α - β) μ = capChain p q n α μ - capChain p q n β μ := by
  rw [sub_eq_add_neg, capChain_add_left, capChain_neg_left, sub_eq_add_neg]

/-- The cap product with an integer multiple of a cochain. -/
theorem capChain_zsmul_left (p q n : ℕ) (r : ℤ) (α : singularCochain X ℤ q)
    (μ : singularChain X n) : capChain p q n (r • α) μ = r • capChain p q n α μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, smul_add]
  | single s k =>
    simp only [capChain, Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul,
      Finsupp.smul_single]
    congr 1
    ring

/-- **The Leibniz rule for the cap product**: for an integral `q`-cochain `α` and a singular
chain `μ` of degree `p + q + 1`, the boundary of the `(p + 1)`-chain `α ∩ μ` is
`α ∩ ∂μ + (-1) ^ (p + 1) • δα ∩ μ`. -/
theorem singularChainBoundary_capChain (p q N : ℕ) (hN : N = p + q + 1)
    (α : singularCochain X ℤ q) (μ : singularChain X N) :
    singularChainBoundary X (p + 1) (capChain (p + 1) q N α μ) =
      capChain p q (N - 1) α (singularChainBoundary X N μ) +
        (-1 : ℤ) ^ (p + 1) • capChain p (q + 1) N (singularCoboundary ℤ X ℤ q α) μ := by
  subst hN
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_linearCombination_eq_zero _ fun (ψ : singularCochain X ℤ p) => ?_
  have h1 := singularCoboundary_cochainCupAux (R := ℤ) (LinearMap.mul ℤ ℤ) p q ψ α
  have h2 := linearCombination_singularCoboundary_eq (R := ℤ) (p + q)
    (cochainCupAux (LinearMap.mul ℤ ℤ) p q (p + q) ψ α) μ
  rw [h1, linearCombination_add_fun, linearCombination_zsmul_fun,
    ← linearCombination_capChain_eq_cochainCupAux, ← linearCombination_capChain_eq_cochainCupAux,
    ← linearCombination_capChain_eq_cochainCupAux] at h2
  have h3 := linearCombination_singularCoboundary_eq (R := ℤ) p ψ
    (capChain (p + 1) q (p + q + 1) α μ)
  rw [map_sub, map_add, map_zsmul]
  refine (sub_eq_zero.2 ?_)
  refine h3.symm.trans ?_
  change _ = Finsupp.linearCombination ℤ ψ
    (capChain p q (p + q) α (singularChainBoundary X (p + q + 1) μ)) + _
  rw [pow_succ, ← h2]
  simp only [smul_eq_mul]
  ring

/-- **The cap product of a cocycle with a cycle is a cycle.** -/
theorem singularChainBoundary_capChain_eq_zero (p q n : ℕ) (hn : n = p + q)
    (α : singularCochain X ℤ q) (hα : singularCoboundary ℤ X ℤ q α = 0) (μ : singularChain X n)
    (hμ : singularChainBoundary X n μ = 0) :
    singularChainBoundary X p (capChain p q n α μ) = 0 := by
  cases p with
  | zero => rfl
  | succ p =>
    rw [singularChainBoundary_capChain p q n (by omega) α μ, hμ, hα, map_zero,
      capChain_zero_left, smul_zero, add_zero]

/-- **The cap product of a cocycle with a boundary is a boundary**: for a cocycle `α`, the cap
product `α ∩ ∂a` is the boundary of `α ∩ a`. -/
theorem capChain_singularChainBoundary (p q N : ℕ) (hN : N = p + q + 1)
    (α : singularCochain X ℤ q) (hα : singularCoboundary ℤ X ℤ q α = 0) (a : singularChain X N) :
    capChain p q (N - 1) α (singularChainBoundary X N a) =
      singularChainBoundary X (p + 1) (capChain (p + 1) q N α a) := by
  rw [singularChainBoundary_capChain p q N hN α a, hα, capChain_zero_left, smul_zero, add_zero]

/-- **The cap product of a coboundary with a cycle is a boundary**: for a cycle `μ`, the cap
product `δm ∩ μ` is, up to sign, the boundary of `m ∩ μ`. -/
theorem capChain_singularCoboundary (p r N : ℕ) (hN : N = p + r + 1)
    (m : singularCochain X ℤ r) (μ : singularChain X N)
    (hμ : singularChainBoundary X N μ = 0) :
    capChain p (r + 1) N (singularCoboundary ℤ X ℤ r m) μ =
      (-1 : ℤ) ^ (p + 1) • singularChainBoundary X (p + 1) (capChain (p + 1) r N m μ) := by
  rw [singularChainBoundary_capChain p r N hN m μ, hμ, map_zero, zero_add, smul_smul,
    ← pow_add, Even.neg_one_pow ⟨p + 1, rfl⟩, one_smul]

/-- **The cap products of cohomologous cochains with a cycle are homologous**: if `α - α'` is a
coboundary and `μ` is a cycle, then `α ∩ μ - α' ∩ μ` is a boundary. -/
theorem exists_singularChainBoundary_eq_capChain_sub_left (p q n : ℕ) (hn : n = p + q)
    {α α' : singularCochain X ℤ q} (h : α - α' ∈ singularCoboundariesB ℤ X ℤ q)
    (μ : singularChain X n) (hμ : singularChainBoundary X n μ = 0) :
    ∃ a : singularChain X (p + 1),
      singularChainBoundary X (p + 1) a = capChain p q n α μ - capChain p q n α' μ := by
  subst hn
  rw [← capChain_sub_left]
  cases q with
  | zero =>
    rw [mem_singularCoboundaries_zero.1 h, capChain_zero_left]
    exact ⟨0, map_zero _⟩
  | succ r =>
    obtain ⟨m, hm⟩ := mem_singularCoboundaries_succ.1 h
    rw [← hm, capChain_singularCoboundary p r (p + (r + 1)) rfl m μ hμ]
    exact ⟨(-1 : ℤ) ^ (p + 1) • capChain (p + 1) r (p + (r + 1)) m μ, map_zsmul _ _ _⟩

/-- **The cap products of a cocycle with homologous chains are homologous**: if `μ - μ'` is a
boundary and `α` is a cocycle, then `α ∩ μ - α ∩ μ'` is a boundary. -/
theorem exists_singularChainBoundary_eq_capChain_sub_right (p q n : ℕ) (hn : n = p + q)
    (α : singularCochain X ℤ q) (hα : singularCoboundary ℤ X ℤ q α = 0)
    {μ μ' : singularChain X n}
    (h : ∃ w : singularChain X (n + 1), singularChainBoundary X (n + 1) w = μ - μ') :
    ∃ a : singularChain X (p + 1),
      singularChainBoundary X (p + 1) a = capChain p q n α μ - capChain p q n α μ' := by
  obtain ⟨w, hw⟩ := h
  refine ⟨capChain (p + 1) q (n + 1) α w, ?_⟩
  rw [← capChain_singularChainBoundary p q (n + 1)
      (Nat.le_antisymm (Nat.succ_le_succ hn.le) (Nat.succ_le_succ hn.ge)) α hα w, ← map_sub, ← hw]
  rfl

/-- The cup product of a cochain `φ` with the constant `0`-cochain `1` takes on a chain the
value of `φ`. -/
theorem linearCombination_cochainCup_const_one (p : ℕ) (φ : singularCochain X ℤ p)
    (μ : singularChain X (p + 0)) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) p 0 φ fun _ => (1 : ℤ)) μ =
      Finsupp.linearCombination ℤ φ μ := by
  refine congrArg (fun f => Finsupp.linearCombination ℤ f μ) (funext fun s => ?_)
  rw [cochainCup_const_right, LinearMap.mul_apply', mul_one]

/-- **The cap product with the unit cochain**: the cap product of a chain with the constant
`0`-cochain `1` is the chain itself. -/
theorem capChain_const_one (p : ℕ) (μ : singularChain X (p + 0)) :
    capChain p 0 (p + 0) (fun _ => (1 : ℤ)) μ = μ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_linearCombination_eq_zero _ fun (φ : singularCochain X ℤ p) => ?_
  rw [map_sub, linearCombination_capChain_eq_cochainCupAux, ← cochainCup_eq_cochainCupAux,
    linearCombination_cochainCup_const_one, sub_self]

end AlgebraicTopology
