/-
Cup products of relative one-cocycles on a relative two-cycle, read through cap products.
-/
import Canon.Lemmas.AlgebraicTopology.CapChain
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.AlgebraicTopology.RelativeCup
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.FundamentalGroup.EdgeLoops
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularHomology.ChainHom

/-!
# Intersection numbers of cap products

For relative one-cocycles `α`, `β` of a pair `(X, S)` and a two-chain `μ` bounded in `S`, the
number `⟨α ∪ β, μ⟩` changes sign when `α` and `β` are exchanged, depends only on the relative
class of `μ`, and hence depends only on the homology classes of `α ∩ μ` and `β ∩ μ`.

## Main results

* `AlgebraicTopology.linearCombination_cochainCup_swap`: exchange of the factors.
* `AlgebraicTopology.linearCombination_cochainCup_eq_of_cycleClass_eq`: dependence on classes.
-/

open CategoryTheory Simplicial Opposite Set

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {S : Set X}

/-- The value of a cocycle on a cycle depends only on the class of the cycle. -/
theorem linearCombination_eq_of_cycleClass_eq {n : ℕ} {φ : singularCochain X ℤ n}
    (hφ : singularCoboundary ℤ X ℤ n φ = 0) {c c' : singularChain X n}
    (hc : singularChainBoundary X n c = 0) (hc' : singularChainBoundary X n c' = 0)
    (h : cycleClass ℤ (singularChainComplexB ℤ X) n
        ((singularChainLinearEquivFinsupp ℤ X n).symm c) =
      cycleClass ℤ (singularChainComplexB ℤ X) n
        ((singularChainLinearEquivFinsupp ℤ X n).symm c')) :
    Finsupp.linearCombination ℤ φ c = Finsupp.linearCombination ℤ φ c' := by
  obtain ⟨a, ha⟩ := (cycleClass_symm_eq_iff _ _ hc hc').1 h
  have h0 := linearCombination_singularCoboundary_eq (R := ℤ) n φ a
  rw [hφ, ha, map_sub] at h0
  simp [Finsupp.linearCombination_apply] at h0 ⊢
  linarith

/-- The value of a relative cocycle depends only on the relative class of the chain. -/
theorem linearCombination_eq_of_relChainClass_eq {d : ℕ} {φ : singularCochain X ℤ (d + 1)}
    (hφ : φ ∈ relativeCocycles ℤ X ℤ S (d + 1)) {z z' : singularChain X (d + 1)}
    (hz : singularChainBoundary X (d + 1) z ∈ singularChainsIn X S d)
    (hz' : singularChainBoundary X (d + 1) z' ∈ singularChainsIn X S d)
    (h : relChainClass S (d + 1) z = relChainClass S (d + 1) z') :
    Finsupp.linearCombination ℤ φ z = Finsupp.linearCombination ℤ φ z' := by
  obtain ⟨w, hw⟩ := (cycleClass_eq_cycleClass_iff ℤ (d + 1) _ _
    (isCycle_toRelativeChain hz) (isCycle_toRelativeChain hz')).1 h
  obtain ⟨v, rfl⟩ := toRelativeChain_surjective S (d + 2) w
  rw [← toRelativeChain_singularChainBoundary, ← map_sub, ← sub_eq_zero, ← map_sub,
    toRelativeChain_eq_zero_iff] at hw
  have h1 := linearCombination_eq_zero_of_mem_relativeCochains (R := ℤ) hφ.1 hw
  have h2 := linearCombination_singularCoboundary_eq (R := ℤ) (d + 1) φ v
  rw [LinearMap.mem_ker.1 hφ.2] at h2
  rw [map_sub, map_sub] at h1
  have h3 : Finsupp.linearCombination ℤ (0 : singularCochain X ℤ (d + 2)) v = 0 := by
    simp [Finsupp.linearCombination_apply]
  rw [h3] at h2
  rw [← h2] at h1
  exact sub_eq_zero.1 (by linarith)

/-- The pointwise product of two one-cochains. -/
private def mulCochain (α β : singularCochain X ℤ 1) : singularCochain X ℤ 1 :=
  fun σ => α σ * β σ

/-- **Exchange of the factors.**  On a chain bounded in `S` the two cup products of relative
one-cocycles are opposite: their sum is minus the coboundary of the pointwise product. -/
theorem linearCombination_cochainCup_swap {α β : singularCochain X ℤ 1}
    (hα : α ∈ relativeCocycles ℤ X ℤ S 1) (hβ : β ∈ relativeCocycles ℤ X ℤ S 1)
    {μ : singularChain X 2} (hμ : singularChainBoundary X 2 μ ∈ singularChainsIn X S 1) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 β α) μ =
      -Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 α β) μ := by
  have hf : frontFace 1 (1 + 1) = SimplexCategory.δ (n := 1) 2 :=
    simplexHom_ext_val _ _ fun i => by
      rw [frontFace_val, simplexδ_val_of_lt _ _ (by have := i.isLt; simp; omega)]
      have := i.isLt
      omega
  have hb : backFace 1 (1 + 1) = SimplexCategory.δ (n := 1) 0 :=
    simplexHom_ext_val _ _ fun i => by
      rw [backFace_val, simplexδ_val_of_le _ _ (by simp)]
      have := i.isLt
      omega
  have key : cochainCup (LinearMap.mul ℤ ℤ) 1 1 α β + cochainCup (LinearMap.mul ℤ ℤ) 1 1 β α =
      -singularCoboundary ℤ X ℤ 1 (mulCochain α β) := by
    funext τ
    have face : ∀ {φ : singularCochain X ℤ 1}, φ ∈ relativeCocycles ℤ X ℤ S 1 →
        φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) - φ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) +
          φ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) = 0 := fun {φ} hφ => by
      have h := congrFun (LinearMap.mem_ker.1 hφ.2) τ
      change ∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) •
        φ ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) = 0 at h
      rw [Fin.sum_univ_three] at h
      simp at h
      linarith
    rw [Pi.add_apply, Pi.neg_apply, cochainCup_eq_cochainCupAux, cochainCupAux_apply,
      cochainCupAux_apply, hf, hb, LinearMap.mul_apply', LinearMap.mul_apply']
    show α ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) * β ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) +
        β ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) * α ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) =
      -∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) •
        (α ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) * β ((TopCat.toSSet.obj (TopCat.of X)).δ i τ))
    rw [Fin.sum_univ_three]
    simp
    linear_combination
      (β ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) + β ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ)) *
          face hα + α ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) * face hβ
  have hm : mulCochain α β ∈ relativeCochains ℤ X ℤ S 1 :=
    mem_relativeCochains_iff_forall.2 fun σ hσ => by
      rw [mulCochain, mem_relativeCochains_iff_forall.1 hα.1 σ hσ, zero_mul]
  have h1 := congrArg (fun φ => Finsupp.linearCombination ℤ φ μ) key
  have h2 := linearCombination_singularCoboundary_eq (R := ℤ) 1 (mulCochain α β) μ
  rw [linearCombination_eq_zero_of_mem_relativeCochains (R := ℤ) hm hμ] at h2
  simp only [← cochainEval_apply (R := ℤ), map_add, map_neg] at h1 h2 ⊢
  rw [h2, neg_zero] at h1
  linarith

/-- The value of a one-cochain on a cap product is the value of the cup product. -/
theorem linearCombination_capChain_one (α φ : singularCochain X ℤ 1) (μ : singularChain X 2) :
    Finsupp.linearCombination ℤ φ (capChain 1 1 2 α μ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 φ α) μ := by
  rw [linearCombination_capChain_eq_cochainCupAux, cochainCup_eq_cochainCupAux]

/-- The cap product of a relative one-cocycle with a chain bounded in `S` is a cycle. -/
theorem singularChainBoundary_capChain_relative {α : singularCochain X ℤ 1}
    (hα : α ∈ relativeCocycles ℤ X ℤ S 1) {μ : singularChain X 2}
    (hμ : singularChainBoundary X 2 μ ∈ singularChainsIn X S 1) :
    singularChainBoundary X 1 (capChain 1 1 2 α μ) = 0 := by
  have hcap : capChain 0 1 1 α (singularChainBoundary X 2 μ) = 0 := by
    refine eq_zero_of_forall_linearCombination_eq_zero _ fun φ => ?_
    rw [linearCombination_capChain_eq_cochainCupAux]
    exact linearCombination_eq_zero_of_mem_relativeCochains (R := ℤ)
      (cochainCupAux_mem_relativeCochains_right _ hα.1 0 1 φ) hμ
  rw [singularChainBoundary_capChain 0 1 2 rfl α μ, LinearMap.mem_ker.1 hα.2,
    capChain_zero_left, smul_zero, add_zero]
  exact hcap

/-- **Dependence on the classes alone.**  For two chains of one relative class, equal classes of
the cap products give equal numbers. -/
theorem linearCombination_cochainCup_eq_of_cycleClass_eq {α β α' β' : singularCochain X ℤ 1}
    (hα : α ∈ relativeCocycles ℤ X ℤ S 1) (hβ : β ∈ relativeCocycles ℤ X ℤ S 1)
    (hα' : α' ∈ relativeCocycles ℤ X ℤ S 1) (hβ' : β' ∈ relativeCocycles ℤ X ℤ S 1)
    {μ μ' : singularChain X 2} (hμ : singularChainBoundary X 2 μ ∈ singularChainsIn X S 1)
    (hμ' : singularChainBoundary X 2 μ' ∈ singularChainsIn X S 1)
    (hμμ : relChainClass S 2 μ = relChainClass S 2 μ')
    (hab : cycleClass ℤ (singularChainComplexB ℤ X) 1
        ((singularChainLinearEquivFinsupp ℤ X 1).symm (capChain 1 1 2 α μ)) =
      cycleClass ℤ (singularChainComplexB ℤ X) 1
        ((singularChainLinearEquivFinsupp ℤ X 1).symm (capChain 1 1 2 α' μ')))
    (hba : cycleClass ℤ (singularChainComplexB ℤ X) 1
        ((singularChainLinearEquivFinsupp ℤ X 1).symm (capChain 1 1 2 β μ)) =
      cycleClass ℤ (singularChainComplexB ℤ X) 1
        ((singularChainLinearEquivFinsupp ℤ X 1).symm (capChain 1 1 2 β' μ'))) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 α β) μ =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 α' β') μ' := by
  have step : ∀ (φ : singularCochain X ℤ 1), φ ∈ relativeCocycles ℤ X ℤ S 1 →
      ∀ {ψ ψ' : singularCochain X ℤ 1}, ψ ∈ relativeCocycles ℤ X ℤ S 1 →
      ψ' ∈ relativeCocycles ℤ X ℤ S 1 →
      cycleClass ℤ (singularChainComplexB ℤ X) 1
          ((singularChainLinearEquivFinsupp ℤ X 1).symm (capChain 1 1 2 ψ μ)) =
        cycleClass ℤ (singularChainComplexB ℤ X) 1
          ((singularChainLinearEquivFinsupp ℤ X 1).symm (capChain 1 1 2 ψ' μ')) →
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 φ ψ) μ =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 φ ψ') μ' :=
    fun φ hφ ψ ψ' hψ hψ' h => by
      rw [← linearCombination_capChain_one, ← linearCombination_capChain_one]
      exact linearCombination_eq_of_cycleClass_eq (LinearMap.mem_ker.1 hφ.2)
        (singularChainBoundary_capChain_relative hψ hμ)
        (singularChainBoundary_capChain_relative hψ' hμ') h
  rw [step α hα hβ hβ' hba, linearCombination_cochainCup_swap hβ' hα hμ',
    ← linearCombination_eq_of_relChainClass_eq (d := 1)
      (cochainCup_mem_relativeCocycles (LinearMap.mul ℤ ℤ) hβ' hα) hμ hμ' hμμ,
    step β' hβ' hα hα' hab, ← linearCombination_cochainCup_swap hβ' hα' hμ']

end AlgebraicTopology

end
