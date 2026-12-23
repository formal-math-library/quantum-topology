import Canon.CobordismSingularities.Proofs.Excision.Comparison.Intervals
import Canon.CobordismSingularities.Proofs.Excision.EncodeConfig

/-!
# The labels of encoded bordisms

The labels of the members of an encoded bordism are exactly the labels of its strata, each with
its codimension.

## Main results

* `CobordismSingularities.Excision.hasLabelsIn_encMembers_iff`: the labels are those of the strata.
-/

open CategoryTheory Set Canon.Bordism HigherBord CobordismLow

noncomputable section

namespace CobordismSingularities.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k}

/-- The members of an encoded bordism have labels in `S` exactly when its strata have. -/
theorem hasLabelsIn_encMembers_iff (hk : k ≤ n) (p : X.Tuple m K l) (S : Set (Σ j, X.Label j)) :
    (∀ s, HasLabelsIn S (encMembers hk p s)) ↔
      ∀ j β, ∀ w ∈ p.1.2 j β, (⟨j, w.2.proj.ofTopology⟩ : Σ j, X.Label j) ∈ S := by
  constructor
  · intro h j β w hw
    obtain ⟨r, σ, -, hσ⟩ := p.2.1 j
    have hfold : fold (k - j) w.1.1.1 = w.1.1.1 :=
      fold_eq_self (nonneg_of_mem_graphPoints (hσ β).2.2 ⟨w, hw, rfl⟩)
    let y : ℕ → ℝ := fun i ↦ if i = 0 then ((j : ℕ) : ℝ) else
      if i = 1 then 1 else if i < n + 2 then 0 else w.1.1.1 (i - (n + 2))
    have hst : IsStandIn n j y := ⟨rfl, by
      rw [Finset.sum_eq_single 0 (fun i hir hi ↦ ?_) (by simp)]
      · simp [y]
      · have := Finset.mem_range.1 hir
        simp [y, show i ≠ 0 from hi, show i < n + 1 by omega],
      fun i hi hi' ↦ by simp [y, show i ≠ 0 by omega, show i ≠ 1 by omega, hi']⟩
    have hy : coordPart n y = w.1.1.1 := funext fun i ↦ by
      simp [coordPart, y, show n + 2 + i ≠ 1 by omega]
    have hmem : ((y, w.1.1.2.1), w.1.1.2.2) ∈ (encodeTuple hk p).toFamily.total :=
      mem_iUnion.2 ⟨β, (mem_encSet.2 ⟨j, hst, w, hw, by
        show w.1.1 = (fold (k - j) (coordPart n y), w.1.1.2)
        rw [hy, hfold]⟩ : ((y, w.1.1.2) : TotalInf n l) ∈ encSet fun j ↦ p.1.2 j β)⟩
    obtain ⟨j', x, hv, hst', hfr⟩ := isEncodedValue_encodeValue hk p ⟨_, hmem⟩
    obtain rfl := hst.fin_eq hst'
    obtain ⟨rτ, τ, -, -, hG⟩ := exists_double (p.2.1 j)
    have hproj : w.2.proj = WithTopology.toTopology ⊥ x :=
      hfr.proj_eq hG (mem_iUnion.2 ⟨β, hw⟩) (by
        show w.1.1 = (fold (k - j) (coordPart n y), w.1.1.2)
        rw [hy, hfold])
    have := h _ _ _ (encMembers_value hk p hmem)
    rw [hv] at this
    exact hproj ▸ this
  · intro h s e v he
    have hmem : (e, s) ∈ (encodeTuple hk p).toFamily.total := by
      by_contra hn
      rw [(isFieldMemberFamily_encMembers hk p).value_eq_none s e
        fun h' ↦ hn (ParamFamily.mem_union_member.1 h')] at he
      exact (Option.some_ne_none v he.symm).elim
    rw [encMembers_value hk p hmem] at he
    obtain ⟨j, x, hv, -, ⟨z, hz, -, hzl⟩, -⟩ := isEncodedValue_encodeValue hk p ⟨_, hmem⟩
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hz
    rw [← Option.some_injective _ he, hv]
    have := h j β z hβ
    rwa [hzl] at this

end CobordismSingularities.Excision
