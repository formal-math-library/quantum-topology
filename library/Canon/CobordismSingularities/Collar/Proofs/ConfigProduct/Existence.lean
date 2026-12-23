import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Collar
import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Family

/-!
# Products of configurations of the point datum with a link exist

A configuration of the point datum of codimension `k + 1` and a label `x` of this codimension
have a product: a configuration whose parts have the strata of the product of the parts with the
link at `x`.

## Main results

* `CobordismSingularities.Collar.exists_isProductConfig`: the product exists.
-/

open Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- **Products of configurations with links exist.** When every link of `X` satisfies `IsLink`,
every configuration of the point datum has a product with the link at `x`, which is a
configuration. -/
theorem exists_isProductConfig (hn : k < n) (hlink : ∀ i (y : X.Label i.succ), X.IsLink i y)
    (x : X.Label (Fin.last k).succ)
    {σ : StructuredFamily (fieldStructure (configType (pointShape n k))) m K a}
    (hσ : IsConfig σ) :
    ∃ τ, IsConfig τ ∧ IsProductConfig x σ τ := by
  have hx := hlink (Fin.last k) x
  let τ := productFamily hn hx hσ
  have hv : ∀ {β : Fin m} (p : τ.family.total), p.1 ∈ τ.family.part β →
      IsProductValue x σ β p.1 (value τ p) :=
    fun p hp ↦ isProductValue_value_productFamily hn hx hσ p hp
  refine ⟨τ, fun β ↦ ⟨⟨fun p hp ↦ (hv p hp).1, fun p hp y hy hf ↦ ?_, fun p hp q hq ↦ ?_⟩,
    fun p hp hpos ↦ ?_, fun i q hq ↦ ?_⟩, rfl, strata_productFamily hn hx hσ⟩
  · have h' := (hv p hp).of_fold hy hf
    exact ⟨⟨_, h'⟩, (hv ⟨_, τ.family.mem_total_of_mem_part (β := β) ⟨_, h'⟩⟩ ⟨_, h'⟩).unique
      hn hx (hσ β) h'⟩
  · exact coordPart_eq_zero_of_isProductValue hn hx (hσ β) (hv p hp) hq
  · obtain ⟨hli, h0⟩ := (hv p hp).frame hn hx (hσ β) hpos
    refine ⟨hli, fun d ↦ ⟨?_, h0 d⟩⟩
    rw [← τ.family.verticalTangent_part hp]
    exact liftVector_mem_verticalTangent_productPart hn hx (hσ β) (hv p hp) hpos d
  · rw [strata_productFamily hn hx hσ]
    exact exists_collar_productStrata hn hlink (hσ β) i hq

end CobordismSingularities.Collar
