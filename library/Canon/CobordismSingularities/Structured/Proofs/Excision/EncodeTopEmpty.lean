import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeStrata

/-!
# Encoded bordisms with empty deepest stratum

The deepest stratum of a tuple of bordisms with structured singularities is empty exactly when
no value of its encoded members has the greatest codimension.

## Main results

* `CobordismSingularities.Structured.Excision.topEmpty_iff_codim_le`.
-/

open Set HigherBord Canon Canon.Bordism CobordismLow
open CobordismSingularities.Excision (fold fold_eq_self placeCoord coordPart_placeCoord
  isStandIn_placeCoord IsStandIn mem_encSet)

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ} {X : StructuredShape n (k + 1)}

/-- The deepest stratum of a tuple is empty exactly when no encoded value has its codimension. -/
theorem topEmpty_iff_codim_le (hk : k + 1 ≤ n) (p : X.Tuple m K l) :
    (∀ β, p.strata (Fin.last (k + 1)) β = ∅) ↔
      ∀ s e v, (encMembers hk p s).value e = some v → codim v ≤ k := by
  constructor
  · intro h s e v hv
    have he : e ∈ (encMembers hk p s).base.union := by
      by_contra he
      rw [(isFieldMemberFamily_encMembers hk p).value_eq_none s e he] at hv
      exact absurd hv (by simp)
    obtain ⟨β, hβ⟩ := mem_iUnion.1 he
    obtain ⟨j, r, rfl, -, hr⟩ := exists_isRepAt_of_mem_part hk hβ hv
    obtain ⟨z, hz, -⟩ := hr.exists_mem
    induction j using Fin.lastCases with
    | last =>
      rw [h β] at hz
      exact hz.elim
    | cast j => exact Nat.lt_succ_iff.1 j.isLt
  · intro h β
    refine eq_empty_of_forall_notMem fun z hz ↦ ?_
    have hfold : fold (k + 1 - (Fin.last (k + 1) : ℕ)) z.1.1.1 = z.1.1.1 :=
      fold_eq_self fun x hx ↦ absurd hx (by simp)
    let e : Canon.Bordism.Ambient n := (placeCoord n (Fin.last (k + 1)) z.1.1.1, z.1.1.2.1)
    have hy : IsStandIn n (Fin.last (k + 1)) e.1 := isStandIn_placeCoord (by simp [hk]) _
    have hmem : (e, z.1.1.2.2) ∈ (encodeTuple hk p).toFamily.part β :=
      (mem_encSet.2 ⟨Fin.last (k + 1), hy, z, hz, by
        rw [coordPart_placeCoord, hfold]⟩ : (e.1, e.2, z.1.1.2.2) ∈
          CobordismSingularities.Excision.encSet fun j ↦ p.strata j β)
    have hv := encMembers_value hk p (mem_iUnion.2 ⟨β, hmem⟩)
    obtain ⟨j, r, hr, hst, -⟩ := exists_isRepAt_of_mem_part hk hmem hv
    obtain rfl := hst.fin_eq hy
    have := h _ _ _ hv
    rw [hr] at this
    simp [codim, mkValue] at this

end CobordismSingularities.Structured.Excision
