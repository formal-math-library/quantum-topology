import Canon.CobordismSingularities.Structured.Proofs.Extend.Transport.Nested

/-!
# Bordisms with moved strata

Maps that may move the strata in the band of a wall carry a flat bordism with straight walls
below that codimension to one with straight walls below it.

## Main results

* `CobordismSingularities.Extend.exists_transport`: the moved bordism.
-/

open HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} (X : SingularityShape n k) {K : Fin n → ℕ} (i : Fin k)

/-- **The moved strata and identifications form a bordism**, straight below the codimension
`i + 1`. -/
theorem exists_transport (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) {w w₀ : ℝ}
    {p : X.toStructured.Tuple m K l} (hflat : IsFlat w p) (hs : IsStraightBelow X i p)
    {f : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → FamilyVector n l}
    (h : IsTransport X i w w₀ p f) :
    ∃ q : X.toStructured.Tuple m K l,
      q.1 = (p.intervals, transportStrata X i p f, transportWalls X i p f) ∧
        IsStraightBelow X i q := by
  refine ⟨⟨(p.intervals, transportStrata X i p f, transportWalls X i p f),
    h.isBundleStratum_transportStrata,
    fun j β z hz c hc => h.eq_zero_of_mem_transportStrata hz hc, fun i' j β => ?_,
    fun i' j β => h.exists_isCollared hk hX hflat hs i' j β,
    fun c d j β => h.exists_isNested hk hX hflat hs c d j β, p.2.isDatumShape⟩, rfl,
    fun i' j β hi => transportWalls_of_lt hi j β⟩
  rcases lt_or_ge i' i with hi | hi
  · show IsWallMap k i' _ (transportWalls X i p f i' j β)
    rw [transportWalls_of_lt hi]
    exact SingularityShape.isWallMap_productWalls hX j β
      (isBundleStratum_iff.1 (h.isBundleStratum_transportStrata i'.succ))
      fun z hz c hc => h.eq_zero_of_mem_transportStrata hz hc
  · show IsWallMap k i' (X.toStructured.wallDomain i' j (transportStrata X i p f i'.succ β))
      (transportWalls X i p f i' j β)
    rw [transportStrata_of_lt (j := i'.succ) (Nat.lt_succ_of_le hi)]
    rcases le_or_gt (j : ℕ) i with hj | hj
    · exact h.isWallMap_transportWalls hk hX hi hj β
    · rw [transportWalls_of_gt hi hj]
      exact p.2.2.2.1 i' j β

end CobordismSingularities.Extend
