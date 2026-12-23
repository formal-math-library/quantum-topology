/-
The grid invariant τ, the genus and the four-ball genus of closures of positive braids.
-/
import Canon.KnotFloer.Tau.Proofs.PositiveBraid
import Canon.KnotFloer.Tau.Proofs.TorusClosure
import Canon.Lemmas.GridConcordance.Braid.Genus

/-!
# Positive braid closures: `τ = g₄ = g`

The value of `τ` of the closure of a positive word is joined with the values of the two genera, and
both are read on the torus knots `T(p, q)` for all coprime positive `p` and `q`.

## Main results

* `GridConcordance.isGridTau_unique`: the relation `IsGridTau` has at most one value.
* `GridConcordance.isGridTau_genus_of_isClosure_positive`: `τ = g₄ = g = (c - n + 1) / 2`.
* `GridConcordance.exists_isGridTau_torusKnot`: `2 τ (T(p, q)) = (p - 1) (q - 1)`.
-/

open scoped Manifold

namespace GridConcordance

variable {n : ℕ}

/-- The grid invariant `τ` of a knot has at most one value. -/
theorem isGridTau_unique {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {a b : ℤ} (ha : KnotFloer.IsGridTau K a) (hb : KnotFloer.IsGridTau K b) : a = b := by
  obtain ⟨⟨m, G, hG⟩, ha⟩ := ha
  obtain ⟨_, h₁⟩ := ha m G hG
  obtain ⟨_, h₂⟩ := hb.2 m G hG
  exact h₁.unique h₂

/-- **`τ = g₄ = g = (c - n + 1) / 2`** for a knot that is a closure of a braid which a word of `c`
generators on `n` strands, none inverted, represents. -/
theorem isGridTau_genus_of_isClosure_positive {w : List (Fin (n - 1) × Bool)}
    (hw : ∀ a ∈ w, a.2 = true) {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : L.toSphere.IsotopicB K) :
    KnotFloer.IsGridTau K (Knot.genus K) ∧ Knot.fourBallGenus K = Knot.genus K ∧
      2 * (Knot.genus K : ℤ) = (w.length : ℤ) - n + 1 := by
  obtain ⟨C, hC, hCL⟩ := exists_isClosedBraid_of_isClosure h
  have hCK := hCL.toSphere.trans hK
  refine ⟨?_, fourBallGenus_eq_genus_of_isClosedBraid_positive hw hC hCK,
    two_mul_genus_of_isClosedBraid_positive hw hC hCK⟩
  obtain ⟨v, rfl⟩ : ∃ v : List (Fin (n - 1)), w = v.map fun i => (i, true) :=
    ⟨w.map Prod.fst, by
      rw [List.map_map]
      refine (List.map_id' w).symm.trans (List.map_congr_left fun a ha => ?_)
      simp [← hw a ha]⟩
  refine isGridTau_of_isClosedBraid_positive hC hCK ?_
  simpa using two_mul_genus_of_isClosedBraid_positive hw hC hCK

/-- **`τ` of positive torus knots**: `2 τ = (p - 1) (q - 1)`, for every coprime positive `p`, `q`,
one being allowed to be `1`. -/
theorem exists_isGridTau_torusKnot (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (h : Int.gcd (p : ℤ) q = 1) :
    ∃ g : ℕ, KnotFloer.IsGridTau (Knot.torusKnot p q h) g ∧
      2 * (g : ℤ) = ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
  obtain ⟨k, hk, hkT⟩ := exists_isClosure_torusBraid_torusKnot p q hp hq h
  rw [← mk_torusWord] at hk
  have hw : ∀ a ∈ (List.replicate q ((List.finRange (p - 1)).map fun i => (i, true))).flatten,
      a.2 = true := fun a ha => by
    obtain ⟨l, hl, ha⟩ := List.mem_flatten.1 ha
    rw [(List.mem_replicate.1 hl).2] at ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    rfl
  obtain ⟨hτ, -, hg⟩ := isGridTau_genus_of_isClosure_positive hw hk hkT
  refine ⟨_, hτ, hg.trans ?_⟩
  simp [Nat.cast_sub (show 1 ≤ p by omega)]
  ring

end GridConcordance
