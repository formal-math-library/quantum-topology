/-
The swapped point in the closure of an orbit of twist flows.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.SwapWord
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.TwistFamilies

/-!
# The swap of two handles in the closure of an orbit

Products of Dehn twists keep the closure of an orbit of the twist flows that meets logarithms of
the values of all five curves.  So the swap word puts into the closure a point with the two pairs
exchanged up to the rotation
`(a, b) ↦ (a b a⁻¹, a⁻¹)` and a conjugation: one is good when the other was.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_mem_closure_orbit_swap`: the swapped point in the
  closure of the orbit.
-/

open Set NormedSpace

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {M : Type*} [NormedRing M] [StarRing M] [ContinuousStar M] [NormedAlgebra ℝ M]
  [StarModule ℝ M] [CompleteSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : Type*} {L : E →L[ℝ] M} {F : κ → M → E}

/-- **The swapped point is in the closure of the orbit.**  If the fields give commuting logarithms
where `c` does not vanish and each of the five curves has such a value somewhere on the orbit of
`p`, the closure of the orbit contains the point whose second pair is `(a b a⁻¹, a⁻¹)` for the first
pair `(a, b)` of `p` and whose first pair is the same formed from the second, conjugated by
`[a, b]`. -/
theorem exists_mem_closure_orbit_swap (hF : ∀ w, AnalyticOnNhd ℝ (F w) univ)
    (hskew : ∀ X, star (L X) = -L X) {S : Submonoid M} (hSu : S ≤ unitary M)
    (hS : ∀ u ∈ S, star u ∈ S) (hexp : ∀ X, ∀ t : ℝ, exp (t • L X) ∈ S)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : M → W} (hc : AnalyticOnNhd ℝ c univ)
    (hlog : ∀ k ∈ S, c k ≠ 0 → ∃ l : List (κ × ℝ),
      (∀ a ∈ l, ∀ b ∈ l, Commute (L (F a.1 k)) (L (F b.1 k))) ∧
        exp (l.map fun a => a.2 • L (F a.1 k)).sum = k)
    {p : Fin 4 → M} (hp : ∀ k, p k ∈ S)
    (hreg : ∀ i, ∃ u : List ((Fin 5 × κ) × ℝ),
      c (curve i (u.foldr (fun q y => twistFlow L F q.1 q.2 y) p)) ≠ 0) :
    ![p 0 * p 1 * star (p 0) * star (p 1) * (p 2 * p 3 * star (p 2)) *
        star (p 0 * p 1 * star (p 0) * star (p 1)),
      p 0 * p 1 * star (p 0) * star (p 1) * star (p 2) *
        star (p 0 * p 1 * star (p 0) * star (p 1)),
      p 0 * p 1 * star (p 0), star (p 0)] ∈
      closure (range fun w : List ((Fin 5 × κ) × ℝ) =>
        w.foldr (fun q y => twistFlow L F q.1 q.2 y) p) := by
  let p' : Fin 4 → unitary M := fun k => ⟨p k, hSu (hp k)⟩
  let P : unitary M → unitary M → unitary M → unitary M → Prop := fun a b c d =>
    ∃ T : List (Fin 5 × Bool), T.foldr (fun a y => twistBy a.1 (frame a.1 y *
      (if a.2 then curve a.1 y else star (curve a.1 y)) * star (frame a.1 y)) y) p =
        ![(a : M), b, c, d]
  have h : P (p' 0) (p' 1) (p' 2) (p' 3) := ⟨[], by ext k; fin_cases k <;> rfl⟩
  obtain ⟨T, hT⟩ := exists_swap_of_twist_closed (P := P)
    (fun a b c d ⟨T, hT⟩ => ⟨(0, false) :: T, by
      rw [List.foldr_cons, hT]
      ext k; fin_cases k <;> simp [twistBy, frame, curve, ← Unitary.star_eq_inv]⟩)
    (fun a b c d ⟨T, hT⟩ => ⟨(1, true) :: T, by
      rw [List.foldr_cons, hT]
      ext k; fin_cases k <;> simp [twistBy, frame, curve]⟩)
    (fun a b c d ⟨T, hT⟩ => ⟨(2, false) :: T, by
      rw [List.foldr_cons, hT]
      ext k; fin_cases k <;> simp [twistBy, frame, curve, ← Unitary.star_eq_inv]⟩)
    (fun a b c d ⟨T, hT⟩ => ⟨(3, true) :: T, by
      rw [List.foldr_cons, hT]
      ext k; fin_cases k <;> simp [twistBy, frame, curve]⟩)
    (fun a b c d ⟨T, hT⟩ => ⟨(4, false) :: T, by
      rw [List.foldr_cons, hT]
      ext k; fin_cases k <;>
        simp [twistBy, frame, curve, ← Unitary.star_eq_inv, star_mul, mul_assoc]⟩) h
  have hmem := foldr_dehnTwist_mem_closure hF hskew hSu hS hexp hc hlog hp hreg T
  rw [hT] at hmem
  simpa [p', ← Unitary.star_eq_inv, star_mul, mul_assoc] using hmem

end Goldman.CompactErgodicity.Orbit
