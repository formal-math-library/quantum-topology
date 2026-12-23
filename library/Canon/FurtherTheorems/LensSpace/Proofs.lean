import Canon.Lemmas.FurtherTheorems.LensSpace.Order
import Canon.Manifold3.LensSpace.Proofs.Homeomorph
import Canon.Manifold3.LensSpace.Proofs.HomotopyEquiv
import Canon.FurtherTheorems.LensSpace.Statements

/-!
# The classification of lens spaces, with different orders allowed: proof

Equality of the orders comes from the fundamental group; for equal orders the two classifications
are those of `Canon.Manifold3.LensSpace.Statements`.
-/

open Manifold3

namespace FurtherTheorems.LensSpace

/-- For coprime parameters, `L(p, q)` and `L(p, q')` are homotopy equivalent exactly when `q` is
plus or minus a square times `q'` modulo `p`. The order `p` is positive; for `p = 1` both spaces are
the sphere. -/
theorem nonempty_homotopyEquiv_iff_sq_mul {p : ℕ} (hp : 0 < p) {q q' : ℤ}
    (hq : IsCoprime (p : ℤ) q) (hq' : IsCoprime (p : ℤ) q') :
    Nonempty (ContinuousMap.HomotopyEquiv (LensSpace p q) (LensSpace p q')) ↔
      ∃ b : ℤ, q ≡ b ^ 2 * q' [ZMOD p] ∨ q ≡ -(b ^ 2 * q') [ZMOD p] := by
  rcases Nat.lt_or_ge p 2 with h | h
  · obtain rfl : p = 1 := by omega
    obtain ⟨e⟩ := (LensSpace.nonempty_homeomorph_iff_proved 1 hp q q' hq hq').2
      (.inl (.inl (by simpa using Int.modEq_one)))
    exact ⟨fun _ => ⟨0, .inl (by simpa using Int.modEq_one)⟩, fun _ => ⟨e.toHomotopyEquiv⟩⟩
  · exact (LensSpace.nonempty_homotopyEquiv_iff_proved p h q q' hq hq').trans
      (exists_modEq_sq_mul_iff hq')

/-- Classification of the three-dimensional lens spaces.

Route: the page states the theorem and proves it in later chapters. Homotopy equivalent lens
spaces have isomorphic fundamental groups, cyclic of orders `p` and `p'`
(`FurtherTheorems.LensSpace.eq_of_homotopyEquiv`). For equal orders the homotopy classification is
`Manifold3.LensSpace.nonempty_homotopyEquiv_iff_proved`, by degrees of lifts to the sphere in place
of obstruction theory, and the homeomorphism classification is
`Manifold3.LensSpace.nonempty_homeomorph_iff_proved`, which replaces the torsion by the Alexander
polynomial of a link with two components. -/
theorem nonempty_homotopyEquiv_iff_and_nonempty_homeomorph_iff_proved (p p' : ℕ) (hp : 0 < p)
    (hp' : 0 < p') (q q' : ℤ) (hq : IsCoprime (p : ℤ) q) (hq' : IsCoprime (p' : ℤ) q') :
    (Nonempty (ContinuousMap.HomotopyEquiv (LensSpace p q) (LensSpace p' q')) → p = p') ∧
    (Nonempty (LensSpace p q ≃ₜ LensSpace p' q') → p = p') ∧
    (Nonempty (ContinuousMap.HomotopyEquiv (LensSpace p q) (LensSpace p' q')) ↔
      p = p' ∧ ∃ b : ℤ, q ≡ b ^ 2 * q' [ZMOD p] ∨ q ≡ -(b ^ 2 * q') [ZMOD p]) ∧
    (Nonempty (LensSpace p q ≃ₜ LensSpace p' q') ↔
      p = p' ∧ ((q ≡ q' [ZMOD p] ∨ q ≡ -q' [ZMOD p]) ∨
        (q * q' ≡ 1 [ZMOD p] ∨ q * q' ≡ -1 [ZMOD p]))) := by
  have hE : Nonempty (ContinuousMap.HomotopyEquiv (LensSpace p q) (LensSpace p' q')) → p = p' :=
    fun ⟨e⟩ => eq_of_homotopyEquiv hp hp' hq hq' e
  have hH : Nonempty (LensSpace p q ≃ₜ LensSpace p' q') → p = p' :=
    fun ⟨e⟩ => hE ⟨e.toHomotopyEquiv⟩
  refine ⟨hE, hH, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · obtain rfl := hE h
    exact ⟨rfl, (nonempty_homotopyEquiv_iff_sq_mul hp hq hq').1 h⟩
  · rintro ⟨rfl, h⟩
    exact (nonempty_homotopyEquiv_iff_sq_mul hp hq hq').2 h
  · obtain rfl := hH h
    refine ⟨rfl, ?_⟩
    rcases (LensSpace.nonempty_homeomorph_iff_proved p hp q q' hq hq').1 h with h | h | h
    · exact .inr h
    · exact .inl (.inl h.symm)
    · exact .inl (.inr (by simpa using h.symm.neg))
  · rintro ⟨rfl, h⟩
    refine (LensSpace.nonempty_homeomorph_iff_proved p hp q q' hq hq').2 ?_
    rcases h with (h | h) | h
    · exact .inr (.inl h.symm)
    · exact .inr (.inr (by simpa using h.symm.neg))
    · exact .inl h

end FurtherTheorems.LensSpace
