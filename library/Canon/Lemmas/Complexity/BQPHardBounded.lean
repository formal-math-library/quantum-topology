import Canon.Complexity.BQP

/-!
# BQP-hard search problems with short answers

`Complexity.IsBQPHard` restricts a search problem to answers of polynomially bounded length.  For a
problem all of whose answers are that short the restriction is no condition, and BQP-hard has its
plain meaning: every promise problem in BQP is polynomial-time Turing reducible to the problem.
Decision problems and function problems with polynomially bounded values are of this kind.
-/

namespace Complexity

/-- A search problem `R` all of whose answers have polynomially bounded length is BQP-hard if and
only if every promise problem in BQP is polynomial-time Turing reducible to `R`. -/
theorem isBQPHard_iff_of_length_le {N : ℕ} {G : Fin N → Quantum.Gate} {Γ Γ' : Type}
    {R : List Γ → List Γ' → Prop} (p : Polynomial ℕ)
    (hR : ∀ x y, R x y → y.length ≤ p.eval x.length) :
    IsBQPHard G R ↔ ∀ Y No : Set (List Bool), InPromiseBQP G Y No →
      PolyTimeTuringReducibleRel
        (fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false])) R := by
  have h (B : Polynomial ℕ) : IsBQPHard.shortAnswers (B + p) R = R := by
    ext x y
    refine ⟨And.left, fun hy => ⟨hy, (hR x y hy).trans ?_⟩⟩
    simp
  refine ⟨fun ⟨B₀, hB₀⟩ Y No hY => ?_, fun H => ⟨p, fun C Y No hY => ?_⟩⟩
  · have := hB₀ p Y No hY
    rwa [h] at this
  · rw [add_comm, h]
    exact H Y No hY

end Complexity
