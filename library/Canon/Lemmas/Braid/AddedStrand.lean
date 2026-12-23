/-
The straight strand that is added to a braid, after Chmutov, Duzhin and Mostovoy, Introduction to
Vassiliev knot invariants, §12.3.
-/
import Canon.Braid.PureForget
import Canon.Braid.Representative
import Canon.Lemmas.Braid.ClosedBraid.LiftedStrand
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation

/-!
# A vertical strand beside a braid

The homomorphism from the braid group on `n` strands to the braid group on `n + 1` strands that
keeps the index of every generator puts a vertical strand to the right of a braid: if a geometric
braid represents `b`, then this braid together with the vertical segment over the point `n`
represents the image of `b`.

## Main results

* `Braid.IsGeometricBraidOf.union_segment`: the vertical strand beside a braid.
* `Braid.PureBraidGroup.isGeometricBraidOf_inclSucc`: the same for pure braids.
-/

open scoped ContDiff

namespace Braid

variable {n : ℕ}

/-- A family of `n + 1` strands consists of the first `n` strands and the last one. -/
private theorem setOf_strands_succ (f : Fin (n + 1) → ℝ → ℂ) (hf : ∀ s, f (Fin.last n) s = n) :
    {p : EuclideanSpace ℝ (Fin 3) | ∃ (k : Fin (n + 1)) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(f k s).re, (f k s).im, 1 - s]} =
      {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(f k.castSucc s).re, (f k.castSucc s).im, 1 - s]} ∪
        {p | p 0 = n ∧ p 1 = 0 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} := by
  ext p
  constructor
  · rintro ⟨k, s, h0, h1, rfl⟩
    induction k using Fin.lastCases with
    | last => exact .inr (by simp [hf, h0, h1])
    | cast k => exact .inl ⟨k, s, h0, h1, rfl⟩
  · rintro (⟨k, s, h0, h1, rfl⟩ | ⟨hx, hy, h0, h1⟩)
    · exact ⟨k.castSucc, s, h0, h1, rfl⟩
    · refine ⟨Fin.last n, 1 - p 2, by linarith, by linarith, ?_⟩
      ext i
      fin_cases i <;> simp [hf, hx, hy]

/-- **A vertical strand beside a braid.** If the geometric braid `β` on `n` strands represents `b`,
then `β` together with the vertical segment over the point `n`, to the right of its strands,
represents the braid `BraidGroup.inclSucc n b` on `n + 1` strands. -/
theorem IsGeometricBraidOf.union_segment {b : BraidGroup n} {β : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsGeometricBraidOf b β) :
    IsGeometricBraidOf (BraidGroup.inclSucc n b)
      (β ∪ {p | p 0 = n ∧ p 1 = 0 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}) := by
  obtain ⟨w, Γ, rfl, hs, he, hi, hb, h0, rfl⟩ := h
  refine ⟨w.map liftLetter, fun v => Fin.lastCases (fun _ => n) (Γ v), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact BraidGroup.mk_map_liftLetter w
  · intro k
    induction k using Fin.lastCases with
    | last => simpa using contDiff_const
    | cast k => simpa using hs k
  · intro v hv k
    induction k using Fin.lastCases with
    | last => simp
    | cast k => simpa using he v hv k
  · intro v hv s hs k l hkl
    induction k using Fin.lastCases with
    | last =>
      induction l using Fin.lastCases with
      | last => rfl
      | cast l =>
        have := (hb v hv s hs l).2.1
        have h := congrArg Complex.re hkl
        simp at h
        linarith
    | cast k =>
      induction l using Fin.lastCases with
      | last =>
        have := (hb v hv s hs k).2.1
        have h := congrArg Complex.re hkl
        simp at h
        linarith
      | cast l => exact congrArg _ (hi v hv s hs (by simpa using hkl))
  · intro v hv s hs k
    induction k using Fin.lastCases with
    | last =>
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      simp only [Fin.lastCases_last, Complex.natCast_re, Complex.natCast_im, abs_zero, zero_lt_one,
        Nat.cast_add, Nat.cast_one, and_true]
      constructor <;> linarith
    | cast k =>
      obtain ⟨h1, h2, h3⟩ := hb v hv s hs k
      simp only [Fin.lastCases_castSucc, Nat.cast_add, Nat.cast_one]
      exact ⟨h1, by linarith, h3⟩
  · have h1 := setOf_strands_succ
      (fun k s => strand (w.map liftLetter) k ((w.map liftLetter).length * s))
      fun s => strand_map_liftLetter_last w _
    have h2 := setOf_strands_succ (Fin.lastCases (fun _ => n) (Γ 0)) (by simp)
    simp only [strand_map_liftLetter_castSucc, List.length_map] at h1
    simp only [Fin.lastCases_castSucc] at h2
    rw [geometricBraid, List.length_map, h1, h2, ← h0]
    rfl
  · have h2 := setOf_strands_succ (Fin.lastCases (fun _ => n) (Γ 1)) (by simp)
    simp only [Fin.lastCases_castSucc] at h2
    exact h2.symm

/-- `Braid.PureBraidGroup.inclSucc` **adds a vertical strand on the right.** If the geometric braid
`β` on `n` strands represents the pure braid `b`, then `β` together with the vertical segment over
the point `n`, to the right of its strands, represents the pure braid `inclSucc n b`. -/
theorem PureBraidGroup.isGeometricBraidOf_inclSucc {b : PureBraidGroup n}
    {β : Set (EuclideanSpace ℝ (Fin 3))} (h : IsGeometricBraidOf (b : BraidGroup n) β) :
    IsGeometricBraidOf (inclSucc n b : BraidGroup (n + 1))
      (β ∪ {p | p 0 = n ∧ p 1 = 0 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}) :=
  h.union_segment

end Braid
