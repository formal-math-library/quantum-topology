/-
The cobordism that caps a pair of parallels off and bears it anew is a fold.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.FoldMotion

/-!
# Cup after cap as a fold

The cobordism `⌣ ∘ ⌢` of a cable has the points of the fold over the arc between the last pair, at
any time at which the parallels of a motion with a moving arc stand at the strands.

## Main results

* `Lasagna.Shape.mem_carrier_stillFold`: the points of a fold at one time.
* `StatementNotions.IsCapCup.carrier_eq_fold`: the cobordism is a fold.
-/

open scoped Manifold ContDiff
open Metric Set
open Lasagna Lasagna.Shape

noncomputable section

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {σ : Type}
  {cmp : σ → Fin m} {dir : σ → ℝ} {W : σ → ℝ → ℂ} {i : Fin m} {Γ : ℝ → ℝ → ℂ} {s : ℝ}

/-- **The points of a fold at one time**: the standing parallels and the two annuli. -/
theorem Lasagna.Shape.mem_carrier_stillFold (hd : ∀ a, dir a * dir a = 1) {z : E4} :
    z ∈ carrier T (ofCurves (pairComp cmp i) (foldCurve W dir Γ fun _ => s)) ↔
      (∃ a, ∃ t, ∃ ρ ∈ Icc (1 / 2 : ℝ) 1, z = ρ • (T (cmp a) (t, W a s) : E4)) ∨
        ∃ b t, ∃ u ∈ Icc (0 : ℝ) 1, z = foldRadius b u • (T i (t, Γ s (foldTime b u)) : E4) := by
  rw [mem_carrier_ofCurves]
  constructor
  · rintro ⟨a | b, u, hu, t, rfl⟩
    · exact .inl ⟨a, t, _, foldLevel_mem_Icc hd (.inl a) hu, rfl⟩
    · exact .inr ⟨b, t, u, hu, rfl⟩
  · rintro (⟨a, t, ρ, hρ, rfl⟩ | ⟨b, t, u, hu, rfl⟩)
    · have e : motionRadius (1 / 2) (dir a) (1 / 2 + dir a * (2 * ρ - 3 / 2)) = ρ := by
        simp only [motionRadius]
        linear_combination (ρ - 3 / 4) * hd a
      refine ⟨.inl a, 1 / 2 + dir a * (2 * ρ - 3 / 2), ?_, t, ?_⟩
      · rcases mul_self_eq_one_iff.1 (hd a) with e | e <;> rw [e] <;> constructor <;>
          linarith [hρ.1, hρ.2]
      · simp only [foldCurve, foldLevel, foldPlace, Sum.elim_inl, e]
        rfl
    · exact ⟨.inr b, u, hu, t, rfl⟩

/-- **The cobordism `⌣ ∘ ⌢` has the points of a fold**, at a time at which the parallels stand at
the strands. -/
theorem StatementNotions.IsCapCup.carrier_eq_fold {k : (Fin m → ℕ) × (Fin m → ℕ)}
    {E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    (h : IsCapCup T i E) (hd : ∀ a, dir a * dir a = 1) (f : σ ≃ Strand k)
    (hf : ∀ a, (f a).1 = cmp a) (hW : ∀ a, W a s = (f a).point) (hΓ : Γ s = bornArc k i) :
    E.surface.carrier = carrier T (ofCurves (pairComp cmp i) (foldCurve W dir Γ fun _ => s)) := by
  rw [h.2.1]
  ext z
  rw [mem_carrier_stillFold hd]
  refine or_congr ⟨?_, ?_⟩ ?_
  · rintro ⟨a, t, ρ, hρ, rfl⟩
    obtain ⟨a, rfl⟩ := f.surjective a
    exact ⟨a, t, ρ, hρ, by rw [hf, hW]⟩
  · rintro ⟨a, t, ρ, hρ, rfl⟩
    exact ⟨f a, t, ρ, hρ, by rw [hf, hW]⟩
  · rw [hΓ]
    constructor
    · rintro (⟨t, u, hu, rfl⟩ | ⟨t, u, hu, rfl⟩)
      · exact ⟨false, t, u, hu, rfl⟩
      · refine ⟨true, t, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
        simp only [foldRadius, foldTime, pairArc, if_true, bornRadius, mul_sub, mul_one,
          Real.sin_pi_sub]
        ring_nf
    · rintro ⟨b, t, u, hu, rfl⟩
      cases b
      · exact .inl ⟨t, u, hu, rfl⟩
      · refine .inr ⟨t, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
        simp only [foldRadius, foldTime, pairArc, if_true, bornRadius, mul_sub, mul_one,
          Real.sin_pi_sub]
        ring_nf

end
