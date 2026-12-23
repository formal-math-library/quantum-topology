/-
The degree of surfaces with dots.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.SeveralDots
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeDegree

/-!
# The degree of surfaces with dots

The degree of a surface with dots is its Euler characteristic, less two for each dot.  A tube and a
handle lower the Euler characteristic by two.  So, if the dots are replaced along lines, the surface
becomes a combination of surfaces without dots of the same degree.

## Main results

* `RefinedNotions.EmbeddedLocal.dotCls_mem_closure`: surfaces with dots are combinations of surfaces
  without dots of the same degree.
-/

open Set Function FurtherNotions.AnnularCobordism AlgebraicTopology

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U P : Set (ℂ × ℝ)} {V : Type*} [AddCommGroup V] {L : TubeTheory Ω V} {b : ℂ × ℝ} {n : ℕ}

/-- A sum that replaces a dot lies in a subgroup if its terms do. -/
theorem expand_mem {f : ℂ × ℝ → ℂ × ℝ} {m : ℕ} {c : Set (ℂ × ℝ) → V} {A : AddSubgroup V}
    (h : ∀ M, IsLineModel m M → c (implant f U M) ∈ A) : expand f U m c ∈ A := by
  rw [expand_apply]
  refine A.add_mem (h _ (Or.inr ⟨0, Nat.zero_le m, rfl⟩)) (A.sum_mem fun i hi => ?_)
  have hi := Finset.mem_range.1 hi
  exact A.sub_mem (h _ (Or.inl ⟨i, hi, rfl⟩)) (h _ (Or.inr ⟨i, hi.le, rfl⟩))

/-- **Surfaces with dots are combinations of surfaces without dots** of the same degree. -/
theorem dotCls_mem_closure (hL : HasLines L b) (hD : HasDot L b) (hb : b ∉ Ω)
    (hfin : ∀ ⦃U⦄, L.IsSurface U → ∃ N, IsHomologyFinite U N) (h : IsDotted L U P n) :
    dotCls L b n U P ∈ AddSubgroup.closure {v | ∃ U', L.IsSurface U' ∧
      eulerCharacteristic U' = eulerCharacteristic U - 2 * n ∧ L.cls U' = v} := by
  induction n generalizing U P with
  | zero => exact AddSubgroup.subset_closure ⟨U, h.isSurface, by simp, rfl⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ : P.Nonempty := nonempty_of_ncard_ne_zero (by rw [h.ncard_eq]; omega)
    obtain ⟨m, f, hf, -⟩ := hL.exists_isDotLine h hp isClosed_empty (isThin_of_finite finite_empty)
      (notMem_empty p)
    rw [(isInvariant_and_isExpanded hL hD hb n).2 h hf]
    refine expand_mem fun M hM => ?_
    have h1 := ih (h.implant hf hM)
    obtain ⟨N, hN⟩ := hfin (h.implant hf hM).isSurface
    have h2 : eulerCharacteristic U = eulerCharacteristic ↥(implant f U M) + 2 := by
      rcases hM with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact eulerCharacteristic_implant_tubedPlanes hf.isWindow hf.preimage_eq hi hN
      · exact eulerCharacteristic_implant_handledPlanes hf.isWindow hf.preimage_eq (by omega) hN
    have h3 : eulerCharacteristic U - 2 * (n + 1 : ℕ) =
        eulerCharacteristic ↥(implant f U M) - 2 * n := by
      rw [h2]
      push_cast
      ring
    rwa [h3]

end RefinedNotions.EmbeddedLocal
