/-
The results of Kashiwara's grand loop on the integrable modules.
-/
import Canon.Lemmas.Crystal.Loop.Step
import Canon.Lemmas.Crystal.Loop.Existence
import Canon.Lemmas.Crystal.Loop.InfinityBasis

/-!
# The outputs of the grand loop

`loopOutput`: the induction hypothesis of the grand loop, now known at every height (`loopInv`),
gives what the passage to the negative part needs: every `(L(λ), B(λ))` is a crystal basis, and
the projections `p : V(λ + μ) → V(λ)` commute modulo `q L(λ)` with `f̃_i` on `L(λ + μ)` and with
`ẽ_i` on the monomials whose image is not in `q L(λ)`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise TensorProduct

variable {I : Type*} (C : CartanDatum I)

/-- `p f̃_i ≡ f̃_i p` modulo `q L(λ)` on `L(λ + μ)`. -/
theorem weightProj_kashiwaraF_sub_mem (n m : I → ℕ) (i : I) {x : IntegrableModule.RootForm C (n + m)}
    (hx : x ∈ crystalLattice C (n + m)) :
    weightProj C n m (kashiwaraF C (n + m) i x) - kashiwaraF C n i (weightProj C n m x) ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  have key := Crystal.map_mem_of_mem_span
    (weightProj C n m ∘ₗ kashiwaraF C (n + m) i - kashiwaraF C n i ∘ₗ weightProj C n m)
    (L' := (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ?_ hx
  · simpa using key
  rintro _ ⟨w, rfl⟩
  have h := loopInv C w.length
  have hξ : (LusztigFree.weight w).degree ≤ w.length := (degree_weight w).le
  have h1 := h.tensorProj_tensorKashiwaraF (n := n) (m := m) i hξ
    (h.tensorMap_mem (hξ.trans (Nat.le_succ _))
      (mono_mem_crystalLattice C (n + m) w) (mono_mem_weightSpace C (n + m) w))
  rw [← tensorMap_kashiwaraF, ← weightProj_apply, ← weightProj_apply] at h1
  exact h1

/-- `p ẽ_i ≡ ẽ_i p` modulo `q L(λ)` on the monomials that `p` does not send into `q L(λ)`. -/
theorem weightProj_kashiwaraE_mono_sub_mem (n m : I → ℕ) (i : I) (w : List I)
    (hw : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    weightProj C n m (kashiwaraE C (n + m) i (mono C (n + m) w)) -
        kashiwaraE C n i (mono C n w) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  have h := loopInv C w.length
  have hA : ∀ n : I → ℕ, RaiseStable C n (w.length + 1) := fun n => h.raiseStable_succ n
  have h1 := h.weightProj_mono (n := n) (m := m) (w := w) (Nat.le_succ _)
  have hp : weightProj C n m (mono C (n + m) w) ∉
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n := fun hcon =>
    hw (by simpa using sub_mem hcon h1)
  have h2 := h.weightProj_kashiwaraE_mono (n := n) (m := m) hA i (Nat.le_succ _) hp
  have h3 := (hA n).kashiwaraE_mem_X_smul i
    (ξ := LusztigFree.weight w) ((degree_weight w).le.trans (Nat.le_succ _)) h1
    (sub_mem (weightProj_mem_weightSpace C n m (mono_mem_weightSpace C (n + m) w))
      (mono_mem_weightSpace C n w))
  rw [map_sub] at h3
  have h4 := add_mem h2 h3
  rwa [sub_add_sub_cancel] at h4

/-- **The outputs of the grand loop.** -/
theorem loopOutput : LoopOutput C where
  basis := isCrystalBasis_of_loopInv (loopInv C)
  proj_lower := fun n m i _ hx => weightProj_kashiwaraF_sub_mem C n m i hx
  proj_raise := weightProj_kashiwaraE_mono_sub_mem C

end IntegrableModule.RootForm

end QuantumGroup
