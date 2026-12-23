/-
Slices of an open quotient are open quotients.
-/
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Sequences

/-!
# Slices of open quotients

Let `r : C → M` be an open quotient map and `q : X → M` a continuous map such that a convergent
sequence in `C` has, up to a subsequence, lifts to a convergent sequence in `X`, and two points of
one fibre of `q` are carried into each other by maps that are continuous there and keep the
classes nearby.  Then `q` is an open quotient map.  In gauge theory `C` is the space of solutions
and `X` that of the solutions on a slice, the lifts being given by compactness.

## Main result

* `ParametrisedTransversality.isOpenQuotientMap_of_subseq_lift`.
-/

open Filter Topology Set

namespace ParametrisedTransversality

/-- **A slice of an open quotient is an open quotient.** -/
theorem isOpenQuotientMap_of_subseq_lift {X C M : Type*} [TopologicalSpace X] [TopologicalSpace C]
    [SequentialSpace C] [TopologicalSpace M] {r : C → M} (hr : IsOpenQuotientMap r) {q : X → M}
    (hq : Continuous q)
    (hlift : ∀ (c : ℕ → C) (c₀ : C), Tendsto c atTop (𝓝 c₀) →
      ∃ (φ : ℕ → ℕ) (y : ℕ → X) (y₀ : X), StrictMono φ ∧ (∀ n, q (y n) = r (c (φ n))) ∧
        Tendsto y atTop (𝓝 y₀) ∧ q y₀ = r c₀)
    (hdeck : ∀ y z, q y = q z → ∃ F : X → X, ContinuousAt F y ∧ F y = z ∧
      ∀ᶠ w in 𝓝 y, q (F w) = q w) :
    IsOpenQuotientMap q := by
  refine ⟨fun m => ?_, hq, fun U hU => ?_⟩
  · obtain ⟨c, rfl⟩ := hr.surjective m
    obtain ⟨-, -, y, -, -, -, hy⟩ := hlift (fun _ => c) c tendsto_const_nhds
    exact ⟨y, hy⟩
  · rw [← hr.isQuotientMap.isOpen_preimage, ← isClosed_compl_iff]
    refine IsSeqClosed.isClosed fun c c₀ hc hlim => ?_
    rintro ⟨x, hxU, hx⟩
    obtain ⟨φ, y, y₀, -, hy, hlimy, hy₀⟩ := hlift c c₀ hlim
    obtain ⟨F, hF, hFy, hev⟩ := hdeck y₀ x (hy₀.trans hx.symm)
    have hUF : ∀ᶠ w in 𝓝 y₀, F w ∈ U :=
      hF.tendsto (hFy.symm ▸ hU.mem_nhds hxU)
    obtain ⟨n, hn, hn'⟩ := (hlimy.eventually (hUF.and hev)).exists
    exact hc (φ n) ⟨F (y n), hn, hn'.trans (hy n)⟩

end ParametrisedTransversality
