import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Bridge.Proofs.Knot.Movie.Family
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge

/-!
# The Euler characteristic of a trace

The trace of a moving link, and so every Reidemeister step, has Euler characteristic zero.

## Main results

* `Knot.IsTrace.eulerCharacteristic_eq`, `Knot.IsReidemeisterStep.eulerCharacteristic_eq`.
-/

noncomputable section

open Set
open scoped Manifold

namespace Knot

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}
  {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
  {e : Fin F.n ≃ Fin G.n}

/-- A trace of a moving link has Euler characteristic zero. -/
theorem IsTrace.eulerCharacteristic_eq (h : IsTrace F G E Φ e) :
    AlgebraicTopology.eulerCharacteristic E.surface = 0 := by
  have h1 := h.sweep.hasEulerChar_below E.toSlab.hasEulerChar_below_zero
  have hbelow : E.toSlab.below 1 = E.toSlab.carrier :=
    Set.ext fun q => ⟨fun hq => hq.1, fun hq => ⟨hq, (E.toSlab.mem_slab q hq).2⟩⟩
  rw [hbelow] at h1
  rw [← LinkCobordism.eulerCharacteristic_toSlab, h1.eulerCharacteristic_eq]

/-- A Reidemeister step has Euler characteristic zero. -/
theorem IsReidemeisterStep.eulerCharacteristic_eq (h : IsReidemeisterStep F G E s) :
    AlgebraicTopology.eulerCharacteristic E.surface = 0 := by
  obtain ⟨Φ, e, D, c, r, t₀, ht, -⟩ := h
  exact IsTrace.eulerCharacteristic_eq ht

end Knot

end
