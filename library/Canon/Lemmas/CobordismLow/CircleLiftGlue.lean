import Canon.Lemmas.CobordismLow.CircleLift
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Lemmas

/-!
# Comparing real lifts

Two continuous real lifts of one circle-valued map which agree at a point of a preconnected set
agree on it.
-/

open Set Function Topology

noncomputable section

namespace CobordismLow

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {θ : X → Circle}

/-- Two continuous lifts which agree at a point of a preconnected set agree on it. -/
theorem circleLift_eqOn {s : Set X} {φ φ' : X → ℝ} (hs : IsPreconnected s)
    (hφ : ContinuousOn φ s) (hφ' : ContinuousOn φ' s)
    (h : ∀ x ∈ s, Circle.exp (φ x) = Circle.exp (φ' x)) {x : X} (hx : x ∈ s) (hxe : φ x = φ' x) :
    EqOn φ φ' s := by
  intro y hy
  have hd : (fun z ↦ φ z - φ' z) '' s ⊆ range fun n : ℤ ↦ (n : ℝ) * (2 * Real.pi) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp
      (show Circle.exp (φ z - φ' z) = 1 by rw [Circle.exp_sub, h z hz, div_self'])
    exact ⟨n, hn.symm⟩
  have := (Set.countable_range fun n : ℤ ↦ (n : ℝ) * (2 * Real.pi)).isTotallyDisconnected _ hd
    (hs.image _ (hφ.sub hφ')) (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)
  simp only [hxe, sub_self, sub_eq_zero] at this
  exact this

end CobordismLow
