/-
Labelled braids of loops of configurations, and slot conjugacy.
-/
import Canon.Lemmas.Braid.LabelledMarkov
import Canon.Lemmas.Braid.PolyAngle

/-!
# Holonomies and the labels of the points

The holonomy of a path of configurations permutes the slots: the point in the slot `j` at the
end of the path is in the slot `toPerm g j` at its beginning (`Braid.Holonomy.toPerm_eq`).  If
the points of a loop of configurations carry labels, the slots at the angle `0` are labelled
and the holonomy becomes a labelled braid (`Braid.lbraid`).  If two loops on the same points are
slot conjugate (`Braid.SlotConj`: their holonomies are conjugate by a braid whose permutation
matches the slots of the points at the angle `0`), their labelled braids are labelled Markov
equivalent for every labelling of the points (`Braid.SlotConj.lConjEquiv`).  The holonomies of
the two ends of a homotopy of loops are slot conjugate (`Braid.Holonomy.slotConj_of_family`),
and so are the holonomies of one loop from two base angles
(`Braid.Holonomy.slotConj_of_shift`).
-/

namespace Braid

open Garside.Perm

variable {m : ℕ} {ι : Type*}

/-! ### Labelled braids of paths of configurations -/

/-- The labelled braid of a path of configurations with the holonomy `g` whose points carry the
labels `L`: the slot `j` has the label of the point that is in it at the angle `θ₀`. -/
noncomputable def lbraid (r z : Fin (m + 1) → ℝ → ℝ) (θ₀ : ℝ) (g : BraidGroup (m + 1))
    (L : Fin (m + 1) → ι) : (n : ℕ) × BraidGroup n × (Fin n → ι) :=
  ⟨m + 1, g, L ∘ slotPerm (fun a => r a θ₀) (fun a => z a θ₀)⟩

/-- Renumbering the points of a path, with their labels, does not change its labelled braid. -/
theorem lbraid_relabel {r z : Fin (m + 1) → ℝ → ℝ} {θ₀ : ℝ}
    (h : SamePattern (fun a => r a θ₀) (fun a => z a θ₀) (fun a => r a θ₀) (fun a => z a θ₀))
    (τ : Equiv.Perm (Fin (m + 1))) (g : BraidGroup (m + 1)) (L : Fin (m + 1) → ι) :
    lbraid (fun a => r (τ a)) (fun a => z (τ a)) θ₀ g (L ∘ τ) = lbraid r z θ₀ g L := by
  have h1 := slotPerm_relabel h τ
  have h2 : slotPerm (fun a => r (τ a) θ₀) (fun a => z (τ a) θ₀) =
      τ⁻¹ * slotPerm (fun a => r a θ₀) (fun a => z a θ₀) := h1
  unfold lbraid
  rw [h2]
  congr 2
  funext j
  simp

/-- The labelled braid of a path depends only on the configuration at the base angle. -/
theorem lbraid_congr {r z r₁ z₁ : Fin (m + 1) → ℝ → ℝ} {θ₀ : ℝ} (hr : ∀ a, r₁ a θ₀ = r a θ₀)
    (hz : ∀ a, z₁ a θ₀ = z a θ₀) (g : BraidGroup (m + 1)) (L : Fin (m + 1) → ι) :
    lbraid r₁ z₁ θ₀ g L = lbraid r z θ₀ g L := by
  unfold lbraid
  rw [funext hr, funext hz]

/-! ### Slot conjugacy and labels -/

/-- **Slot conjugate holonomies are conjugate as labelled braids**, for every labelling of the
points. -/
theorem SlotConj.lConjEquiv {r z r₁ z₁ : Fin (m + 1) → ℝ → ℝ} {g g₁ : BraidGroup (m + 1)}
    (h : SlotConj r z r₁ z₁ g g₁) (L : Fin (m + 1) → ι) :
    LConjEquiv (lbraid r z 0 g L) (lbraid r₁ z₁ 0 g₁ L) := by
  obtain ⟨c, rfl, hperm⟩ := h
  have h1 := LConjEquiv.conj c g (L ∘ slotPerm (fun a => r a 0) (fun a => z a 0))
  have h2 : (L ∘ slotPerm (fun a => r a 0) (fun a => z a 0)) ∘ BraidGroup.toPerm (m + 1) c =
      L ∘ slotPerm (fun a => r₁ a 0) (fun a => z₁ a 0) := by
    funext j
    simp [hperm]
  rw [h2] at h1
  exact h1

/-- **Turning the base angle.**  For a path of configurations that repeats after a full turn up
to the numbering of its points, the holonomy over the full turn from the angle `φ` of the first
turn is the conjugate of the holonomy from the angle `0` by the holonomy from `0` to `φ`; the
loops are slot conjugate. -/
theorem Holonomy.slotConj_of_shift {r z : Fin (m + 1) → ℝ → ℝ} {π : Equiv.Perm (Fin (m + 1))}
    (hπr : ∀ a θ, r a (θ + 2 * Real.pi) = r (π a) θ)
    (hπz : ∀ a θ, z a (θ + 2 * Real.pi) = z (π a) θ) {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 (2 * Real.pi)) {g g' : BraidGroup (m + 1)}
    (hg : Holonomy r z 0 (2 * Real.pi) g) (hg' : Holonomy r z φ (φ + 2 * Real.pi) g') :
    SlotConj r z (fun a θ => r a (θ + φ)) (fun a θ => z a (θ + φ)) g g' := by
  obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ := hg.split (γ := φ) hφ
  obtain ⟨g₂', g₃, hg₂', hg₃, rfl⟩ := hg'.split (γ := 2 * Real.pi) ⟨hφ.2, le_add_of_nonneg_left
      hφ.1⟩
  have e2 : g₂' = g₂ := hg₂'.unique hg₂
  have e3 : g₃ = g₁ := by
    have h3 := hg₃.comp_add (2 * Real.pi)
    have hr : (fun a θ => r a (θ + 2 * Real.pi)) = fun a => r (π a) := by
      funext a θ
      exact hπr a θ
    have hz : (fun a θ => z a (θ + 2 * Real.pi)) = fun a => z (π a) := by
      funext a θ
      exact hπz a θ
    rw [hr, hz, sub_self, add_sub_cancel_right] at h3
    exact h3.unique (hg₁.relabel π)
  refine ⟨g₁, by rw [e2, e3]; group, ?_⟩
  rw [hg₁.toPerm_eq]
  simp only [zero_add]

end Braid
