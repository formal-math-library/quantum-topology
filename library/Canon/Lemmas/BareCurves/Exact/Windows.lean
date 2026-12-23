/-
Lemmas only: windows for templates.
-/
import Canon.Lemmas.BareCurves.Exact.Basic

/-!
# Windows for templates

## Main results

* `BareCurves.IsWindowed.comp`: repeated templates.
* `BareCurves.IsWindowed.exists_smaller`: smaller windows.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L O : Set X} {N : ℕ}
  {R : Fin N → EndoField E X} {W : Fin N → Set X}

/-- Repeated templates with their windows. -/
theorem IsWindowed.comp (h : IsWindowed L O R W) {N' : ℕ} (π : Fin N' → Fin N) :
    IsWindowed L O (R ∘ π) (W ∘ π) where
  isTemplate :=
    { isSmoothEndoAt := fun j => h.isTemplate.isSmoothEndoAt (π j)
      exists_support := h.isTemplate.exists_support.imp fun _ hC => ⟨hC.1, hC.2.1, fun j =>
        hC.2.2 (π j)⟩ }
  isOpen j := h.isOpen (π j)
  exists_support j := h.exists_support (π j)

/-- **Smaller windows**, with functions that are negative in the windows only. -/
theorem IsWindowed.exists_smaller [FiniteDimensional ℝ E] [T2Space X] (h : IsWindowed L O R W)
    (hL : IsClosed L) : ∃ (C : Fin N → Set X) (α : Fin N → X → ℝ),
      (∀ j, IsCompact (C j) ∧ C j ⊆ W j) ∧ IsWindowed L O R (fun j => interior (C j)) ∧
      (∀ j, Continuous (α j)) ∧ (∀ j, ∀ x ∈ L, 0 ≤ α j x) ∧ (∀ j x, R j x ≠ 0 → α j x ≤ -1) ∧
        ∀ j x, α j x < 0 → x ∈ W j := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨C₀, hC₀, hCL, hR₀⟩ := h.isTemplate.exists_support
  choose K hK hKW hRK using h.exists_support
  have hK' (j) : IsCompact (K j ∩ C₀) := (hK j).inter hC₀
  have hKL (j) : K j ∩ C₀ ⊆ W j ∩ Lᶜ := fun x hx => ⟨(hKW j hx.1).1, fun h =>
    disjoint_left.1 hCL hx.2 h⟩
  have hRK' (j x) (hx : R j x ≠ 0) : x ∈ K j ∩ C₀ :=
    ⟨not_not.1 fun h => hx (hRK j x h), not_not.1 fun h => hx (hR₀ j x h)⟩
  choose C hC hKC hCW using fun j =>
    exists_compact_between (hK' j) ((h.isOpen j).inter hL.isOpen_compl) (hKL j)
  choose f hf0 hf1 hf using fun j => exists_continuous_zero_one_of_isCompact (hK' j)
    ((h.isOpen j).inter hL.isOpen_compl).isClosed_compl (disjoint_compl_right_iff_subset.2 (hKL j))
  refine ⟨C, fun j x => f j x - 1, fun j => ⟨hC j, (hCW j).trans inter_subset_left⟩,
    ⟨h.isTemplate, fun j => isOpen_interior, fun j => ⟨K j ∩ C₀, hK' j,
      fun x hx => ⟨hKC j hx, (hKW j hx.1).2⟩, fun x hx => not_not.1 fun h => hx (hRK' j x h)⟩⟩,
    fun j => by fun_prop, fun j x hx => ?_, fun j x hx => ?_, fun j x hx => ?_⟩
  · beta_reduce
    rw [hf1 j (show x ∈ (W j ∩ Lᶜ)ᶜ from fun h => h.2 hx), Pi.one_apply, sub_self]
  · beta_reduce
    rw [hf0 j (hRK' j x hx), Pi.zero_apply, zero_sub]
  · by_contra hxW
    beta_reduce at hx
    rw [hf1 j (show x ∈ (W j ∩ Lᶜ)ᶜ from fun h => hxW h.1), Pi.one_apply, sub_self] at hx
    exact lt_irrefl _ hx

end BareCurves
