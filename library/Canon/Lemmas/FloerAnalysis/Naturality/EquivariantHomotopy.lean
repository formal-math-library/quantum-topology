/-
Equivariant chain homotopy is a congruence, and homotopy inverses are unique.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem

/-!
# The calculus of equivariant chain homotopy

Equivariant chain maps compose, equivariant chain homotopy is an equivalence relation compatible
with composition on both sides, and homotopic maps have homotopic homotopy inverses.

## Main results

* `FloerAnalysis.AreEquivariantlyHomotopic.comp`: homotopic maps have homotopic composites.
* `FloerAnalysis.IsEquivariantHomotopyInverse.unique`: uniqueness of inverses up to homotopy.
* `FloerAnalysis.IsEquivariantHomotopyInverse.comp`: inverses of composites.
-/

namespace FloerAnalysis

variable {R M M' M'' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup M''] [Module R M''] {U δ : Module.End R M} {U' δ' : Module.End R M'}
  {U'' δ'' : Module.End R M''} {φ φ' ψ χ : M →ₗ[R] M'} {ξ ξ' : M' →ₗ[R] M''}

namespace IsEquivariantChainMap

/-- The identity is an equivariant chain map. -/
protected theorem id : IsEquivariantChainMap U δ U δ LinearMap.id :=
  ⟨rfl, rfl⟩

/-- Equivariant chain maps compose. -/
theorem comp (hξ : IsEquivariantChainMap U' δ' U'' δ'' ξ)
    (hφ : IsEquivariantChainMap U δ U' δ' φ) : IsEquivariantChainMap U δ U'' δ'' (ξ ∘ₗ φ) :=
  ⟨by rw [LinearMap.comp_assoc, hφ.1, ← LinearMap.comp_assoc, hξ.1, LinearMap.comp_assoc],
    by rw [LinearMap.comp_assoc, hφ.2, ← LinearMap.comp_assoc, hξ.2, LinearMap.comp_assoc]⟩

/-- An equivariant chain map is homotopic to itself. -/
theorem homotopic (hφ : IsEquivariantChainMap U δ U' δ' φ) :
    AreEquivariantlyHomotopic U δ U' δ' φ φ :=
  ⟨hφ, hφ, 0, by simp, by simp⟩

end IsEquivariantChainMap

namespace AreEquivariantlyHomotopic

/-- Homotopy is symmetric. -/
protected theorem symm (h : AreEquivariantlyHomotopic U δ U' δ' φ ψ) :
    AreEquivariantlyHomotopic U δ U' δ' ψ φ := by
  obtain ⟨hφ, hψ, H, hU, hH⟩ := h
  refine ⟨hψ, hφ, -H, by rw [LinearMap.neg_comp, LinearMap.comp_neg, hU], ?_⟩
  rw [LinearMap.neg_comp, LinearMap.comp_neg, ← neg_add, ← hH, neg_sub]

/-- Homotopy is transitive. -/
protected theorem trans (h : AreEquivariantlyHomotopic U δ U' δ' φ ψ)
    (h' : AreEquivariantlyHomotopic U δ U' δ' ψ χ) :
    AreEquivariantlyHomotopic U δ U' δ' φ χ := by
  obtain ⟨hφ, -, H, hU, hH⟩ := h
  obtain ⟨-, hχ, H', hU', hH'⟩ := h'
  refine ⟨hφ, hχ, H + H', by rw [LinearMap.add_comp, LinearMap.comp_add, hU, hU'], ?_⟩
  rw [← sub_add_sub_cancel φ ψ χ, hH, hH', LinearMap.comp_add, LinearMap.add_comp]
  abel

/-- Following homotopic maps by one chain map keeps them homotopic. -/
theorem comp_left (hξ : IsEquivariantChainMap U' δ' U'' δ'' ξ)
    (h : AreEquivariantlyHomotopic U δ U' δ' φ ψ) :
    AreEquivariantlyHomotopic U δ U'' δ'' (ξ ∘ₗ φ) (ξ ∘ₗ ψ) := by
  obtain ⟨hφ, hψ, H, hU, hH⟩ := h
  refine ⟨hξ.comp hφ, hξ.comp hψ, ξ ∘ₗ H,
    by rw [LinearMap.comp_assoc, hU, ← LinearMap.comp_assoc, hξ.1, LinearMap.comp_assoc], ?_⟩
  rw [← LinearMap.comp_sub, hH, LinearMap.comp_add, ← LinearMap.comp_assoc, hξ.2,
    LinearMap.comp_assoc, LinearMap.comp_assoc]

/-- Preceding homotopic maps by one chain map keeps them homotopic. -/
theorem comp_right (h : AreEquivariantlyHomotopic U' δ' U'' δ'' ξ ξ')
    (hφ : IsEquivariantChainMap U δ U' δ' φ) :
    AreEquivariantlyHomotopic U δ U'' δ'' (ξ ∘ₗ φ) (ξ' ∘ₗ φ) := by
  obtain ⟨hξ, hξ', H, hU, hH⟩ := h
  refine ⟨hξ.comp hφ, hξ'.comp hφ, H ∘ₗ φ,
    by rw [LinearMap.comp_assoc, hφ.1, ← LinearMap.comp_assoc, hU, LinearMap.comp_assoc], ?_⟩
  rw [← LinearMap.sub_comp, hH, LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
    ← hφ.2, LinearMap.comp_assoc]

/-- Homotopic maps have homotopic composites. -/
theorem comp (h : AreEquivariantlyHomotopic U' δ' U'' δ'' ξ ξ')
    (h' : AreEquivariantlyHomotopic U δ U' δ' φ ψ) :
    AreEquivariantlyHomotopic U δ U'' δ'' (ξ ∘ₗ φ) (ξ' ∘ₗ ψ) :=
  (comp_right h h'.1).trans (h'.comp_left h.2.1)

end AreEquivariantlyHomotopic

namespace IsEquivariantHomotopyInverse

variable {g g' : M' →ₗ[R] M} {k : M'' →ₗ[R] M'}

/-- A map is inverse to its homotopy inverse. -/
protected theorem symm (h : IsEquivariantHomotopyInverse U δ U' δ' φ g) :
    IsEquivariantHomotopyInverse U' δ' U δ g φ :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Homotopic maps have homotopic inverses. -/
theorem unique (h : IsEquivariantHomotopyInverse U δ U' δ' φ g)
    (h' : IsEquivariantHomotopyInverse U δ U' δ' φ' g')
    (e : AreEquivariantlyHomotopic U δ U' δ' φ φ') :
    AreEquivariantlyHomotopic U' δ' U δ g g' := by
  obtain ⟨-, hg, hgφ, -⟩ := h
  obtain ⟨-, hg', -, hφg'⟩ := h'
  have h₁ : AreEquivariantlyHomotopic U' δ' U δ g (g ∘ₗ (φ' ∘ₗ g')) := by
    simpa only [LinearMap.comp_id] using hφg'.symm.comp_left hg
  have h₂ : AreEquivariantlyHomotopic U' δ' U δ (g ∘ₗ (φ' ∘ₗ g')) ((g ∘ₗ φ) ∘ₗ g') := by
    rw [← LinearMap.comp_assoc]
    exact (e.symm.comp_left hg).comp_right hg'
  have h₃ : AreEquivariantlyHomotopic U' δ' U δ ((g ∘ₗ φ) ∘ₗ g') g' := by
    simpa only [LinearMap.id_comp] using hgφ.comp_right hg'
  exact h₁.trans (h₂.trans h₃)

/-- A composite has the composite of the inverses as an inverse. -/
theorem comp (h : IsEquivariantHomotopyInverse U δ U' δ' φ g)
    (h' : IsEquivariantHomotopyInverse U' δ' U'' δ'' ξ k) :
    IsEquivariantHomotopyInverse U δ U'' δ'' (ξ ∘ₗ φ) (g ∘ₗ k) := by
  obtain ⟨hφ, hg, hgφ, hφg⟩ := h
  obtain ⟨hξ, hk, hkξ, hξk⟩ := h'
  refine ⟨hξ.comp hφ, hg.comp hk, ?_, ?_⟩
  · have := (hkξ.comp_left hg).comp_right hφ
    simp only [LinearMap.comp_id, LinearMap.comp_assoc] at this ⊢
    exact this.trans hgφ
  · have := (hφg.comp_left hξ).comp_right hk
    simp only [LinearMap.comp_id, LinearMap.comp_assoc] at this ⊢
    exact this.trans hξk

end IsEquivariantHomotopyInverse

end FloerAnalysis
