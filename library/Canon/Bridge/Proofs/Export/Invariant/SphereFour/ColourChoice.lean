/-
The colours by which the two theories see a class of infinite order.
-/
import Canon.Bridge.Proofs.QuantumRep.PuncturedOperator
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.Assembly
import Canon.QuantumRep.Basic

/-!
# Colours acting as the colour one in the two theories

If at every large level a class has infinite order at each constant colouring by a colour with
the meridian eigenvalue of the colour one, then it has infinite order at large levels of the
SU(2) theory, at colour one, and of the SO(3) theory, at colour `r - 3`.

## Main results

* `Export.SphereFour.infiniteOrder_su_so_of_forall_colour`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Export.SphereFour

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {o : Manifold.Orientation (𝓡 2) M} {P : Finset M}
  {φ : _root_.Surface.Mod o (P : Set M)}

/-- Infinite order at the colours acting as colour one gives infinite order at the large levels
of both theories. -/
theorem infiniteOrder_su_so_of_forall_colour
    (h₀ : ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot (A ^ 4) r →
      ∀ c ∈ _root_.QuantumRep.colours r,
        _root_.QuantumRep.peripheralValue (A : ℂ) c = _root_.QuantumRep.peripheralValue (A : ℂ) 1 →
          ∀ h, ¬ IsOfFinOrder (_root_.QuantumRep.rep o (P : Set M) A 0 (fun _ => c) φ h)) :
    (∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      ∃ (d : M → ℕ) (h : ∀ f : _root_.Surface.diffeoGroup o (P : Set M),
          (QuotientGroup.mk f : _root_.Surface.Mod o (P : Set M)) = φ →
            ∀ p ∈ (P : Set M), d ((↑f : M ≃ₜ M) p) = d p),
        (∀ p ∈ P, d p ∈ _root_.QuantumRep.colours r) ∧
          ¬ IsOfFinOrder (_root_.QuantumRep.rep o (P : Set M) A 0 d φ h)) ∧
    ∃ r₀ : ℕ, ∀ r ≥ r₀, Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) →
      ∃ (d : M → ℕ) (h : ∀ f : _root_.Surface.diffeoGroup o (P : Set M),
          (QuotientGroup.mk f : _root_.Surface.Mod o (P : Set M)) = φ →
            ∀ p ∈ (P : Set M), d ((↑f : M ≃ₜ M) p) = d p),
        (∀ p ∈ P, d p ∈ _root_.QuantumRep.evenColours r) ∧
          ¬ IsOfFinOrder (_root_.QuantumRep.rep o (P : Set M) A 0 d φ h) := by
  obtain ⟨r₀, hr₀⟩ := h₀
  constructor
  · refine ⟨max r₀ 3, fun r hr A hA => ?_⟩
    simp only [max_le_iff, ge_iff_le] at hr
    have h4 : IsPrimitiveRoot (A ^ 4) r := hA.pow (by omega) rfl
    have h1 : 1 ∈ _root_.QuantumRep.colours r := Finset.mem_range.2 (by omega)
    exact ⟨fun _ => 1, fun _ _ _ _ => rfl, fun _ _ => h1, hr₀ r hr.1 A h4 1 h1 rfl _⟩
  · refine ⟨max r₀ 3, fun r hr hodd A hA => ?_⟩
    simp only [max_le_iff, ge_iff_le] at hr
    have h4 : IsPrimitiveRoot (A ^ 4) r := by
      have h2 : IsPrimitiveRoot (A ^ 2) r := hA.pow (by omega) rfl
      rw [show A ^ 4 = (A ^ 2) ^ 2 by rw [← pow_mul]]
      exact h2.pow_of_coprime 2 (Nat.coprime_two_left.2 hodd)
    have hc : r - 3 ∈ _root_.QuantumRep.colours r := Finset.mem_range.2 (by omega)
    have he : r - 3 ∈ _root_.QuantumRep.evenColours r :=
      Finset.mem_filter.2 ⟨hc, Nat.Odd.sub_odd hodd (by decide)⟩
    refine ⟨fun _ => r - 3, fun _ _ _ _ => rfl, fun _ _ => he, hr₀ r hr.1 A h4 (r - 3) hc ?_ _⟩
    rw [← _root_.QuantumRep.meridianEigenvalue_eq_peripheralValue,
      ← _root_.QuantumRep.meridianEigenvalue_eq_peripheralValue]
    exact Canon.FourPuncturedSphere.meridianEigenvalue_sub_three hr.2 hA.pow_eq_one

end Export.SphereFour
