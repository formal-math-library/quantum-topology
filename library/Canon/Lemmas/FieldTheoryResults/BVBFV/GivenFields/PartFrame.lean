/-
Frames next to spectators come from frames of a part.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Symplectic
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Frames

/-!
# Frames of a part from frames next to spectators

Some residual fields of a part are integrated out next to spectators.  Every frame for this is a
frame of the part, extended by zero.

## Main results

* `FieldTheoryResults.BVBFV.exists_isLagrangianFrame_of_extendMatrix`: the frame of the part.
-/

open scoped Classical Manifold ContDiff
open QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {ι ρ ρ' ρ₀ ρ₀' τ : Type} {κ : ρ₀ ⊕ τ ≃ ρ} {κ' : ρ₀' ⊕ τ ≃ ρ'}

/-- Vectors of the part are determined by their extensions. -/
theorem extendVector_injective : Function.Injective (extendVector (ι := ι) κ) := fun v w h =>
  funext fun y => by rw [← extendVector_inl (κ := κ) v y, h, extendVector_inl]

/-- A vector without spectators is an extension. -/
theorem extendVector_eq {v : Bool × ι × ρ → ℝ}
    (h : ∀ t, v (splitCoordinates κ ι (Sum.inr t)) = 0) :
    extendVector κ (fun y => v (splitCoordinates κ ι (Sum.inl y))) = v := by
  funext y
  obtain ⟨y | t, rfl⟩ := (splitCoordinates κ ι).surjective y
  exacts [extendVector_inl _ y, (extendVector_inr _ t).trans (h t).symm]

variable [Fintype ι] [Fintype ρ] [Fintype ρ₀] [Fintype τ] {A : Bool × ι × ρ₀' → Bool × ι × ρ₀ → ℝ}
  {deg : ρ → ℕ} {m : ℕ} {de : Fin m → ℤ} {e f : Fin m → Bool × ι × ρ → ℝ}
  {L : Submodule ℝ (Bool × ι × ρ₀ → ℝ)}

omit [Fintype ρ₀] [Fintype τ] in
/-- A vector that is orthogonal to the spectators has none. -/
theorem eq_zero_of_orthogonal_spectators {v : Bool × ι × ρ → ℝ}
    (h : ∀ t : Bool × ι × τ, coordinatePairing n deg v
      (Pi.single (splitCoordinates κ ι (Sum.inr t)) 1) = 0) (t : Bool × ι × τ) :
    v (splitCoordinates κ ι (Sum.inr t)) = 0 := by
  obtain ⟨b, i, t⟩ := t
  show v (b, i, κ (Sum.inr t)) = 0
  have hs : coordinatePairing n deg v (Pi.single (!b, i, κ (Sum.inr t)) 1) = 0 := h (!b, i, t)
  rw [coordinatePairing, Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun s _ => by
      simp [hj]) (by simp), Finset.sum_eq_single (κ (Sum.inr t))
        (fun s _ hs => by simp [hs]) (by simp)] at hs
  have h0 : koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (deg (κ (Sum.inr t)) : ℤ))) ≠ 0 := fun e => by
    have := pairingSign_mul_self n (deg (κ (Sum.inr t)))
    simp [pairingSign, e] at this
  cases b <;> simpa [Pi.single_apply, h0] using hs

/-- **A frame next to spectators is a frame of the part**, extended by zero. -/
theorem exists_isLagrangianFrame_of_extendMatrix
    (h : IsLagrangianFrame n deg (extendMatrix κ κ' A) (L.map (extendVector κ)) de e f) :
    ∃ e₀ f₀, e = (fun r => extendVector κ (e₀ r)) ∧ f = (fun r => extendVector κ (f₀ r)) ∧
      IsLagrangianFrame n (fun r => deg (κ (Sum.inl r))) A L de e₀ f₀ := by
  obtain ⟨hL, hdeg, horth, hdual, hspan⟩ := h
  have hs : ∀ {v : Bool × ι × ρ → ℝ} (t : Bool × ι × τ), coordinatePairing n deg v
      (extendMatrix κ κ' A (splitCoordinates κ' ι (Sum.inr t))) = 0 →
        coordinatePairing n deg v (Pi.single (splitCoordinates κ ι (Sum.inr t)) 1) = 0 :=
    fun t h => by rwa [extendMatrix_inr] at h
  obtain ⟨e₀, rfl⟩ : ∃ e₀ : Fin m → Bool × ι × ρ₀ → ℝ, e = fun r => extendVector κ (e₀ r) :=
    ⟨_, funext fun r => (extendVector_eq (eq_zero_of_orthogonal_spectators
      fun t => hs t (horth r _).1)).symm⟩
  obtain ⟨f₀, rfl⟩ : ∃ f₀ : Fin m → Bool × ι × ρ₀ → ℝ, f = fun r => extendVector κ (f₀ r) :=
    ⟨_, funext fun r => (extendVector_eq (eq_zero_of_orthogonal_spectators
      fun t => hs t (horth r _).2)).symm⟩
  refine ⟨e₀, f₀, rfl, rfl, ?_, fun r y => ?_, fun r x => ?_, fun r s => ?_, ?_⟩
  · refine Submodule.map_injective_of_injective (f := extendVector κ) extendVector_injective ?_
    rw [← hL, Submodule.map_span, ← Set.range_comp]
    rfl
  · have h := hdeg r (splitCoordinates κ ι (Sum.inl y))
    simp only [extendVector_inl] at h
    exact h
  · have h := horth r (splitCoordinates κ' ι (Sum.inl x))
    simp only [extendMatrix_inl, coordinatePairing_extendVector] at h
    exact h
  · have h := hdual r s
    simp only [coordinatePairing_extendVector] at h
    exact h
  · refine eq_top_iff.2 fun v _ => ?_
    let p : (Bool × ι × ρ → ℝ) →ₗ[ℝ] Bool × ι × ρ₀ → ℝ :=
      LinearMap.funLeft ℝ ℝ fun y => splitCoordinates κ ι (Sum.inl y)
    have hp : ∀ u, p (extendVector κ u) = u := fun u => funext fun y => extendVector_inl u y
    have hmem : ∀ (S : Submodule ℝ (Bool × ι × ρ₀ → ℝ)) {u}, u ∈ S → extendVector κ u ∈ S.comap p :=
      fun S u hu => by rwa [Submodule.mem_comap, hp]
    have hle : Submodule.span ℝ (Set.range (extendMatrix κ κ' A) ∪
        Set.range (fun r => extendVector κ (e₀ r)) ∪ Set.range fun r => extendVector κ (f₀ r)) ≤
          (Submodule.span ℝ (Set.range A ∪ Set.range e₀ ∪ Set.range f₀)).comap p := by
      refine Submodule.span_le.2 ?_
      rintro _ ((⟨x, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩)
      · obtain ⟨x | t, rfl⟩ := (splitCoordinates κ' ι).surjective x
        · rw [extendMatrix_inl]
          exact hmem _ (Submodule.subset_span (Or.inl (Or.inl ⟨x, rfl⟩)))
        · rw [extendMatrix_inr]
          refine (Submodule.mem_comap (f := p)).2 ?_
          rw [show p (Pi.single (splitCoordinates κ ι (Sum.inr t)) 1) = 0 from funext fun y => by
            simp [p, LinearMap.funLeft_apply]]
          exact Submodule.zero_mem _
      · exact hmem _ (Submodule.subset_span (Or.inl (Or.inr ⟨r, rfl⟩)))
      · exact hmem _ (Submodule.subset_span (Or.inr ⟨r, rfl⟩))
    exact hp v ▸ hle (hspan ▸ Submodule.mem_top)

end FieldTheoryResults.BVBFV
