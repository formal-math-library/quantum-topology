/-
Lemmas only: changes of changes of families of perturbations.
-/
import Canon.Lemmas.BareCurves.Exact.Basic
import Canon.Lemmas.BareCurves.Exact.Setting
import Canon.Lemmas.BareCurves.StructureNorm

/-!
# Changes of families of perturbations

A family of perturbations may be changed several times.

## Main results

* `BareCurves.isWithin_add`: the triangle inequality for endomorphisms.
* `BareCurves.Family.IsChange.mono`, `BareCurves.Family.IsChange.trans`
-/

open Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **The triangle inequality** for the distance of endomorphisms. -/
theorem isWithin_add {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} (hσ : σ.IsTamed J) {x : X}
    {A B C : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {ε ε' : ℝ} (hε : 0 ≤ ε)
    (hε' : 0 ≤ ε') (h : IsWithin σ J ε x A B) (h' : IsWithin σ J ε' x B C) :
    IsWithin σ J (ε + ε') x A C := by
  rw [isWithin_iff_structureNorm hσ hε] at h
  rw [isWithin_iff_structureNorm hσ hε'] at h'
  refine (isWithin_iff_structureNorm hσ (add_nonneg hε hε')).2 fun v => ?_
  have h₁ : (A - C) v = (A - B) v + (B - C) v := (sub_add_sub_cancel (A v) (B v) (C v)).symm
  rw [h₁, add_mul]
  exact (map_add_le_add (structureNorm hσ x) _ _).trans (add_le_add (h v) (h' v))

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} [FiniteDimensional ℝ E]
  [IsManifold (𝓡 3) ∞ M] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V}
  (h : IsTamedFamily w σ J J₀ i) {Λ Λ' Λ'' : Family σ J J₀ (range i)} {A : Set T} {O : Set X}
  {ρ : T → BareMap (range i) → ℝ} {N N' N'' : ℕ} {ε ε' : ℝ} {R : Fin N → EndoField E X}
  {D : Labels σ J (range i) Λ.number (Fin N → ℝ)} {R' : Fin N' → EndoField E X}
  {D' : Labels σ J (range i) Λ'.number (Fin N' → ℝ)} {R'' : Fin N'' → EndoField E X}
  {D'' : Labels σ J (range i) Λ''.number (Fin N'' → ℝ)}

include h

/-- A change is one with a larger bound. -/
theorem Family.IsChange.mono (hε : 0 ≤ ε) (hε' : ε ≤ ε') (h₁ : Λ.IsChange Λ' A O ρ ε R D R' D') :
    Λ.IsChange Λ' A O ρ ε' R D R' D' := by
  obtain ⟨m, e, h₁⟩ := h₁
  exact ⟨m, e, fun t u k p x => ⟨(h₁ t u k p x).1, fun ht =>
    ⟨isWithin_mono (h.isTamed t) hε hε' ((h₁ t u k p x).2 ht).1,
      isWithin_mono (h.isTamed t) hε hε' ((h₁ t u k p x).2 ht).2⟩⟩⟩

/-- **Changes of changes** are changes. -/
theorem Family.IsChange.trans (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (h₁ : Λ.IsChange Λ' A O ρ ε R D R' D')
    (h₂ : Λ'.IsChange Λ'' A O ρ ε' R' D' R'' D'') :
    Λ.IsChange Λ'' A O ρ (ε + ε') R D R'' D'' := by
  obtain ⟨m, e, h₁⟩ := h₁
  obtain ⟨m', e', h₂⟩ := h₂
  refine ⟨m * m', e'.trans ((e.prodCongr (.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
    ((Equiv.refl _).prodCongr finProdFinEquiv))), fun t u k p x => ?_⟩
  obtain ⟨h₃, h₄⟩ := h₁ t u (e' k).1 p x
  obtain ⟨h₅, h₆⟩ := h₂ t u k p x
  rw [add_comm ε]
  exact ⟨fun hx => (h₅ hx).trans (h₃ hx), fun ht =>
    ⟨isWithin_add (h.isTamed t) hε' hε (h₆ ht).1 (h₄ ht).1,
      isWithin_add (h.isTamed t) hε' hε (h₆ ht).2 (h₄ ht).2⟩⟩

end BareCurves
