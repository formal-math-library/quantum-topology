/-
Cocycles of an open set with closed support extend to the whole space.
-/
import Canon.Lemmas.Duality.SmallCochains

/-!
# Extension of cocycles with closed support

A cochain that is a cocycle on an open set and vanishes there off a closed subset agrees on that
open set with a cocycle of the whole space supported in the closed subset.

## Main results

* `AlgebraicTopology.exists_singularCoboundary_eq_zero`.
-/

open Set

universe u v w

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {R : Type w} [CommRing R] {A : Type v}
  [AddCommGroup A] [Module R A]

open Classical in
/-- **Extension of cocycles with closed support.**  A cocycle on an open set `S` which vanishes off
a closed subset `K` of `S` agrees on `S` with a cocycle of the whole space supported in `K`. -/
theorem exists_singularCoboundary_eq_zero {S K : Set X} (hS : IsOpen S) (hK : IsClosed K)
    (hKS : K ⊆ S) {m : ℕ} {φ : singularCochain X A m}
    (hφ : IsVanishingOn (singularCoboundary R X A m φ) S) (hφK : IsVanishingOn φ (S ∩ Kᶜ)) :
    ∃ γ : singularCochain X A m, singularCoboundary R X A m γ = 0 ∧ IsVanishingOn γ Kᶜ ∧
      IsVanishingOn (γ - φ) S := by
  set φ₀ : singularCochain X A m :=
    fun σ => if ∀ t, SingularSimplex.toMap σ t ∈ S then φ σ else 0
  have hφ₀K : IsVanishingOn φ₀ Kᶜ := fun σ hσ => by
    by_cases h : ∀ t, SingularSimplex.toMap σ t ∈ S
    · exact (if_pos h).trans (hφK σ fun t => ⟨h t, hσ t⟩)
    · exact if_neg h
  have hφ₀S : IsVanishingOn (φ₀ - φ) S := fun σ hσ => by
    show φ₀ σ - φ σ = 0
    rw [show φ₀ σ = φ σ from if_pos hσ, sub_self]
  obtain ⟨γ, hγd, hγS, hγK⟩ := exists_isVanishingOn_coboundary_union (R := R) hS hK.isOpen_compl
    φ₀ (by
      have h := (hφ₀S.singularCoboundary R).add hφ
      rwa [map_sub, sub_add_cancel] at h)
    (hφ₀K.singularCoboundary R)
  have hu : S ∪ Kᶜ = univ := eq_univ_of_forall fun x =>
    (_root_.em (x ∈ K)).elim (fun h => Or.inl (hKS h)) Or.inr
  refine ⟨γ, ?_, ?_, ?_⟩
  · rw [← isVanishingOn_univ_iff, ← hu]
    exact hγd
  · have h := hγK.add hφ₀K
    rwa [sub_add_cancel] at h
  · have h := hγS.add hφ₀S
    rwa [sub_add_sub_cancel] at h

end AlgebraicTopology
