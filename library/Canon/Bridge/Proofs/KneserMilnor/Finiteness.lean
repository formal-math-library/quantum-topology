/-
Kneser's finiteness of the good pieces of sphere systems in a mesh.
-/
import Canon.Bridge.Proofs.KneserMilnor.Bigon
import Canon.Bridge.Proofs.KneserMilnor.DiscRims
import Canon.Bridge.Proofs.KneserMilnor.Transport

/-!
# Kneser's finiteness theorem

Among the systems with more good pieces than the count allows, take one of least crossing number.
It may be given disc rims, and then its traces are normal, as a returning arc would be pushed off
with fewer crossings; so the count applies to it.

* `KneserMilnor.exists_bound_goodPieces_of`: a bound, given the cut step and the count for systems
  in normal position.
-/

open Set Geometry
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

open Canon Canon.Chartwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {K : SimplicialComplex ℝ E} {φ : E → N}

/-- The good pieces of sphere systems inside a mesh are boundedly many, once cuts do not lower
their number and systems in normal position have boundedly many. -/
theorem exists_bound_goodPieces_of (hK : IsMesh K φ)
    (hstep : ∀ (h h₁ : N → ℝ) (σ τ : ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N),
      IsSphereSystem h → (σ = 1 ∨ σ = -1) → IsMeridianChart (fun x => σ * h x) e →
      IsHandleCut (fun x => σ * h x) e τ h₁ → e '' slab τ ⊆ interior (φ '' K.space) →
      IsSphereSystem (fun x => σ * h₁ x) ∧
        (goodPieces K φ h).encard ≤ (goodPieces K φ fun x => σ * h₁ x).encard)
    (hcount : ∃ B : ℕ, ∀ h, IsSphereSystem h → {x | h x = 0} ⊆ interior (φ '' K.space) →
      IsTransverseTo K (h ∘ φ) → HasDiscRims K (h ∘ φ) →
      HasNormalTrace K (h ∘ φ) → (goodPieces K φ h).encard ≤ B) :
    ∃ B : ℕ, ∀ h, IsSphereSystem h → {x | h x = 0} ⊆ interior (φ '' K.space) →
      (goodPieces K φ h).encard ≤ B := by
  classical
  obtain ⟨B, hB⟩ := hcount
  refine ⟨B, fun h₀ hh₀ hin₀ => le_of_not_gt fun hlt => ?_⟩
  let S : Set ℕ := {w | ∃ h, IsSphereSystem h ∧ {x | h x = 0} ⊆ interior (φ '' K.space) ∧
    IsTransverseTo K (h ∘ φ) ∧ (B : ℕ∞) < (goodPieces K φ h).encard ∧
    crossingNumber K (h ∘ φ) = w}
  have hfin : ∀ {h : N → ℝ}, (B : ℕ∞) < (goodPieces K φ h).encard →
      ∃ F ⊆ goodPieces K φ h, F.Finite ∧ (B : ℕ∞) < F.encard := fun {h} hlt => by
    obtain ⟨F, hF, hcard⟩ := exists_subset_encard_eq
      (show ((B + 1 : ℕ) : ℕ∞) ≤ (goodPieces K φ h).encard by
        exact_mod_cast Order.add_one_le_of_lt hlt)
    exact ⟨F, hF, finite_of_encard_eq_coe hcard, by rw [hcard]; exact_mod_cast Nat.lt_succ_self B⟩
  have hS : S.Nonempty := by
    obtain ⟨F, hF, hFf, hFB⟩ := hfin hlt
    obtain ⟨Φ, hz, ht, hle⟩ := hh₀.exists_transverse hK hin₀ hFf hF
    exact ⟨_, _, hh₀.comp Φ, hz, ht, hFB.trans_le hle, rfl⟩
  obtain ⟨h, hh, hin, ht, hgood, hw⟩ := Nat.sInf_mem hS
  obtain ⟨k, hk, hkin, hkt, hkw, hkg, hkd⟩ := exists_hasDiscRims_of_step hstep hK hh hin ht
  have hgk : (B : ℕ∞) < (goodPieces K φ k).encard := hgood.trans_le hkg
  by_cases hn : HasNormalTrace K (k ∘ φ)
  · exact (hB k hk hkin hkt hkd hn).not_gt hgk
  obtain ⟨F, hF, hFf, hFB⟩ := hfin hgk
  obtain ⟨Φ, hz, ht', hlt', hP⟩ :=
    exists_crossingNumber_lt_of_not_hasNormalTrace hK hk hkin hkt hn hF hFf
  have hm : crossingNumber K ((k ∘ Φ) ∘ φ) ∈ S := ⟨_, hk.comp Φ, hz, ht',
    hFB.trans_le (encard_le_goodPieces_comp Φ.toHomeomorph hF hP), rfl⟩
  exact (Nat.sInf_le hm).not_gt ((hlt'.trans_le hkw).trans_eq hw)

end KneserMilnor
