/-
Disjoint unions of punctured surfaces in the symplectisation.
-/
import Canon.EmbeddedContact.Index
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Disjoint unions of punctured surfaces

## Main definitions

* `EmbeddedContact.Parametrisation.sum u v`: the disjoint union of the surfaces `u` and `v`.

## Main results

* `EmbeddedContact.Parametrisation.IsEnd.inl`, `EmbeddedContact.Parametrisation.IsEnd.inr`: the ends
  of the two surfaces are ends of the disjoint union.
* `EmbeddedContact.IsFramedSurface.sum`: the disjoint union of framed surfaces is framed.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

namespace Parametrisation

section

variable {M : Type u}

/-- The disjoint union of two punctured surfaces. -/
def sum (u v : Parametrisation M) : Parametrisation M where
  Domain := u.Domain ⊕ v.Domain
  punctures := u.punctures.disjSum v.punctures
  map := Sum.elim u.map v.map

variable {u v : Parametrisation M}

/-- The punctured part of the first surface. -/
theorem inl_mem_interior {z : u.Domain} :
    (Sum.inl z : (u.sum v).Domain) ∈ (u.sum v).interior ↔ z ∈ u.interior :=
  not_congr (Finset.mem_coe.trans Finset.inl_mem_disjSum)

/-- The punctured part of the second surface. -/
theorem inr_mem_interior {z : v.Domain} :
    (Sum.inr z : (u.sum v).Domain) ∈ (u.sum v).interior ↔ z ∈ v.interior :=
  not_congr (Finset.mem_coe.trans Finset.inr_mem_disjSum)

/-- The coordinates round a puncture of the first surface. -/
theorem endPoint_inl (p : u.Domain) (σ : ℤˣ) (q : ℝ × ℝ) :
    (u.sum v).endPoint (Sum.inl p) σ q = Sum.inl (u.endPoint p σ q) := by
  have h := ChartedSpace.sum_chartAt_inl (H := ℂ) (M' := v.Domain) p
  change (chartAt ℂ (Sum.inl p : u.Domain ⊕ v.Domain)).symm
    (chartAt ℂ (Sum.inl p : u.Domain ⊕ v.Domain) (Sum.inl p) + _) = _
  rw [sum_chartAt_inl_apply, h, OpenPartialHomeomorph.lift_openEmbedding_symm]
  rfl

/-- The coordinates round a puncture of the second surface. -/
theorem endPoint_inr (p : v.Domain) (σ : ℤˣ) (q : ℝ × ℝ) :
    (u.sum v).endPoint (Sum.inr p) σ q = Sum.inr (v.endPoint p σ q) := by
  have h := ChartedSpace.sum_chartAt_inr (H := ℂ) (M := u.Domain) p
  change (chartAt ℂ (Sum.inr p : u.Domain ⊕ v.Domain)).symm
    (chartAt ℂ (Sum.inr p : u.Domain ⊕ v.Domain) (Sum.inr p) + _) = _
  rw [sum_chartAt_inr_apply, h, OpenPartialHomeomorph.lift_openEmbedding_symm]
  rfl

end

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {u v : Parametrisation M} {σ : ℤˣ} {C : Set M} {m : ℕ}

/-- An end of the first surface is one of the disjoint union. -/
theorem IsEnd.inl {p : u.Domain} (h : u.IsEnd α p σ C m) :
    (u.sum v).IsEnd α (Sum.inl p) σ C m := by
  simp only [IsEnd, endPoint_inl]
  exact h

/-- An end of the second surface is one of the disjoint union. -/
theorem IsEnd.inr {p : v.Domain} (h : v.IsEnd α p σ C m) :
    (u.sum v).IsEnd α (Sum.inr p) σ C m := by
  simp only [IsEnd, endPoint_inr]
  exact h

omit [IsManifold (𝓡 3) ∞ M] in
/-- The disjoint union of smooth surfaces is smooth. -/
theorem contMDiffOn_sum (hu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior) [T1Space u.Domain]
    [T1Space v.Domain] :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (u.sum v).map (u.sum v).interior := by
  rintro (z | z) hz
  · exact (Manifold.contMDiffAt_sum_inl_iff.2 (hu.contMDiffAt
      (u.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds
        (inl_mem_interior.1 hz)))).contMDiffWithinAt
  · exact (Manifold.contMDiffAt_sum_inr_iff.2 (hv.contMDiffAt
      (v.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds
        (inr_mem_interior.1 hz)))).contMDiffWithinAt

end Parametrisation

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {u v : Parametrisation M} {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- The disjoint union of framed surfaces is framed. -/
theorem IsFramedSurface.sum (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v) :
    IsFramedSurface α ψ (u.sum v) := by
  obtain ⟨hu1, hu2, hu3, hu4, hu5⟩ := hu
  obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := hv
  refine ⟨inferInstanceAs (IsManifold 𝓘(ℂ) ω (u.Domain ⊕ v.Domain)),
    inferInstanceAs (CompactSpace (u.Domain ⊕ v.Domain)),
    inferInstanceAs (T2Space (u.Domain ⊕ v.Domain)), Parametrisation.contMDiffOn_sum hu4 hv4, ?_⟩
  rintro (p | p) hp
  · obtain ⟨σ, C, m, h, h'⟩ := hu5 p (Finset.inl_mem_disjSum.1 hp)
    exact ⟨σ, C, m, h.inl, h'⟩
  · obtain ⟨σ, C, m, h, h'⟩ := hv5 p (Finset.inr_mem_disjSum.1 hp)
    exact ⟨σ, C, m, h.inr, h'⟩

end EmbeddedContact
