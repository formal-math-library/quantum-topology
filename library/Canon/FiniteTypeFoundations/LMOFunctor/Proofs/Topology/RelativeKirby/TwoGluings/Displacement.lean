/-
Moving the cores of one surgery off the link of another.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position

/-!
# Moving cores with given support

The cores of a surgery gluing are moved by a diffeomorphism fixed on a given compact part of the
image of the exterior to come from space off the link of a second gluing.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_displaced`
-/

open Set Function
open Canon (toSphereThree ManifoldOrientation IsOrientationPreserving)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- **The cores of the first surgery are moved off the second link, fixing a compact set of the
exterior.** -/
theorem exists_displaced {M : Canon.ClosedOrientedManifold 3} {F F₂ : Canon.Link}
    {τ : Fin F.numComponents → ℝ × ℂ → E} {ψ : Canon.SphereThree → M.carrier}
    {σ : Fin F.numComponents → ℝ × ℂ → M.carrier}
    {τ₂ : Fin F₂.numComponents → ℝ × ℂ → E} {ψ₂ : Canon.SphereThree → M.carrier}
    {σ₂ : Fin F₂.numComponents → ℝ × ℂ → M.carrier}
    (g : F.IsSurgeryGluing M.orientation τ ψ σ) (g₂ : F₂.IsSurgeryGluing M.orientation τ₂ ψ₂ σ₂)
    {X : Set M.carrier} (hX : IsCompact X) (hXF : X ⊆ ψ '' F.sphereImageᶜ) :
    ∃ f : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier,
      IsOrientationPreserving M.orientation M.orientation f ∧ (∀ x ∈ X, f x = x) ∧
      ∀ i t, ∃ x ∉ F₂.image, ψ₂ (toSphereThree x) = f (σ i (t, 0)) := by
  let k : Option (Fin F₂.numComponents) → ℝ → M.carrier := fun o =>
    o.elim (fun _ => ψ₂ Canon.SphereThree.northPole) fun i t => σ₂ i (t, 0)
  have hk : ∀ o, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k o) := by
    rintro (_ | i)
    · exact contMDiff_const
    · exact (g₂.isSurgeryExchange.target_tubes.isLocalDiffeomorph i).contMDiff.comp
        (contMDiff_id.prodMk_space contMDiff_const)
  have hper : ∀ o, Periodic (k o) 1 := by
    rintro (_ | i) t
    · rfl
    · exact g₂.solid_periodic i t 0
  have hK : IsCompact (⋃ o, range (k o)) :=
    isCompact_iUnion fun o => (hper o).compact_of_continuous one_ne_zero (hk o).continuous
  let γ : Fin F.numComponents → ℝ → M.carrier := fun i t => σ i (t, 0)
  obtain ⟨h, hh, hdis⟩ := Canon.exists_isIsotopicToIdIn_disjoint_curves hk hK.isClosed subset_rfl
    (γ := γ) (S := fun _ => Icc 0 1) (fun _ => isCompact_Icc) (fun _ => convex_Icc 0 1)
    (fun i => ((g.isSurgeryExchange.target_tubes.isLocalDiffeomorph i).contMDiff.comp
      (contMDiff_id.prodMk_space contMDiff_const)).contMDiffOn)
    (B := ∅) isCompact_empty (empty_disjoint _) hX.isClosed.isOpen_compl (fun i x => by
      rintro ⟨t, -, rfl⟩ hm
      exact g.core_notMem i t (hXF hm))
  obtain ⟨f, rfl⟩ := hh.exists_diffeomorph
  refine ⟨f, hh.isCompactlyIsotopicToId.isOrientationPreserving,
    fun x hx => hh.apply_of_notMem fun hc => hc hx, fun i t => ?_⟩
  obtain ⟨s, hs, e⟩ := Periodic.exists_mem_Ico₀ (f := fun t => σ i (t, 0))
    (fun t => g.solid_periodic i t 0) one_pos t
  have hmem : f (σ i (t, 0)) ∈ f '' (∅ ∪ ⋃ i, γ i '' Icc 0 1) :=
    mem_image_of_mem _ (.inr (mem_iUnion.2 ⟨i, s, Ico_subset_Icc_self hs, e.symm⟩))
  refine g₂.exists_spatial_eq (fun e' => disjoint_left.1 hdis hmem ?_) fun j u e' =>
    disjoint_left.1 hdis hmem ?_
  · exact mem_iUnion.2 ⟨none, 0, e'.symm⟩
  · exact mem_iUnion.2 ⟨some j, u, e'⟩

end FiniteTypeFoundations.RelativeKirby

end
