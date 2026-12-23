/-
Cobordisms that are changed inside the cylinder.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.PlaneImplant
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.LocalInstance

/-!
# Changing cobordisms inside the cylinder

A cobordism of the solid cylinder may be changed inside a compact part of the open cylinder, and an
isotopy with compact support there does not change its class in Bar-Natan's category.

## Main results

* `RefinedNotions.EmbeddedLocal.isCobordism_change`: a cobordism that is changed inside the cylinder.
* `RefinedNotions.EmbeddedLocal.IsotopicIn.boundaryIsotopic`: an isotopy inside the cylinder is one that
  preserves its boundary.
-/

open Set Function Metric Manifold BarNatan FurtherNotions.AnnularCobordism
open BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
open ComparisonTheorems.WehrliEmbedded (interior_solidCylinder localTheory EmbeddedCobEll.of)
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {B S S' : Set ℂ} {C C' F K M : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ}

/-- A cobordism may be changed inside compact parts of the open cylinder. -/
theorem isCobordism_change (h : IsCobordism B S' S C) (hv : IsVertical C) (hF : IsClosed F)
    (hs : ∀ p ∈ F ∩ interior solidCylinder, IsSurfaceAt F p) (hK : IsCompact K)
    (hKΩ : K ⊆ interior solidCylinder) (hFC : ∀ p ∉ K, p ∈ F ↔ p ∈ C) :
    IsCobordism B S' S F ∧ IsVertical F := by
  obtain ⟨W, hW, -⟩ := (localTheory (EmbeddedCobEll.of S' h.1) (EmbeddedCobEll.of S h.2.1)
    ).exists_change ⟨C, ∅, h, hv, finite_empty, empty_subset _⟩ (F := F) (P := ∅) hF
    (fun p hp hp' => hs p ⟨hp, hp'⟩) hK hKΩ hFC finite_empty (empty_subset _)
  exact ⟨hW ▸ W.isCobordism, hW ▸ W.isVertical⟩

/-- An isotopy with compact support in the open cylinder preserves the boundary of the cylinder. -/
theorem IsotopicIn.boundaryIsotopic (h : IsotopicIn (interior solidCylinder) C C') :
    BoundaryIsotopic C C' := by
  obtain ⟨Θ, hΘ, h⟩ := h
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨-, -, -, K, hK, hKΩ, hid⟩ := id hΘ
  obtain ⟨ε, hε, hεK⟩ := hK.exists_forall_le' (f := fun p : ℂ × ℝ => min p.2 (1 - p.2))
    (by fun_prop) (a := 0) fun p hp => by
      have h := hKΩ hp
      rw [interior_solidCylinder] at h
      exact lt_min h.2.1 (sub_pos.2 h.2.2)
  have hm : ∀ {Φ : ℝ → ℂ × ℝ → ℂ × ℝ}, IsSupportedFamily (interior solidCylinder) Φ → ∀ s,
      MapsTo (Φ s) solidCylinder solidCylinder := fun {Φ} hΦ s p hp => by
    by_cases hp' : p ∈ interior solidCylinder
    · exact interior_subset (hΦ.mapsTo s hp')
    · rwa [hΦ.eq_of_notMem s hp']
  have hw : ∀ {p : ℂ × ℝ}, ‖p.1‖ = 1 → p ∉ interior solidCylinder := fun {p} hp h => by
    rw [interior_solidCylinder] at h
    exact (mem_ball_zero_iff.1 h.1).ne hp
  refine ⟨Θ, ε, hε, hΘ.1.contDiffOn, fun s _ => ⟨Θ' s, (hΘ'.contDiff s).contDiffOn, hm hΘ s,
    hm hΘ' s, fun p _ => ⟨(hinv s p).1, (hinv s p).2, fun hp => ?_, fun hp => hid s p fun hpK => ?_⟩⟩,
    fun p _ => hΘ.2.1 p, ?_⟩
  · rw [hΘ.eq_of_notMem s (hw hp), hΘ'.eq_of_notMem s (hw hp)]
    exact ⟨rfl, rfl⟩
  · have h1 := le_min_iff.1 (hεK p hpK)
    rcases hp with hp | hp <;> linarith [h1.1, h1.2]
  · ext q
    obtain ⟨p, rfl⟩ := (hΘ.bijective 1).2 q
    rw [(hΘ.bijective 1).1.mem_set_image, h]

end RefinedNotions.EmbeddedLocal
