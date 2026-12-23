/-
Homeomorphisms of disoriented surfaces from homeomorphisms of the surfaces cut open.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.CutParts
import Canon.Lemmas.TopologicalFour.Skyscraper.Pattern.MappingTorus

/-!
# Descent of homeomorphisms

A homeomorphism between two disoriented surfaces cut open, which respects the sides of the seams and
the ends, is glued to a homeomorphism of the surfaces.

## Main result

* `ClarkMorrisonWalker.SmoothCobordism.Cut.exists_isRelHomeomorph`.
-/

open Set Filter Function Topology Module Manifold Sum
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism.Cut

open OpenClosedTFT

variable {S T : DisorientedSmoothing} {M M' : SmoothCobordism S T}

/-- **Descent.**  A homeomorphism of two disoriented surfaces cut open, which respects the sides of
the seams, the ends and the dots, is glued to one of the surfaces. -/
theorem exists_isRelHomeomorph (C : M.Cut) (C' : M'.Cut) (eA : C.Arc ≃ C'.Arc)
    (eL : C.Loop ≃ C'.Loop) (ψ : C.surface.carrier ≃ₜ C'.surface.carrier)
    (hi : ∀ a b s, ψ (C.surface.intervalEnd (a, b) s) = C'.surface.intervalEnd (eA a, b) s)
    (hl : ∀ l b z,
      ψ (C.surface.circleEnd (inl (l, b)) z) = C'.surface.circleEnd (inl (eL l, b)) z)
    (hc : ∀ c z, ψ (C.surface.circleEnd (inr c) z) = C'.surface.circleEnd (inr c) z)
    (hf : ∀ i s, ψ (C.freeCollar i (halfLineMk 0, s)) = C'.freeCollar i (halfLineMk 0, s))
    (hd : ∀ x h h', M'.dots (M'.region (C'.glue (ψ x)) h') = M.dots (M.region (C.glue x) h)) :
    ∃ f, M.IsRelHomeomorph M' f ∧ ∀ x, f (C.glue x) = C'.glue (ψ x) := by
  have hi' : ∀ {x a b s}, ψ x = C'.surface.intervalEnd (eA a, b) s →
      x = C.surface.intervalEnd (a, b) s := fun h => ψ.injective (h.trans (hi _ _ _).symm)
  have hl' : ∀ {x l b z}, ψ x = C'.surface.circleEnd (inl (eL l, b)) z →
      x = C.surface.circleEnd (inl (l, b)) z := fun h => ψ.injective (h.trans (hl _ _ _).symm)
  have hfib : ∀ x y, C.glue x = C.glue y ↔ C'.glue (ψ x) = C'.glue (ψ y) := by
    refine fun x y => ⟨fun h => ?_, fun h => ?_⟩
    · rcases C.eq_or_of_glue_eq x y h with rfl | ⟨a, b, s, rfl, rfl⟩ | ⟨l, b, z, rfl, rfl⟩
      · rfl
      · rw [hi, hi, C'.glue_arc]
      · rw [hl, hl, C'.glue_loop]
    · rcases C'.eq_or_of_glue_eq _ _ h with h | ⟨a, b, s, h1, h2⟩ | ⟨l, b, z, h1, h2⟩
      · rw [ψ.injective h]
      · obtain ⟨a, rfl⟩ := eA.surjective a
        rw [hi' h1, hi' h2, C.glue_arc]
      · obtain ⟨l, rfl⟩ := eL.surjective l
        rw [hl' h1, hl' h2, C.glue_loop]
  have hseam : ∀ x, C'.glue (ψ x) ∈ M'.seam ↔ C.glue x ∈ M.seam := by
    refine fun x => ⟨fun h => ?_, fun h => ?_⟩
    · rcases (C'.glue_mem_seam_iff _).1 h with ⟨a, b, s, h1⟩ | ⟨l, b, z, h1⟩
      · obtain ⟨a, rfl⟩ := eA.surjective a
        exact (C.glue_mem_seam_iff x).2 (.inl ⟨a, b, s, hi' h1⟩)
      · obtain ⟨l, rfl⟩ := eL.surjective l
        exact (C.glue_mem_seam_iff x).2 (.inr ⟨l, b, z, hl' h1⟩)
    · rcases (C.glue_mem_seam_iff x).1 h with ⟨a, b, s, rfl⟩ | ⟨l, b, z, rfl⟩
      · exact hi a b s ▸ C'.glue_intervalEnd_mem_seam _ s
      · exact hl l b z ▸ C'.glue_circleEnd_mem_seam _ z
  obtain ⟨f, hfg⟩ := TopologicalFour.Skyscraper.exists_homeomorph_of_fibres_eq C.continuous_glue
    (C'.continuous_glue.comp ψ.continuous) C.surjective_glue
    (C'.surjective_glue.comp ψ.surjective) hfib
  replace hfg : ∀ x, f (C.glue x) = C'.glue (ψ x) := hfg
  refine ⟨f, ⟨fun c z => ?_, fun i t ht => ?_, fun y => ?_, fun y φ φ' hφ hφ' => ?_,
    fun y h h' => ?_⟩, hfg⟩
  · have h1 := C.glue_circle c (if c.isRight then z⁻¹ else z)
    have h2 := C'.glue_circle c (if c.isRight then z⁻¹ else z)
    have h3 : (if c.isRight then (if c.isRight then z⁻¹ else z)⁻¹
        else if c.isRight then z⁻¹ else z) = z := by split_ifs <;> simp
    rw [h3] at h1 h2
    rw [← h1, ← h2, hfg, hc]
  · have h1 := C.glue_freeCollar_zero i ⟨t, ht⟩
    have h2 := C'.glue_freeCollar_zero i ⟨t, ht⟩
    exact (congrArg f h1).symm.trans ((hfg _).trans ((congrArg C'.glue (hf i _)).trans h2))
  · obtain ⟨x, rfl⟩ := C.surjective_glue y
    rw [hfg, hseam]
  · have key : ∀ x, C.glue x = y → ∀ᶠ z in 𝓝 x, 0 < φ' (f (C.glue z)) ↔ 0 < φ (C.glue z) := by
      rintro x rfl
      rw [hfg] at hφ'
      obtain ⟨b, h1, h2⟩ : ∃ b : Bool,
          (∀ᶠ z in 𝓝 x, C.glue z ∉ M.seam → (0 < φ (C.glue z) ↔ b = true)) ∧
            ∀ᶠ z in 𝓝 (ψ x), C'.glue z ∉ M'.seam → (0 < φ' (C'.glue z) ↔ b = true) := by
        rcases (C.glue_mem_seam_iff x).1 hφ.mem_seam with ⟨a, b, s, rfl⟩ | ⟨l, b, z, rfl⟩
        · rw [hi] at hφ' ⊢
          exact ⟨b, C.side_arc a b s φ hφ, C'.side_arc _ b s φ' hφ'⟩
        · rw [hl] at hφ' ⊢
          exact ⟨b, C.side_loop l b z φ hφ, C'.side_loop _ b z φ' hφ'⟩
      filter_upwards [h1, ψ.continuous.continuousAt.eventually h2,
        C.continuous_glue.continuousAt.eventually hφ.eq_zero_iff,
        (C'.continuous_glue.comp ψ.continuous).continuousAt.eventually hφ'.eq_zero_iff]
        with z h1 h2 h3 h4
      rw [hfg]
      by_cases hz : C.glue z ∈ M.seam
      · rw [h3.2 hz, show φ' (C'.glue (ψ z)) = 0 from h4.2 ((hseam z).2 hz)]
      · rw [h1 hz, h2 fun h => hz ((hseam z).1 h)]
    filter_upwards [C.continuous_glue.isClosedMap.eventually_nhds_fiber y key] with w hw
    obtain ⟨z, rfl⟩ := C.surjective_glue w
    exact hw z rfl
  · obtain ⟨x, rfl⟩ := C.surjective_glue y
    have h1 := hd x h (hfg x ▸ h')
    simp only [hfg]
    exact h1

end ClarkMorrisonWalker.SmoothCobordism.Cut
