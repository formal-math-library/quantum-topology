/-
Coboundary operators on spaces of functionals, in terms of the images of functionals.
-/
import Canon.FieldTheoryResults.BVBFV.CoboundaryOperator

/-!
# Coboundary operators and images of functionals

The image of a functional with Laurent series as values under an operator on series in the vertex
variable is unique if it exists.  So an operator is a coboundary operator on a space of functionals
exactly when every functional in the space has an image there, the image depends linearly on the
functional and has the image zero, and it has the next degree.

## Main results

* `FieldTheoryResults.BVBFV.isCoboundaryOperator_iff`
-/

open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {G : GradedSpace.{0}} {T : (List G.Point → StateRing) → List G.Point → StateRing}

/-- **Coboundary operators** are the operators that map the space `H` to itself, are linear over
Laurent series there, square to zero and raise the degree by one. -/
theorem isCoboundaryOperator_iff
    (H : Submodule (LaurentSeries ℂ) (List G.Point → LaurentSeries ℂ)) :
    IsCoboundaryOperator T H ↔
      (∀ F ∈ H, ∃ F' ∈ H, IsFormalImage T F F' ∧ IsFormalImage T F' 0 ∧
        ∀ m, HasDegree m F → HasDegree (m + 1) F') ∧
      ∀ F₁ ∈ H, ∀ F₂ ∈ H, ∀ F₁' F₂' (c : LaurentSeries ℂ), IsFormalImage T F₁ F₁' →
        IsFormalImage T F₂ F₂' → IsFormalImage T (c • F₁ + F₂) (c • F₁' + F₂') := by
  have unique {F F' F'' : List G.Point → LaurentSeries ℂ} (h' : IsFormalImage T F F')
      (h'' : IsFormalImage T F F'') : F' = F'' :=
    funext fun l => HahnSeries.ext (funext fun e => (h' l e).2.trans (h'' l e).2.symm)
  constructor
  · rintro ⟨L, hL, hs, hd⟩
    have h (F : H) : IsFormalImage T (L F) (0 : List G.Point → LaurentSeries ℂ) := by
      have h := hL (L F)
      rwa [show L (L F) = 0 from LinearMap.congr_fun hs F] at h
    refine ⟨fun F hF => ⟨L ⟨F, hF⟩, (L ⟨F, hF⟩).2, hL ⟨F, hF⟩, h ⟨F, hF⟩, fun m => hd m ⟨F, hF⟩⟩,
      fun F₁ hF₁ F₂ hF₂ F₁' F₂' c h₁ h₂ => ?_⟩
    rw [unique h₁ (hL ⟨F₁, hF₁⟩), unique h₂ (hL ⟨F₂, hF₂⟩)]
    have h := hL (c • ⟨F₁, hF₁⟩ + ⟨F₂, hF₂⟩)
    rwa [map_add, map_smul] at h
  · rintro ⟨h, hl⟩
    choose! L hLH hL hL0 hd using h
    refine ⟨⟨⟨fun F => ⟨L F, hLH F F.2⟩, fun F₁ F₂ => ?_⟩, fun c F => ?_⟩, fun F => hL F F.2,
      LinearMap.ext fun F => ?_, fun m F => hd F F.2 m⟩
    · refine Subtype.ext (unique (hL _ (F₁ + F₂).2) ?_)
      simpa using hl F₁ F₁.2 F₂ F₂.2 _ _ 1 (hL F₁ F₁.2) (hL F₂ F₂.2)
    · refine Subtype.ext (unique (hL _ (c • F).2) ?_)
      have h0 : IsFormalImage T (0 : List G.Point → LaurentSeries ℂ) 0 := by
        simpa using hl F F.2 F F.2 _ _ (-1) (hL F F.2) (hL F F.2)
      simpa using hl F F.2 0 H.zero_mem _ _ c (hL F F.2) h0
    · exact Subtype.ext (unique (hL _ (hLH F F.2)) (hL0 F F.2))

end FieldTheoryResults.BVBFV
