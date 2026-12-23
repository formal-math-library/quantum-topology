import Canon.NormalSurface.Gluing

/-!
# Normal isotopy is an equivalence

Two subsets of a gluing of tetrahedra are normally isotopic if an isotopy that preserves every
simplex carries one to the other.  This is an equivalence relation.
-/

open Set unitInterval

namespace TetrahedralGluing.Checks

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- **Normal isotopy is an equivalence relation.** -/
theorem equivalence_isNormallyIsotopic : Equivalence g.IsNormallyIsotopic where
  refl S := ⟨fun _ => .refl _, continuous_snd, fun _ => rfl, image_id S, fun _ _ _ => image_id _⟩
  symm := by
    rintro S _ ⟨H, hc, h0, rfl, hF⟩
    refine ⟨fun s => (H 1).symm.trans (H (σ s)), ?_, by simp, ?_, fun s t F => ?_⟩
    · exact hc.comp ((continuous_symm.comp continuous_fst).prodMk
        ((H 1).symm.continuous.comp continuous_snd))
    · simp [image_image, h0]
    · conv_lhs => rw [← hF 1 t F, image_image]
      simpa using hF (σ s) t F
  trans := by
    rintro S _ _ ⟨H, hc, h0, rfl, hF⟩ ⟨K, hc', h0', rfl, hF'⟩
    refine ⟨fun s => (H s).trans (K s), hc'.comp (continuous_fst.prodMk hc), by simp [h0, h0'],
      image_comp (K 1) (H 1) S, fun s t F => (image_comp (K s) (H s) _).trans ?_⟩
    rw [hF, hF']

end TetrahedralGluing.Checks
