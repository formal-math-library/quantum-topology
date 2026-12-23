/-
Systems of meridians of a handlebody in the 3-sphere do not link.
-/
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.SurfaceTube
import Canon.WRT.SkeinHermitianForm.MeridianLink

/-!
# Meridian links have linking matrix zero

## Main statement

* `ComparisonTheorems.SkeinHermitianForm.IsMeridianLink.linkingMatrix_eq_zero`: a system of meridians with
  the framing of the surface has linking matrix zero.
-/

open scoped Manifold ContDiff
open Metric Set WRT

namespace ComparisonTheorems.SkeinHermitianForm

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- **The linking matrix of a system of meridians**, with the framing of the Heegaard surface on the
diagonal, is zero. -/
theorem IsMeridianLink.linkingMatrix_eq_zero {s : HeegaardSplitting oF g}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) g}
    (h : IsMeridianLink s L) : L.toLink.linkingMatrix L.framing = 0 := by
  obtain ⟨γ, T, ⟨-, -, -, hγ⟩, hT, h⟩ := h
  have hr : ∀ i, range (L.toLink i) ⊆ range fun x => s.bicollar (x, 0) := fun i => by
    rw [(h i).1]
    exact image_subset_range _ _
  ext i j
  obtain ⟨D, hD, hu, hDi, hDj⟩ := hγ j
  rw [← (h j).1] at hDj
  by_cases hij : i = j
  · subst hij
    have key : (T.corePair i).sphereLinkingNumber 1 0 = 0 := by
      have e : range (T.corePair i 0) = range (L.toLink i) :=
        congrArg range (funext fun t => T.corePair_zero i t)
      refine sphereLinkingNumber_eq_zero_of_lower s _ one_ne_zero ?_ (e ▸ hr i) hD hu hDi
        (hDj.trans e.symm)
      rintro _ ⟨t, rfl⟩
      simpa [Knot.Tube.corePair] using (h i).2 t 1 (by norm_num)
    rw [Knot.Link.sphereLinkingNumber_symm, hT i] at key
    simpa [Knot.Link.linkingMatrix] using key
  · simpa [Knot.Link.linkingMatrix, hij] using
      sphereLinkingNumber_eq_zero_of_lower s L.toLink hij (hr i) (hr j) hD hu hDi hDj

end ComparisonTheorems.SkeinHermitianForm
