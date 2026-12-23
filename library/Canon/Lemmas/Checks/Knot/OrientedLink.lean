/-
Oriented links are subsets of space with a direction on each component, up to ambient
diffeomorphisms.
-/
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Knot.OrientedImage

/-!
# Equivalence of oriented links

An oriented link is the image of a parametrized link together with a direction on each component,
and two such links are equivalent if an orientation-preserving diffeomorphism of space carries one
to the other, directions included.  The library parametrizes links and allows relabellings and
isotopies.  For links of `ℝ³`, and of every finite-dimensional space, the two relations agree.

## Main result

* `Checks.OrientedLink.equivalent_iff_exists_image_eq`
-/

open Knot
open scoped Manifold ContDiff

namespace Checks.OrientedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- **Oriented links as subsets of space with directions.** Two links are equivalent as oriented
links exactly when some orientation-preserving diffeomorphism `Φ` of the space maps the one subset
onto the other and respects the directions: every component of `L'` has a point where its velocity
is a positive multiple of the image under `Φ` of the velocity of `L`. -/
theorem equivalent_iff_exists_image_eq {L L' : Link 𝓘(ℝ, E) E n} :
    L.Equivalent L' ↔ ∃ Φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (∀ x, 0 < (fderiv ℝ Φ x).det) ∧ Φ '' L.carrier = L'.carrier ∧
        ∀ i, ∃ j s t, L' i s = Φ (L j t) ∧
          ∃ c : ℝ, 0 < c ∧ deriv (L' i) s = c • fderiv ℝ Φ (L j t) (deriv (L j) t) := by
  have hderiv (Φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (j : Fin n) (t : ℝ) :
      deriv (L.mapDiffeo Φ j) t = fderiv ℝ Φ (L j t) (deriv (L j) t) :=
    ((Φ.contMDiff_toFun.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((L.contDiff j).differentiable (by simp) t).hasDerivAt).deriv
  constructor
  · rintro ⟨σ, h⟩
    obtain ⟨Φ, hΦ, rfl⟩ := h.exists_mapDiffeo
    refine ⟨Φ, hΦ, by simp [Link.carrier_mapDiffeo], fun i => ⟨σ i, 0, 0, rfl, 1, one_pos, ?_⟩⟩
    rw [one_smul, ← hderiv Φ (σ i) 0]
    rfl
  · rintro ⟨Φ, hΦ, h, hdir⟩
    refine (Link.isotopic_mapDiffeo_of_det_pos L Φ hΦ).symm.equivalent.trans
      (Link.equivalent_of_carrier_eq _ _ ((L.carrier_mapDiffeo Φ).trans h) fun i => ?_)
    obtain ⟨j, s, t, hst, c, hc, hd⟩ := hdir i
    exact ⟨j, s, t, hst, c, hc, by rw [hderiv, hd]⟩

end Checks.OrientedLink
