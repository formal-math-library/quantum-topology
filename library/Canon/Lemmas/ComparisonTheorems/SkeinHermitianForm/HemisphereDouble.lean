/-
The double of a hemisphere of the 3-sphere.
-/
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.EquatorReflection
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.HandlebodyDouble
import Canon.Lemmas.WRT.SphereSplitting

/-!
# The double of a ball

The 3-sphere is the double of each of its hemispheres, the second copy being the mirror image of the
first in the equator.

## Main result

* `ComparisonTheorems.SkeinHermitianForm.isDouble_hemisphere`: the 3-sphere is the double of a hemisphere.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open BordismB Function Metric Set WRT

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g}
  {S : ClosedOrientedManifold 2} {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.carrier}
  {H : BordismB (ClosedOrientedManifold.empty 2) S}
  {j : H.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The 3-sphere is the double of the hemisphere around `-v`. -/
theorem isDouble_hemisphere (hl : s.lower = Hemisphere.lower v) (hu : s.upper = Hemisphere.upper v)
    (hj : FurtherNotions.IsFirstHandlebody s e H j) :
    Manifold.IsDouble H.orientation s.orientation j (equatorReflection v ∘ j) := by
  have hb := mem_boundary_iff hj
  obtain ⟨-, hjs, hji, hjo, hjr, -⟩ := hj
  rw [hl] at hb
  rw [hu] at hjr
  have hs := contMDiff_equatorReflection v
  have hi := involutive_equatorReflection v
  have hh := inner_equatorReflection v
  have hle (w : H.carrier) :
      ⟪(j w : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ ≤ 0 :=
    not_lt.1 (hjr.le (mem_range_self w))
  have hr : s.orientation.Reverses s.orientation (equatorReflection v) := by
    rcases Manifold.eq_sphereOrientation_or_eq_neg 3 (by norm_num) s.orientation with h | h <;>
      rw [h]
    exacts [reverses_equatorReflection v,
      Manifold.Orientation.preserves_neg_neg_iff.2 (reverses_equatorReflection v)]
  refine ⟨⟨hjs.continuous.isClosedEmbedding hji,
    (hs.comp hjs).continuous.isClosedEmbedding (hi.injective.comp hji), ?_, fun x y => ?_⟩, hjo,
    fun x => (hr _).comp (hjo x) (hs.mdifferentiable (by simp) _)
      (hjs.mdifferentiable (by simp) _)⟩
  · refine eq_univ_of_forall fun z => ?_
    rcases le_or_gt ⟪(z : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ 0 with hz | hz
    · exact Or.inl (hjr.ge (not_lt.2 hz))
    · obtain ⟨w, hw⟩ := hjr.ge (show equatorReflection v z ∈ _ from
        not_lt.2 ((hh z).trans_le (neg_nonpos.2 hz.le)))
      exact Or.inr ⟨w, (congrArg _ hw).trans (hi z)⟩
  · rw [hb]
    constructor
    · intro h
      have h1 := (congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ⟪(z : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫) h).trans (hh (j y))
      have h2 : ⟪(j y : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ = 0 :=
        le_antisymm (hle y) (neg_nonpos.1 (h1.symm.trans_le (hle x)))
      exact ⟨hji (h.trans (equatorReflection_eq_self h2)),
        fun h3 => (h1.trans (neg_eq_zero.2 h2)).not_lt h3⟩
    · rintro ⟨rfl, h⟩
      exact (equatorReflection_eq_self (le_antisymm (hle x) (not_lt.1 h))).symm

end ComparisonTheorems.SkeinHermitianForm
