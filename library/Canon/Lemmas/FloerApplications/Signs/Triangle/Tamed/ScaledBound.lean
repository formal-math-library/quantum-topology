/-
The bound along the scaling of a tamed family.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Settle

/-!
# The scalings of a tamed family are bounded

The scalings of one tamed family, read in the frame of a representative, are continuous in the
scaling and the point together and settle at the three ends uniformly, so one number bounds all
of them on the triangle.

## Main results

* `FarFloer.Signs.IsTamedTriangleFamily.exists_bound_scaled`: the bound.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint IsOverTriangle)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {r : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

namespace IsTamedTriangleFamily

/-- The scalings read in one frame are continuous in the scaling and the point together. -/
theorem continuousOn_frameStructure_scaled (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K ψ) :
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) =>
      ContactIndependence.frameStructure r (scaledFamily a.1 K) a.2)
      (Icc 0 1 ×ˢ triangleStrip) :=
  (continuousOn_frameStructure_scaledFamily (r := fun _ => r) (K := fun _ => K)
    (fun _ _ => ⟨hK, hr⟩)
    (fun x₀ => (hK.contDiffOn x₀).continuousOn.comp continuous_snd.continuousOn fun a ha => ha.2)
    (hK.isContinuousTriangleFamily_const hr)).comp
    (f := fun a : ℝ × (ℝ × ℝ) => (((0 : ℝ), a.1), a.2)) (by fun_prop)
    fun a ha => ⟨⟨left_mem_Icc.2 zero_le_one, ha.1⟩, ha.2⟩

/-- **The bound along the scaling.**  One number bounds the scalings in the frame on the
triangle. -/
theorem exists_bound_scaled (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K ψ) :
    ∃ C, 0 ≤ C ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ triangleStrip,
      ‖ContactIndependence.frameStructure r (scaledFamily τ K) p‖ ≤ C := by
  have hf := hK.continuousOn_frameStructure_scaled hr
  obtain ⟨hs, hc⟩ := hK.hasUniformStructure_scaledFamily hr
  have hside : ∀ σ : ℤˣ, ∃ M R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ strip,
      R ≤ ((σ : ℤ) : ℝ) * q.2 →
        ‖ContactIndependence.frameStructure r (scaledFamily τ K) q‖ ≤ M := fun σ => by
    refine exists_bound_of_settling isCompact_Icc (fun t ht => hf.comp
      (f := fun a : ℝ × ℝ => (a.1, (a.2, t))) (by fun_prop) fun a ha =>
        ⟨ha.1, ⟨ha.2, mem_univ _⟩, fun h => ?_⟩) (hs σ)
    rw [show t = 0 from congrArg Prod.snd (mem_singleton_iff.1 h), mul_zero] at ht
    linarith
  obtain ⟨M₁, R₁, h₁⟩ := hside 1
  obtain ⟨M₂, R₂, h₂⟩ := hside (-1)
  obtain ⟨M₃, R₃, h₃⟩ := exists_bound_of_settling (σ := -1) isCompact_Icc
    (f := fun τ q => ContactIndependence.frameStructure r (scaledFamily τ K) (cornerPoint q))
    (fun t ht => by
      have ht' : t < 0 := by simp at ht; linarith
      exact hf.comp (f := fun a : ℝ × ℝ => (a.1, cornerPoint (a.2, t)))
        (continuous_fst.continuousOn.prodMk
          (contDiffOn_cornerPoint.continuousOn.comp (by fun_prop) fun a _ => ht'))
        fun a ha =>
          ⟨ha.1, (cornerPoint_mem (show (a.2, t) ∈ strip from ⟨ha.2, mem_univ _⟩) ht').1⟩) hc
  obtain ⟨E, hE, hEs, hcases⟩ := triangle_cases (max R₁ (max R₂ R₃))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod hE).exists_bound_of_continuousOn
    (hf.mono (prod_mono Subset.rfl hEs))
  refine ⟨max (max |M₀| M₁) (max M₂ M₃), (abs_nonneg M₀).trans
    ((le_max_left _ _).trans (le_max_left _ _)), fun τ hτ p hp => ?_⟩
  rcases hcases p hp with h | h | ⟨q, hq, -, hqR, rfl⟩
  · exact ((hM₀ (τ, p) ⟨hτ, h⟩).trans (le_abs_self _)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · rcases le_abs.1 h with h' | h'
    · exact (h₁ τ hτ p hp.1 (by simpa using (le_max_left _ _).trans h')).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · exact (h₂ τ hτ p hp.1 (by
        simpa using ((le_max_left _ _).trans (le_max_right _ _)).trans h')).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h₃ τ hτ q hq (by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      linarith [((le_max_right R₂ R₃).trans (le_max_right R₁ _))])).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end IsTamedTriangleFamily

end FarFloer.Signs

end
