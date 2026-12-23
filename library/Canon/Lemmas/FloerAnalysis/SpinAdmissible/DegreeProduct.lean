import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.SeibergWitten.TuraevClass
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The degree of a product

* `FloerAnalysis.SpinAdmissible.degree_mul`: the degree of `(θ θ', n)` is the sum of those of `(θ,
  n)` and `(θ', n)`.
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory

noncomputable section

namespace FloerAnalysis.SpinAdmissible

open SeibergWitten

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {o : Manifold.Orientation (𝓡 3) M}

/-- The degree of `(θ θ', n)` is the sum of those of `(θ, n)` and `(θ', n)`. -/
theorem degree_mul (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {θ θ' : M → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ')
    (hθ1 : ∀ x, ‖θ x‖ = 1) (hθ'1 : ∀ x, ‖θ' x‖ = 1)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ x, u x ≠ 0) :
    IsTuraevClass.degree o he (fun x => θ x * θ' x) u =
      IsTuraevClass.degree o he θ u + IsTuraevClass.degree o he θ' u := by
  borelize M
  have hm : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => θ x * θ' x :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hθ.prodMk_space hθ')
  unfold IsTuraevClass.degree
  rw [integral_wedgeOne_angularForm_halfChernForm o he ho hm he u hu hu0,
    integral_wedgeOne_angularForm_halfChernForm o he ho hθ he u hu hu0,
    integral_wedgeOne_angularForm_halfChernForm o he ho hθ' he u hu hu0]
  have hn := contMDiff_direction he u hu hu0
  have hint : ∀ {F : M → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F →
      Integrable (fun x => ∑ k : Fin 3, angularForm (𝓡 3) F x (fun _ => e k x)
        * areaComponent e (direction he u) (k + 1) (k + 2) x) (frameVolume e) := by
    intro F hF
    have := isLocallyFiniteMeasure_frameVolume he
    exact (continuous_finsetSum _ fun k _ => (contMDiff_angularForm_frame he hF k).continuous.mul
      (contMDiff_areaComponent he hn _ _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : ∀ x, angularForm (𝓡 3) (fun y => θ y * θ' y) x =
      angularForm (𝓡 3) θ x + angularForm (𝓡 3) θ' x := fun x =>
    angularForm_mul (𝓡 3) ((hθ x).mdifferentiableAt (by simp))
      ((hθ' x).mdifferentiableAt (by simp)) (hθ1 x) (hθ'1 x)
  simp only [hsplit, ContinuousAlternatingMap.add_apply, add_mul, Finset.sum_add_distrib]
  rw [integral_add (hint hθ) (hint hθ'), mul_add]

end FloerAnalysis.SpinAdmissible
