/-
The product of the two-sphere and the circle has no corrected count of representations.
-/
import Canon.Casson.Walker.CorrectedCount
import Canon.Lemmas.Casson.CliffordSplitting
import Canon.Lemmas.Casson.MarkingOfChart
import Canon.Lemmas.HeegaardFloer.SphereCircleModel
import Canon.Lemmas.Manifold3.HeegaardSphereCircle
import Canon.Lemmas.Walker.Marking.Homology

/-!
# No corrected count for an infinite first homology group

If a map from a closed 3-manifold to the circle winds loops of the first handlebody of a Heegaard
splitting around the circle, the splitting has no marking, since its homology matrix would be
singular.  So Walker's invariant has no value there.  The projection of the product of the
two-sphere and the circle to the circle is such a map.

## Main results

* `ComparisonTheorems.Walker.not_isCorrectedCount_of_winding_ne_one`: the general criterion.
* `ComparisonTheorems.Walker.not_isCorrectedCount_sphereCircle`: the product of the two-sphere and the
  circle.
-/

open Set Metric
open scoped Manifold ContDiff
open Casson.IsCassonOrientation Casson.CliffordSplitting

noncomputable section

namespace ComparisonTheorems.Walker

/-- If a map to the circle winds some loop at each point of the first handlebody around the circle,
there is no corrected count. -/
theorem not_isCorrectedCount_of_winding_ne_one {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {g : ℕ} {W₁ W₂ : Set M}
    (hs : Manifold3.IsHeegaardSplitting g W₁ W₂) (f : C(M, Circle))
    (hf : ∀ x : W₁, winding (f.comp (ContinuousMap.restrict W₁ (.id M))) x ≠ 1) (v : ℝ) :
    ¬ IsCorrectedCount o hs v := by
  rintro ⟨x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, Φ, ⟨-, -, -, hm⟩, -⟩
  let i₁ : C(W₁, M) := ContinuousMap.restrict W₁ (.id M)
  let i₂ : C(W₂, M) := ContinuousMap.restrict W₂ (.id M)
  let k₁ : C(puncturedSurface W₁ W₂ ψ, W₁) := ⟨inclusion fun _ hy => hy.1.1, by fun_prop⟩
  let k₂ : C(puncturedSurface W₁ W₂ ψ, W₂) := ⟨inclusion fun _ hy => hy.1.2, by fun_prop⟩
  have key : ∀ z, winding (f.comp i₁) (k₁ ⟨x₀, hψ⟩) (FundamentalGroup.map k₁ ⟨x₀, hψ⟩ z) =
      winding (f.comp i₂) (k₂ ⟨x₀, hψ⟩) (FundamentalGroup.map k₂ ⟨x₀, hψ⟩ z) := fun z => by
    rw [winding_map, winding_map]
    exact winding_congr (ContinuousMap.ext fun _ => rfl) _ _
  exact hf ⟨x₀, hx₀.1⟩ (eq_one_of_isPositiveBasis hm key)

/-- A map to the circle winds a loop at each point of a section around the circle. -/
theorem winding_ne_one_of_section {X : Type*} [TopologicalSpace X] {r : C(X, Circle)}
    {s : C(Circle, X)} (h : r.comp s = .id Circle) (z : Circle) : winding r (s z) ≠ 1 := by
  intro h₁
  obtain ⟨α, hα⟩ := (Circle.fundamentalGroupEquiv z).surjective (Multiplicative.ofAdd 1)
  have h₂ := winding_map r s z α
  rw [h₁, winding_congr h, winding, MonoidHom.comp_apply, FundamentalGroup.map_id_apply] at h₂
  exact one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd (hα.symm.trans h₂.symm))

attribute [local instance] HeegaardFloer.SphereCircleModel.fact_finrank
  HeegaardFloer.SphereCircleModel.chartedSpace HeegaardFloer.SphereCircleModel.isManifold

/-- The product of the two-sphere and the circle, whose first homology group is infinite, has no
corrected count. -/
theorem not_isCorrectedCount_sphereCircle
    (o : Manifold.Orientation (𝓡 3) HeegaardFloer.SphereCircleModel.Space) (v : ℝ) :
    ¬ IsCorrectedCount o Manifold3.isHeegaardSplitting_sphereCircle v := by
  refine not_isCorrectedCount_of_winding_ne_one o _ ContinuousMap.snd (fun x => ?_) v
  let s : C(Circle, {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
      (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}) := ⟨fun w => ⟨(x.1.1, w), x.2⟩, by fun_prop⟩
  have h := winding_ne_one_of_section (r := ContinuousMap.snd.comp (ContinuousMap.restrict _
    (.id _))) (s := s) (ContinuousMap.ext fun _ => rfl) x.1.2
  exact h

end ComparisonTheorems.Walker

end
