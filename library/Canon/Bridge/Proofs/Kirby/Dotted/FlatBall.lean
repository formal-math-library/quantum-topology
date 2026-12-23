/-
Cocycles of the ball less the flat discs of a dot configuration.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.CircleLink
import Canon.Bridge.Proofs.Kirby.DottedStraighten.StandardPosition
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureBall
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureForm

/-!
# The second cohomology of the ball less flat discs

The open 4-ball less the flat discs of a dot configuration is homeomorphic to the dotted ball of
the unlink of their boundary circles, so its two-cocycles are coboundaries.

## Main results

* `Kirby.exists_coboundaryOne_eq_ball_diff_flatDiscs`
-/

noncomputable section

open Set Metric

namespace Kirby

/-- **The ball less flat discs has no real second cohomology.** -/
theorem exists_coboundaryOne_eq_ball_diff_flatDiscs {S : Set ℂ} {ε : ℝ}
    (hc : IsDotConfiguration S ε)
    {y : Canon.SingularSimplex ↥(ball (0 : EuclideanSpace ℝ (Fin 4)) 1 \
      {p | ∃ b ∈ S, secondCoord p = b}) 2 → ℝ}
    (hy : y ∈ Canon.relativeTwoCocycles (∅ : Set ↥(ball (0 : EuclideanSpace ℝ (Fin 4)) 1 \
      {p | ∃ b ∈ S, secondCoord p = b}))) :
    ∃ G, ∀ s, y s = Canon.coboundaryOne G s := by
  obtain ⟨L, c, hinj, hrange, hcurve⟩ := exists_circleLink hc
  have himg : c '' ↑(Finset.univ : Finset (Fin L.numComponents)) = S := by
    rw [Finset.coe_univ, image_univ, hrange]
  obtain ⟨Δ, G, O, O', hΔ, -, hG, -⟩ := Straightening.exists_standardPosition (himg.symm ▸ hc)
    hinj.injOn (fun i _ => hcurve i) isCompact_empty (by simp) (P := ∅) (by simp) (by simp)
  rw [himg] at hG
  -- the dotted ball is homeomorphic to the ball less the flat discs
  let φ : ↥(L.dottedBall Finset.univ Δ) ≃ₜ ↥(ball (0 : EuclideanSpace ℝ (Fin 4)) 1 \
      {p | ∃ b ∈ S, secondCoord p = b}) := (G.image _).trans (Homeomorph.setCongr hG)
  let f : C(↥(L.dottedBall Finset.univ Δ), ↥(ball (0 : EuclideanSpace ℝ (Fin 4)) 1 \
      {p | ∃ b ∈ S, secondCoord p = b})) := ⟨φ, φ.continuous⟩
  let g : C(↥(ball (0 : EuclideanSpace ℝ (Fin 4)) 1 \
      {p | ∃ b ∈ S, secondCoord p = b}), ↥(L.dottedBall Finset.univ Δ)) :=
    ⟨φ.symm, φ.symm.continuous⟩
  obtain ⟨b, hb⟩ := Canon.Link.exists_coboundaryOne_eq_of_dottedBall hΔ
    (Canon.comp_mem_relativeTwoCocycles hy f)
  refine ⟨fun u => b (g.comp u), fun s => ?_⟩
  rw [Canon.coboundaryOne_comp, ← hb, ← ContinuousMap.comp_assoc]
  congr 1
  ext1 x
  simp [f, g]

end Kirby

end
