/-
Parametrisations of the boundary of a linked ball extend to the ball.
-/
import Canon.Lemmas.FloerLinks.Ball.CompositeReading.Matching
import Canon.Lemmas.FloerLinks.BallCoordinates.NestedBalls
import Canon.Lemmas.Lasagna.CableBraid.Model.Transfer
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Proofs.Transport

/-!
# The boundary sphere of a linked ball

Two parametrisations of the boundary sphere of a linked ball differ by an orientation-preserving
diffeomorphism of the sphere, which extends to the ball as it is isotopic to the identity.

## Main results

* `AdditionalLemmas.LinkedBalls.exists_preserves_diffeomorph_retract`: every oriented parametrisation of
  the boundary extends to a parametrisation of the ball.
-/

open Set Function Metric Module Manifold FoamCat
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.LinkedBalls

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- An orientation-preserving diffeomorphism of the sphere extends to the unit ball. -/
theorem exists_preserves_diffeomorph_of_sphere {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (sphereOrientation 3).Preserves (sphereOrientation 3) g) :
    ∃ T : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ UnitBall.Pt,
      UnitBall.orientation.Preserves UnitBall.orientation T ∧
        ∀ p : S3, T (UnitBall.retract p) = UnitBall.retract (g p) := by
  obtain ⟨ψ, hψ, h0, h1⟩ := (Lasagna.isSmoothlyIsotopicRefl_of_preserves hg).exists_family
  set v : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨Φ, hΦo, hΦ⟩ := Lasagna.exists_radialDiffeomorph v hψ h0
  have hΦ1 (p : S3) : Φ p = g p := by
    have h := Manifold.SphereCone.radial_smul v one_pos p
    rw [one_smul] at h
    rw [hΦ, Knot.radialExtension, norm_eq_of_mem_sphere, h, one_smul,
      Knot.radialTime_of_ge (by norm_num), h1]
  obtain ⟨T, hT⟩ := FloerLinks.Ball.exists_diffeomorph_pt Φ fun x => by
    rw [hΦ, Knot.norm_radialExtension]
  have hv (x : UnitBall.Pt) : UnitBall.orientation.PreservesAt (Orientation.euclidean 4)
      UnitBall.val x := Orientation.preserves_comap _ _ _ _ x
  have hvd (x : UnitBall.Pt) : MDifferentiableAt (𝓡∂ 4) (𝓡 4) UnitBall.val x :=
    (UnitBall.contMDiff_val x).mdifferentiableAt (by simp)
  refine ⟨T, fun x => .of_comp_left (hv (T x)) ?_ (hvd _) (T.mdifferentiable (by simp) x),
    fun p => UnitBall.val_injective ?_⟩
  · rw [show UnitBall.val ∘ T = Φ ∘ UnitBall.val from funext hT]
    exact (hΦo _).comp (hv x) (Φ.mdifferentiable (by simp) _) (hvd x)
  · have h (p : S3) : UnitBall.val (UnitBall.retract p) = p :=
      UnitBall.coe_retract (norm_eq_of_mem_sphere p).le
    rw [hT, h, h, hΦ1]

/-- **The boundary sphere.**  Every parametrisation of the oriented boundary of a linked ball by the
unit sphere extends to an orientation-preserving diffeomorphism from the unit ball. -/
theorem exists_preserves_diffeomorph_retract {X : BallLink} {i : S3 → X.space}
    (hi : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ i) (hb : (sphereOrientation 3).IsBoundary i X.orientation) :
    ∃ P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space, UnitBall.orientation.Preserves X.orientation P ∧
      ∀ p : S3, P (UnitBall.retract p) = i p := by
  obtain ⟨P, hP⟩ := FloerLinks.Ball.exists_preserves_diffeomorph X
  have hPb := FloerLinks.Ball.isBoundary_comp_retract hP
  have hPs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun p : S3 => P (UnitBall.retract p) :=
    P.contMDiff.comp (UnitBall.contMDiffOn_retract.comp_contMDiff contMDiff_coe_sphere fun p =>
      sphere_subset_closedBall p.2)
  obtain ⟨k, hk, -, hkp, hkc⟩ := FloerLinks.Ball.exists_preserves_comp_eq hPs hPb hi hb
  obtain ⟨l, hl, -, -, hlc⟩ := FloerLinks.Ball.exists_preserves_comp_eq hi hb hPs hPb
  have hkl (p) : k (l p) = p :=
    hPb.2.1.injective ((congrFun hkc (l p)).trans (congrFun hlc p))
  have hlk (p) : l (k p) = p :=
    hb.2.1.injective ((congrFun hlc (k p)).trans (congrFun hkc p))
  let g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := ⟨⟨k, l, hlk, hkl⟩, hk, hl⟩
  obtain ⟨T, hT, hTg⟩ := exists_preserves_diffeomorph_of_sphere (g := g) hkp
  refine ⟨T.trans P, hT.diffeomorph_trans hP, fun p => ?_⟩
  show P (T _) = _
  rw [hTg]
  exact congrFun hkc p

end AdditionalLemmas.LinkedBalls

end
