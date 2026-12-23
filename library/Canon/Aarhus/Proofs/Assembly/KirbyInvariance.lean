import Canon.Aarhus.Proofs.Assembly.Theorems
import Canon.Kirby.Proofs.Kirby

/-!
# Kirby invariance of the Århus integral, given the closing theorem

Kirby equivalent framed links have orientation-preservingly homeomorphic surgeries, so the
Århus integral, which depends only on the oriented surgery, takes the same value on them. This
is the one part of the invariance that needs the moves, and is kept apart from the rest.

## Main results

* `Aarhus.exists_homeomorphPreserves_of_equivalent`: the easy half of Kirby's theorem.
* `Aarhus.integral_eq_of_equivalent`, `Aarhus.integral_invariant_of`: Kirby invariance.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Aarhus

open Jacobi

variable {m m' : ℕ} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'}
  {M M' : BordismB.ClosedOrientedManifold 3} {T : TangleB m 0} {T' : TangleB m' 0}

/-- Surgeries on Kirby equivalent framed links are related by an orientation-preserving
homeomorphism. -/
theorem exists_homeomorphPreserves_of_equivalent
    (he : Kirby.Equivalent L.toSphere L'.toSphere)
    (h : Kirby.IsSurgery L.toSphere M.carrier M.orientation)
    (h' : Kirby.IsSurgery L'.toSphere M'.carrier M'.orientation) :
    ∃ f : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation f := by
  obtain ⟨P, _, _, _, _, _, _, _, _, o, hP⟩ := Kirby.exists_isSurgery_halfSpace L.toSphere
  obtain ⟨P', _, _, _, _, _, _, _, _, o', hP'⟩ := Kirby.exists_isSurgery_halfSpace L'.toSphere
  obtain ⟨g, hg⟩ :=
    (Kirby.exists_homeomorphPreserves_iff_equivalent_proved.2 _ _ _ _ P o P' o' hP hP').2 he
  let g' : Manifold.OverEuclidean 3 P ≃ₜ Manifold.OverEuclidean 3 P' :=
    ((Manifold.ModelChange.homeomorph _ P _).symm.trans g).trans
      (Manifold.ModelChange.homeomorph _ P' _)
  have hg' : (Manifold.OverEuclidean.orientation 3 o).HomeomorphPreserves
      (Manifold.OverEuclidean.orientation 3 o') g' :=
    (Manifold.OverEuclidean.homeomorphPreserves_iff (h := g) (h' := g') fun _ => rfl).2 hg
  obtain ⟨f, hf⟩ := (h.areOrientedHomeomorphic hP.overEuclidean).trans
    (Canon.AreOrientedHomeomorphic.trans
      ⟨g', ((Manifold.OverEuclidean.orientation 3 o).homeomorphPreserves_toOther_iff _ g').2 hg'⟩
      (hP'.overEuclidean.areOrientedHomeomorphic h'))
  exact ⟨f, (M.orientation.homeomorphPreserves_toOther_iff M'.orientation f).1 hf⟩

/-- **Kirby invariance.** -/
theorem integral_eq_of_equivalent
    (hC : ∀ {k : ℕ} {S : TangleB k 0} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k},
      S.IsMorse → S.ClosesTo K → IsReducedClosure S K)
    (hdet : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0)
    (hdet' : (L'.toSphere.toLink.linkingMatrix L'.framing).det ≠ 0) (hT : T.IsMorse)
    (hTL : T.ClosesTo L.toLink) (hT' : T'.IsMorse) (hTL' : T'.ClosesTo L'.toLink)
    (he : Kirby.Equivalent L.toSphere L'.toSphere) : integral T L = integral T' L' := by
  obtain ⟨N, hN⟩ := exists_closedOrientedManifold_isSurgery L
  obtain ⟨N', hN'⟩ := exists_closedOrientedManifold_isSurgery L'
  exact integral_eq_of_homeomorphPreserves hC hdet hdet' hN hN' hT hTL hT' hTL'
    (exists_homeomorphPreserves_of_equivalent he hN hN')

/-- Kirby invariance of the Århus integral, given the closing theorem. -/
theorem integral_invariant_of
    (hC : ∀ {k : ℕ} {S : TangleB k 0} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k},
    S.IsMorse → S.ClosesTo K → IsReducedClosure S K) :
    ((∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
        ∃ T : TangleB m 0, T.IsMorse ∧ T.ClosesTo L.toLink) ∧
      ∀ (M : BordismB.ClosedOrientedManifold 3),
        Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
        ∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
          Kirby.IsSurgery L.toSphere M.carrier M.orientation →
            (L.toSphere.toLink.linkingMatrix L.framing).det.natAbs =
                Manifold3.firstHomologyOrder M.carrier ∧
              (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0) ∧
    (∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (T : TangleB m 0),
      T.IsMorse → T.ClosesTo L.toLink →
        (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 →
          IsGaussian ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℂ)) (symmetrizedIntegral T L.framing) ∧
          GaussianIntegralConverges ((L.toSphere.toLink.linkingMatrix L.framing).map
              (Int.cast : ℤ → ℂ)) (symmetrizedIntegral T L.framing) ∧
          GradedCompletion.component _ 0 (preIntegral T L) = 1) ∧
    (∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      IsGaussian (Matrix.of fun _ _ => (ε : ℂ) : Matrix (Fin 1) (Fin 1) ℂ)
          (symmetrizedIntegral straightStrand fun _ => ε) ∧
        GaussianIntegralConverges (Matrix.of fun _ _ => (ε : ℂ) : Matrix (Fin 1) (Fin 1) ℂ)
          (symmetrizedIntegral straightStrand fun _ => ε) ∧
        GradedCompletion.component _ 0 (unknotIntegral ε) = 1) ∧
    (∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
        (T T' : TangleB m 0),
      (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 →
        T.IsMorse → T.ClosesTo L.toLink → T'.IsMorse → T'.ClosesTo L.toLink →
          integral T L = integral T' L) ∧
    (∀ (m m' : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
        (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m')
        (T : TangleB m 0) (T' : TangleB m' 0),
      (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 →
        (L'.toSphere.toLink.linkingMatrix L'.framing).det ≠ 0 →
          T.IsMorse → T.ClosesTo L.toLink → T'.IsMorse → T'.ClosesTo L'.toLink →
            Kirby.Equivalent L.toSphere L'.toSphere → integral T L = integral T' L') ∧
    (∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      ∃ z, IsValue M z ∧
        ∃ x : Space.Completed ℚ, Space.Completed.baseChange (algebraMap ℚ ℂ) x = z) ∧
    ∀ (M M' : BordismB.ClosedOrientedManifold 3) (z z' : Space.Completed ℂ),
      (∃ h : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation h) →
        IsValue M z → IsValue M' z' → z = z' := by
  refine ⟨⟨fun m L => TangleB.exists_isMorse_closesTo L.toLink,
      fun M hM m L hL => natAbs_det_linkingMatrix hM hL⟩, fun m L T hT hTL hdet => ?_,
    fun ε hε => ?_, fun m L T T' hdet hT hTL hT' hTL' =>
      integral_eq_of_closesTo hC hdet hT hTL hT' hTL',
    fun m m' L L' T T' hdet hdet' hT hTL hT' hTL' he =>
      integral_eq_of_equivalent hC hdet hdet' hT hTL hT' hTL' he,
    fun M hM => ?_, fun M M' z z' hf hz hz' => ?_⟩
  · have h := isGaussian_of_closesTo hC hT hTL
    refine ⟨h, gaussianIntegralConverges_of_isGaussian h ?_, component_zero_preIntegral T L⟩
    rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact Int.cast_ne_zero.2 hdet
  · have h := (straightStrand_spec hC ε).2
    rw [matrixOf_unknot] at h
    refine ⟨h, gaussianIntegralConverges_of_isGaussian h ?_, component_zero_unknotIntegral ε⟩
    rcases hε with rfl | rfl <;> simp
  · obtain ⟨z, hz⟩ := exists_isValue M hM
    exact ⟨z, hz, exists_baseChange_eq_of_isValue hC hz⟩
  · obtain ⟨m, L, T, hdet, hL, hT, hTL, rfl⟩ := hz
    obtain ⟨m', L', T', hdet', hL', hT', hTL', rfl⟩ := hz'
    exact integral_eq_of_homeomorphPreserves hC hdet hdet' hL hL' hT hTL hT' hTL' hf

end Aarhus

end
