/-
The smooth structure of a glued surface on the second side of its seam.
-/
import Canon.Bordism.MarkedGlueing
import Canon.Lemmas.Bordism.SphereTorus.PlaneRay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The second side of the seam of a glueing

A marked surface is glued to itself at two of its marked points `p` and `q`, and the seam of the
glued surface separates the points that the collapse sends near `p` from those that it sends near
`q`.  The collapse is not continuous along the seam, but from the side of `q` it extends smoothly
across it, with the value `q` on the seam: the smooth structure of the glued surface is that of the
blow-up on this side too.
-/

open scoped Manifold ContDiff

namespace BordismB.MarkedSurface.Glueing

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- Near each point of the seam there is a smooth map to the surface that agrees with the collapse
at all the points which the collapse sends near `q`, and that sends the seam to `q`. -/
theorem exists_contMDiffAt_eq_collapse_right (G : S.Glueing p q c S')
    (u : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))) :
    ∃ U ∈ nhds (q : S.surface.carrier), ∃ f : S'.surface.carrier → S.surface.carrier,
      ContMDiffAt (𝓡 2) (𝓡 2) ∞ f (G.seam u) ∧ f (G.seam u) = q ∧
        ∀ᶠ y in nhds (G.seam u), G.collapse y ∈ U → f y = G.collapse y := by
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, -, hQ, hQ0, -, -, hΨ, hΨ0, hPlaw, hQlaw⟩ := G.exists_polar
  obtain ⟨θ, hθ⟩ := exists_planeRay_eq (Module.Ray.map A.symm u)
  have hu : G.seam u = Ψ (0, θ) := by
    rw [hΨ0, hθ]
    exact congrArg G.seam ((Module.Ray.map A).apply_symm_apply u).symm
  have hpol : ContDiff ℝ ∞ fun x : ℝ × ℝ => polar x.1 x.2 := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)
    · exact contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)
  have hpol0 (ϑ : ℝ) : polar 0 ϑ = 0 := by
    ext i
    fin_cases i <;> simp [polar]
  have hneg : ContDiff ℝ ∞ fun x : ℝ × ℝ => polar (-x.1) (-x.2) :=
    hpol.comp (contDiff_fst.neg.prodMk contDiff_snd.neg)
  have hinv : (hΨ θ).localInverse (Ψ (0, θ)) = (0, θ) :=
    (hΨ θ).localInverse_left_inv (hΨ θ).localInverse_mem_target
  obtain ⟨V, U, hV, hU, hpV, hqU, hVU⟩ := t2_separation
    (show (p : S.surface.carrier) ≠ q from fun h => G.isGlueingMap.1 (Subtype.ext h))
  refine ⟨U, hU.mem_nhds hqU, fun y => Q (polar (-((hΨ θ).localInverse y).1)
    (-((hΨ θ).localInverse y).2)), ?_, ?_, ?_⟩
  · rw [hu]
    exact (hQ _).comp _ (hneg.contMDiff.contMDiffAt.comp _ (hΨ θ).localInverse_contMDiffAt)
  · rw [hu]
    dsimp only
    rw [hinv, neg_zero, hpol0, hQ0]
  · have hPV : ∀ᶠ x : ℝ × ℝ in nhds (0, θ), P (polar x.1 x.2) ∈ V ∧ -ε < x.1 ∧ x.1 < ε := by
      have h1 : Continuous fun x : ℝ × ℝ => P (polar x.1 x.2) := hP.continuous.comp hpol.continuous
      have h2 : P (polar (0 : ℝ) θ) ∈ V := by rwa [hpol0, hP0]
      exact (h1.continuousAt.eventually (hV.mem_nhds h2)).and
        ((continuous_fst.continuousAt.eventually (lt_mem_nhds (neg_lt_zero.2 hε))).and
          (continuous_fst.continuousAt.eventually (gt_mem_nhds hε)))
    have hlim : Filter.Tendsto (hΨ θ).localInverse (nhds (Ψ (0, θ))) (nhds (0, θ)) := by
      have h := (hΨ θ).localInverse_contMDiffAt.continuousAt.tendsto
      rwa [hinv] at h
    rw [hu]
    filter_upwards [hlim.eventually hPV, (hΨ θ).localInverse_eventuallyEq_right] with y hy hy'
    have hy'' : Ψ (((hΨ θ).localInverse y).1, ((hΨ θ).localInverse y).2) = y := hy'
    intro hyU
    rw [← hy''] at hyU
    conv_rhs => rw [← hy'']
    rcases lt_trichotomy 0 ((hΨ θ).localInverse y).1 with h | h | h
    · rw [hPlaw _ _ h hy.2.2] at hyU
      exact (Set.disjoint_left.1 hVU hy.1 hyU).elim
    · rw [← h, hΨ0, G.collapse_seam] at hyU
      exact (Set.disjoint_left.1 hVU hpV hyU).elim
    · exact (hQlaw _ _ hy.2.1 h).symm

end BordismB.MarkedSurface.Glueing
