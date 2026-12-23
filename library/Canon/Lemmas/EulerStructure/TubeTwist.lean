/-
Every Euler structure has a twist along a tube.
-/
import Canon.Lemmas.EulerStructure.ZeroSurgery.Straight

/-!
# Every Euler structure has a twist along a tube

Every Euler structure is the class of a field which can be twisted along a given tube.

* `Manifold3.ZeroSurgery.twistCoords`: the coordinates of a twisted field.
* `Manifold3.ZeroSurgery.exists_twist`: the two fields.
-/

open scoped Manifold ContDiff
open Set SmoothEulerStructure

noncomputable section

namespace Manifold3.ZeroSurgery

open IsChargeStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) M 1}

/-- The coordinates of a twisted field, written without a quotient. -/
def twistCoords (w : ℂ) : ℝ × ℂ :=
  (Real.cos (Real.pi * ‖w‖), ((Real.pi * Real.sinc (Real.pi * ‖w‖) : ℝ) : ℂ) * w)

/-- The formula of the twist agrees with the coordinates of a twisted field. -/
theorem twistCoords_eq (w : ℂ) :
    twistCoords w =
      (Real.cos (Real.pi * ‖w‖), ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [twistCoords]
  · refine Prod.ext rfl ?_
    dsimp only [twistCoords]
    congr 2
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (norm_ne_zero_iff.2 hw))]
    field_simp

/-- **Every structure has a twist along the new core.** -/
theorem exists_twist [T2Space M] (T : Knot.Tube K) (σ : SmoothEulerStructure (𝓡 3) M) :
    ∃ (u v : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u)
      (_ : IsRelativeVectorField (𝓡 3) v), SmoothEulerStructure.mk u hu = σ ∧
        IsTwistOn univ T u v := by
  induction σ using Quotient.ind with
  | _ G =>
    obtain ⟨u, hu, hGu, hs⟩ := T.exists_straight G.2
    have hg : Continuous fun q : ℝ × ℝ × ℂ => twistCoords q.2.2 := by
      have h0 : Continuous fun q : ℝ × ℝ × ℂ => ‖q.2.2‖ := by fun_prop
      exact ((Real.continuous_cos.comp (continuous_const.mul h0))).prodMk
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul h0)))).mul
            (continuous_snd.comp continuous_snd))
    obtain ⟨F, hF, hin, hoff⟩ := T.exists_field_replace 1 hu.1 hg (fun _ _ _ => rfl)
      fun s p hp => by
        rw [hs p hp.le, twistCoords_eq]
        simp [hp]
    have hne : ∀ x, F 0 x ≠ 0 := fun x h0 => by
      by_cases hx : ∀ p, ‖p.2‖ ≤ 1 → T 0 p ≠ x
      · exact hu.2.1 x ((hoff 0 x hx).symm.trans h0)
      · push Not at hx
        obtain ⟨p, hp, rfl⟩ := hx
        have h1 := (T.coords_eq_zero_iff 0).2 h0
        rw [hin 0 ⟨le_rfl, zero_le_one⟩ p hp, twistCoords_eq] at h1
        have hc := congrArg Prod.fst h1
        have hs' := congrArg Prod.snd h1
        simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, Complex.ofReal_eq_zero,
          div_eq_zero_iff] at hc hs'
        rcases hs' with (hs' | hs') | hs'
        · simpa [hc, hs'] using Real.sin_sq_add_cos_sq (Real.pi * ‖p.2‖)
        · simp [hs'] at hc
        · simp [hs'] at hc
    refine ⟨u, F 0, hu, ⟨hF.comp (continuous_const.prodMk continuous_id), hne, fun x hx => ?_⟩,
      (Quotient.sound hGu).symm, by simp, fun t w hw => ⟨?_, ?_⟩, fun x _ hx => hoff 0 x ?_⟩
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact absurd hx (notMem_empty x)
    · rw [← T.mfderiv_coords 0 (u := u), hs (t, w) hw]
    · rw [← T.mfderiv_coords 0 (u := F 0), hin 0 ⟨le_rfl, zero_le_one⟩ (t, w) hw, twistCoords_eq]
    · exact fun p hp e => hx (mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, e⟩)

end Manifold3.ZeroSurgery
