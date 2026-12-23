/-
Tubes with discs turned about a parallel.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.Slides
import Canon.Lemmas.Knot.TubeTransfer

/-!
# Turned tubes

The discs of one solid torus of a tube are turned about a parallel, at each point of the circle by
an angle.  The turned tube is carried to the given one by an isotopy, so it is enough to bound the
homologies of its cables.

## Main definitions and results

* `Knot.turnDiscs`: the turn of the discs.
* `Knot.Tube.exists_turnedTube`: the turned tube.
-/

open scoped Manifold ContDiff
open Metric Set Function

noncomputable section

namespace Knot

variable {c : ℂ} {β : ℝ → ℝ}

/-- The discs of the solid torus, turned about the parallel through `c` by the angle `s * β t` at
the point `t` of the circle; the points far from the parallel rest. -/
def turnDiscs (c : ℂ) (β : ℝ → ℝ) (s : ℝ) (x : ℝ × ℂ) : ℝ × ℂ :=
  (x.1, c + Complex.exp ((s * β x.1 * nearAxis 4 (Complex.normSq (x.2 - c)) : ℝ) * Complex.I) *
    (x.2 - c))

/-- The turn begins at the identity. -/
theorem turnDiscs_zero (x : ℝ × ℂ) : turnDiscs c β 0 x = x := by
  simp [turnDiscs]

/-- The end of the turn near the parallel. -/
theorem turnDiscs_one {z : ℂ} (hz : Complex.normSq (z - c) ≤ 4) (t : ℝ) :
    turnDiscs c β 1 (t, z) = (t, c + Complex.exp (β t * Complex.I) * (z - c)) := by
  simp [turnDiscs, nearAxis_of_le hz]

/-- The inverse of a turn is the turn back. -/
theorem turnDiscs_neg_turnDiscs (s : ℝ) (x : ℝ × ℂ) :
    turnDiscs c β (-s) (turnDiscs c β s x) = x := by
  have h : Complex.normSq ((turnDiscs c β s x).2 - c) = Complex.normSq (x.2 - c) := by
    simp only [turnDiscs, add_sub_cancel_left, Complex.normSq_mul]
    rw [Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  rw [turnDiscs, h]
  refine Prod.ext rfl ?_
  simp only [turnDiscs, add_sub_cancel_left, ← mul_assoc, ← Complex.exp_add]
  rw [← add_mul, ← Complex.ofReal_add, neg_mul, neg_mul, neg_add_cancel]
  simp

/-- **The turns form a family of maps of the solid torus.** -/
theorem isSolidFamily_turnDiscs (hβ : ContDiff ℝ ∞ β) (hper : Periodic β (2 * Real.pi)) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) : IsSolidFamily (‖c‖ + 3) fun s => turnDiscs c β (u s) where
  contDiff := by
    have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => p.2.2 - c := contDiff_snd.snd.sub contDiff_const
    have hn : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => nearAxis 4 (Complex.normSq (p.2.2 - c)) := by
      simp only [Complex.normSq_eq_norm_sq]
      exact (contDiff_nearAxis 4).comp (hz.norm_sq ℝ)
    exact contDiff_snd.fst.prodMk (contDiff_const.add ((((Complex.ofRealCLM.contDiff.comp
      (((hu.comp contDiff_fst).mul (hβ.comp contDiff_snd.fst)).mul hn))).mul
        contDiff_const).cexp.mul hz))
  add_period s t z k := by
    simp only [turnDiscs]
    rw [hper.int_mul k t]
  of_lt s t z hz := by
    have h : 4 + 1 ≤ Complex.normSq (z - c) := by
      have h : 3 ≤ ‖z - c‖ := by linarith [norm_sub_norm_le z c]
      rw [Complex.normSq_eq_norm_sq]
      nlinarith
    simp [turnDiscs, nearAxis_of_ge h]

/-- **Turned tubes.**  The discs of one solid torus of a tube of a link of space may be turned about
a parallel, at each point of the circle by an angle; an isotopy of the sphere turns them back. -/
theorem Tube.exists_turnedTube {m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (T₀ : Tube L)
    (j : Fin m) (hc : ‖c‖ ≤ 1) (hβ : ContDiff ℝ ∞ β) (hper : Periodic β (2 * Real.pi)) :
    ∃ (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (T : Tube L'),
      (∀ t z, ‖z‖ ≤ 1 → T j (t, z) = T₀ j (t, c + Complex.exp (β t * Complex.I) * (z - c))) ∧
      (∀ i ≠ j, ∀ p, T i p = T₀ i p) ∧
      ∃ Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Manifold.IsSmoothlyIsotopicRefl Ξ ∧ ∀ i p, Ξ (T.toSphere i p) = T₀.toSphere i p := by
  have hF := isSolidFamily_turnDiscs (c := c) hβ hper contDiff_id
  have hF' := isSolidFamily_turnDiscs (c := c) hβ hper contDiff_neg
  have h : ∀ s x, turnDiscs c β (-s) (turnDiscs c β s x) = x := turnDiscs_neg_turnDiscs
  have h' : ∀ s x, turnDiscs c β s (turnDiscs c β (-s) x) = x := fun s x => by
    simpa only [neg_neg] using h (-s) x
  obtain ⟨Ψ, -, -, hΨ⟩ := T₀.exists_solidFamily j hF hF' h h'
  obtain ⟨Φ, hΦs, -, hΦ⟩ := T₀.toSphere.exists_solidFamily j hF hF' h h'
  have key : ∀ i p, (Ψ 1 (T₀ i p) = T₀ i (if i = j then turnDiscs c β 1 p else p)) ∧
      Φ 1 (T₀.toSphere i p) = T₀.toSphere i (if i = j then turnDiscs c β 1 p else p) := by
    intro i p
    rw [hΨ, hΦ]
    split_ifs with hi
    · subst hi
      exact ⟨T₀.solidMove_apply i hF 1 p, T₀.toSphere.solidMove_apply i hF 1 p⟩
    · exact ⟨T₀.solidMove_of_ne hF 1 hi p, T₀.toSphere.solidMove_of_ne hF 1 hi p⟩
  have hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (Ψ 1) x) := fun x =>
    ((Ψ 1).mfderivToContinuousLinearEquiv (by simp) x).injective
  refine ⟨_, T₀.map (Ψ 1) (Ψ 1).contMDiff (Ψ 1).injective hd, fun t z hz => ?_, fun i hi p => ?_,
    (Φ 1).symm, (Manifold.IsSmoothlyIsotopicRefl.of_family hΦs (fun y => ?_) fun _ => rfl).symm,
    fun i p => ?_⟩
  · have hz' : Complex.normSq (z - c) ≤ 4 := by
      have h : ‖z - c‖ ≤ 2 := (norm_sub_le z c).trans (by linarith)
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (z - c)]
    rw [Tube.map_apply, (key j _).1, if_pos rfl, turnDiscs_one hz']
  · rw [Tube.map_apply, (key i p).1, if_neg hi]
  · exact (hΦ 0 y).trans (T₀.toSphere.solidMove_of_forall_eq j hF (fun x => turnDiscs_zero x) y)
  · have e : (T₀.map (Ψ 1) (Ψ 1).contMDiff (Ψ 1).injective hd).toSphere i p =
        Φ 1 (T₀.toSphere i p) := by
      rw [(key i p).2]
      exact congrArg stereoInv (key i p).1
    rw [e]
    exact (Φ 1).symm_apply_apply _

end Knot

end
