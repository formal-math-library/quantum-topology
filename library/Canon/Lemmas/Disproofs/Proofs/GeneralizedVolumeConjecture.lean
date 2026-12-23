import Canon.Bridge.Proofs.TuraevViro.FigureEightExterior
import Canon.Lemmas.Disproofs.FigureEightLiouville
import Canon.Lemmas.VolumeConjecture.FigureEightValue

/-!
# The generalized volume conjecture, as we formalise it, fails in Lean for some irrational numbers

Costantino's Conjecture 4.3 predicts, for a hyperbolic knot and every irrational `a` in a
neighbourhood of `0`, a limit for `2π(1 + a)/n · log |J'_n(exp (2πi(1 + a)/n))|`.  For the
figure-eight knot every neighbourhood of `0` contains irrational numbers `a` for which this
sequence has no limit at all: along some `n` it stays above a positive number, along others its
limit superior is at most `0`.  So the conjecture needs a Diophantine condition on `a`, such as the
finite irrationality measure in `VolumeConjecture.generalizedVolumeConjecture`.

## Main results

* `Disproofs.exists_irrational_not_tendsto_figureEight`: the irrational numbers without a
  limit for the figure-eight knot.
* `Disproofs.not_forall_irrational_exists_tendsto`: the conjecture for all irrational `a` near
  `0`, as we formalise it, fails in Lean, whatever the volume on its right-hand side.
-/

open scoped Manifold
open Filter Topology VolumeConjecture

namespace Disproofs

/-- For a figure-eight knot `K` in the 3-sphere every neighbourhood of `0` contains an irrational
number `a` for which `2π(1 + a)/n · log |J'_n(exp (2πi(1 + a)/n))|` has no limit as `n → ∞`. -/
theorem exists_irrational_not_tendsto_figureEight
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ)) :
    ∃ a ∈ U, Irrational a ∧ ¬ ∃ L : ℝ,
      Tendsto
        (fun n : ℕ =>
          2 * Real.pi * (1 + a) / n *
            Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (1 + a) / n / 4))
                (Complex.exp_ne_zero _))
              (ColoredJones.ofLink K n)‖)
        atTop (𝓝 L) := by
  -- the neighbourhood of `1` of the numbers `b ≠ 0` with `b - 1` in `U`
  have hV : {b : ℝ | b - 1 ∈ U} ∩ Set.Ioi 0 ∈ 𝓝 (1 : ℝ) := by
    refine inter_mem ?_ (Ioi_mem_nhds one_pos)
    have hc : Tendsto (fun b : ℝ => b - 1) (𝓝 1) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto (1 : ℝ) (f := fun b : ℝ => b - 1)
    exact hc hU
  obtain ⟨b, ⟨hbU, hb0⟩, hirr, hno⟩ := exists_irrational_not_tendsto_figureEightSum hV
  have hb : b ≠ 0 := ne_of_gt hb0
  refine ⟨b - 1, hbU, by simpa using hirr.sub_natCast 1, ?_⟩
  rintro ⟨L, hL⟩
  refine hno ⟨L, hL.congr' ?_⟩
  filter_upwards [eventually_ne_atTop 0] with n hn
  have h := eval₂_ofLink_figureEight hK hb hn
  have he : 2 * Real.pi * Complex.I * (1 + ((b - 1 : ℝ) : ℂ)) / n / 4 =
      2 * Real.pi * Complex.I / (((n : ℝ) / b : ℝ) : ℂ) / 4 := by
    have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    push_cast
    field_simp
    ring
  simp only [he]
  rw [h, Complex.norm_real, Real.norm_eq_abs, add_sub_cancel]

/-- **The generalized volume conjecture, as we formalise it, fails in Lean for all irrational
numbers near `0`.**  It is not true that for every hyperbolic knot `K` in the 3-sphere there is a
neighbourhood `U` of `0` such that `2π(1 + a)/n · log |J'_n(exp (2πi(1 + a)/n))|` has a limit
for `a = 0` and for every irrational `a ∈ U`. -/
theorem not_forall_irrational_exists_tendsto :
    ¬ ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, K.IsHyperbolic →
      ∃ U ∈ 𝓝 (0 : ℝ), ∀ a ∈ U, a = 0 ∨ Irrational a → ∃ L : ℝ,
        Tendsto
          (fun n : ℕ =>
            2 * Real.pi * (1 + a) / n *
              Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (1 + a) / n / 4))
                  (Complex.exp_ne_zero _))
                (ColoredJones.ofLink K n)‖)
          atTop (𝓝 L) := by
  intro h
  have hK := Knot.Link.IsotopicB.refl Knot.figureEight.toSphere
  obtain ⟨U, hU, hlim⟩ := h _ (Knot.isHyperbolic_and_volume_figureEight hK).1
  obtain ⟨a, ha, hirr, hno⟩ := exists_irrational_not_tendsto_figureEight hK hU
  exact hno (hlim a ha (Or.inr hirr))

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
