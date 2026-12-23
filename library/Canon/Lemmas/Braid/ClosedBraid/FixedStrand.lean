import Canon.Knot.Standard
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy

/-!
# A strand that returns to its slot closes to an unknot

If the permutation of a word fixes the starting slot of a component of its closed braid, the
component goes once around the axis with increasing angle, so, pushed radially and vertically to
the unit circle, it is a trivial knot.

## Main results

* `Braid.IsClosedBraidFrom.isotopicB_unknot_of_strandPerm_eq`
-/

open scoped Manifold ContDiff

namespace Braid

open ClosedBraid

variable {n m : ℕ}

/-- A component of a closed braid whose strand returns to its slot is a trivial knot. -/
theorem IsClosedBraidFrom.isotopicB_unknot_of_strandPerm_eq {w : List (Fin (n - 1) × Bool)}
    {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraidFrom w f L) (e : Fin 1 ↪ Fin m)
    (hfix : strandPerm w (f (e 0)) = f (e 0)) : (L.sublink e).IsotopicB Knot.unknot := by
  have hp : Function.minimalPeriod (strandPerm w) (f (e 0)) = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 hfix
  set P := strandPos w (f (e 0))
  have hP : ContDiff ℝ ∞ P := contDiff_strandPos w _
  let Q : ℝ → ℝ → ℝ × ℝ := fun u θ => ((1 - u) * (P θ).1 + u, (1 - u) * (P θ).2)
  have hQ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Q q.1 q.2 :=
    (((contDiff_const.sub contDiff_fst).mul (hP.fst.comp contDiff_snd)).add contDiff_fst).prodMk
      ((contDiff_const.sub contDiff_fst).mul (hP.snd.comp contDiff_snd))
  have hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ, 0 < (Q u θ).1 := fun u hu θ => by
    show 0 < (1 - u) * (P θ).1 + u
    nlinarith [hu.1, hu.2, one_le_strandPos_fst w (f (e 0)) θ]
  refine Knot.Link.isotopic_of_curveFamily _ _ (fun u _ t => cyl (Q u t) t)
    (fun _ => contDiff_cyl hQ contDiff_snd) ?_ ?_ ?_ ?_ ?_
  · intro u _ _ t
    have hPt : P (t + 2 * Real.pi) = P t := by
      simp only [P]
      rw [strandPos_add_two_pi, hfix]
    simp only [Q, hPt, cyl, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro u hu _ t
    have hc : ContDiff ℝ ∞ (Q u) := hQ.comp (contDiff_const.prodMk contDiff_id)
    simpa using deriv_cyl_ne_zero hc (hpos u hu) one_pos t
  · intro u hu i j s t hst
    exact ⟨Subsingleton.elim _ _, (cyl_eq_cyl (hpos u hu s) (hpos u hu t) hst).2⟩
  · intro i t
    rw [Subsingleton.elim i 0, show L.sublink e 0 t = L (e 0) t from rfl, h.2 (e 0) t, hp,
      Nat.cast_one, one_mul]
    simp [Q, P]
  · intro i t
    show _ = Knot.unknotCurve t
    simp [Q, cyl, Knot.unknotCurve]

end Braid
