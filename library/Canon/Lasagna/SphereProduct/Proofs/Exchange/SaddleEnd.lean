/-
The link at the end of the saddle between two parallels.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.CoverShell
import Canon.Lemmas.Knot.TubeCoordinates
import Canon.Lemmas.Knot.TubeTransfer

/-!
# The end of the saddle

The saddle between two parallels of a component ends in the standing parallels of the other
components and one closed curve that runs twice along the component, given by a root of the cover.

## Main results

* `Lasagna.mem_coverLevel_one_iff`: the points of such a link.
* `Lasagna.exists_forwards_of_curves`: it runs forwards along the components.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric

noncomputable section

namespace Lasagna

variable {n m : ℕ} {q : Fin n → ℕ} {i : Fin n} {G : ℝ × ℝ → ℂ} {s : ℝ → ℂ} {δ : ℝ}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {Y : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- **The points of the link at the end of the saddle.** -/
theorem mem_coverLevel_one_iff (hG : Knot.IsBraidCover G s δ)
    (h : ∀ k, (∃ j ≠ i, ∃ x < q j, ∀ t, Y k t = T j (t, (copyRadius x : ℂ))) ∨
      ∀ t, Y k t = T i (2 * t, 7 / 12 + s (2 * t)))
    (hrest : ∀ j ≠ i, ∀ x < q j, ∃ k, ∀ t, Y k t = T j (t, (copyRadius x : ℂ)))
    (hcurve : ∃ k, ∀ t, Y k t = T i (2 * t, 7 / 12 + s (2 * t))) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ Y.carrier ↔ Knot.stereoInv x ∈ coverLevel T.toSphere (q, 0) i G 1 := by
  have hG1 : ∀ θ, G (1, θ) = s θ ^ 2 := hG.eq_of_ge 1 ⟨by linarith [hG.margin_pos], le_rfl⟩
  rw [Y.mem_carrier]
  constructor
  · rintro ⟨k, t, rfl⟩
    rcases h k with ⟨j, hj, a, ha, e⟩ | e
    · exact .inl ⟨⟨j, .inl ⟨a, ha⟩⟩, hj, t, congrArg Knot.stereoInv (e t)⟩
    · exact .inr ⟨2 * t, _, by rw [hG1, add_sub_cancel_left], congrArg Knot.stereoInv (e t)⟩
  · rintro (⟨⟨j, a⟩, hj, θ, e⟩ | ⟨θ, z, hz, e⟩)
    · rcases a with a | a
      · obtain ⟨k, hk⟩ := hrest j hj a a.2
        exact ⟨k, θ, (hk θ).trans (Knot.stereoInv_injective e).symm⟩
      · exact a.elim0
    · have e' : x = T i (θ, z) := Knot.stereoInv_injective e
      obtain ⟨k, hk⟩ := hcurve
      rw [hG1] at hz
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hz with hz | hz
      · refine ⟨k, θ / 2, ?_⟩
        rw [hk, mul_div_cancel₀ θ two_ne_zero, ← hz, add_sub_cancel, e']
      · refine ⟨k, (θ + 2 * Real.pi) / 2, ?_⟩
        rw [hk, mul_div_cancel₀ _ (two_ne_zero (α := ℝ)), hG.root_add, ← hz, add_sub_cancel,
          T.periodic, e']

/-- **The link at the end of the saddle runs forwards** along the components. -/
theorem exists_forwards_of_curves (hs : ContDiff ℝ ∞ s)
    (h : ∀ k, (∃ j ≠ i, ∃ x < q j, ∀ t, Y k t = T j (t, (copyRadius x : ℂ))) ∨
      ∀ t, Y k t = T i (2 * t, 7 / 12 + s (2 * t))) (k : Fin m) (u : ℝ) :
    ∃ j p v, T j p = Y k u ∧ fderiv ℝ (T j) p v = deriv (Y k) u ∧ 0 < v.1 := by
  have key : ∀ {j : Fin n} {γ : ℝ → ℝ × ℂ} {v : ℝ × ℂ}, HasDerivAt γ v u → 0 < v.1 →
      (∀ t, Y k t = T j (γ t)) →
        ∃ j p v, T j p = Y k u ∧ fderiv ℝ (T j) p v = deriv (Y k) u ∧ 0 < v.1 := by
    intro j γ v hγ hv he
    refine ⟨j, γ u, v, (he u).symm, ?_, hv⟩
    rw [show (Y k : ℝ → _) = fun t => T j (γ t) from funext he]
    exact (((T.contDiff_apply j).differentiable (by simp) (γ u)).hasFDerivAt.comp_hasDerivAt u
      hγ).deriv.symm
  rcases h k with ⟨j, -, x, -, e⟩ | e
  · exact key ((hasDerivAt_id u).prodMk (hasDerivAt_const u _)) one_pos e
  · have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have h3 := ((hs.differentiable (by simp) (2 * u)).hasDerivAt.scomp u h2).const_add (7 / 12)
    exact key (h2.prodMk h3) two_pos e

end Lasagna

end
