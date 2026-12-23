import Canon.Lemmas.Braid.PointFamily.HalfTwist
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# The braid of a point family around a vertex

Near an isolated vertex `v` some disjoint pairs of points of a family come together, the
difference of each pair making a positive half turn (`Braid.IsHalfTwistsAt`).  The braid along
small circles around `v` is then quasipositive.  Where
the family extends there is no such pair.

## Main definitions

* `Braid.IsHalfTwistsAt m E v`.

## Main results

* `Braid.IsHalfTwistsAt.exists_circleMap`.
* `Braid.IsHalfTwistsAt.of_extends`: a point to which the family extends.
-/

open Set Real Complex Function Filter Topology

namespace Braid

variable {m : ℕ} {E : ℂ → Set ℂ} {v : ℂ}

/-- At `v` disjoint pairs `P` of points of the family `E` come together with positive half twists:
on arbitrarily small circles around `v` the points are close to places `Q c`, which coincide for
the two members of a pair and are otherwise distinct, and the difference of a pair has a continuous
logarithm that grows by half a turn when the circle is run through counterclockwise once.  A slit
condition giving such a logarithm is `Braid.exists_log_add_pi_I`. -/
def IsHalfTwistsAt (m : ℕ) (E : ℂ → Set ℂ) (v : ℂ) : Prop :=
  ∃ (Q : Fin (m + 1) → ℂ) (P : Finset (Fin (m + 1) × Fin (m + 1))),
    (∀ p ∈ P, p.1 ≠ p.2 ∧ Q p.1 = Q p.2) ∧ (∀ p ∈ P, ∀ q ∈ P, Q p.1 = Q q.1 → p = q) ∧
    (∀ c d, c ≠ d → Q c = Q d → (c, d) ∈ P ∨ (d, c) ∈ P) ∧
    ∀ ε > 0, ∃ ρ ∈ Ioo 0 ε, ∃ e : Fin (m + 1) → ℝ → ℂ, (∀ c, Continuous (e c)) ∧
      (∀ θ, Injective (e · θ) ∧ range (e · θ) = E (circleMap v ρ θ) ∧
        ∀ c, ‖e c θ - Q c‖ < ε) ∧
      ∀ p ∈ P, ∃ L : ℝ → ℂ, Continuous L ∧ (∀ θ, exp (L θ) = e p.2 θ - e p.1 θ) ∧
        ∀ θ, L (θ + 2 * π) = L θ + π * I

/-- Where the family extends, no pair comes together. -/
theorem IsHalfTwistsAt.of_extends {N : Set ℂ} (hN : N ∈ 𝓝 v) {e : Fin (m + 1) → ℂ → ℂ}
    (he : ∀ a, ContinuousOn (e a) N) (hinj : ∀ x ∈ N, Injective (e · x))
    (hrange : ∀ x ∈ N, x ≠ v → range (e · x) = E x) : IsHalfTwistsAt m E v := by
  have hv := mem_of_mem_nhds hN
  refine ⟨fun a => e a v, ∅, by simp, by simp, fun c d hcd h => absurd (hinj v hv h) hcd,
    fun ε hε => ?_⟩
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (eventually_all.2 fun a =>
    ((he a).continuousAt hN).eventually (Metric.ball_mem_nhds _ hε)))
  set ρ := min r ε / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ2 : 2 * ρ = min r ε := by ring
  have hmem : ∀ θ, circleMap v ρ θ ∈ Metric.ball v r := fun θ => by
    rw [Metric.mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ]
    linarith [min_le_left r ε]
  refine ⟨ρ, ⟨hρ, by linarith [min_le_right r ε]⟩, fun a θ => e a (circleMap v ρ θ),
    fun a => (he a).comp_continuous (continuous_circleMap v ρ) fun θ => (hrN (hmem θ)).1,
    fun θ => ⟨hinj _ (hrN (hmem θ)).1,
      hrange _ (hrN (hmem θ)).1 (circleMap_ne_center hρ.ne'), fun a => ?_⟩, by simp⟩
  simpa [dist_eq_norm] using (hrN (hmem θ)).2 a

/-- Around a vertex with half twists the braid of some small circle is quasipositive. -/
theorem IsHalfTwistsAt.exists_circleMap (h : IsHalfTwistsAt m E v) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ Ioo 0 ε, ∃ g : BraidGroup (m + 1),
      PathBraid E (circleMap v ρ) 0 (2 * π) g ∧ IsQuasipositive g := by
  obtain ⟨Q, P, hP, hPQ, hPeq, hsmall⟩ := h
  obtain ⟨d, hd, hdle⟩ := exists_pos_le_of_finite
    (fun p : {p : Fin (m + 1) × Fin (m + 1) // Q p.1 ≠ Q p.2} => ‖Q p.1.1 - Q p.1.2‖)
    fun p => norm_pos_iff.2 (sub_ne_zero.2 p.2)
  obtain ⟨ρ, hρ, e, hc, he, hφ⟩ := hsmall (min ε (d / 8)) (by positivity)
  have hlift : IsLiftOn E (circleMap v ρ) (Icc 0 (2 * π)) e :=
    ⟨fun c => (hc c).continuousOn, fun θ _ => (he θ).1, fun θ _ => (he θ).2.1⟩
  obtain ⟨g, hg⟩ := hlift.exists_holonomy (by positivity)
  set p : Fin P.card → Fin (m + 1) × Fin (m + 1) := fun j => (P.equivFin.symm j : _) with hp
  have hpP : ∀ j, p j ∈ P := fun j => (P.equivFin.symm j).2
  have hp' : Injective p := Subtype.val_injective.comp P.equivFin.symm.injective
  have hlog := fun j => hφ (p j) (hpP j)
  refine ⟨ρ, ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩, g, ⟨e, hlift, hg⟩,
    isQuasipositive_of_halfTurns (a := fun j => (p j).1) (b := fun j => (p j).2) (Q := Q)
      ?_ (fun j => (hP _ (hpP j)).2) (fun c c' hcc h => ?_) (by positivity)
      (fun c c' h => le_of_eq_of_le (by ring) (hdle ⟨(c, c'), h⟩)) hc (fun θ => (he θ).1)
      (fun θ => ?_) (fun c θ => ((he θ).2.2 c).trans_le (min_le_right _ _)) hlog hg⟩
  · refine Injective.sumElim (fun i j h => hp' (hPQ _ (hpP i) _ (hpP j) (congrArg Q h)))
      (fun i j h => hp' (hPQ _ (hpP i) _ (hpP j) ?_)) fun i j h => ?_
    · rw [(hP _ (hpP i)).2, (hP _ (hpP j)).2, show (p i).2 = (p j).2 from h]
    · have hij := hp'.eq_iff.1 (hPQ _ (hpP i) _ (hpP j) (by
        rw [(hP _ (hpP j)).2, show (p i).1 = (p j).2 from h]))
      subst hij
      exact (hP _ (hpP i)).1 h
  · rcases hPeq c c' hcc h with h | h
    · exact ⟨P.equivFin ⟨_, h⟩, Or.inl (by simp [hp])⟩
    · exact ⟨P.equivFin ⟨_, h⟩, Or.inr (by simp [hp])⟩
  · rw [(he (θ + 2 * π)).2.1, periodic_circleMap v ρ θ, ← (he θ).2.1]

end Braid
