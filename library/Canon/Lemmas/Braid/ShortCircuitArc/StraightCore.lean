/-
A knot along the straightened strands: the vertical ends, the arcs and the velocity on a strand.
-/
import Canon.Lemmas.Braid.ShortCircuitArc.Traverse

/-!
# A knot along the straightened strands, on one strand

Let the knot `K` run along the straightened strands of the word `w` in turn
(`Braid.ShortCircuitArc.IsStraight`).  On the strand `j` the knot is the point of the
straightened strand at the depth `1 - height`, and the height moves in one direction.  Hence:

* `Braid.ShortCircuitArc.IsStraight.eq_of_three_quarters_le`,
  `Braid.ShortCircuitArc.IsStraight.eq_of_le_quarter`: at the heights from `3 / 4` on and up to
  `1 / 4` the knot is on the vertical segment over the place `j` (the word does not permute the
  strands);
* `Braid.ShortCircuitArc.IsStraight.image_Icc`: between two parameters of the strand the knot
  runs through the piece of the straightened strand between the two depths;
* `Braid.ShortCircuitArc.IsStraight.deriv_eq_smul`: the velocity of the knot is the speed of its
  height times the velocity of the straightened strand with respect to the height.
-/

open Set
open scoped Manifold ContDiff

namespace Braid.ShortCircuitArc

open MonotoneInterpolation

variable {k : ℕ} {w : List (Fin (2 * k + 1 - 1) × Bool)}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {a b : ℕ → ℝ}

/-- On the strand `j`, at the heights from `3 / 4` on, the knot is on the vertical segment over
the place `j`. -/
theorem IsStraight.eq_of_three_quarters_le (hS : IsStraight w K a b) {j : ℕ} (hj : j ≤ 2 * k)
    {t : ℝ} (ht : t ∈ Icc (a j) (b j)) (h : 3 / 4 ≤ K 0 t 2) :
    K 0 t = !₂[(j : ℝ), 0, K 0 t 2] := by
  have h1 := hS.on j (by omega) t ht
  rw [spoint_of_le w _ (show 1 - K 0 t 2 ≤ 1 / 4 by linarith), sub_sub_cancel] at h1
  exact h1

/-- On the strand `j`, at the heights up to `1 / 4`, the knot is on the vertical segment over
the place `j`. -/
theorem IsStraight.eq_of_le_quarter (hS : IsStraight w K a b) {j : ℕ} (hj : j ≤ 2 * k)
    {t : ℝ} (ht : t ∈ Icc (a j) (b j)) (h : K 0 t 2 ≤ 1 / 4) :
    K 0 t = !₂[(j : ℝ), 0, K 0 t 2] := by
  have h1 := hS.on j (by omega) t ht
  rw [spoint_of_ge w _ (show 3 / 4 ≤ 1 - K 0 t 2 by linarith), sub_sub_cancel, hS.perm] at h1
  exact h1

/-- The height of a knot of space is a continuous function of the parameter. -/
private theorem continuous_height : Continuous fun u => K 0 u 2 :=
  (Knot.OneBridge.contDiff_coord K 2).continuous

/-- Between two parameters of a strand the height stays between the heights at the two
parameters: it moves in one direction along the strand. -/
private theorem IsStraight.height_mem_uIcc (hS : IsStraight w K a b) {j : ℕ} (hj : j ≤ 2 * k)
    {t₁ t₂ t : ℝ} (h₁ : a j ≤ t₁) (h₂ : t₂ ≤ b j) (ht : t ∈ Icc t₁ t₂) :
    K 0 t 2 ∈ uIcc (K 0 t₁ 2) (K 0 t₂ 2) := by
  have hm₁ : t₁ ∈ Icc (a j) (b j) := ⟨h₁, (ht.1.trans ht.2).trans h₂⟩
  have hm₂ : t₂ ∈ Icc (a j) (b j) := ⟨h₁.trans (ht.1.trans ht.2), h₂⟩
  have hm : t ∈ Icc (a j) (b j) := ⟨h₁.trans ht.1, ht.2.trans h₂⟩
  rw [mem_uIcc]
  by_cases he : Even j
  · have hanti : StrictAntiOn (fun u => K 0 u 2) (Icc (a j) (b j)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_height.continuousOn
        fun x hx => hS.deriv_neg j hj he x (interior_subset hx)
    exact Or.inr ⟨hanti.antitoneOn hm hm₂ ht.2, hanti.antitoneOn hm₁ hm ht.1⟩
  · have hmono : StrictMonoOn (fun u => K 0 u 2) (Icc (a j) (b j)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_height.continuousOn
        fun x hx => hS.deriv_pos j hj he x (interior_subset hx)
    exact Or.inl ⟨hmono.monotoneOn hm₁ hm ht.1, hmono.monotoneOn hm hm₂ ht.2⟩

/-- Between two parameters of the strand `j` the knot runs through the piece of the straightened
strand between the corresponding depths. -/
theorem IsStraight.image_Icc (hS : IsStraight w K a b) {j : ℕ} (hj : j < 2 * k + 1)
    {t₁ t₂ : ℝ} (h₁ : a j ≤ t₁) (h12 : t₁ ≤ t₂) (h₂ : t₂ ≤ b j) :
    K 0 '' Icc t₁ t₂ = spoint w ⟨j, hj⟩ '' uIcc (1 - K 0 t₁ 2) (1 - K 0 t₂ 2) := by
  have hsub : ∀ t ∈ Icc t₁ t₂, t ∈ Icc (a j) (b j) := fun t ht =>
    ⟨h₁.trans ht.1, ht.2.trans h₂⟩
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨1 - K 0 t 2, ?_, (hS.on j hj t (hsub t ht)).symm⟩
    have hm := hS.height_mem_uIcc (by omega) h₁ h₂ ht
    rw [mem_uIcc] at hm ⊢
    rcases hm with hm | hm
    · exact Or.inr ⟨by linarith [hm.2], by linarith [hm.1]⟩
    · exact Or.inl ⟨by linarith [hm.2], by linarith [hm.1]⟩
  · rintro ⟨σ, hσ, rfl⟩
    have hσ' : 1 - σ ∈ uIcc (K 0 t₁ 2) (K 0 t₂ 2) := by
      rw [mem_uIcc] at hσ ⊢
      rcases hσ with hm | hm
      · exact Or.inr ⟨by linarith [hm.2], by linarith [hm.1]⟩
      · exact Or.inl ⟨by linarith [hm.2], by linarith [hm.1]⟩
    obtain ⟨t, ht, hzt⟩ := intermediate_value_uIcc (f := fun u => K 0 u 2)
      continuous_height.continuousOn hσ'
    rw [uIcc_of_le h12] at ht
    have hzt' : K 0 t 2 = 1 - σ := hzt
    refine ⟨t, ht, (hS.on j hj t (hsub t ht)).trans ?_⟩
    rw [hzt', sub_sub_cancel]

/-- A straightened strand is a smooth curve in the height. -/
private theorem contDiff_spoint_one_sub {n : ℕ} (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    ContDiff ℝ ∞ fun ζ : ℝ => spoint w i (1 - ζ) := by
  have hs : ContDiff ℝ ∞ fun ζ : ℝ => strand w i (w.length * flatDepth (1 - ζ)) :=
    (contDiff_strand w i).comp
      (contDiff_const.mul ((contDiff_switch _ _).comp (contDiff_const.sub contDiff_id)))
  have hre : ContDiff ℝ ∞ fun ζ : ℝ => (strand w i (w.length * flatDepth (1 - ζ))).re :=
    Complex.reCLM.contDiff.comp hs
  have him : ContDiff ℝ ∞ fun ζ : ℝ => (strand w i (w.length * flatDepth (1 - ζ))).im :=
    Complex.imCLM.contDiff.comp hs
  have hid : ContDiff ℝ ∞ fun ζ : ℝ => 1 - (1 - ζ) :=
    contDiff_const.sub (contDiff_const.sub contDiff_id)
  rw [contDiff_euclidean]
  intro l
  fin_cases l
  · exact hre
  · exact him
  · exact hid

/-- The velocity of the knot on the strand `j`: the speed of its height times the velocity of the
straightened strand with respect to the height. -/
theorem IsStraight.deriv_eq_smul (hS : IsStraight w K a b) {j : ℕ} (hj : j < 2 * k + 1)
    {t : ℝ} (ht : t ∈ Ioo (a j) (b j)) :
    deriv (K 0) t = deriv (fun u => K 0 u 2) t •
      deriv (fun ζ : ℝ => spoint w ⟨j, hj⟩ (1 - ζ)) (K 0 t 2) := by
  have hF : HasDerivAt (fun ζ : ℝ => spoint w ⟨j, hj⟩ (1 - ζ))
      (deriv (fun ζ : ℝ => spoint w ⟨j, hj⟩ (1 - ζ)) (K 0 t 2)) (K 0 t 2) :=
    ((contDiff_spoint_one_sub w ⟨j, hj⟩).differentiable (by simp) _).hasDerivAt
  have hz : HasDerivAt (fun u => K 0 u 2) (deriv (fun u => K 0 u 2) t) t :=
    ((Knot.OneBridge.contDiff_coord K 2).differentiable (by simp) t).hasDerivAt
  have heq : K 0 =ᶠ[nhds t] (fun ζ : ℝ => spoint w ⟨j, hj⟩ (1 - ζ)) ∘ fun u => K 0 u 2 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact hS.on j hj u ⟨hu.1.le, hu.2.le⟩
  exact ((hF.scomp t hz).congr_of_eventuallyEq heq).deriv

end Braid.ShortCircuitArc
