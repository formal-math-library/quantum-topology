/-
The equation of the holomorphic curves near a given one is nearly linear.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphLinear

/-!
# The remainder of the equation of holomorphic curves

The holomorphic curves near an immersed holomorphic curve are the solutions of an equation
`df(Y) + i df(iY) + T f = Q (z, f, df)`.  The term `Q` is at most quadratic, with one constant for
all points of the curve.

## Main results

* `EmbeddedContact.IsNormalBox.hasUniformDerivBounds_of_contDiffOn`: smooth structures.
* `EmbeddedContact.exists_norm_fderiv_graphTerm_add_le`: the bound for its derivative.
* `EmbeddedContact.exists_norm_graphTerm_sub_add_le`: the bound for the remainder.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes FloerAnalysis Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {e : v.Domain → ℝ × Space}
  {E : TangentBundle (𝓡 3) M → M} {Y : v.Domain → ℂ} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

section Boxes

variable {r : ℝ} {x₀ : M} {κ : ℂ → v.Domain} {Ω : Set ℂ} (h : IsNormalBox α J E v e Y r x₀ κ Ω)
include h

/-- The points of the normal discs lie in a small part of the chart. -/
theorem IsNormalBox.exists_isOpen : ∃ U : Set Space, IsOpen U ∧ IsCompact (closure U) ∧
    closure U ⊆ (extChartAt (𝓡 3) x₀).target ∧
      ∀ x ∈ Ω ×ˢ ball (0 : ℂ) r, (normalDerivInChart α J E v e Y x₀ (κ x.1) x.2).1 ∈ U := by
  obtain ⟨C, hC, hC', hCG⟩ := h.isBoundedMap.exists_isCompact
  obtain ⟨U, hU, hCU, hUT, hU'⟩ := exists_open_between_and_isCompact_closure
    (hC'.image continuous_fst) (isOpen_extChartAt_target (I := 𝓡 3) x₀)
      (image_subset_iff.2 fun y hy => (hC hy).1)
  exact ⟨U, hU, hU', hUT, fun x hx => hCU (mem_image_of_mem _ (hCG hx))⟩

variable {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  (hX : ContDiffOn ℝ ∞ (chartStructure X x₀) (extChartAt (𝓡 3) x₀).target)
include hX

/-- A smooth structure has bounded derivatives in the coordinates given by the curve and its normal
discs. -/
theorem IsNormalBox.hasUniformDerivBounds_normalStructure_of_contDiffOn {ι : Type*} :
    HasUniformDerivBounds ⊤ (fun (_ : ι) (x : ℂ × ℂ) => normalStructure α J X E v e Y (κ x.1) x.2)
      (Ω ×ˢ ball 0 r) := by
  obtain ⟨U, hU, hU', hUT, hm⟩ := h.exists_isOpen
  exact h.hasUniformDerivBounds_normalStructure hU (X := fun _ => X) (.of_contDiffOn_isCompact hX
    (isOpen_extChartAt_target x₀).uniqueDiffOn hU' hUT subset_closure hU.uniqueDiffOn) hm

/-- For a smooth structure the terms of the equations have bounded derivatives. -/
theorem IsNormalBox.hasUniformDerivBounds_of_contDiffOn :
    HasUniformDerivBounds ⊤ (fun (ζ : Ω) (q : ℂ × ℂ × ℂ) => graphTerm α J X E v e Y (κ ζ) q)
      (ball 0 r) := by
  obtain ⟨_, hκ, -⟩ := h.exists_isCoordinate
  simpa using (h.hasUniformDerivBounds_graphTerm
    (h.hasUniformDerivBounds_normalStructure_of_contDiffOn hX (ι := Ω))).comp_affine
      (hκ.isOpen.prod isOpen_ball).uniqueDiffOn isOpen_ball.uniqueDiffOn
      (fun _ => ContinuousLinearMap.inr ℝ ℂ (ℂ × ℂ × ℂ)) (fun ζ => (ζ, 0)) (fun _ => le_rfl)
        fun ζ q hq => by simpa using hq

end Boxes

/-- The derivative of the equation of the holomorphic curves near a given one. -/
theorem exists_norm_fderiv_graphTerm_add_le [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) : ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ ∀ z ∈ v.interior,
      ∀ q : ℂ × ℂ × ℂ, ‖q‖ < r →
        let R := graphTerm α J (complexStructure α J) E v e Y z
        DifferentiableAt ℝ R q ∧
          ‖fderiv ℝ R q + (T z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))‖ ≤ K * ‖q‖ := by
  obtain ⟨r, n, x₀, κ, Ω, hr, hbox, hcov⟩ := exists_isNormalBox hα hn hJ hE hv
  have hX (x₀ : M) : ContDiffOn ℝ ∞ (chartStructure (complexStructure α J) x₀)
      (extChartAt (𝓡 3) x₀).target :=
    (isStableStructure_of_isContactForm hα hJ).contDiffOn_chartStructure x₀
  have h1 (j : Fin n) := ((hbox j).hasUniformDerivBounds_of_contDiffOn (hX _)).exists_bounds_two
    isOpen_ball.uniqueDiffOn isOpen_ball (convex_ball 0 r) subset_rfl
  choose C hC0 hC using h1
  obtain ⟨K, hK⟩ := (finite_range C).bddAbove
  refine ⟨max K 0, r, le_max_right K 0, hr, fun z hz q hq => ?_⟩
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcov hz)
  refine ⟨(hC j ⟨ζ, hζ⟩ q (mem_ball_zero_iff.2 hq)).1, ?_⟩
  have h4 := ((hC j ⟨ζ, hζ⟩ 0 (mem_ball_self hr)).2.2.2 q (mem_ball_zero_iff.2 hq)).2
  rw [(hasFDerivAt_graphTerm hα hJ hE hv hz).2.fderiv, sub_neg_eq_add, sub_zero] at h4
  exact h4.trans (mul_le_mul_of_nonneg_right (le_max_of_le_left (hK (mem_range_self j)))
    (norm_nonneg q))

/-- **The remainder** of the equation of the holomorphic curves near a given one. -/
theorem exists_norm_graphTerm_sub_add_le [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) : ∃ K r : ℝ, 0 < r ∧ ∀ z ∈ v.interior,
      ∀ q q' : ℂ × ℂ × ℂ, ‖q‖ < r → ‖q'‖ < r →
        let R := graphTerm α J (complexStructure α J) E v e Y z
        ‖R q - R q' + T z (q.1 - q'.1)‖ ≤ K * (‖q‖ + ‖q'‖) * ‖q - q'‖ := by
  obtain ⟨K, r, hK, hr, h⟩ := exists_norm_fderiv_graphTerm_add_le hα hn hJ hE hv
  refine ⟨K, r, hr, fun z hz q q' hq hq' => ?_⟩
  intro R
  set D := (T z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))
  have hball (p : ℂ × ℂ × ℂ) (hp : p ∈ closedBall (0 : ℂ × ℂ × ℂ) (max ‖q‖ ‖q'‖)) :
      ‖p‖ ≤ ‖q‖ + ‖q'‖ ∧ ‖p‖ < r :=
    have h4 := mem_closedBall_zero_iff.1 hp
    ⟨h4.trans (max_le_add_of_nonneg (norm_nonneg q) (norm_nonneg q')), h4.trans_lt (max_lt hq hq')⟩
  have h4 := (convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun p hp => ((h z hz p (hball p hp).2).1.hasFDerivAt.add D.hasFDerivAt).hasFDerivWithinAt)
    (fun p hp => (h z hz p (hball p hp).2).2.trans (mul_le_mul_of_nonneg_left (hball p hp).1 hK))
    (mem_closedBall_zero_iff.2 (le_max_right _ _)) (mem_closedBall_zero_iff.2 (le_max_left _ _))
  change ‖R q + D q - (R q' + D q')‖ ≤ _ at h4
  rwa [add_sub_add_comm, ← map_sub] at h4

end EmbeddedContact
