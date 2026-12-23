/-
A field on a ball changed inside a connected open set about its zeros.
-/
import Canon.HeegaardFloer.SpinClass
import Canon.Lemmas.EulerStructure.BallChange
import Canon.Lemmas.TopManifold.FiniteHomogeneity

/-!
# Moving the change of a field inside a ball

Let `W` be a field on a closed ball of `ℝ³` that agrees on the boundary sphere with a field without
zeros on the ball, and let `N` be a connected open set of the interior that contains the finitely
many zeros of `W`.  Then some field without zeros agrees with `W` off `N`: a homeomorphism
supported in `N` carries the zeros into a small round ball, and there the field is filled in along
the segments to the boundary sphere.

On a manifold the same holds in finitely many disjoint closed balls of charts at once.

## Main results

* `FloerAnalysis.BallExtension.exists_continuousOn_eq_off`: one ball of `ℝ³`.
* `FloerAnalysis.BallExtension.exists_isRelativeVectorField_eq_off`: disjoint chart balls.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Metric Filter

noncomputable section

namespace FloerAnalysis.BallExtension

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A finite set of a connected open set is carried into a ball about one of its points by a
homeomorphism supported in the open set. -/
theorem exists_homeomorph_image_subset_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Set E} (hN : IsOpen N) (hNc : IsPreconnected N) {q : E}
    (hq : q ∈ N) {ρ : ℝ} (hρ : 0 < ρ) {S : Set E} (hS : S.Finite) (hSN : S ⊆ N) :
    ∃ h : E ≃ₜ E, (∀ x ∉ N, h x = x) ∧ h '' S ⊆ ball q ρ := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨Homeomorph.refl E, fun _ _ => rfl, by simp⟩
  | @insert a S _ hS ih =>
    obtain ⟨haN, hSN⟩ := insert_subset_iff.1 hSN
    obtain ⟨h, hh, hhS⟩ := ih hSN
    -- the points already moved lie in a smaller closed ball `K`
    obtain ⟨ρ₁, hρ₁, hρ₁S⟩ : ∃ ρ₁ < ρ, h '' S ⊆ closedBall q ρ₁ := by
      by_cases hne : (h '' S).Nonempty
      · obtain ⟨y, hy, hmax⟩ := (hS.image h).exists_maximalFor (fun y => dist y q) _ hne
        refine ⟨dist y q, mem_ball.1 (hhS hy), fun x hx => mem_closedBall.2 ?_⟩
        rcases le_total (dist x q) (dist y q) with h' | h'
        · exact h'
        · exact hmax hx h'
      · exact ⟨0, hρ, fun x hx => absurd ⟨x, hx⟩ hne⟩
    have haN' : h a ∈ N := by
      by_contra hna
      exact hna (by rw [h.injective (hh _ hna)]; exact haN)
    have hKb : closedBall q ρ₁ ⊆ ball q ρ := closedBall_subset_ball hρ₁
    -- the points to which `h a` is moved off the ball
    set G : Set E := {y | y ∈ N \ closedBall q ρ₁ ∧
      ∃ g : E ≃ₜ E, g (h a) = y ∧ (∀ x ∉ N, g x = x) ∧ ∀ x ∈ closedBall q ρ₁, g x = x}
    suffices hGb : h a ∈ ball q ρ ∨ (G ∩ ball q ρ).Nonempty by
      rcases hGb with hGb | ⟨y, ⟨-, g, hg, hgN, hgK⟩, hy⟩
      · exact ⟨h, hh, image_insert_eq.subset.trans (insert_subset_iff.2 ⟨hGb, hhS⟩)⟩
      · refine ⟨h.trans g, fun x hx => by rw [Homeomorph.trans_apply, hh x hx, hgN x hx], ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        rcases hx with rfl | hx
        · rwa [Homeomorph.trans_apply, hg]
        · rw [Homeomorph.trans_apply, hgK _ (hρ₁S ⟨x, hx, rfl⟩)]
          exact hhS ⟨x, hx, rfl⟩
    by_cases hab : h a ∈ ball q ρ
    · exact Or.inl hab
    refine Or.inr ?_
    have haG : h a ∈ G :=
      ⟨⟨haN', fun hk => hab (hKb hk)⟩, Homeomorph.refl E, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    -- `G` and the rest of `N \ K` are open
    have hpush : ∀ y ∈ N \ closedBall q ρ₁, ∀ᶠ w in 𝓝 y, w ∈ N \ closedBall q ρ₁ ∧
        ∃ g : E ≃ₜ E, g y = w ∧ (∀ x ∉ N, g x = x) ∧ ∀ x ∈ closedBall q ρ₁, g x = x := by
      intro y hy
      obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1
        ((hN.sdiff isClosed_closedBall).mem_nhds hy)
      filter_upwards [ball_mem_nhds y hδ] with w hw
      obtain ⟨g, hgy, hg⟩ := TopManifold.exists_homeomorph_push_of_norm_lt y (v := w - y)
        (mem_ball_iff_norm.1 hw)
      exact ⟨hsub (ball_subset_closedBall hw), g, by rw [hgy, add_sub_cancel],
        fun x hx => hg x fun hm => hx (hsub hm).1, fun x hx => hg x fun hm => (hsub hm).2 hx⟩
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hGo : IsOpen G := isOpen_iff_mem_nhds.2 fun y ⟨hy, g, hg, hgN, hgK⟩ => by
      filter_upwards [hpush y hy] with w ⟨hw, g', hg', hgN', hgK'⟩
      exact ⟨hw, g.trans g', by rw [Homeomorph.trans_apply, hg, hg'],
        fun x hx => by rw [Homeomorph.trans_apply, hgN x hx, hgN' x hx],
        fun x hx => by rw [Homeomorph.trans_apply, hgK x hx, hgK' x hx]⟩
    have hGco : IsOpen ((N \ closedBall q ρ₁) \ G ∪ N ∩ ball q ρ) := by
      refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      rcases hy with ⟨hy, hyG⟩ | hy
      · filter_upwards [hpush y hy] with w ⟨hw, g', hg', hgN', hgK'⟩
        refine Or.inl ⟨hw, fun ⟨_, g, hg, hgN, hgK⟩ => hyG ⟨hy, g.trans g'.symm, ?_,
          fun x hx => ?_, fun x hx => ?_⟩⟩
        · rw [Homeomorph.trans_apply, hg, Homeomorph.symm_apply_eq, hg']
        · rw [Homeomorph.trans_apply, hgN x hx, Homeomorph.symm_apply_eq, hgN' x hx]
        · rw [Homeomorph.trans_apply, hgK x hx, Homeomorph.symm_apply_eq, hgK' x hx]
      · filter_upwards [(hN.inter isOpen_ball).mem_nhds hy] with w hw using Or.inr hw
    have hdisj : Disjoint G ((N \ closedBall q ρ₁) \ G ∪ N ∩ ball q ρ) :=
      disjoint_left.2 fun y hy hy' => hy'.elim (fun h' => h'.2 hy) fun h' =>
        notMem_empty y (hempty ▸ ⟨hy, h'.2⟩)
    have hqG : q ∈ G := hNc.subset_left_of_subset_union hGo hGco hdisj (fun y hy => ?_)
      ⟨h a, haN', haG⟩ hq
    · exact notMem_empty q (hempty ▸ ⟨hqG, mem_ball_self hρ⟩)
    · by_cases hyG : y ∈ G
      · exact Or.inl hyG
      · exact Or.inr ((em (y ∈ closedBall q ρ₁)).elim (fun hk => Or.inr ⟨hy, hKb hk⟩)
          fun hk => Or.inl ⟨⟨hy, hk⟩, hyG⟩)

/-- The segments joining corresponding points of the spheres of radius `ρ` about `q` and `r`
about `c` stay in the larger closed ball and avoid the smaller open one. -/
theorem segment_mem {c q θ : E3} {r ρ t : ℝ} (hθ : ‖θ‖ = 1) (hsub : ‖c - q‖ ≤ r - ρ)
    (hρ : 0 ≤ ρ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • (q + ρ • θ) + t • (c + r • θ) ∈ closedBall c r \ ball q ρ := by
  have hr : ρ ≤ r := by linarith [norm_nonneg (c - q)]
  refine ⟨(convex_closedBall c r) ?_ ?_ (by linarith [ht.2]) ht.1 (by ring), fun h => ?_⟩
  · rw [mem_closedBall, dist_eq_norm, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev, norm_smul, hθ, Real.norm_of_nonneg hρ]
    linarith
  · simp [norm_smul, hθ, abs_of_nonneg (hρ.trans hr)]
  · rw [mem_ball, dist_eq_norm] at h
    have h1 := real_inner_le_norm ((1 - t) • (q + ρ • θ) + t • (c + r • θ) - q) θ
    have h2 : ⟪(1 - t) • (q + ρ • θ) + t • (c + r • θ) - q, θ⟫_ℝ =
        ρ + t * (⟪c - q, θ⟫_ℝ + r - ρ) := by
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hθ]
      ring
    have h3 : -(r - ρ) ≤ ⟪c - q, θ⟫_ℝ := by
      have h4 := abs_real_inner_le_norm (c - q) θ
      rw [hθ, mul_one] at h4
      linarith [neg_le_of_abs_le h4]
    rw [h2, hθ, mul_one] at h1
    nlinarith [mul_nonneg ht.1 (show 0 ≤ ⟪c - q, θ⟫_ℝ + r - ρ by linarith)]

/-- **One ball.**  A field on a closed ball that agrees on the sphere with a field without zeros,
and whose zeros lie in a connected open subset `N` of the interior, is changed in `N` alone to one
without zeros. -/
theorem exists_continuousOn_eq_off {c : E3} {r : ℝ} {W v : E3 → E3}
    (hW : ContinuousOn W (closedBall c r)) (hv : ContinuousOn v (closedBall c r))
    (hv0 : ∀ y ∈ closedBall c r, v y ≠ 0) (hvW : ∀ y ∈ sphere c r, v y = W y)
    {N : Set E3} (hN : IsOpen N) (hNc : IsPreconnected N) (hNb : N ⊆ ball c r) {q : E3}
    (hq : q ∈ N) (hfin : {y ∈ closedBall c r | W y = 0}.Finite)
    (hzero : {y ∈ closedBall c r | W y = 0} ⊆ N) :
    ∃ u : E3 → E3, ContinuousOn u (closedBall c r) ∧ (∀ y ∈ closedBall c r, u y ≠ 0) ∧
      ∀ y ∈ closedBall c r, y ∉ N → u y = W y := by
  classical
  obtain ⟨ρ, hρ, hρN⟩ := nhds_basis_closedBall.mem_iff.1 (hN.mem_nhds hq)
  obtain ⟨h, hh, hhS⟩ := exists_homeomorph_image_subset_ball hN hNc hq hρ hfin hzero
  have hr0 : 0 ≤ r := dist_nonneg.trans (mem_ball.1 (hNb hq)).le
  have hsub : ‖c - q‖ ≤ r - ρ := by
    rcases eq_or_ne q c with rfl | hne
    · obtain ⟨θ, hθ⟩ := exists_norm_eq E3 hρ.le
      have := hNb (hρN (show q + θ ∈ closedBall q ρ by simp [hθ]))
      rw [mem_ball, dist_self_add_left, hθ] at this
      simpa using this.le
    · have h0 : 0 < ‖q - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have := hNb (hρN (show q + (ρ / ‖q - c‖) • (q - c) ∈ closedBall q ρ by
        simp [norm_smul, abs_of_pos hρ, h0.ne']))
      rw [mem_ball, dist_eq_norm, add_sub_right_comm] at this
      nth_rw 1 [← one_smul ℝ (q - c)] at this
      rw [← add_smul, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
        div_mul_cancel₀ _ h0.ne', norm_sub_rev] at this
      linarith
  -- `n` has no zero off the open small ball
  set n : E3 → E3 := fun y => W (h.symm y) with hn
  have hD : ∀ y ∈ closedBall c r, h.symm y ∈ closedBall c r := fun y hy => by
    by_cases hyN : h.symm y ∈ N
    · exact ball_subset_closedBall (hNb hyN)
    · rwa [← hh _ hyN, h.apply_symm_apply] at *
  have hnc : ContinuousOn n (closedBall c r) := hW.comp h.symm.continuous.continuousOn hD
  have hn0 : ∀ y ∈ closedBall c r \ ball q ρ, n y ≠ 0 := fun y hy h0 =>
    hy.2 (hhS ⟨h.symm y, ⟨hD y hy.1, h0⟩, h.apply_symm_apply y⟩)
  -- the filling of the small ball
  set s : E3 → ℝ := fun y => ‖y - q‖ / ρ with hs
  set outer : E3 → E3 := fun y =>
    (1 - (2 - 2 * s y)) • (q + (ρ / ‖y - q‖) • (y - q)) +
      (2 - 2 * s y) • (c + (r / ‖y - q‖) • (y - q)) with houter
  set inner : E3 → E3 := fun y => c + (2 * r / ρ) • (y - q) with hinner
  set fill : E3 → E3 := fun y => if 1 / 2 ≤ s y then n (outer y) else v (inner y) with hfill
  have hsc : Continuous s := by fun_prop
  have houtmem : ∀ y ∈ closedBall q ρ, 1 / 2 ≤ s y → outer y ∈ closedBall c r \ ball q ρ := by
    intro y hy hsy
    have h0 : 0 < ‖y - q‖ := by
      have : ρ / 2 ≤ ‖y - q‖ := by
        rw [hs, le_div_iff₀ hρ] at hsy; linarith
      linarith
    have hle : s y ≤ 1 := (div_le_one hρ).2 (mem_closedBall_iff_norm.1 hy)
    have := segment_mem (θ := (1 / ‖y - q‖) • (y - q)) (t := 2 - 2 * s y)
      (by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp) hsub hρ.le
      ⟨by linarith, by linarith⟩
    rwa [smul_smul, smul_smul, mul_one_div, mul_one_div] at this
  have hinmem : ∀ y, s y ≤ 1 / 2 → inner y ∈ closedBall c r := fun y hy => by
    rw [hs, div_le_iff₀ hρ] at hy
    simp only [hinner, mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 * r / ρ by positivity)]
    calc 2 * r / ρ * ‖y - q‖ ≤ 2 * r / ρ * (1 / 2 * ρ) := by gcongr
      _ = r := by field_simp
  have hfillc : ContinuousOn fill (closedBall q ρ) := by
    refine ContinuousOn.if (fun y hy => ?_) ?_ ?_
    · obtain ⟨hy, hfr⟩ := hy
      have hsy : s y = 1 / 2 := by
        simpa using (frontier_le_subset_eq continuous_const hsc hfr).symm
      have h0 : ‖y - q‖ = ρ / 2 := by
        rw [hs] at hsy; field_simp at hsy; linarith
      have he : outer y = inner y := by
        simp only [houter, hinner, h0, hsy]
        norm_num
        field_simp
      have hsph : inner y ∈ sphere c r := by
        simp only [hinner, mem_sphere, dist_self_add_left, norm_smul, h0, Real.norm_eq_abs,
          abs_of_nonneg (show (0 : ℝ) ≤ 2 * r / ρ by positivity)]
        field_simp
      have hout : inner y ∉ N := fun hm => (ne_of_lt (mem_ball.1 (hNb hm))) hsph
      show n (outer y) = v (inner y)
      rw [he, hn, hvW _ hsph]
      conv_rhs => rw [← h.symm_apply_apply (inner y), hh _ hout]
    · have hc : ContinuousOn outer {y | 1 / 2 ≤ s y} := by
        have hd : ∀ y ∈ {y : E3 | 1 / 2 ≤ s y}, ‖y - q‖ ≠ 0 := fun y hy h0 => by
          simp [hs, h0] at hy
          linarith
        simp only [houter]
        fun_prop (disch := assumption)
      refine hnc.comp (hc.mono ?_) fun y hy => (houtmem y hy.1 ?_).1
      · exact inter_subset_right.trans
          (closure_minimal (fun y hy => hy) (isClosed_le continuous_const hsc))
      · exact closure_minimal (fun y hy => hy) (isClosed_le continuous_const hsc) hy.2
    · refine hv.comp (Continuous.continuousOn (by simp only [hinner]; fun_prop)) fun y hy =>
        hinmem y (closure_minimal (t := {y | s y ≤ 1 / 2}) (fun y (hy : ¬ _) => (not_le.1 hy).le)
          (isClosed_le hsc continuous_const) hy.2)
  have hfill0 : ∀ y ∈ closedBall q ρ, fill y ≠ 0 := fun y hy => by
    simp only [hfill]
    split_ifs with hsy
    · exact hn0 _ (houtmem y hy hsy)
    · exact hv0 _ (hinmem y (not_le.1 hsy).le)
  have hfilleq : ∀ y ∈ sphere q ρ, fill y = n y := fun y hy => by
    have h0 : ‖y - q‖ = ρ := mem_sphere_iff_norm.1 hy
    have hsy : s y = 1 := by simp [hs, h0, hρ.ne']
    simp only [hfill, hsy, if_pos (show (1 : ℝ) / 2 ≤ 1 by norm_num), houter, h0]
    norm_num [div_self hρ.ne']
  -- the whole ball
  set U : E3 → E3 := fun y => if y ∈ closedBall q ρ then fill y else n y with hU
  have hUc : ContinuousOn U (closedBall c r) := by
    refine ContinuousOn.if (fun y hy => hfilleq y ?_) (hfillc.mono ?_) (hnc.mono inter_subset_left)
    · have := hy.2
      rwa [show {a | a ∈ closedBall q ρ} = closedBall q ρ from rfl,
        frontier_closedBall q hρ.ne'] at this
    · exact inter_subset_right.trans isClosed_closedBall.closure_subset
  have hhD : ∀ y ∈ closedBall c r, h y ∈ closedBall c r := fun y hy => by
    by_cases hyN : h y ∈ N
    · exact ball_subset_closedBall (hNb hyN)
    · rwa [h.injective (hh _ hyN)]
  refine ⟨fun y => U (h y), hUc.comp h.continuous.continuousOn hhD, fun y hy => ?_,
    fun y hy hyN => ?_⟩
  · simp only [hU]
    split_ifs with hyb
    · exact hfill0 _ hyb
    · exact hn0 _ ⟨hhD y hy, fun hm => hyb (ball_subset_closedBall hm)⟩
  · have hyb : h y ∉ closedBall q ρ := by rw [hh y hyN]; exact fun hm => hyN (hρN hm)
    simp only [hU, if_neg hyb, hn, h.symm_apply_apply]

open SmoothEulerStructure SmoothEulerStructure.BallChange

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {w v : ∀ q : M, TangentSpace (𝓡 3) q}

omit [T2Space M] in
/-- A field in one chart ball changed in a connected open subset of its interior. -/
theorem exists_coordinates_eq_off (hw : Continuous fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M))
    (hv : IsRelativeVectorField (𝓡 3) v) {B N : Set M}
    (hB : HeegaardFloer.IsGeneratorSpinClass.IsChartBall B) (hfr : ∀ q ∈ frontier B, v q = w q)
    (hN : IsOpen N) (hNc : IsPreconnected N) (hNB : N ⊆ B) {p : M} (hp : p ∈ N)
    (hfin : {q ∈ B | w q = 0}.Finite) (hzero : {q ∈ B | w q = 0} ⊆ N) :
    ∃ u : ∀ q : M, TangentSpace (𝓡 3) q,
      ContinuousOn (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) M)) B ∧
        (∀ q ∈ B, u q ≠ 0) ∧ ∀ q ∈ B, q ∉ N → u q = w q := by
  obtain ⟨e, he, c, r, hr, hball, rfl⟩ := hB
  have he1 : e ∈ IsManifold.maximalAtlas (𝓡 3) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by decide) he
  have hed : e.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨fun x hx => (mdifferentiableAt_of_mem_maximalAtlas he1 hx).mdifferentiableWithinAt,
      fun x hx => (mdifferentiableAt_symm_of_mem_maximalAtlas he1 hx).mdifferentiableWithinAt⟩
  have hsrc : e.symm '' closedBall c r ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hball hy)
  have hmem : ∀ q ∈ e.symm '' closedBall c r, e q ∈ closedBall c r := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [e.right_inv (hball hy)]
  have hco : ∀ u : ∀ q : M, TangentSpace (𝓡 3) q, ∀ y ∈ closedBall c r,
      (coordinates e u y = 0 ↔ u (e.symm y) = 0) := fun u y hy => by
    refine ⟨fun h0 => hed.mfderiv_injective (e.map_target (hball hy)) (h0.trans (map_zero _).symm),
      fun h0 => ?_⟩
    simp only [coordinates, h0, map_zero]
    rfl
  have hNim : IsOpen (e '' N) := e.isOpen_image_of_subset_source hN (hNB.trans hsrc)
  have hNb : e '' N ⊆ ball c r := by
    rw [← interior_closedBall c hr.ne']
    exact interior_maximal (image_subset_iff.2 fun q hq => hmem q (hNB hq)) hNim
  obtain ⟨u, huc, hu0, hue⟩ := exists_continuousOn_eq_off (W := coordinates e w)
    (v := coordinates e v) ((continuousOn_coordinates he1 hw).mono hball)
    ((continuousOn_coordinates he1 hv.1).mono hball)
    (fun y hy h0 => hv.2.1 _ ((hco v y hy).1 h0))
    (fun y hy => by
      have hfy : e.symm y ∈ frontier (e.symm '' closedBall c r) := by
        refine ⟨subset_closure ⟨y, sphere_subset_closedBall hy, rfl⟩, fun hi => ?_⟩
        have hsub : e '' interior (e.symm '' closedBall c r) ⊆ ball c r := by
          rw [← interior_closedBall c hr.ne']
          exact interior_maximal
            (image_subset_iff.2 fun q hq => hmem q (interior_subset hq))
            (e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hsrc))
        exact (mem_ball.1 (hsub ⟨_, hi, e.right_inv (hball (sphere_subset_closedBall hy))⟩)).ne
          (mem_sphere.1 hy)
      simp only [coordinates, hfr _ hfy]
      rfl)
    hNim (hNc.image e (e.continuousOn.mono (hNB.trans hsrc))) hNb ⟨p, hp, rfl⟩
    ((hfin.image e).subset fun y hy => ⟨e.symm y, ⟨⟨y, hy.1, rfl⟩, (hco w y hy.1).1 hy.2⟩,
      e.right_inv (hball hy.1)⟩)
    (fun y hy => ⟨e.symm y, hzero ⟨⟨y, hy.1, rfl⟩, (hco w y hy.1).1 hy.2⟩,
      e.right_inv (hball hy.1)⟩)
  refine ⟨fun q => vectorAt e q (u (e q)) q, ?_, fun q hq h0 => ?_, fun q hq hqN => ?_⟩
  · exact continuousOn_vectorAt he1 continuousOn_id
      (huc.comp (e.continuousOn.mono hsrc) hmem) hsrc
  · exact hu0 _ (hmem q hq)
      (hed.symm.mfderiv_injective (e.map_source (hsrc hq)) (h0.trans (map_zero _).symm))
  · show vectorAt e q (u (e q)) q = w q
    rw [hue _ (hmem q hq) (fun ⟨p', hp', he'⟩ => hqN (e.injOn (hsrc (hNB hp')) (hsrc hq) he' ▸ hp')),
      vectorAt_coordinates hed w (hsrc hq)]

/-- **Disjoint balls.**  If a field without zeros equals `w` off finitely many disjoint chart
balls, and the zeros of `w` in each ball lie in a connected open subset of it, then some field
without zeros equals `w` off these open subsets. -/
theorem exists_isRelativeVectorField_eq_off
    (hw : Continuous fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M))
    (hv : IsRelativeVectorField (𝓡 3) v) {ι : Type*} [Finite ι] {B N : ι → Set M}
    (hB : ∀ i, HeegaardFloer.IsGeneratorSpinClass.IsChartBall (B i))
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) (hvw : ∀ q ∉ ⋃ i, B i, v q = w q)
    (hN : ∀ i, IsOpen (N i)) (hNc : ∀ i, IsPreconnected (N i)) (hNB : ∀ i, N i ⊆ B i)
    (hNe : ∀ i, (N i).Nonempty) (hfin : {q | w q = 0}.Finite)
    (hzero : ∀ i, {q ∈ B i | w q = 0} ⊆ N i) :
    ∃ u, IsRelativeVectorField (𝓡 3) u ∧ ∀ q ∉ ⋃ i, N i, u q = w q := by
  classical
  have hcl : ∀ i, IsClosed (B i) := fun i => by
    obtain ⟨e, -, c, r, -, hball, hi⟩ := hB i
    exact hi ▸ ((isCompact_closedBall c r).image_of_continuousOn
      (e.continuousOn_symm.mono hball)).isClosed
  have hfr : ∀ i, ∀ q ∈ frontier (B i), v q = w q := fun i q hq => by
    have hU : IsOpen (⋃ (j) (_ : j ≠ i), B j)ᶜ :=
      (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => hcl j).isOpen_compl
    have hqU : q ∈ (⋃ (j) (_ : j ≠ i), B j)ᶜ := by
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun j hj hm => disjoint_left.1 (hd hj) hm (frontier_subset_iff_isClosed.2 (hcl i) hq)
    rw [frontier_eq_closure_inter_closure] at hq
    have hq2 : q ∈ closure ((⋃ (j) (_ : j ≠ i), B j)ᶜ ∩ (B i)ᶜ) :=
      hU.inter_closure ⟨hqU, hq.2⟩
    have hsub : (⋃ (j) (_ : j ≠ i), B j)ᶜ ∩ (B i)ᶜ ⊆
        {x | (⟨x, v x⟩ : TangentBundle (𝓡 3) M) = ⟨x, w x⟩} := fun x ⟨hx, hxi⟩ => by
      simp only [mem_compl_iff, mem_iUnion, not_exists] at hx
      refine congrArg _ (hvw x ?_)
      simp only [mem_iUnion, not_exists]
      intro j hm
      rcases eq_or_ne j i with rfl | hj
      exacts [hxi hm, hx j hj hm]
    set e := chartAt E3 q
    have he : e ∈ IsManifold.maximalAtlas (𝓡 3) 1 M := IsManifold.chart_mem_maximalAtlas q
    have hq3 := e.open_source.closure_inter ⟨hq2, mem_chart_source E3 q⟩
    have hc : ContinuousWithinAt (fun x => (coordinates e v (e x), coordinates e w (e x)))
        e.source q :=
      ((((continuousOn_coordinates he hv.1).comp e.continuousOn e.mapsTo).prodMk
        ((continuousOn_coordinates he hw).comp e.continuousOn e.mapsTo)) q (mem_chart_source E3 q))
    have heq := (hc.mono inter_subset_right).mem_closure hq3 (t := {p : E3 × E3 | p.1 = p.2})
      fun x hx => by
        have h := eq_of_heq (Bundle.TotalSpace.ext_iff.1 (hsub hx.1)).2
        have h' : v (e.symm (e x)) = w (e.symm (e x)) := by rw [e.left_inv hx.2]; exact h
        exact congrArg (mfderiv (𝓡 3) (𝓡 3) e (e.symm (e x))) h'
    rw [(isClosed_eq continuous_fst continuous_snd).closure_eq] at heq
    have hed : e.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨fun x hx => (mdifferentiableAt_of_mem_maximalAtlas he hx).mdifferentiableWithinAt,
        fun x hx => (mdifferentiableAt_symm_of_mem_maximalAtlas he hx).mdifferentiableWithinAt⟩
    rw [← vectorAt_coordinates hed v (mem_chart_source E3 q),
      ← vectorAt_coordinates hed w (mem_chart_source E3 q)]
    exact congrArg (fun y => vectorAt e q y q) heq
  choose u huc hu0 hue using fun i => exists_coordinates_eq_off hw hv (hB i) (hfr i) (hN i) (hNc i)
    (hNB i) (hNe i).choose_spec (hfin.subset fun q hq => hq.2) (hzero i)
  let U : ∀ q : M, TangentSpace (𝓡 3) q := fun q =>
    if hq : ∃ i, q ∈ B i then u hq.choose q else w q
  have hUB : ∀ i, ∀ q ∈ B i, U q = u i q := fun i q hq => by
    have h : ∃ j, q ∈ B j := ⟨i, hq⟩
    simp only [U, dif_pos h]
    rw [not_ne_iff.1 fun hne => disjoint_left.1 (hd hne) h.choose_spec hq]
  have hUout : ∀ q, (∀ i, q ∉ N i) → U q = w q := fun q hq => by
    by_cases h : ∃ i, q ∈ B i
    · obtain ⟨i, hi⟩ := h
      rw [hUB i q hi, hue i q hi (hq i)]
    · simp only [U, dif_neg h]
  refine ⟨U, ⟨?_, fun q h0 => ?_, fun q hq => ?_⟩, fun q hq => hUout q (by simpa using hq)⟩
  · have hout : ContinuousOn (fun q => (⟨q, U q⟩ : TangentBundle (𝓡 3) M)) (⋂ i, (N i)ᶜ) :=
      hw.continuousOn.congr fun q hq =>
        congrArg (Bundle.TotalSpace.mk q) (hUout q (mem_iInter.1 hq))
    have hcov : (⋂ i, (N i)ᶜ) ∪ (⋃ i, B i) = univ := eq_univ_of_forall fun q => by
      by_cases h : ∀ i, q ∉ N i
      · exact Or.inl (mem_iInter.2 h)
      · rw [not_forall_not] at h
        exact Or.inr (mem_iUnion.2 (h.imp fun i hi => hNB i hi))
    rw [← continuousOn_univ, ← hcov]
    exact hout.union_of_isClosed
      ((locallyFinite_of_finite B).continuousOn_iUnion hcl fun i =>
        (huc i).congr fun q hq => congrArg (Bundle.TotalSpace.mk q) (hUB i q hq))
      (isClosed_iInter fun i => (hN i).isClosed_compl) (isClosed_iUnion_of_finite hcl)
  · by_cases h : ∃ i, q ∈ B i
    · obtain ⟨i, hi⟩ := h
      exact hu0 i q hi (by rwa [← hUB i q hi])
    · rw [hUout q fun i hi => h ⟨i, hNB i hi⟩] at h0
      exact hv.2.1 q ((hvw q (by simpa using h)).trans h0)
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
    exact absurd hq (notMem_empty q)

end FloerAnalysis.BallExtension
