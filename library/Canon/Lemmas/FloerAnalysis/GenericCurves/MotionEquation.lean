/-
The linearised equation of a holomorphic disc at the motions of one point of its tuples.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointMotion

/-!
# The equation for moving points

The points of a tuple without double points move independently, so a motion of the tuple is given by
the velocities of its points. For a motion of one point of the tuples of a holomorphic disc, the
linearised equation of the disc is the Cauchy-Riemann equation for the velocity of this point.

## Main results

* `FloerAnalysis.GenericCurves.eq_of_pointVelocity_eq`: motions with the same velocities.
* `FloerAnalysis.GenericCurves.linearExpr_pointMotion`: the equation for motions of one point.
-/

open Complex Filter FloerAnalysis.TR HeegaardFloer Metric Set SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] {d : ℕ}
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Tα Tβ : Set (SymmetricProductSpace S d)} {x y : SymmetricProductSpace S d}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {ξ : StripSections d p}
  {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}

/-- A motion of a tuple without double points is given by **the velocities of its points**. -/
theorem eq_of_pointVelocity_eq (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ} (hq : q ∈ strip) (hn : (points (stripForm u q)).Nodup)
    {X Y : Fin d → ℂ} (hXY : ∀ s ∈ points (stripForm u q), ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ∃ (c : ℂ) (r : ℝ), closedBall c r ⊆ φ.target ∧ stripForm u q ∈ onePoint φ c r d ∧
        s ∈ φ.source ∧ ‖φ s - c‖ < r ∧
        pointVelocity Φ φ c r (q, CR.rep ξ q) X = pointVelocity Φ φ c r (q, CR.rep ξ q) Y) :
    X = Y := by
  obtain ⟨s, hs⟩ := isQuotientMap_mk.surjective (stripForm u q)
  have hinj : Function.Injective s := by
    rwa [← hs, points_mk, Multiset.coe_nodup, List.nodup_ofFn] at hn
  have h1 (k : Fin d) : points (stripForm u q) = s k ::ₘ (Finset.univ.erase k).val.map s :=
    hs ▸ points_mk_eq_cons s k
  choose φ hφ c r hc hφq hsφ hsr hXY using fun k =>
    hXY (s k) (h1 k ▸ Multiset.mem_cons_self _ _)
  have h2 (k : Fin d) : ∀ p ∈ (Finset.univ.erase k).val.map s, p ∈ (φ k).source →
      r k < ‖φ k p - c k‖ := by
    obtain ⟨t, h3, -, -, h4⟩ := exists_points_eq_cons_coordinate (hφq k) (p := s k) (by
      rw [coordinate_eq_of_mem (hφq k) (h1 k ▸ Multiset.mem_cons_self _ _) (hsφ k) (hsr k),
        add_sub_cancel, (φ k).left_inv (hsφ k)])
    rwa [(Multiset.cons_inj_right (s k)).1 ((h1 k).symm.trans h3)]
  let N : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := ∑ k, (pointMotion Ψ u (φ k) (c k) (r k) q).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k)
  let D (k : Fin d) := pointVelocity Φ (φ k) (c k) (r k) (q, CR.rep ξ q)
  have hDN (v : Fin d → ℂ) (k : Fin d) : D k (N v) = v k := by
    simp only [N, sum_apply, ContinuousLinearMap.comp_apply, map_sum,
      ContinuousLinearMap.proj_apply]
    refine (Finset.sum_eq_single k (fun j _ hjk => ?_) (by simp)).trans ?_
    · have hj : s j ∈ (Finset.univ.erase k).val.map s :=
        Multiset.mem_map_of_mem s (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩)
      exact (pointVelocity_pointMotion h hξ (hφ j) (hc j) hq (h1 j) (hsφ j) (hsr j) (h2 j) _).2 _
        (hφ k) _ _ (hc k) (hφq k) (h2 k _ hj)
    · exact (pointVelocity_pointMotion h hξ (hφ k) (hc k) hq (h1 k) (hsφ k) (hsr k) (h2 k) _).1
  have hN : Function.Surjective N := LinearMap.injective_iff_surjective (f := N.toLinearMap).1
    fun v w hvw => funext fun k => (hDN v k).symm.trans ((congrArg (D k) hvw).trans (hDN w k))
  obtain ⟨v, rfl⟩ := hN X
  obtain ⟨w, rfl⟩ := hN Y
  exact congrArg N (funext fun k => (hDN v k).symm.trans ((hXY k).trans (hDN w k)))

/-- **The equation for a moving point**: the linearised equation of the disc at a motion of one
point with the velocity `f` is the Cauchy-Riemann equation for `f`. -/
theorem linearExpr_pointMotion (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {q : ℝ × ℝ} (hq : q ∈ openStrip)
    (hqs : stripForm u q ∈ onePoint φ c r d) (hn : (points (stripForm u q)).Nodup) {f : ℝ × ℝ → ℂ}
    (hf : DifferentiableAt ℝ f q) :
    linearExpr Φ (complexStructurePath _) (CR.rep ξ) (fun a => pointMotion Ψ u φ c r a (f a)) q =
      pointMotion Ψ u φ c r q (fderiv ℝ f q (1, 0) + I * fderiv ℝ f q (0, 1)) := by
  have hsub : openStrip ⊆ strip := fun q hq => ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
  have hu : ContinuousAt (stripForm u) q := (StripDisc.continuousOn_stripForm u).continuousAt
    (mem_of_superset (isOpen_openStrip.mem_nhds hq) hsub)
  have hO : {q ∈ openStrip | stripForm u q ∈ onePoint φ c r d} ∈ 𝓝 q :=
    inter_mem (isOpen_openStrip.mem_nhds hq) (hu.eventually ((isOpen_onePoint hc).mem_nhds hqs))
  have hη : DifferentiableAt ℝ (fun a => pointMotion Ψ u φ c r a (f a)) q :=
    (((contDiffOn_pointMotion h hsm hξ hφ hc).contDiffAt hO).differentiableAt
      (by simp)).clm_apply hf
  obtain ⟨t, hst, hs, hsr, ht⟩ := exists_points_eq_cons_coordinate hqs rfl
  refine eq_of_pointVelocity_eq h hξ (hsub hq) hn fun s' hs' => ?_
  by_cases h1 : s' = φ.symm (c + coordinate φ c r (stripForm u q))
  · subst h1
    refine ⟨φ, hφ, c, r, hc, hqs, hs, hsr, ?_⟩
    rw [← dbar_pointVelocity h hhol hξ hφ hc hq hqs hη,
      (pointVelocity_pointMotion h hξ hφ hc (hsub hq) hst hs hsr ht _).1]
    have h2 : (fun a => pointVelocity Φ φ c r (a, CR.rep ξ a) (pointMotion Ψ u φ c r a (f a)))
        =ᶠ[𝓝 q] f := by
      filter_upwards [hO] with a ha
      obtain ⟨t, hst, hs, hsr, ht⟩ := exists_points_eq_cons_coordinate ha.2 rfl
      exact (pointVelocity_pointMotion h hξ hφ hc (hsub ha.1) hst hs hsr ht _).1
    rw [h2.fderiv_eq]
  · obtain ⟨φ', hφ'⟩ : ∃ φ', φ' = chartAt ℂ s' := ⟨_, rfl⟩
    have hs'φ : s' ∈ φ'.source := hφ' ▸ mem_chart_source ℂ s'
    replace hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S :=
      hφ' ▸ IsManifold.chart_mem_maximalAtlas s'
    obtain ⟨r', hr', hc', hq'⟩ := exists_mem_onePoint hn hs' hs'φ
    replace hr' : ‖φ' s' - φ' s'‖ < r' := by simpa using hr'
    refine ⟨φ', hφ', φ' s', r', hc', hq', hs'φ, hr', ?_⟩
    -- the moving point stays outside of this disc
    let K := φ'.symm '' closedBall (φ' s') r'
    have hK : IsClosed K :=
      ((isCompact_closedBall _ r').image_of_continuousOn (φ'.continuousOn_symm.mono hc')).isClosed
    have hsK : φ.symm (c + coordinate φ c r (stripForm u q)) ∉ K := by
      obtain ⟨t', h2, -, -, h3⟩ := exists_points_eq_cons_coordinate hq' (p := s') (by
        rw [coordinate_eq_of_mem hq' hs' hs'φ hr', add_sub_cancel, φ'.left_inv hs'φ])
      rintro ⟨w, hw, hws⟩
      have h4 := h3 _ ((Multiset.mem_cons.1 (h2 ▸ hst ▸ Multiset.mem_cons_self _ _)).resolve_left
        (Ne.symm h1)) (hws ▸ φ'.map_target (hc' hw))
      rw [← hws, φ'.right_inv (hc' hw)] at h4
      exact h4.not_ge (mem_closedBall_iff_norm.1 hw)
    have h0 : ∀ a ∈ openStrip, stripForm u a ∈ onePoint φ c r d →
        stripForm u a ∈ onePoint φ' (φ' s') r' d →
        φ.symm (c + coordinate φ c r (stripForm u a)) ∉ K → ∀ b : ℂ, pointVelocity Φ φ' (φ' s') r'
          (a, CR.rep ξ a) (pointMotion Ψ u φ c r a b) = 0 := fun a ha h2 h3 h4 b => by
      obtain ⟨t, hst, hs, hsr, ht⟩ := exists_points_eq_cons_coordinate h2 rfl
      exact (pointVelocity_pointMotion h hξ hφ hc (hsub ha) hst hs hsr ht b).2 φ' hφ' _ r' hc' h3
        fun h5 => not_le.1 fun h6 => h4 ⟨_, mem_closedBall_iff_norm.2 h6, φ'.left_inv h5⟩
    have h2 : (fun a => pointVelocity Φ φ' (φ' s') r' (a, CR.rep ξ a)
        (pointMotion Ψ u φ c r a (f a))) =ᶠ[𝓝 q] fun _ => 0 := by
      have h3 : ContinuousAt (fun a => φ.symm (c + coordinate φ c r (stripForm u a))) q :=
        (φ.continuousAt_symm (hc (by
          rw [mem_closedBall_iff_norm, add_sub_cancel_left, coordinate_eq hst hs hsr ht]
          exact hsr.le))).comp (continuousAt_const.add (((contMDiffOn_coordinate hφ
            hc).continuousOn.continuousAt ((isOpen_onePoint hc).mem_nhds hqs)).comp hu))
      filter_upwards [hO, hu.eventually ((isOpen_onePoint hc').mem_nhds hq'),
        h3.eventually (hK.isOpen_compl.mem_nhds hsK)] with a h4 h5 h6 using h0 a h4.1 h4.2 h5 h6 _
    rw [← dbar_pointVelocity h hhol hξ hφ' hc' hq hq' hη, h0 q hq hqs hq' hsK, h2.fderiv_eq]
    simp

end FloerAnalysis.GenericCurves
