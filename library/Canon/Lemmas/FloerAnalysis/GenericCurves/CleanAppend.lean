/-
A family of tuples that is clean stays clean when a point is appended that is not met.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.LocalPoly

/-!
# Clean families with a point appended

The curve swept out by a family of tuples with a constant point appended is the curve of the family
and the line of the constant point.  Where the family does not meet the point the two are disjoint,
so the curve is smooth where that of the family is.

## Main result

* `FloerAnalysis.GenericCurves.IsCleanAt.append`
-/

open Filter Metric Set SymmetricProductSpace Topology

open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}

open Classical in
/-- The local polynomial of a tuple with a point appended. -/
theorem localPoly_appendPoint (s : SymmetricProductSpace S d) (e : S) (w : ℂ) :
    localPoly φ c r (appendPoint (s, e)) w =
      (if e ∈ φ.source ∧ ‖φ e - c‖ < r then w - φ e else 1) * localPoly φ c r s w := by
  rw [localPoly, points_appendPoint, Multiset.map_cons, Multiset.prod_cons, localPoly]

/-- A slightly smaller disc contains the same points of the tuples near a tuple without points on
the boundary. -/
theorem eventually_localPoly_eq [T2Space S] (hc : closedBall c r ⊆ φ.target)
    {s : SymmetricProductSpace S d} (hs : ∀ p ∈ points s, p ∈ φ.source → ‖φ p - c‖ ≠ r) :
    ∀ᶠ r' in 𝓝[<] r, (∀ p ∈ points s, p ∈ φ.source → ‖φ p - c‖ ≠ r') ∧
      ∀ᶠ t in 𝓝 s, localPoly φ c r' t = localPoly φ c r t := by
  classical
  have h : ∀ᶠ r' in 𝓝[<] r, ∀ p ∈ (points s).toFinset, ‖φ p - c‖ < r → ‖φ p - c‖ < r' := by
    rw [eventually_all_finset]
    intro p _
    by_cases hp : ‖φ p - c‖ < r
    · filter_upwards [Ioo_mem_nhdsLT hp] with r' hr' _ using hr'.1
    · exact Eventually.of_forall fun r' h => absurd h hp
  filter_upwards [h, self_mem_nhdsWithin] with r' h (hr' : r' < r)
  have h₁ : ∀ p ∈ points s, p ∈ φ.source → ‖φ p - c‖ < r' ∨ r < ‖φ p - c‖ := fun p hp hp' =>
    (hs p hp hp').lt_or_gt.imp_left (h p (Multiset.mem_toFinset.2 hp))
  refine ⟨fun p hp hp' => (h₁ p hp hp').elim LT.lt.ne fun h => (hr'.trans h).ne', ?_⟩
  have hO : IsOpen (φ.source ∩ φ ⁻¹' ball c r' ∪ (φ.symm '' closedBall c r)ᶜ) :=
    (φ.isOpen_inter_preimage isOpen_ball).union (isOpen_compl_image_symm_closedBall hc)
  have h₂ : ∀ p ∈ points s, p ∈ φ.source ∩ φ ⁻¹' ball c r' ∪ (φ.symm '' closedBall c r)ᶜ := by
    intro p hp
    rw [mem_union, mem_compl_image_symm_closedBall hc, mem_inter_iff, mem_preimage, mem_ball,
      dist_eq_norm]
    have := h₁ p hp
    tauto
  filter_upwards [(isOpen_setOf_forall_mem hO).mem_nhds h₂] with t ht
  funext w
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun p hp => if_congr ?_ rfl rfl)
  refine and_congr_right fun hp' => ⟨fun h => h.trans hr', fun h => ?_⟩
  obtain h₃ | h₃ := ht p hp
  · simpa [dist_eq_norm] using h₃.2
  · exact absurd h ((mem_compl_image_symm_closedBall hc).1 h₃ hp').not_gt

variable [ChartedSpace ℂ S] [RiemannSurface S]

/-- A clean family stays clean when a point is appended that is not met. -/
theorem IsCleanAt.append {z : S} {v : ℂ → SymmetricProductSpace S d} {ζ₀ : ℂ}
    (h : IsCleanAt z v ζ₀) (hv : ContinuousAt v ζ₀) {e : S} (he : e ∉ points (v ζ₀)) (hez : e ≠ z) :
    IsCleanAt z (fun ζ => appendPoint (v ζ, e)) ζ₀ := by
  classical
  intro p hp
  rw [points_appendPoint, Multiset.mem_cons] at hp
  obtain rfl | hp := hp
  · have h₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ closedBall (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target ∧
        ∀ q ∈ (points (v ζ₀)).toFinset, q ∈ (chartAt ℂ p).source →
          r < ‖chartAt ℂ p q - chartAt ℂ p p‖ := by
      refine eventually_mem_nhdsWithin.and (((eventually_closedBall_subset
        (chart_target_mem_nhds ℂ p)).and ((eventually_all_finset _).2 fun q hq => ?_)).filter_mono
          nhdsWithin_le_nhds)
      by_cases hq' : q ∈ (chartAt ℂ p).source
      · refine (eventually_lt_nhds (norm_pos_iff.2 (sub_ne_zero.2 fun h' => he ?_))).mono
          fun r hr _ => hr
        rw [← (chartAt ℂ p).injOn hq' (mem_chart_source ℂ p) h']
        exact Multiset.mem_toFinset.1 hq
      · exact Eventually.of_forall fun r h => absurd h hq'
    obtain ⟨r, hr, hc, hq⟩ := h₁.exists
    have hs : ∀ q ∈ points (v ζ₀), q ∈ (chartAt ℂ p).source →
        r < ‖chartAt ℂ p q - chartAt ℂ p p‖ := fun q hq' => hq q (Multiset.mem_toFinset.2 hq')
    refine ⟨chartAt ℂ p, IsManifold.chart_mem_maximalAtlas p, chartAt ℂ p p, r, hc,
      mem_chart_source ℂ p, by simpa using hr, fun q hq hq' => ?_, ContinuousLinearMap.snd ℂ ℂ ℂ,
        ?_, fun h => ?_, fun h => absurd h hez⟩
    · rw [points_appendPoint, Multiset.mem_cons] at hq
      obtain rfl | hq := hq
      · simpa using hr.ne
      · exact (hs q hq hq').ne'
    · have h₂ := eventually_countP_eq hc fun q hq hq' => (hs q hq hq').ne'
      rw [Multiset.countP_eq_zero.2 fun q hq h => h.2.not_gt (hs q hq h.1)] at h₂
      refine (hasFDerivAt_snd.sub_const (chartAt ℂ p p)).congr_of_eventuallyEq ?_
      filter_upwards [(hv.comp continuousAt_fst).eventually h₂] with a ha
      rw [localPoly_appendPoint, if_pos ⟨mem_chart_source ℂ p, by simpa using hr⟩, localPoly,
        Multiset.prod_eq_one fun x hx => ?_, mul_one]
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
      exact if_neg (Multiset.countP_eq_zero.1 ha.2 q hq)
    · simpa using congrArg (fun L : ℂ × ℂ →L[ℂ] ℂ => L (0, 1)) h
  · obtain ⟨φ, hφ, c, r, hc, hpφ, hpr, hs, F, hF, hF₀, hz⟩ := h p hp
    have hrr : ∀ᶠ r' in 𝓝[<] r, ‖φ e - c‖ ≠ r' := by
      by_cases h : ‖φ e - c‖ < r
      · filter_upwards [Ioo_mem_nhdsLT h] with r' hr' using hr'.1.ne
      · filter_upwards [self_mem_nhdsWithin] with r' (hr' : r' < r)
        exact fun h' => h (h' ▸ hr')
    obtain ⟨r', ⟨hr', hev⟩, hpr', her', hrr'⟩ := ((eventually_localPoly_eq hc hs).and
      (((eventually_gt_nhds hpr).filter_mono nhdsWithin_le_nhds).and
        (hrr.and eventually_mem_nhdsWithin))).exists
    refine ⟨φ, hφ, c, r', (closedBall_subset_closedBall hrr'.le).trans hc, hpφ, hpr', ?_, ?_⟩
    · intro q hq
      rw [points_appendPoint, Multiset.mem_cons] at hq
      obtain rfl | hq := hq
      · exact fun _ => her'
      · exact hr' q hq
    · have h₀ : localPoly φ c r (v ζ₀) (φ p) = 0 := (localPoly_eq_zero_iff hc
        (by rwa [mem_ball, dist_eq_norm])).2 (by rwa [φ.left_inv hpφ])
      have hg : DifferentiableAt ℂ (fun a : ℂ × ℂ =>
          if e ∈ φ.source ∧ ‖φ e - c‖ < r' then a.2 - φ e else 1) (ζ₀, φ p) := by
        split_ifs <;> fun_prop
      have hg₀ : (if e ∈ φ.source ∧ ‖φ e - c‖ < r' then φ p - φ e else 1) ≠ 0 := by
        split_ifs with h'
        · exact sub_ne_zero.2 fun h'' => he (φ.injOn hpφ h'.1 h'' ▸ hp)
        · exact one_ne_zero
      have hd : HasFDerivAt (fun a : ℂ × ℂ => localPoly φ c r' (appendPoint (v a.1, e)) a.2)
          ((if e ∈ φ.source ∧ ‖φ e - c‖ < r' then φ p - φ e else 1) • F) (ζ₀, φ p) := by
        refine ((hg.hasFDerivAt.mul hF).congr_fderiv ?_).congr_of_eventuallyEq ?_
        · refine ContinuousLinearMap.ext fun x => ?_
          simp [h₀]
        · filter_upwards [(hv.comp continuousAt_fst).eventually hev] with a ha
          rw [localPoly_appendPoint]
          exact congrArg _ (congrFun ha a.2)
      exact ⟨_, hd, smul_ne_zero hg₀ hF₀, fun hpz =>
        ⟨smul_ne_zero hg₀ (hz hpz).1, smul_ne_zero hg₀ (hz hpz).2⟩⟩

end FloerAnalysis.GenericCurves
