/-
The two closed sides of a flat side pushed off the core of the chart of a bend.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.BendStabilisation
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendModelDrift
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotBends

/-!
# The closed sides pushed off the core of a bend

In the chart of a bend `V` of `U` the sides differ only in the ball of radius `46`.  Moving the
first coordinate down, respectively up, off this ball gives continuous maps of the closure of `U`
into the closure of `V` and of the complement of `U` into that of `V`, which are the identity off
the chart.  A disc or a homotopy in a closed side off a set which the chart misses so becomes one
in the closed side of the bend, unchanged off the chart.

## Main results

* `FloerAnalysis.MOV.IsBendChart.exists_pushDown`: the map of the closure of `U`.
* `FloerAnalysis.MOV.IsBendChart.exists_pushUp`: the map of the complement of `U`.
* `FloerAnalysis.MOV.IsBendChart.exists_pullDown`, `FloerAnalysis.MOV.IsBendChart.exists_pullUp`:
  the maps back from the closed sides of the bend to those of `U`.
-/

noncomputable section

open Set Filter Metric Topology Canon Canon.BirthModel
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

/-- The first coordinate of the point of the flat level over the plane coordinates of `p`. -/
def flatHeight (p : Space) : ℝ := cubicRoot (p 2 ^ 2 - p 1 ^ 2)

/-- The length by which the push moves the flat level over the plane coordinates of `p`. -/
def pushLength (p : Space) : ℝ := 70 * max 0 (min 1 (47 - √(p 1 ^ 2 + p 2 ^ 2)))

/-- The point of `p` with first coordinate at most that of the flat level less the length. -/
def pushDownModel (p : Space) : Space := !₂[min (p 0) (flatHeight p - pushLength p), p 1, p 2]

/-- The point of `p` with first coordinate at least that of the flat level plus the length. -/
def pushUpModel (p : Space) : Space := !₂[max (p 0) (flatHeight p + pushLength p), p 1, p 2]

/-- The root of the cubic is compared through the cubic. -/
theorem le_cubicRoot_iff (u y : ℝ) : u ≤ cubicRoot y ↔ u ^ 3 / 3 + u ≤ y := by
  have h := strictMono_cubic.le_iff_le (a := u) (b := cubicRoot y)
  simp only [cubicRoot_spec] at h
  exact h.symm

/-- The root of the cubic is compared through the cubic from the other side. -/
theorem cubicRoot_le_iff (u y : ℝ) : cubicRoot y ≤ u ↔ y ≤ u ^ 3 / 3 + u := by
  have h := strictMono_cubic.le_iff_le (a := cubicRoot y) (b := u)
  simp only [cubicRoot_spec] at h
  exact h.symm

/-- The flat function is not positive below the flat level. -/
theorem flat_nonpos_iff (p : Space) : flat 1 (-1) p ≤ 0 ↔ p 0 ≤ flatHeight p := by
  rw [flatHeight, le_cubicRoot_iff, flat]
  constructor <;> intro h <;> linarith

/-- The flat function is not negative above the flat level. -/
theorem flat_nonneg_iff (p : Space) : 0 ≤ flat 1 (-1) p ↔ flatHeight p ≤ p 0 := by
  rw [flatHeight, cubicRoot_le_iff, flat]
  constructor <;> intro h <;> linarith

/-- Over the disc of radius `47` the flat level stays near the plane. -/
theorem abs_flatHeight_le {p : Space} (hp : √(p 1 ^ 2 + p 2 ^ 2) ≤ 47) :
    |flatHeight p| ≤ 19 := by
  have h : p 1 ^ 2 + p 2 ^ 2 ≤ 2209 := by
    have := (Real.sqrt_le_left (by norm_num)).1 hp
    linarith
  rw [flatHeight, abs_le, le_cubicRoot_iff, cubicRoot_le_iff]
  constructor <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]

/-- The push is not backwards. -/
theorem pushLength_nonneg (p : Space) : 0 ≤ pushLength p :=
  mul_nonneg (by norm_num) (le_max_left _ _)

/-- Off the disc of radius `47` nothing is pushed. -/
theorem pushLength_eq_zero {p : Space} (hp : 47 ≤ √(p 1 ^ 2 + p 2 ^ 2)) : pushLength p = 0 := by
  rw [pushLength, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]

/-- Over the disc of radius `46` the push has its full length. -/
theorem pushLength_eq {p : Space} (hp : √(p 1 ^ 2 + p 2 ^ 2) ≤ 46) : pushLength p = 70 := by
  rw [pushLength, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]

/-- The push is at most of its full length. -/
theorem pushLength_le (p : Space) : pushLength p ≤ 70 :=
  (mul_le_mul_of_nonneg_left (max_le zero_le_one (min_le_left _ _)) (by norm_num)).trans
    (mul_one _).le

/-- What the two models share: a continuous move of the first coordinate, which leaves the core
and fixes the far points of its side. -/
theorem exists_push_model (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ F : Space → Space, Continuous F ∧
      ∀ p, 0 ≤ σ * flat 1 (-1) p → 0 ≤ σ * flat 1 (-1) (F p) ∧ 46 ≤ ‖F p‖ ∧
        (110 ≤ ‖p‖ → F p = p) ∧ (‖p‖ < 110 → ‖F p‖ ≤ 128) := by
  have hw : Continuous pushLength := by unfold pushLength; fun_prop
  have hf : Continuous flatHeight := contDiff_cubicRoot.continuous.comp (by fun_prop)
  have hplane : ∀ (p : Space) (c : ℝ), (!₂[c, p 1, p 2] : Space) 1 = p 1 ∧
      (!₂[c, p 1, p 2] : Space) 2 = p 2 ∧ (!₂[c, p 1, p 2] : Space) 0 = c := fun p c => by simp
  have hfh : ∀ (p : Space) (c : ℝ), flatHeight !₂[c, p 1, p 2] = flatHeight p := fun p c => by
    simp [flatHeight]
  have hsq : ∀ p : Space, √(p 1 ^ 2 + p 2 ^ 2) ^ 2 = p 1 ^ 2 + p 2 ^ 2 := fun p =>
    Real.sq_sqrt (by positivity)
  -- the estimates for a new first coordinate `c`
  have key : ∀ (p : Space) (c : ℝ), (√(p 1 ^ 2 + p 2 ^ 2) ≤ 46 → 46 ≤ |c|) →
      (c = p 0 ∨ √(p 1 ^ 2 + p 2 ^ 2) < 47 ∧ |c| ≤ 89 ∧ |p 0| ≤ max |c| 19) →
      46 ≤ ‖(!₂[c, p 1, p 2] : Space)‖ ∧ (110 ≤ ‖p‖ → !₂[c, p 1, p 2] = p) ∧
        (‖p‖ < 110 → ‖(!₂[c, p 1, p 2] : Space)‖ ≤ 128) := by
    intro p c hin hmove
    have hn : ‖(!₂[c, p 1, p 2] : Space)‖ ^ 2 = c ^ 2 + (p 1 ^ 2 + p 2 ^ 2) := by
      rw [BendLevel.norm_sq_eq, BendLevel.planeSq]; simp
    have hself : c = p 0 → (!₂[c, p 1, p 2] : Space) = p := by
      rintro rfl
      ext i
      fin_cases i <;> simp
    have h0 := norm_nonneg (!₂[c, p 1, p 2] : Space)
    have hr := Real.sqrt_nonneg (p 1 ^ 2 + p 2 ^ 2)
    refine ⟨?_, fun hp => ?_, fun hp => ?_⟩
    · rcases le_or_gt √(p 1 ^ 2 + p 2 ^ 2) 46 with h | h
      · nlinarith [hin h, sq_abs c, abs_nonneg c]
      · nlinarith [hsq p, sq_nonneg c]
    · rcases hmove with h | ⟨h, hc, hp0⟩
      · exact hself h
      · have : |p 0| ≤ 89 := hp0.trans (max_le hc (by norm_num))
        have he : ‖p‖ ^ 2 = p 0 ^ 2 + (p 1 ^ 2 + p 2 ^ 2) := BendLevel.norm_sq_eq p
        nlinarith [he, hsq p, sq_abs (p 0), abs_nonneg (p 0)]
    · rcases hmove with h | ⟨h, hc, -⟩
      · rw [hself h]; linarith
      · nlinarith [hsq p, sq_abs c, abs_nonneg c]
  rcases hσ with rfl | rfl
  · refine ⟨pushUpModel, by unfold pushUpModel; fun_prop, fun p hp => ?_⟩
    rw [one_mul, flat_nonneg_iff] at hp
    have hw0 := pushLength_nonneg p
    refine ⟨?_, key p _ (fun h => ?_) ?_⟩
    · rw [one_mul, flat_nonneg_iff, pushUpModel, hfh, (hplane p _).2.2]
      exact hp.trans (le_max_left _ _)
    · have hb := abs_le.1 (abs_flatHeight_le (h.trans (by norm_num)))
      rw [pushLength_eq h]
      exact le_trans (le_trans (by linarith) (le_max_right _ _)) (le_abs_self _)
    · rcases le_or_gt (flatHeight p + pushLength p) (p 0) with h | h
      · exact Or.inl (max_eq_left h)
      · have hlt : √(p 1 ^ 2 + p 2 ^ 2) < 47 := not_le.1 fun h47 => by
          rw [pushLength_eq_zero h47] at h; linarith
        have hb := abs_le.1 (abs_flatHeight_le hlt.le)
        have hle := pushLength_le p
        rw [max_eq_right h.le]
        exact Or.inr ⟨hlt, abs_le.2 ⟨by linarith, by linarith⟩,
          abs_le.2 ⟨by linarith [le_max_right |flatHeight p + pushLength p| 19],
            h.le.trans ((le_abs_self _).trans (le_max_left _ _))⟩⟩
  · refine ⟨pushDownModel, by unfold pushDownModel; fun_prop, fun p hp => ?_⟩
    rw [neg_one_mul, neg_nonneg, flat_nonpos_iff] at hp
    have hw0 := pushLength_nonneg p
    refine ⟨?_, key p _ (fun h => ?_) ?_⟩
    · rw [neg_one_mul, neg_nonneg, flat_nonpos_iff, pushDownModel, hfh, (hplane p _).2.2]
      exact (min_le_left _ _).trans hp
    · have hb := abs_le.1 (abs_flatHeight_le (h.trans (by norm_num)))
      rw [pushLength_eq h]
      exact le_trans (le_trans (by linarith) (neg_le_neg (min_le_right _ _))) (neg_le_abs _)
    · rcases le_or_gt (p 0) (flatHeight p - pushLength p) with h | h
      · exact Or.inl (min_eq_left h)
      · have hlt : √(p 1 ^ 2 + p 2 ^ 2) < 47 := not_le.1 fun h47 => by
          rw [pushLength_eq_zero h47] at h; linarith
        have hb := abs_le.1 (abs_flatHeight_le hlt.le)
        have hle := pushLength_le p
        rw [min_eq_right h.le]
        exact Or.inr ⟨hlt, abs_le.2 ⟨by linarith, by linarith⟩,
          abs_le.2 ⟨by linarith [neg_le_abs (flatHeight p - pushLength p),
              le_max_left |flatHeight p - pushLength p| 19],
            by linarith [le_max_right |flatHeight p - pushLength p| 19]⟩⟩

/-- The two pulls of the model: the first coordinate is moved back to the flat side.  A point of
a side of the bend off the core is on that side already. -/
theorem exists_pull_model (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ F : Space → Space, Continuous F ∧
      ∀ p, 0 ≤ σ * height 1 (-1) 0 p → 0 ≤ σ * flat 1 (-1) (F p) ∧
        (110 ≤ ‖p‖ → F p = p) ∧ (‖p‖ < 110 → ‖F p‖ ≤ 128) := by
  have hf : Continuous flatHeight := contDiff_cubicRoot.continuous.comp (by fun_prop)
  have hfh : ∀ (p : Space) (c : ℝ), flatHeight !₂[c, p 1, p 2] = flatHeight p := fun p c => by
    simp [flatHeight]
  have hh0 : ∀ (p : Space) (c : ℝ), (!₂[c, p 1, p 2] : Space) 0 = c := fun p c => by simp
  -- outside the core the point stays, inside it stays near
  have key : ∀ (p : Space) (c : ℝ), (46 ≤ ‖p‖ → c = p 0) → (c = p 0 ∨ c = flatHeight p) →
      (110 ≤ ‖p‖ → !₂[c, p 1, p 2] = p) ∧
        (‖p‖ < 110 → ‖(!₂[c, p 1, p 2] : Space)‖ ≤ 128) := by
    intro p c hout hc
    have hself : c = p 0 → (!₂[c, p 1, p 2] : Space) = p := by
      rintro rfl
      ext i
      fin_cases i <;> simp
    refine ⟨fun hp => hself (hout (by linarith)), fun hp => ?_⟩
    rcases le_or_gt 46 ‖p‖ with h | h
    · rw [hself (hout h)]; linarith
    rcases hc with hc | hc
    · rw [hself hc]; linarith
    have hn : ‖(!₂[c, p 1, p 2] : Space)‖ ^ 2 = c ^ 2 + (p 1 ^ 2 + p 2 ^ 2) := by
      rw [BendLevel.norm_sq_eq, BendLevel.planeSq]; simp
    have hp2 : ‖p‖ ^ 2 = p 0 ^ 2 + (p 1 ^ 2 + p 2 ^ 2) := BendLevel.norm_sq_eq p
    have hpl : p 1 ^ 2 + p 2 ^ 2 ≤ 46 ^ 2 := by nlinarith [sq_nonneg (p 0), norm_nonneg p]
    have hb := abs_le.1 (abs_flatHeight_le (p := p)
      ((Real.sqrt_le_left (by norm_num)).2 (by linarith)))
    rw [← hc] at hb
    nlinarith [norm_nonneg (!₂[c, p 1, p 2] : Space), hb.1, hb.2]
  rcases hσ with rfl | rfl
  · refine ⟨fun p => !₂[max (p 0) (flatHeight p), p 1, p 2], by fun_prop, fun p hp => ⟨?_,
      key p _ (fun h => max_eq_left ?_) (max_choice _ _)⟩⟩
    · rw [one_mul, flat_nonneg_iff, hfh, hh0]
      exact le_max_right _ _
    · rw [one_mul, height_zero_eq_flat 1 (-1) (by nlinarith)] at hp
      exact (flat_nonneg_iff p).1 hp
  · refine ⟨fun p => !₂[min (p 0) (flatHeight p), p 1, p 2], by fun_prop, fun p hp => ⟨?_,
      key p _ (fun h => min_eq_left ?_) (min_choice _ _)⟩⟩
    · rw [neg_one_mul, neg_nonneg, flat_nonpos_iff, hfh, hh0]
      exact min_le_right _ _
    · rw [neg_one_mul, neg_nonneg, height_zero_eq_flat 1 (-1) (by nlinarith)] at hp
      exact (flat_nonpos_iff p).1 hp

variable {M : ClosedOrientedManifold 3}

namespace IsBendChart

variable {K U V : Set M.carrier} {ψ : OpenPartialHomeomorph M.carrier Space}

/-- Near a point off the chart the bend is the side. -/
theorem eventually_iff (h : IsBendChart K U V ψ) {x : M.carrier} (hx : x ∉ ψ.source) :
    ∀ᶠ y in 𝓝 x, y ∈ V ↔ y ∈ U := by
  obtain ⟨-, hball, hin, hout, -⟩ := h
  have hsub : closedBall (0 : Space) 46 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  have hC : IsClosed (ψ.symm '' closedBall (0 : Space) 46) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hsub)).isClosed
  have hxC : x ∉ ψ.symm '' closedBall (0 : Space) 46 := fun ⟨p, hp, e⟩ =>
    hx (e ▸ ψ.map_target (hsub hp))
  filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hyC
  exact Bridge.Stable.mem_iff_of_notMem_core hin hout fun hys => le_of_not_gt fun hlt =>
    hyC ⟨ψ y, mem_closedBall_zero_iff.2 hlt.le, ψ.left_inv hys⟩

/-- Off the chart the closures of the bend and of the side agree. -/
theorem mem_closure_iff_out (h : IsBendChart K U V ψ) {x : M.carrier} (hx : x ∉ ψ.source) :
    x ∈ closure V ↔ x ∈ closure U := by
  simp only [mem_closure_iff_frequently]
  exact frequently_congr (h.eventually_iff hx)

/-- Off the chart the frontiers of the bend and of the side agree. -/
theorem mem_frontier_iff_out (h : IsBendChart K U V ψ) {x : M.carrier} (hx : x ∉ ψ.source) :
    x ∈ frontier V ↔ x ∈ frontier U := by
  simp only [frontier_eq_closure_inter_closure, mem_inter_iff, h.mem_closure_iff_out hx,
    mem_closure_iff_frequently]
  exact and_congr Iff.rfl
    (frequently_congr ((h.eventually_iff hx).mono fun y hy => not_congr hy))

/-- A continuous map of the model between sides `SA` and `SB`, fixed far out, is carried into the
manifold to a map of a set `A` which reads as `SA` in the chart. -/
theorem exists_modelMove (h : IsBendChart K U V ψ) {SA SB : Space → Prop} {F : Space → Space}
    (hFc : Continuous F) (hF : ∀ p, SA p →
      SB (F p) ∧ (110 ≤ ‖p‖ → F p = p) ∧ (‖p‖ < 110 → ‖F p‖ ≤ 128))
    {A B : Set M.carrier} (hA : ∀ x ∈ ψ.source, x ∈ A ↔ SA (ψ x))
    (hB : ∀ x ∈ ψ.source, x ∈ B ↔ SB (ψ x)) (hout : ∀ x ∈ A, x ∉ ψ.source → x ∈ B) :
    ∃ r : M.carrier → M.carrier, ContinuousOn r A ∧ MapsTo r A B ∧
      (∀ x ∉ ψ.source, r x = x) ∧ ∀ x ∈ A, r x ∈ K → x ∈ K := by
  classical
  obtain ⟨-, hball, -, -, hdis⟩ := h
  set r : M.carrier → M.carrier := fun x => if x ∈ ψ.source then ψ.symm (F (ψ x)) else x
    with hr
  have htgt : ∀ x ∈ A, x ∈ ψ.source → F (ψ x) ∈ ψ.target := fun x hxA hxs => by
    obtain ⟨-, h1, h2⟩ := hF _ ((hA x hxs).1 hxA)
    rcases le_or_gt 110 ‖ψ x‖ with hp | hp
    · rw [h1 hp]; exact ψ.map_source hxs
    · exact hball (mem_closedBall_zero_iff.2 (h2 hp))
  set C := ψ.symm '' closedBall (0 : Space) 110
  have hCsub : closedBall (0 : Space) 110 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  have hC : IsClosed C :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hCsub)).isClosed
  have hid : ∀ x ∈ A, x ∉ C → r x = x := fun x hxA hxC => by
    by_cases hxs : x ∈ ψ.source
    · have hp : 110 ≤ ‖ψ x‖ := le_of_not_gt fun hlt =>
        hxC ⟨ψ x, mem_closedBall_zero_iff.2 hlt.le, ψ.left_inv hxs⟩
      simp only [hr, if_pos hxs, (hF _ ((hA x hxs).1 hxA)).2.1 hp, ψ.left_inv hxs]
    · simp only [hr, if_neg hxs]
  refine ⟨r, fun x hxA => ?_, fun x hxA => ?_, fun x hxs => if_neg hxs, fun x hxA hxK => ?_⟩
  · by_cases hxs : x ∈ ψ.source
    · have hc : ContinuousAt (fun y => ψ.symm (F (ψ y))) x :=
        ContinuousAt.comp (f := fun y => F (ψ y)) (ψ.continuousAt_symm (htgt x hxA hxs))
          ((hFc.continuousAt (x := ψ x)).comp (ψ.continuousAt hxs))
      refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (if_pos hxs)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ψ.open_source.mem_nhds hxs)] with y hy
      exact if_pos hy
    · have hxC : x ∉ C := fun ⟨p, hp, e⟩ => hxs (e ▸ ψ.map_target (hCsub hp))
      refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (if_neg hxs)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hC.isOpen_compl.mem_nhds hxC)] with y hyA hyC
      exact hid y hyA hyC
  · by_cases hxs : x ∈ ψ.source
    · simp only [hr, if_pos hxs]
      rw [hB _ (ψ.map_target (htgt x hxA hxs)), ψ.right_inv (htgt x hxA hxs)]
      exact (hF _ ((hA x hxs).1 hxA)).1
    · simp only [hr, if_neg hxs]
      exact hout x hxA hxs
  · by_cases hxs : x ∈ ψ.source
    · simp only [hr, if_pos hxs] at hxK
      exact absurd hxK (disjoint_left.1 hdis (ψ.map_target (htgt x hxA hxs)))
    · simpa only [hr, if_neg hxs] using hxK

/-- A model push carried into the manifold: a continuous map on a set `A` which is a side of the
flat function in the chart. -/
theorem exists_push (h : IsBendChart K U V ψ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    {A B : Set M.carrier} (hA : ∀ x ∈ ψ.source, x ∈ A ↔ 0 ≤ σ * flat 1 (-1) (ψ x))
    (hB : ∀ x ∈ ψ.source, x ∈ B ↔ 0 ≤ σ * height 1 (-1) 0 (ψ x))
    (hout : ∀ x ∈ A, x ∉ ψ.source → x ∈ B) :
    ∃ r : M.carrier → M.carrier, ContinuousOn r A ∧ MapsTo r A B ∧
      (∀ x ∉ ψ.source, r x = x) ∧ ∀ x ∈ A, r x ∈ K → x ∈ K := by
  obtain ⟨F, hFc, hF⟩ := exists_push_model σ hσ
  refine h.exists_modelMove (SA := fun p => 0 ≤ σ * flat 1 (-1) p)
    (SB := fun p => 0 ≤ σ * height 1 (-1) 0 p) hFc (fun p hp => ?_) hA hB hout
  obtain ⟨h1, h2, h3, h4⟩ := hF p hp
  exact ⟨by rwa [height_zero_eq_flat 1 (-1) (by nlinarith)], h3, h4⟩

/-- A model pull carried into the manifold: a continuous map on a set `A` which is a side of the
height of the bend in the chart. -/
theorem exists_pull (h : IsBendChart K U V ψ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    {A B : Set M.carrier} (hA : ∀ x ∈ ψ.source, x ∈ A ↔ 0 ≤ σ * height 1 (-1) 0 (ψ x))
    (hB : ∀ x ∈ ψ.source, x ∈ B ↔ 0 ≤ σ * flat 1 (-1) (ψ x))
    (hout : ∀ x ∈ A, x ∉ ψ.source → x ∈ B) :
    ∃ r : M.carrier → M.carrier, ContinuousOn r A ∧ MapsTo r A B ∧
      (∀ x ∉ ψ.source, r x = x) ∧ ∀ x ∈ A, r x ∈ K → x ∈ K := by
  obtain ⟨F, hFc, hF⟩ := exists_pull_model σ hσ
  exact h.exists_modelMove (SA := fun p => 0 ≤ σ * height 1 (-1) 0 p)
    (SB := fun p => 0 ≤ σ * flat 1 (-1) p) hFc hF hA hB hout

/-- The closure of `U` goes continuously into that of the bend, unchanged off the chart, and no
point off `K` goes to `K`. -/
theorem exists_pushDown (h : IsBendChart K U V ψ) :
    ∃ r : M.carrier → M.carrier, ContinuousOn r (closure U) ∧
      MapsTo r (closure U) (closure V) ∧ (∀ x ∉ ψ.source, r x = x) ∧
      ∀ x ∈ closure U, r x ∈ K → x ∈ K := by
  have h' := h
  obtain ⟨hψ, -, hin, -, -⟩ := h'
  refine exists_push h (-1) (Or.inr rfl) (fun x hx => ?_) (fun x hx => ?_) fun x hx hxs => ?_
  · rw [Bridge.Stable.mem_closure_iff_nonpos hψ (contDiff_flat 1 (-1))
      (fun p _ => Bridge.Stable.fderiv_flat_ne_zero p) (fun y hy => (hin y hy).1) hx,
      neg_one_mul, neg_nonneg]
  · rw [Bridge.Stable.mem_closure_iff_nonpos hψ (contDiff_height 1 (-1) 0)
      (fun p hp => Bridge.Stable.fderiv_height_ne_zero hp) (fun y hy => (hin y hy).2) hx,
      neg_one_mul, neg_nonneg]
  · exact (h.mem_closure_iff_out hxs).2 hx

/-- The complement of `U` goes continuously into that of the bend, unchanged off the chart, and
no point off `K` goes to `K`. -/
theorem exists_pushUp (h : IsBendChart K U V ψ) :
    ∃ r : M.carrier → M.carrier, ContinuousOn r Uᶜ ∧ MapsTo r Uᶜ Vᶜ ∧
      (∀ x ∉ ψ.source, r x = x) ∧ ∀ x ∈ Uᶜ, r x ∈ K → x ∈ K := by
  have h' := h
  obtain ⟨-, -, hin, hout, -⟩ := h'
  exact exists_push h 1 (Or.inl rfl) (fun x hx => by rw [mem_compl_iff, (hin x hx).1, not_lt,
    one_mul]) (fun x hx => by rw [mem_compl_iff, (hin x hx).2, not_lt, one_mul])
    fun x hx hxs => fun hxV => hx ((hout x hxs).1 hxV)

/-- The closure of the bend goes continuously into that of `U`, unchanged off the chart, and no
point off `K` goes to `K`. -/
theorem exists_pullDown (h : IsBendChart K U V ψ) :
    ∃ r : M.carrier → M.carrier, ContinuousOn r (closure V) ∧
      MapsTo r (closure V) (closure U) ∧ (∀ x ∉ ψ.source, r x = x) ∧
      ∀ x ∈ closure V, r x ∈ K → x ∈ K := by
  have h' := h
  obtain ⟨hψ, -, hin, -, -⟩ := h'
  refine exists_pull h (-1) (Or.inr rfl) (fun x hx => ?_) (fun x hx => ?_) fun x hx hxs => ?_
  · rw [Bridge.Stable.mem_closure_iff_nonpos hψ (contDiff_height 1 (-1) 0)
      (fun p hp => Bridge.Stable.fderiv_height_ne_zero hp) (fun y hy => (hin y hy).2) hx,
      neg_one_mul, neg_nonneg]
  · rw [Bridge.Stable.mem_closure_iff_nonpos hψ (contDiff_flat 1 (-1))
      (fun p _ => Bridge.Stable.fderiv_flat_ne_zero p) (fun y hy => (hin y hy).1) hx,
      neg_one_mul, neg_nonneg]
  · exact (h.mem_closure_iff_out hxs).1 hx

/-- The complement of the bend goes continuously into that of `U`, unchanged off the chart, and
no point off `K` goes to `K`. -/
theorem exists_pullUp (h : IsBendChart K U V ψ) :
    ∃ r : M.carrier → M.carrier, ContinuousOn r Vᶜ ∧ MapsTo r Vᶜ Uᶜ ∧
      (∀ x ∉ ψ.source, r x = x) ∧ ∀ x ∈ Vᶜ, r x ∈ K → x ∈ K := by
  have h' := h
  obtain ⟨-, -, hin, hout, -⟩ := h'
  exact exists_pull h 1 (Or.inl rfl) (fun x hx => by rw [mem_compl_iff, (hin x hx).2, not_lt,
    one_mul]) (fun x hx => by rw [mem_compl_iff, (hin x hx).1, not_lt, one_mul])
    fun x hx hxs => fun hxU => hx ((hout x hxs).2 hxU)

end IsBendChart

end FloerAnalysis.MOV

end
