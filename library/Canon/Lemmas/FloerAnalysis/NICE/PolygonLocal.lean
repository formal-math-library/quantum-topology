/-
The boundary of the set of coefficient one of a domain with coefficients zero and one.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsRegionBoundary
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded

/-!
# The local shape of a polygon

Let a domain have coefficients zero and one and let `K` be the closure of the regions of
coefficient one.  The boundary of `K` runs along curves.  At a crossing on it one, two or three of
the four quarters have coefficient one: with one quarter it is a corner, where the boundary turns
from one family to the other; with two neighbouring quarters it follows one curve straight on;
the other two cases do not occur in a polygon with convex corners.

## Main results

* `FloerAnalysis.Cells.CurvePair.mem_frontier_or_oppositeQuarters`: the local shapes.
* `FloerAnalysis.Cells.CurvePair.frontier_of_corner`: the two sides at a corner.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer
open scoped ComplexConjugate

namespace FloerAnalysis.Cells

/-- The six shapes of a function with two values on four cyclically ordered places. -/
theorem bool_shapes (b : ZMod 4 → Bool) :
    (∃ j, b j = true ∧ ∀ k, k ≠ j → b k = false) ∨
      (∃ j, b j = true ∧ b (j + 1) = true ∧ b (j + 2) = false ∧ b (j + 3) = false) ∨
      (∃ j, b j = true ∧ b (j + 1) = false ∧ b (j + 2) = true ∧ b (j + 3) = false) ∨
      (∃ j, b j = false ∧ ∀ k, k ≠ j → b k = true) ∨
      (∀ k, b k = true) ∨ ∀ k, b k = false := by
  revert b
  decide

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

namespace CurvePair

variable (P : CurvePair S d) {f : S → ℤ}

/-- The closure of the regions of coefficient one. -/
def polygonSet (f : S → ℤ) : Set S := closure {q | q ∈ P.off ∧ f q = 1}

/-- Near a point off the curves the coefficient is constant. -/
theorem eventually_eq_of_mem_off (hf : P.IsRegionConstant f) {q : S} (hq : q ∈ P.off) :
    ∀ᶠ r in 𝓝 q, r ∈ P.off ∧ f r = f q := by
  filter_upwards [(P.isOpen_regionOf q).mem_nhds (mem_connectedComponentIn hq)] with r hr
  exact ⟨connectedComponentIn_subset _ _ hr, hf q hq r hr⟩

/-- A point of a region of coefficient one is inside. -/
theorem mem_interior_polygonSet (hf : P.IsRegionConstant f) {q : S} (hq : q ∈ P.off)
    (h1 : f q = 1) : q ∈ interior (P.polygonSet f) := by
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [P.eventually_eq_of_mem_off hf hq] with r hr
  exact subset_closure ⟨hr.1, hr.2.trans h1⟩

/-- A point of another region is outside. -/
theorem notMem_polygonSet (hf : P.IsRegionConstant f) {q : S} (hq : q ∈ P.off) (h1 : f q ≠ 1) :
    q ∉ P.polygonSet f := fun h => by
  obtain ⟨r, hr, hr1⟩ := mem_closure_iff_nhds.1 h _ (P.eventually_eq_of_mem_off hf hq)
  exact h1 (hr.2.symm.trans hr1.2)

/-- The boundary lies on the curves. -/
theorem notMem_off_of_mem_frontier (hf : P.IsRegionConstant f) {q : S}
    (hq : q ∈ frontier (P.polygonSet f)) : q ∉ P.off := fun hoff => by
  by_cases h1 : f q = 1
  · exact hq.2 (P.mem_interior_polygonSet hf hoff h1)
  · exact P.notMem_polygonSet hf hoff h1 (isClosed_closure.frontier_subset hq)

/-- A limit of points of coefficient not one is not inside. -/
theorem notMem_interior_of_mem_closure (hf : P.IsRegionConstant f) {q : S}
    (hq : q ∈ closure {r | r ∈ P.off ∧ f r ≠ 1}) : q ∉ interior (P.polygonSet f) := fun h => by
  obtain ⟨r, hr, hr'⟩ := mem_closure_iff_nhds.1 hq _ (isOpen_interior.mem_nhds h)
  exact P.notMem_polygonSet hf hr'.1 hr'.2 (interior_subset hr)

/-- An open set with coefficient one off the curves is inside. -/
theorem mem_interior_of_forall {W : Set S} (hW : IsOpen W)
    (h : ∀ r ∈ W, r ∈ P.off → f r = 1) {q : S} (hq : q ∈ W) :
    q ∈ interior (P.polygonSet f) :=
  interior_maximal (fun _ hr => closure_mono (fun s (hs : s ∈ W ∩ P.off) =>
    (⟨hs.2, h s hs.1 hs.2⟩ : s ∈ P.off ∧ f s = 1))
      (P.dense_off.open_subset_closure_inter hW hr)) hW hq

omit [RiemannSurface S] in
/-- An open set without coefficient one off the curves misses the closure. -/
theorem notMem_of_forall {W : Set S} (hW : IsOpen W) (h : ∀ r ∈ W, r ∈ P.off → f r ≠ 1)
    {q : S} (hq : q ∈ W) : q ∉ P.polygonSet f := fun hK => by
  obtain ⟨r, hr, hr'⟩ := mem_closure_iff_nhds.1 hK _ (hW.mem_nhds hq)
  exact h r hr hr'.1 hr'.2

/-! ### At a point of one curve -/

/-- **The boundary off the crossings** follows the curve, and the curve near it is boundary. -/
theorem eventually_frontier_of_not_mem_crossings (hf : P.IsRegionConstant f) {c : Bool}
    {i : Fin d} {θ : ℝ} (hnc : P.path c i θ ∉ P.crossings)
    (hq : P.path c i θ ∈ frontier (P.polygonSet f)) :
    ∀ᶠ x in 𝓝 (P.path c i θ), (x ∈ frontier (P.polygonSet f) → x ∈ P.union c) ∧
      (x ∈ P.union c → x ∈ P.polygonSet f → x ∈ frontier (P.polygonSet f)) := by
  obtain ⟨χ, htgt, h0, hreal, hhalf⟩ := P.exists_halves hnc
  have hop : IsOpen (χ.symm '' ball 0 1) :=
    χ.isOpen_image_symm_of_subset_target isOpen_ball htgt.ge
  have hW : χ.symm '' ball 0 1 ∈ 𝓝 (P.path c i θ) :=
    hop.mem_nhds ⟨0, mem_ball_self one_pos, h0⟩
  have hc : ∀ᶠ x in 𝓝 (P.path c i θ), x ∉ P.union (!c) :=
    (P.isClosed_union _).isOpen_compl.mem_nhds (mt P.path_mem_crossings_iff.2 hnc)
  -- one of the two halves has coefficient different from one
  obtain ⟨v, hv⟩ : ∃ v, ∀ z ∈ ball (0 : ℂ) 1, 0 < sgn v * z.im → f (χ.symm z) ≠ 1 := by
    by_contra hall
    push Not at hall
    refine hq.2 (P.mem_interior_of_forall hop ?_ ⟨0, mem_ball_self one_pos, h0⟩)
    rintro _ ⟨z, hz, rfl⟩ hoff
    obtain ⟨v, hv⟩ := exists_sgn_mul_pos fun him => hreal z hz him hoff
    obtain ⟨w, hw, hwv, hw1⟩ := hall v
    obtain ⟨h1, h2⟩ := hhalf v z hz hv
    obtain ⟨h3, h4⟩ := hhalf v w hw hwv
    exact (hf _ h3 _ (show χ.symm z ∈ P.regionOf (χ.symm w) from
      h4.symm ▸ h2 ▸ mem_connectedComponentIn h1)).trans hw1
  filter_upwards [hW, hc] with x hx hxc
  refine ⟨fun hfr => ?_, fun hxu hxK => ⟨subset_closure hxK, ?_⟩⟩
  · have := P.notMem_off_of_mem_frontier hf hfr
    rw [P.mem_off_iff, Bool.forall_bool, not_and_or, not_not, not_not] at this
    cases c <;> simp_all
  · obtain ⟨z, hz, rfl⟩ := hx
    have him : z.im = 0 := by
      by_contra him
      obtain ⟨v', hv'⟩ := exists_sgn_mul_pos him
      exact P.mem_off_iff.1 (hhalf v' z hz hv').1 c hxu
    set g : ℝ → ℂ := fun ε => z + ((sgn v * ε : ℝ) : ℂ) * Complex.I
    have hlim : Tendsto g (𝓝[>] 0) (𝓝 z) := tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous g).tendsto' 0 z (by simp [g]))
    refine P.notMem_interior_of_mem_closure hf
      (mem_closure_of_tendsto ((χ.continuousAt_symm (htgt ▸ hz)).tendsto.comp hlim) ?_)
    filter_upwards [hlim.eventually (isOpen_ball.mem_nhds hz), self_mem_nhdsWithin] with ε hε hεpos
    have hpos : 0 < sgn v * (g ε).im := by
      simp only [g, Complex.add_im, him, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add, ← mul_assoc, sgn_mul_self,
        one_mul]
      exact hεpos
    exact ⟨(hhalf v _ hε hpos).1, hv _ hε hpos⟩

/-! ### At a crossing -/

/-- The coefficient on a quarter is that of its corner. -/
theorem eq_dartValue_of_mem_quarter (hf : P.IsRegionConstant f) {e : P.Dart} {r : S}
    (hr : r ∈ P.quarter e) : f r = P.dartValue f e :=
  hf _ (P.cornerPoint_mem_off e) r (P.quarter_subset_cornerRegion e hr)

/-- The points of an axis of a frame as limits of the two quarters beside it. -/
theorem axis_mem_closure_quarter (p : P.Crossing) (j k : ZMod 4) (hk : k = j ∨ k = j - 1)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    (P.frame p).chart.symm ((s : ℂ) * dir j) ∈ closure (P.quarter (p, k)) := by
  set σ : ℝ := if k = j then 1 else -1 with hσ
  set g : ℝ → ℂ := fun ε => dir j * (((s + ε : ℝ) : ℂ) + ((σ * ε : ℝ) : ℂ) * Complex.I)
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 ((s : ℂ) * dir j)) := tendsto_nhdsWithin_of_tendsto_nhds
    ((by fun_prop : Continuous g).tendsto' 0 _ (by simp [g, mul_comm]))
  have hd : ‖dir j‖ = 1 := by simp [dir]
  have hz : (s : ℂ) * dir j ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hd, mul_one, Complex.norm_real, Real.norm_of_nonneg hs]
    exact hs1
  refine mem_closure_of_tendsto
    (((P.frame p).chart.continuousAt_symm ((P.frame p).target_eq ▸ hz)).tendsto.comp hlim) ?_
  filter_upwards [hlim.eventually (isOpen_ball.mem_nhds hz), self_mem_nhdsWithin] with ε hε hεpos
  have hε0 : (0 : ℝ) < ε := hεpos
  refine ⟨g ε, mem_sector_iff_dir.2 ⟨hε, ?_⟩, rfl⟩
  by_cases hkj : k = j
  · subst hkj
    simp only [g, ← mul_assoc, conj_dir_mul_dir, one_mul]
    simp [hσ]
    constructor <;> linarith
  · obtain rfl : k = j - 1 := hk.resolve_left hkj
    have hd' : conj (dir (j - 1)) * dir j = Complex.I := by
      conv_lhs => rw [show dir j = Complex.I * dir (j - 1) by rw [← dir_add_one, sub_add_cancel]]
      rw [mul_left_comm, conj_dir_mul_dir, mul_one]
    simp only [g, ← mul_assoc, hd']
    simp [hσ, hkj]
    constructor <;> linarith

/-- An axis between two quarters of coefficient one is inside; one beside a quarter of another
coefficient is not. -/
theorem axis_spec (hf : P.IsRegionConstant f) (p : P.Crossing) (j : ZMod 4) {s : ℝ} (hs : 0 < s)
    (hs1 : s < 1) :
    (P.dartValue f (p, j) = 1 → P.dartValue f (p, j - 1) = 1 →
      (P.frame p).chart.symm ((s : ℂ) * dir j) ∈ interior (P.polygonSet f)) ∧
    (P.dartValue f (p, j) ≠ 1 → P.dartValue f (p, j - 1) ≠ 1 →
      (P.frame p).chart.symm ((s : ℂ) * dir j) ∉ P.polygonSet f) ∧
    (P.dartValue f (p, j) = 1 ∨ P.dartValue f (p, j - 1) = 1 →
      (P.frame p).chart.symm ((s : ℂ) * dir j) ∈ P.polygonSet f) ∧
    (P.dartValue f (p, j) ≠ 1 ∨ P.dartValue f (p, j - 1) ≠ 1 →
      (P.frame p).chart.symm ((s : ℂ) * dir j) ∉ interior (P.polygonSet f)) := by
  set F := P.frame p
  set U : Set ℂ := {w | w ∈ ball (0 : ℂ) 1 ∧ 0 < (conj (dir j) * w).re}
  have hUo : IsOpen U :=
    isOpen_ball.inter (isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_const_mul _)))
  have hop : IsOpen (F.chart.symm '' U) :=
    F.chart.isOpen_image_symm_of_subset_target hUo fun w hw => F.target_eq ▸ hw.1
  have hmem : F.chart.symm ((s : ℂ) * dir j) ∈ F.chart.symm '' U := by
    refine mem_image_of_mem _ ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, show ‖dir j‖ = 1 by simp [dir], mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs.le]
      exact hs1
    · rw [mul_left_comm, conj_dir_mul_dir, mul_one]
      exact hs
  have hquad : ∀ r ∈ F.chart.symm '' U, r ∈ P.off →
      r ∈ P.quarter (p, j) ∨ r ∈ P.quarter (p, j - 1) := by
    rintro _ ⟨w, ⟨hw, hre⟩, rfl⟩ hoff
    rcases lt_trichotomy (conj (dir j) * w).im 0 with h | h | h
    · refine Or.inr ⟨w, mem_sector_iff_dir.2 ⟨hw, ?_⟩, rfl⟩
      have hd' : conj (dir (j - 1)) * w = Complex.I * (conj (dir j) * w) := by
        conv_rhs => rw [show dir j = Complex.I * dir (j - 1) by rw [← dir_add_one, sub_add_cancel]]
        rw [map_mul, Complex.conj_I, ← mul_assoc, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg,
          one_mul]
      rw [hd']
      simp only [Complex.I_mul_re, Complex.I_mul_im]
      exact ⟨by linarith, hre⟩
    · exfalso
      have hw' : w = dir j * ((conj (dir j) * w).re : ℝ) := by
        conv_lhs => rw [← one_mul w, ← conj_dir_mul_dir j, mul_assoc, mul_left_comm]
        congr 1
        apply Complex.ext <;> simp [h]
      obtain ⟨h1, h2⟩ := F.mem_union_iff w hw
      rw [P.mem_off_iff, Bool.forall_bool, h1, h2] at hoff
      obtain ⟨r, rfl⟩ : ∃ r : ℝ, w = dir j * r := ⟨_, hw'⟩
      rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
        simp [dir, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
          show (3 : ZMod 4).val = 3 from rfl, pow_succ] at hoff
    · exact Or.inl ⟨w, mem_sector_iff_dir.2 ⟨hw, hre, h⟩, rfl⟩
  have hcl := fun k hk => P.axis_mem_closure_quarter p j k hk hs.le hs1
  have hval : ∀ k r, r ∈ P.quarter (p, k) → r ∈ P.off ∧ f r = P.dartValue f (p, k) :=
    fun k r hr => ⟨P.quarter_subset_off _ hr, P.eq_dartValue_of_mem_quarter hf hr⟩
  have hone : ∀ k, P.dartValue f (p, k) = 1 →
      P.quarter (p, k) ⊆ {q | q ∈ P.off ∧ f q = 1} := fun k h r hr =>
    ⟨(hval k r hr).1, (hval k r hr).2.trans h⟩
  have hnone : ∀ k, P.dartValue f (p, k) ≠ 1 →
      P.quarter (p, k) ⊆ {q | q ∈ P.off ∧ f q ≠ 1} := fun k h r hr =>
    ⟨(hval k r hr).1, (hval k r hr).2.trans_ne h⟩
  refine ⟨fun h h' => P.mem_interior_of_forall hop (fun r hr hoff => ?_) hmem,
    fun h h' => P.notMem_of_forall hop (fun r hr hoff => ?_) hmem, fun h => ?_, fun h => ?_⟩
  · rcases hquad r hr hoff with hq | hq <;> rw [(hval _ r hq).2] <;> assumption
  · rcases hquad r hr hoff with hq | hq <;> rw [(hval _ r hq).2] <;> assumption
  · rcases h with h | h
    · exact closure_mono (hone j h) (hcl j (Or.inl rfl))
    · exact closure_mono (hone (j - 1) h) (hcl (j - 1) (Or.inr rfl))
  · refine P.notMem_interior_of_mem_closure hf ?_
    rcases h with h | h
    · exact closure_mono (hnone j h) (hcl j (Or.inl rfl))
    · exact closure_mono (hnone (j - 1) h) (hcl (j - 1) (Or.inr rfl))

/-- A point near a crossing is the crossing, lies on one of the axes, or is off the curves. -/
theorem eventually_axis (p : P.Crossing) :
    ∀ᶠ x in 𝓝 (p : S), x ∉ P.off → x = p ∨ ∃ (k : ZMod 4) (s : ℝ), 0 < s ∧ s < 1 ∧
      x = (P.frame p).chart.symm ((s : ℂ) * dir k) ∧
      ∀ c, x ∈ P.union c ↔ endFamily k = c := by
  set F := P.frame p
  filter_upwards [(F.chart.isOpen_image_symm_of_subset_target isOpen_ball F.target_eq.ge).mem_nhds
    ⟨0, mem_ball_self one_pos, F.symm_zero⟩]
  rintro _ ⟨z, hz, rfl⟩ hx
  obtain ⟨h1, h2⟩ := F.mem_union_iff z hz
  by_cases h0 : z = 0
  · exact Or.inl (h0 ▸ F.symm_zero)
  have hax : z.im = 0 ∨ z.re = 0 := by
    rw [P.mem_off_iff, Bool.forall_bool, h1, h2] at hx
    tauto
  obtain ⟨k, s, hs, hs1, rfl⟩ := exists_eq_mul_dir hz h0 hax
  refine Or.inr ⟨k, s, hs, hs1, rfl, fun c => ?_⟩
  rcases Manifold3.quarter_cases k with rfl | rfl | rfl | rfl <;> cases c <;>
    simp [show endFamily (0 : ZMod 4) = false from rfl, show endFamily (1 : ZMod 4) = true from rfl,
      show endFamily (2 : ZMod 4) = false from rfl, show endFamily (3 : ZMod 4) = true from rfl,
      dir, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl, pow_succ, hs.ne'] at h1 h2 ⊢ <;>
    first
      | exact h1
      | exact h2

/-- A crossing is a limit of points of its axes. -/
theorem tendsto_axis (p : P.Crossing) (k : ZMod 4) :
    Tendsto (fun s : ℝ => (P.frame p).chart.symm ((s : ℂ) * dir k)) (𝓝[>] 0) (𝓝[≠] (p : S)) := by
  set F := P.frame p
  have h0 : (0 : ℂ) ∈ F.chart.target := by simp [F.target_eq]
  have hlim : Tendsto (fun s : ℝ => (s : ℂ) * dir k) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop :
      Continuous fun s : ℝ => (s : ℂ) * dir k).tendsto' 0 0 (by simp))
  refine tendsto_nhdsWithin_iff.2
    ⟨(F.symm_zero ▸ (F.chart.continuousAt_symm h0).tendsto).comp hlim, ?_⟩
  filter_upwards [hlim.eventually (F.chart.open_target.mem_nhds h0), self_mem_nhdsWithin]
    with s hs hs0 h
  have := F.chart.symm.injOn hs h0
    ((mem_singleton_iff.1 h).trans F.symm_zero.symm)
  simp [dir, (show (0 : ℝ) < s from hs0).ne'] at this

/-- **A corner.** At a crossing with exactly one quarter of coefficient one the boundary lies on
both curves, and near it the points of the closure on the curves are boundary. -/
theorem frontier_of_corner (hf : P.IsRegionConstant f) (p : P.Crossing) {j : ZMod 4}
    (hj : P.dartValue f (p, j) = 1) (hother : ∀ k, k ≠ j → P.dartValue f (p, k) ≠ 1) :
    (p : S) ∈ frontier (P.polygonSet f) ∧
      (∀ᶠ x in 𝓝 (p : S), x ∉ P.off → x ∈ P.polygonSet f → x ∈ frontier (P.polygonSet f)) ∧
      ∀ c, (p : S) ∈ closure ((frontier (P.polygonSet f) ∩ P.union c) \ {(p : S)}) := by
  have hne : ∀ k, P.dartValue f (p, k) ≠ 1 ∨ P.dartValue f (p, k - 1) ≠ 1 := fun k => by
    by_cases h : k = j
    · exact Or.inr (hother _ (h ▸ (show ∀ a : ZMod 4, a - 1 ≠ a by decide) j))
    · exact Or.inl (hother k h)
  have haxis := P.eventually_axis p
  have hp0 : ∀ k : ZMod 4, (p : S) ∈ closure (P.quarter (p, k)) := fun k => by
    have h := P.axis_mem_closure_quarter p k k (Or.inl rfl) le_rfl one_pos
    rwa [Complex.ofReal_zero, zero_mul, (P.frame p).symm_zero] at h
  have hK : (p : S) ∈ P.polygonSet f := by
    refine closure_mono (fun r hr => ?_)
      (hp0 j)
    exact ⟨P.quarter_subset_off _ hr, (P.eq_dartValue_of_mem_quarter hf hr).trans hj⟩
  have hnot : (p : S) ∉ interior (P.polygonSet f) := by
    refine P.notMem_interior_of_mem_closure hf (closure_mono (fun r hr => ?_)
      (hp0 (j + 1)))
    exact ⟨P.quarter_subset_off _ hr, (P.eq_dartValue_of_mem_quarter hf hr).trans_ne
      (hother _ ((show ∀ a : ZMod 4, a + 1 ≠ a by decide) j))⟩
  refine ⟨⟨subset_closure hK, hnot⟩, ?_, fun c => ?_⟩
  · filter_upwards [haxis] with x hx hoff hxK
    refine ⟨subset_closure hxK, ?_⟩
    rcases hx hoff with rfl | ⟨k, s, hs, hs1, rfl, -⟩
    · exact hnot
    · exact (P.axis_spec hf p k hs hs1).2.2.2 (hne k)
  · obtain ⟨k, hk, hkc⟩ := (show ∀ (a : ZMod 4) (c : Bool),
      ∃ k, (k = a ∨ k = a + 1) ∧ endFamily k = c by decide) j c
    refine mem_closure_of_tendsto ((P.tendsto_axis p k).mono_right nhdsWithin_le_nhds) ?_
    have hne' := (P.tendsto_axis p k).eventually self_mem_nhdsWithin
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos), hne'] with s hs hsne
    obtain ⟨-, -, h3, h4⟩ := P.axis_spec hf p k hs.1 hs.2
    refine ⟨⟨⟨subset_closure (h3 ?_), h4 (hne k)⟩, ?_⟩, hsne⟩
    · rcases hk with rfl | rfl
      · exact Or.inl hj
      · exact Or.inr (by rwa [add_sub_cancel_right])
    · obtain ⟨h1, h2⟩ := (P.frame p).mem_union_iff ((s : ℂ) * dir k) (by
        rw [mem_ball_zero_iff, norm_mul, show ‖dir k‖ = 1 by simp [dir], mul_one,
          Complex.norm_real, Real.norm_of_nonneg hs.1.le]
        exact hs.2)
      subst hkc
      rcases Manifold3.quarter_cases k with rfl | rfl | rfl | rfl
      · exact (h1.2 (by simp [dir]))
      · exact (h2.2 (by simp [dir, show (1 : ZMod 4).val = 1 from rfl]))
      · exact (h1.2 (by simp [dir, show (2 : ZMod 4).val = 2 from rfl]))
      · exact (h2.2 (by simp [dir, show (3 : ZMod 4).val = 3 from rfl, pow_succ]))

/-- **A straight crossing.** At a crossing with two neighbouring quarters of coefficient one and
two of another the boundary follows one curve. -/
theorem frontier_of_straight (hf : P.IsRegionConstant f) (p : P.Crossing) {j : ZMod 4}
    (hj : P.dartValue f (p, j) = 1) (hj1 : P.dartValue f (p, j + 1) = 1)
    (hj2 : P.dartValue f (p, j + 2) ≠ 1) (hj3 : P.dartValue f (p, j + 3) ≠ 1)
    (hp : (p : S) ∈ frontier (P.polygonSet f)) :
    ∃ c, ∀ᶠ x in 𝓝 (p : S), (x ∈ frontier (P.polygonSet f) → x ∈ P.union c) ∧
      (x ∈ P.union c → x ∈ P.polygonSet f → x ∈ frontier (P.polygonSet f)) := by
  refine ⟨endFamily j, ?_⟩
  filter_upwards [P.eventually_axis p] with x hx
  refine ⟨fun hfr => ?_, fun hxu hxK => ⟨subset_closure hxK, ?_⟩⟩
  · rcases hx (P.notMem_off_of_mem_frontier hf hfr) with rfl | ⟨k, s, hs, hs1, rfl, hfam⟩
    · cases endFamily j
      exacts [p.2.1, p.2.2]
    · rw [hfam]
      obtain ⟨a1, a2, -, -⟩ := P.axis_spec hf p k hs hs1
      rcases (show ∀ a b : ZMod 4, b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3 by decide) j k
        with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd (a1 hj1 (by rwa [add_sub_cancel_right])) hfr.2
      · exact (show ∀ a : ZMod 4, endFamily (a + 2) = endFamily a by decide) j
      · refine absurd (isClosed_closure.frontier_subset hfr) (a2 hj3 ?_)
        rwa [show j + 3 - 1 = j + 2 by ring]
  · rcases hx (fun h => P.mem_off_iff.1 h _ hxu) with rfl | ⟨k, s, hs, hs1, rfl, hfam⟩
    · exact hp.2
    · refine (P.axis_spec hf p k hs hs1).2.2.2 ?_
      have hk : endFamily k = endFamily j := (hfam _).1 hxu
      rcases (show ∀ a b : ZMod 4, endFamily b = endFamily a → b = a ∨ b = a + 2 by decide) j k hk
        with rfl | rfl
      · exact Or.inr (by rwa [(show ∀ a : ZMod 4, a - 1 = a + 3 by decide) k])
      · exact Or.inl hj2

/-- At a crossing of the boundary some quarter has coefficient one and some has not. -/
theorem exists_dartValue_of_mem_frontier (hf : P.IsRegionConstant f) (p : P.Crossing)
    (hp : (p : S) ∈ frontier (P.polygonSet f)) :
    (∃ j, P.dartValue f (p, j) = 1) ∧ ∃ j, P.dartValue f (p, j) ≠ 1 := by
  set F := P.frame p
  have hop : IsOpen (F.chart.symm '' ball 0 1) :=
    F.chart.isOpen_image_symm_of_subset_target isOpen_ball F.target_eq.ge
  have hmem : (p : S) ∈ F.chart.symm '' ball 0 1 := ⟨0, mem_ball_self one_pos, F.symm_zero⟩
  have hval : ∀ r ∈ F.chart.symm '' ball 0 1, r ∈ P.off →
      ∃ j, f r = P.dartValue f (p, j) := by
    rintro _ ⟨z, hz, rfl⟩ hoff
    obtain ⟨h1, h2⟩ := F.mem_union_iff z hz
    rw [P.mem_off_iff, Bool.forall_bool] at hoff
    obtain ⟨j, hj⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hz)
      (fun h => hoff.2 (h2.2 h)) (fun h => hoff.1 (h1.2 h))
    exact ⟨j, P.eq_dartValue_of_mem_quarter hf ⟨z, hj, rfl⟩⟩
  constructor <;> by_contra hall <;> push Not at hall
  · refine P.notMem_of_forall hop (fun r hr hoff => ?_) hmem (isClosed_closure.frontier_subset hp)
    obtain ⟨j, hj⟩ := hval r hr hoff
    exact hj ▸ hall j
  · refine hp.2 (P.mem_interior_of_forall hop (fun r hr hoff => ?_) hmem)
    obtain ⟨j, hj⟩ := hval r hr hoff
    exact hj.trans (hall j)

/-- A crossing has two opposite quarters of coefficient one and the other two of another. -/
def HasOppositeQuarters (f : S → ℤ) (p : P.Crossing) : Prop :=
  ∃ j, P.dartValue f (p, j) = 1 ∧ P.dartValue f (p, j + 1) ≠ 1 ∧
    P.dartValue f (p, j + 2) = 1 ∧ P.dartValue f (p, j + 3) ≠ 1

/-- **The local shapes at a crossing of the boundary.** -/
theorem mem_frontier_or_oppositeQuarters (hf : P.IsRegionConstant f) (p : P.Crossing)
    (hp : (p : S) ∈ frontier (P.polygonSet f)) :
    (∃ j, P.dartValue f (p, j) = 1 ∧ ∀ k, k ≠ j → P.dartValue f (p, k) ≠ 1) ∨
      (∃ c, ∀ᶠ x in 𝓝 (p : S), (x ∈ frontier (P.polygonSet f) → x ∈ P.union c) ∧
        (x ∈ P.union c → x ∈ P.polygonSet f → x ∈ frontier (P.polygonSet f))) ∨
      P.HasOppositeQuarters f p ∨
      ∃ j, P.dartValue f (p, j) ≠ 1 ∧ ∀ k, k ≠ j → P.dartValue f (p, k) = 1 := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := P.exists_dartValue_of_mem_frontier hf p hp
  rcases bool_shapes fun j => decide (P.dartValue f (p, j) = 1) with
    ⟨j, h, h'⟩ | ⟨j, h1, h2, h3, h4⟩ | ⟨j, h1, h2, h3, h4⟩ | ⟨j, h, h'⟩ | h | h
  · exact Or.inl ⟨j, of_decide_eq_true h, fun k hk => of_decide_eq_false (h' k hk)⟩
  · exact Or.inr (Or.inl (P.frontier_of_straight hf p (of_decide_eq_true h1) (of_decide_eq_true h2)
      (of_decide_eq_false h3) (of_decide_eq_false h4) hp))
  · exact Or.inr (Or.inr (Or.inl ⟨j, of_decide_eq_true h1, of_decide_eq_false h2,
      of_decide_eq_true h3, of_decide_eq_false h4⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, of_decide_eq_false h,
      fun k hk => of_decide_eq_true (h' k hk)⟩))
  · exact absurd (of_decide_eq_true (h b)) hb
  · exact absurd ha (of_decide_eq_false (h a))

end CurvePair

end FloerAnalysis.Cells
