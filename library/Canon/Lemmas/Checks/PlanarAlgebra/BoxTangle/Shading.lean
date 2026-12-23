/-
The shading of the regions of a tangle in the standard box.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Closing
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Existence
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Normal
import Canon.Lemmas.Planar.CoherentUnique

/-!
# The shading of the regions of a tangle in the standard box

The regions of a planar tangle have an orientation for which the region at the corner of the
standard box is positive. If the tangle is cut out of a drawing, the positive regions are the white
regions of the drawing. The string at the first marked point of an inner box leaves this box. So the
region on its left, which reaches the left side of the box, is positive. Hence all inner boxes lie
in white regions, and the list of slices of the drawing is valid.

## Main results

* `Checks.BoxTangle.mem_iff_not_isShadedAt`: the positive regions are the white ones.
* `Checks.BoxTangle.bottom_mem`: the region next to the left side of a box is positive.
* `Checks.BoxTangle.valid_of_consistsOf`: the drawing of a tangle is a drawing of a valid list.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open ShadedPlanar (discs shade Slice Valid)
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

variable {L : ℕ → Type*} {k : ℕ} {T : LabelledBoxTangle L k} {ι : Type} {f : ι → Sigma L}
  {m : ι → ℕ} {J : ℕ → ℂ ≃ₜ ℂ} {c : ι → ℂ ≃ₜ ℂ} {v : ι → ℂ} {ρ : ι → ℝ} {A P S : Set ℂ}

/-! ### The region below a disc of a drawing -/

section Drawing

variable {X : ι → ShadedPlanar.Colour} {w : List (Slice ι)} {r s t : ℝ} {A B : Set ℝ} {σ : Bool}

/-- The rays to the marked points of a disc do not point to the left or down. -/
theorem mul_exp_notMem_cone {n : ℕ} {R α : ℝ} (hR : 0 < R) (h : markAngle n 0 < α)
    (h' : α ≤ 3 * Real.pi / 2) : R * Complex.exp (α * Complex.I) ∉ cone n := by
  have h1 : R * Complex.exp (α * Complex.I) = polar ⟨Real.pi / 2 - α, Real.log R⟩ := by
    apply Complex.ext
    · rw [polar_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.sin_pi_div_two_sub,
        Real.exp_log hR]
    · rw [polar_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.cos_pi_div_two_sub,
        Real.exp_log hR]
  have h2 : -Real.pi / 2 < α := by
    refine lt_of_le_of_lt ?_ h
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    rw [markAngle, Nat.cast_zero, zero_add]
    nlinarith [Real.pi_pos]
  rw [h1, polar_mem_cone_iff ⟨by linarith, by linarith⟩, coneAngles, Finset.mem_image]
  rintro ⟨j, -, hj⟩
  rcases Nat.eq_zero_or_pos j with rfl | h3
  · linarith
  · linarith [markAngle_lt (n := n) h3]

/-- The angle of the lowest point of a circle. -/
theorem exp_bottom : Complex.exp ((3 * Real.pi / 2 : ℝ) * Complex.I) = -Complex.I := by
  rw [show ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
    Real.pi * Complex.I + Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_add,
    Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I, neg_one_mul]

/-- The discs of a drawing may have the shadings of the regions about them. -/
theorem exists_isShaded (h : IsDrawing X v s t r A w B S) (σ : Bool) :
    ∃ X', (∀ i, (X' i).2 = (X i).2) ∧ IsDrawing X' v s t r A w B S ∧ IsShaded X' σ w := by
  refine ⟨fun i => (shade σ (leftCount S (v i)), (X i).2), fun _ => rfl,
    ⟨h.isClosed, h.abs_re_lt, h.below, h.above, h.events⟩, fun g hg i hgi => ?_⟩
  obtain ⟨z, hz⟩ := h.exists_hasEvents
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  obtain ⟨-, h1, h2⟩ := hz.event j hj
  generalize w[j] = g at hgi h1 h2
  cases g with
  | min p => cases hgi
  | max p => cases hgi
  | disc p k =>
    cases hgi
    have h3 : v i = z j := h2.1
    exact congrArg (shade σ) (h3 ▸ h1.symm)

/-- The shading of the region right below a disc. -/
theorem isShadedAt_bottom (hD : IsDrawing X v s t r A w B S) (hσ : IsShaded X σ w) {i : ι}
    (hi : i ∈ discs w) {R : ℝ} (hR : 0 < R)
    (hS : ∀ z ∈ closedBall (v i) R, z ∈ S ↔ z - v i ∈ cone (2 * (X i).2)) :
    IsShadedAt σ S (v i - R * Complex.I) ↔ (X i).1 = true := by
  obtain ⟨u, hu, hu0⟩ := ((hD.eventually_isShadedAt_gap hσ hi (Nat.zero_le _)).and
    (Ioo_mem_nhdsGT hR)).exists
  generalize 2 * (X i).2 = n at hu hS
  obtain ⟨α, hα, hα1, hα2⟩ : ∃ α : ℝ, gapDir n 0 = Complex.exp (α * Complex.I) ∧
      markAngle n 0 < α ∧ α ≤ 3 * Real.pi / 2 := by
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [markAngle]
      gcongr
      norm_num
    · have h : 0 ≤ (((0 : ℕ) : ℝ) + 1 / 2) / (n + 1) * (Real.pi / 2) := by positivity
      linarith [Real.pi_pos]
  -- a sector without strings
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℂ, ∀ q, F q = v i + q.2 * Complex.exp (q.1 * Complex.I) :=
    ⟨_, fun _ => rfl⟩
  have h1 : F '' (Ioc (markAngle n 0) (3 * Real.pi / 2) ×ˢ Ioc 0 R) ⊆ Sᶜ := by
    rintro _ ⟨⟨α, q⟩, ⟨hα, hq⟩, rfl⟩
    rw [mem_compl_iff, hF, hS, add_sub_cancel_left]
    · exact mul_exp_notMem_cone hq.1 hα.1 hα.2
    · rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
        mul_one, Complex.norm_of_nonneg hq.1.le]
      exact hq.2
  have h2 : IsPreconnected (F '' (Ioc (markAngle n 0) (3 * Real.pi / 2) ×ˢ Ioc 0 R)) := by
    refine (isPreconnected_Ioc.prod isPreconnected_Ioc).image F ?_
    rw [funext hF]
    fun_prop
  have h3 := h2.subset_connectedComponentIn ⟨(3 * Real.pi / 2, R),
    ⟨⟨hα1.trans_le hα2, le_rfl⟩, hR, le_rfl⟩, rfl⟩ h1 ⟨(α, u), ⟨⟨hα1, hα2⟩, hu0.1, hu0.2.le⟩, rfl⟩
  rw [hF, hF, ← hα] at h3
  rw [show shade (X i).1 0 = (X i).1 by simp [shade],
    ← hD.isShadedAt_iff hσ disjoint_compl_left h3, exp_bottom, mul_neg] at hu
  rwa [sub_eq_add_neg]

end Drawing

/-! ### The positive regions -/

/-- Being positive is locally constant off the curves and boxes. -/
theorem eventually_mem_iff {C : CurveSystem} {B : Set ℂ} (hP : C.IsCoherent B P) (hB : IsClosed B)
    {p : ℂ} (hp : p ∈ (C.support ∪ B)ᶜ) : ∀ᶠ a in 𝓝 p, (a ∈ P ↔ p ∈ P) := by
  have ho : IsOpen (C.support ∪ B)ᶜ := ((isCompact_support C).isClosed.union hB).isOpen_compl
  filter_upwards [ho.connectedComponentIn.mem_nhds (mem_connectedComponentIn hp)] with a ha
  refine ⟨fun h => hP.2.1 a h ?_, fun h => hP.2.1 p h ha⟩
  rw [← connectedComponentIn_eq ha]
  exact mem_connectedComponentIn hp

/-- A path that meets no string and no box stays in the positive regions. -/
theorem mem_of_path {C : CurveSystem} {B : Set ℂ} (hP : C.IsCoherent B P) {γ : ℝ → ℂ}
    (hγ : Continuous γ) {a b : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Icc a b, γ t ∈ (C.support ∪ B)ᶜ)
    (ha : γ a ∈ P) : γ b ∈ P :=
  hP.2.1 _ ha ((isPreconnected_Icc.image γ hγ.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem γ (left_mem_Icc.2 hab)) (F := (C.support ∪ B)ᶜ) (image_subset_iff.2 h)
    (mem_image_of_mem γ (right_mem_Icc.2 hab)))

/-- The corner of the standard box is a limit of inner points. -/
theorem zero_mem_closure (k : ℕ) : (0 : ℂ) ∈ closure (interior (standardBox k)) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [show standardBox k = Icc 0 ((k : ℝ) + 1) ×ℂ Icc 0 1 from rfl, Complex.interior_reProdIm,
    interior_Icc, interior_Icc, Complex.closure_reProdIm, closure_Ioo hk.ne,
    closure_Ioo zero_ne_one]
  exact ⟨⟨le_rfl, hk.le⟩, le_rfl, zero_le_one⟩

/-- The open standard box stays connected without the boxes of a tangle. -/
theorem isPreconnected_sdiff_boxUnion (T : LabelledBoxTangle L k) :
    IsPreconnected (interior (standardBox k) \ boxUnion T.size T.chart) := by
  have hc : ∀ i, IsClosed (T.chart i '' standardBox (T.size i)) := fun i =>
    (T.chart i).isClosed_image.2 (isClosed_standardBox _)
  have key : ∀ I : Finset (Fin T.b), IsPreconnected
      (interior (standardBox k) \ ⋃ i ∈ I, T.chart i '' standardBox (T.size i)) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      have hk : Convex ℝ (standardBox k) :=
        ((convex_Icc (0 : ℝ) (k + 1)).is_linear_preimage Complex.reLm.isLinear).inter
          ((convex_Icc (0 : ℝ) 1).is_linear_preimage Complex.imLm.isLinear)
      simpa using hk.interior.isPreconnected
    | insert i I hi ih =>
      rw [Finset.set_biUnion_insert, union_comm, ← Set.sdiff_sdiff]
      by_cases h : (T.chart i '' standardBox (T.size i) ∩ standardBox k).Nonempty
      · refine isPreconnected_diff_image_standardBox ih (isOpen_interior.sdiff
          (I.finite_toSet.isClosed_biUnion fun j _ => hc j)) (T.chart i) fun x hx =>
          ⟨box_subset_interior T.isPlanarTangle h hx, fun h' => ?_⟩
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h'
        exact disjoint_left.1 (T.disjoint (ne_of_mem_of_not_mem hj hi)) hxj hx
      · rwa [sdiff_eq_left.2]
        exact disjoint_left.2 fun x hx hx' => h ⟨x, hx', interior_subset hx.1⟩
  simpa [boxUnion] using key Finset.univ

/-- **The positive regions of a tangle are the white regions of its drawing.** -/
theorem mem_iff_not_isShadedAt {X : ι → ShadedPlanar.Colour} {w : List (Slice ι)} {r s t : ℝ}
    {A B : Set ℝ} (hD : IsDrawing X v s t r A w B S) (hσ : IsShaded X false w)
    (hS : ∀ z ∈ interior (standardBox k) \ boxUnion T.size T.chart,
      (z ∈ T.curves.support ↔ z ∈ S) ∧ ∀ i ∈ discs w, v i ≠ z)
    (h0 : 0 ∉ S) (h0' : ¬IsShadedAt false S 0)
    (hP : T.curves.IsCoherent (boxUnion T.size T.chart) P) (hP0 : 0 ∈ P) {z : ℂ}
    (hz : z ∈ interior (standardBox k)) (hz' : z ∈ (T.curves.support ∪ boxUnion T.size T.chart)ᶜ) :
    z ∈ P ↔ ¬IsShadedAt false S z := by
  have hB := isClosed_boxUnion T.size T.chart
  obtain ⟨U, hUeq⟩ : ∃ U, U = interior (standardBox k) \ boxUnion T.size T.chart := ⟨_, rfl⟩
  have hU : IsOpen U := hUeq ▸ isOpen_interior.sdiff hB
  rw [← hUeq] at hS
  have hO : U \ S = U \ T.curves.support :=
    ext fun a => and_congr_right fun ha => not_congr (hS a ha).1.symm
  have hO' : U \ S ⊆ (T.curves.support ∪ boxUnion T.size T.chart)ᶜ := fun a ha h =>
    h.elim (hO ▸ ha).2 (hUeq ▸ ha.1).2
  have hmem : ∀ a ∈ U, a ∈ (T.curves.support ∪ boxUnion T.size T.chart)ᶜ → a ∈ U \ S :=
    fun a ha h => hO ▸ ⟨ha, fun h' => h (Or.inl h')⟩
  obtain ⟨a, ⟨h1, h2⟩, h3⟩ := mem_closure_iff_nhds.1 (zero_mem_closure k) _
    (inter_mem (eventually_mem_iff hP hB (hP.1 hP0)) (hD.eventually_isShadedAt hσ h0))
  have haP := h1.2 hP0
  have ha : a ∈ U := hUeq ▸ ⟨h3, fun h => hP.1 haP (Or.inr h)⟩
  have hzU : z ∈ U := hUeq ▸ ⟨hz, fun h => hz' (Or.inr h)⟩
  refine forall_of_locally (D := fun z => z ∈ P ↔ ¬IsShadedAt false S z)
    (hUeq ▸ isPreconnected_sdiff_boxUnion T) (hD.dense_compl.open_subset_closure_inter hU)
    (fun p hp => ?_) ha (hmem a ha (hP.1 haP)) hzU (hmem z hzU hz') (iff_of_true haP (h2.not.2 h0'))
  by_cases hpS : p ∈ S
  -- both change across the strings
  · obtain ⟨W, hW, h4⟩ := hD.exists_connectedComponentIn hσ (hS p hp).2 hpS (hU.mem_nhds hp)
    have h5 : ∀ a ∈ W, ∀ b ∈ W, a ∈ U \ S → b ∈ U \ S →
        (IsShadedAt false S a ↔ IsShadedAt false S b) → (a ∈ P ↔ b ∈ P) := by
      intro a ha b hb haO hbO hab
      have h6 := connectedComponentIn_mono a hO' (h4 a ⟨ha, haO.2⟩ b ⟨hb, hbO.2⟩ hab)
      refine ⟨fun h => hP.2.1 a h h6, fun h => hP.2.1 b h ?_⟩
      rw [← connectedComponentIn_eq h6]
      exact mem_connectedComponentIn (hO' haO)
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 ((hS p hp).1.2 hpS)
    have h6 := hP.2.2 i t ht fun ⟨x, hx⟩ => by
      obtain ⟨i', j, hj⟩ := T.ends.mapsTo (mem_univ x)
      rw [hUeq, ← hx, ← hj] at hp
      exact hp.2 (mem_iUnion_of_mem i' (mem_image_of_mem _ (standardBoxMark_mem _)))
    have h7 : ∀ u : ℂ, ∀ᶠ r : ℝ in 𝓝[>] 0, T.curves.curve i t + r * u ∈ U ∩ W := fun u => by
      refine nhdsWithin_le_nhds (Tendsto.eventually_mem ?_ (inter_mem (hU.mem_nhds hp) hW))
      have : Continuous fun r : ℝ => T.curves.curve i t + r * u := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨r, ⟨hx, hy⟩, hxU, hyU⟩ := (h6.and ((h7 (Complex.I * deriv (T.curves.curve i) t)).and
      (h7 (-(Complex.I * deriv (T.curves.curve i) t))))).exists
    rw [← mul_assoc] at hxU
    rw [mul_neg, ← sub_eq_add_neg, ← mul_assoc] at hyU
    refine ⟨W, hW, fun a ha b hb haO hbO hab => ?_⟩
    by_cases h8 : IsShadedAt false S a ↔ IsShadedAt false S b
    · exact (h5 a ha b hb haO hbO h8).symm.trans (hab.trans (not_congr h8))
    suffices h9 : ¬(a ∈ P ↔ b ∈ P) from
      (not_iff.1 h9).symm.trans ((not_congr hab).trans (not_congr (not_iff.1 h8)))
    intro h9
    have key : ∀ c ∈ W, c ∈ U \ S → (c ∈ P ↔ a ∈ P) := fun c hc hcO => by
      by_cases h10 : IsShadedAt false S c ↔ IsShadedAt false S a
      · exact h5 c hc a ha hcO haO h10
      · exact (h5 c hc b hb hcO hbO (not_not.symm.trans ((not_congr (not_iff.1 h10)).trans
          (not_iff.1 h8)))).trans h9.symm
    exact hy.2 ((key _ hyU.2 (hmem _ hyU.1 hy.1)).2 ((key _ hxU.2 (hmem _ hxU.1 (hP.1 hx))).1 hx))
  · refine ⟨_, inter_mem (eventually_mem_iff hP hB (hO' ⟨hp, hpS⟩))
      (hD.eventually_isShadedAt hσ hpS), ?_⟩
    rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ - - hab
    exact hb.trans (ha.symm.trans (hab.trans (not_congr (ha'.trans hb'.symm))))

/-! ### The string at a marked point -/

/-- A curve outside a box that starts at a marked point and runs on the rays from the vertex moves
away from the vertex. -/
theorem IsPlaced.exists_deriv_eq (hc : IsPlaced J m v ρ c) {i : ι} (hρ : 0 < ρ i)
    {j : Fin (2 * m i)} {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (hi : InjOn γ (Icc 0 1))
    (h0 : γ 0 = c i (standardBoxMark (m i) j))
    (hγi : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (v i) (ρ i) →
      γ t - v i ∈ cone (2 * m i) ∧ γ t ∉ c i '' interior (standardBox (m i))) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ a b : ℝ, 1 < a ∧ a < 2 ∧ 0 < b ∧ γ t = v i + a * (γ 0 - v i) ∧
      deriv γ t = b * (γ 0 - v i) := by
  obtain ⟨s, hs⟩ := hc.isTurn (m i)
  have hd : γ 0 - v i ≠ 0 := h0 ▸ hc.mark_ne i hρ j
  have hball : γ 0 ∈ ball (v i) (ρ i) :=
    h0 ▸ hc.box_subset hρ (mem_image_of_mem _ (standardBoxMark_mem j))
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ t, g t = ((γ t - v i) / (γ 0 - v i)).re := ⟨_, fun _ => rfl⟩
  have hgd : ∀ t, HasDerivAt g (deriv γ t / (γ 0 - v i)).re t := fun t => by
    rw [funext hg]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (((hγ.differentiable (by simp) t).hasDerivAt.sub_const _).div_const _)
  have hg0 : g 0 = 1 := by rw [hg, div_self hd, Complex.one_re]
  have hray : ∀ᶠ t in 𝓝 0, t ∈ Icc (0 : ℝ) 1 → γ t = v i + g t * (γ 0 - v i) ∧ 1 ≤ g t ∧
      g t < 2 := by
    filter_upwards [((hγ.continuous.tendsto 0).sub_const (v i)).eventually
      (eventually_mem_cone (hγi 0 (left_mem_Icc.2 zero_le_one) hball).1 hd),
      hγ.continuous.continuousAt.eventually_mem (isOpen_ball.mem_nhds hball),
      (hgd 0).continuousAt.eventually (lt_mem_nhds (hg0 ▸ one_pos)),
      (hgd 0).continuousAt.eventually (gt_mem_nhds (hg0 ▸ one_lt_two))] with t h1 h2 h3 h4 ht
    obtain ⟨h5, h6⟩ := hγi t ht h2
    have h7 : (γ t - v i) / (γ 0 - v i) = g t := by
      refine Complex.ext (by rw [hg, Complex.ofReal_re]) ?_
      rw [Complex.div_im, ← sub_div, h1.1 h5, sub_self, zero_div, Complex.ofReal_im]
    have h8 : γ t = v i + g t * (γ 0 - v i) := by
      rw [← h7, div_mul_cancel₀ _ hd, add_sub_cancel]
    refine ⟨h8, not_lt.1 fun h9 => h6 ⟨_, (hs.symm_mul_mem_iff j h3).2.2 h9, ?_⟩, h4⟩
    rw [hc.apply_eq, (J (m i)).apply_symm_apply, h8, h0, hc.apply_eq, add_sub_cancel_left,
      mul_left_comm]
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 hray
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (lt_min hε one_pos)
  have hδ1 := hδ.trans_le (min_le_right _ _)
  have h2 : ∀ t ∈ Ioc 0 δ, γ t = v i + g t * (γ 0 - v i) ∧ 1 < g t ∧ g t < 2 := fun t ht => by
    obtain ⟨h3, h4, h5⟩ := h1 (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_lt (hδ.trans_le (min_le_left _ _))) ⟨ht.1.le, ht.2.trans hδ1.le⟩
    refine ⟨h3, h4.lt_of_ne fun h6 => ht.1.ne' (hi ⟨ht.1.le, ht.2.trans hδ1.le⟩
      (left_mem_Icc.2 zero_le_one) ?_), h5⟩
    rw [h3, ← h6, Complex.ofReal_one, one_mul, add_sub_cancel]
  obtain ⟨t, ht, h3⟩ := exists_hasDerivAt_eq_slope g _ hδ0
    (fun t _ => (hgd t).continuousAt.continuousWithinAt) fun t _ => hgd t
  obtain ⟨h4, h5⟩ := h2 t (Ioo_subset_Ioc_self ht)
  refine ⟨t, ⟨ht.1, ht.2.trans hδ1⟩, g t, _, h5.1, h5.2, (div_pos (sub_pos.2 (hg0.trans_lt
    (h2 δ ⟨hδ0, le_rfl⟩).2.1)) (sub_pos.2 hδ0)).trans_eq h3.symm, h4, ?_⟩
  have h6 : γ =ᶠ[𝓝 t] fun t => v i + (g t : ℂ) * (γ 0 - v i) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu using (h2 u (Ioo_subset_Ioc_self hu)).1
  exact (((hgd t).ofReal_comp.mul_const _).const_add _).congr_of_eventuallyEq h6 |>.deriv

/-- A turned box is star-shaped. -/
theorem IsTurn.symm_mul_mem {n : ℕ} {s : ℝ} {J : ℂ ≃ₜ ℂ} (hJ : IsTurn n s J) {w : ℂ}
    (hw : w ∈ standardBox n) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    J.symm (l * J w) ∈ standardBox n := by
  obtain ⟨z, hz⟩ : ∃ z, z = J.symm (l * J w) := ⟨_, rfl⟩
  rw [← hz]
  by_contra h
  have h1 : 1 / 2 ≤ ‖z - centre n‖ :=
    not_lt.1 fun h1 => h (interior_subset (ball_centre_subset n (mem_ball_iff_norm.2 h1)))
  have hl0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have h2 := hJ.ray z (by linarith) l⁻¹ ((one_le_inv₀ hl).2 hl1)
  rw [hz, J.apply_symm_apply, ← hz, Complex.ofReal_inv, inv_mul_cancel_left₀ hl0] at h2
  have h3 : z = l * (w - centre n) + centre n := by
    rw [← J.injective h2, add_sub_cancel_left, mul_inv_cancel_left₀ hl0, sub_add_cancel]
  rw [← sub_add_cancel w (centre n), add_centre_mem_standardBox] at hw
  rw [h3, add_centre_mem_standardBox, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul,
    abs_mul, abs_of_pos hl] at h
  exact h ⟨(mul_le_of_le_one_left (abs_nonneg _) hl1).trans hw.1,
    (mul_le_of_le_one_left (abs_nonneg _) hl1).trans hw.2⟩

namespace ConsistsOf

variable (h : ConsistsOf T f c A)
include h

/-- The boxes of the network in the standard box are those of the tangle. -/
theorem mem_boxUnion_iff {z : ℂ} (hz : z ∈ standardBox k) :
    z ∈ boxUnion T.size T.chart ↔ ∃ i, z ∈ c i '' standardBox (f i).1 := by
  obtain ⟨-, τ, hτ⟩ := h
  simp_rw [← (hτ _).2.1]
  refine ⟨fun h => ?_, fun ⟨i, hi⟩ => mem_iUnion_of_mem _ hi⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  obtain ⟨i, hi⟩ := τ.surjective
    ⟨j, (box_subset_interior T.isPlanarTangle ⟨z, hj, hz⟩).trans interior_subset⟩
  exact ⟨i, hi ▸ hj⟩

/-- At the first marked point of every box a string starts. -/
theorem exists_curve_zero {i : ι} (hi : 0 < 2 * (f i).1) :
    ∃ a, T.curves.curve (.inl a) 0 = c i (standardBoxMark (f i).1 ⟨0, hi⟩) := by
  obtain ⟨-, τ, hτ⟩ := h
  have hs : T.size (τ i).1 = (f i).1 := congrArg Sigma.fst (hτ i).1
  obtain ⟨⟨a, b⟩, -, hx⟩ := T.ends.surjOn ⟨(τ i).1, ⟨0, by rwa [hs]⟩, rfl⟩
  cases b with
  | true => exact absurd hx (T.exits a _ _ Even.zero)
  | false => exact ⟨a, hx.trans ((hτ i).2.2 ⟨0, hi⟩ ⟨0, by rwa [hs]⟩ rfl)⟩

end ConsistsOf

/-! ### Tangles that are cut out of a drawing -/

section CutOut

variable {u : List (Slice ι)} (hS : IsBoxDrawing (fun i => (false, (f i).1)) k u v ρ S)
  (hc : IsPlaced J (fun i => (f i).1) v ρ c)
  (hT : ConsistsOf T f c {z ∈ S ∩ standardBox k | ∀ i, z ∉ c i '' interior (standardBox (f i).1)})
include hS hc hT

omit hc in
/-- The strings near a box. -/
theorem sub_mem_cone {i : ι} {z : ℂ} (hz : z ∈ closedBall (v i) (2 * ρ i))
    (hzT : z ∈ T.curves.support) :
    z - v i ∈ cone (2 * (f i).1) ∧ z ∉ c i '' interior (standardBox (f i).1) := by
  have h : z ∈ T.strings := ⟨hzT, interior_subset (hS.subset i hz)⟩
  rw [hT.1] at h
  exact ⟨(hS.mem_iff i z hz).1 h.1.1, h.2 i⟩

/-- There is a positive region on the left of the first string at a box. -/
theorem exists_mem_left (hP : T.curves.IsCoherent (boxUnion T.size T.chart) P) {i : ι}
    (hi : 0 < 2 * (f i).1) : ∃ R ∈ Ioc 0 (2 * ρ i), ∃ α ∈ Ioc (markAngle (2 * (f i).1) 0)
      (3 * Real.pi / 2), v i + R * Complex.exp (α * Complex.I) ∈ P := by
  have hρ := hS.pos i
  obtain ⟨s, hs⟩ := hc.isTurn (f i).1
  obtain ⟨q, hq, hj⟩ := hs.exists_apply_mark ⟨0, hi⟩
  obtain ⟨n, h0⟩ := hT.exists_curve_zero hi
  obtain ⟨t, ht, a, b, ha1, ha2, hb, h1, h2⟩ := hc.exists_deriv_eq hρ (T.curves.smooth (.inl n))
    (T.curves.injOn_arc n) h0 fun t ht htb => sub_mem_cone hS hT (closedBall_subset_closedBall
      (by linarith) (ball_subset_closedBall htb)) (mem_iUnion_of_mem (.inl n)
        (mem_image_of_mem _ ht))
  have h3 := hP.2.2 (.inl n) t (Ioo_subset_Icc_self ht) (T.curves.notMem_range_endpoint
    (Ioo_subset_Icc_self ht) fun _ _ => ⟨ht.1.ne', ht.2.ne⟩)
  have h4 : ∀ᶠ r : ℝ in 𝓝 0, ‖a + r * b * Complex.I‖ < 2 := by
    have : Continuous fun r : ℝ => ‖a + r * b * Complex.I‖ := by fun_prop
    refine this.continuousAt.eventually (gt_mem_nhds ?_)
    simpa [abs_of_pos (one_pos.trans ha1)] using ha2
  obtain ⟨r, ⟨h5, -⟩, h6, hr : 0 < r⟩ := (h3.and ((h4.filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin)).exists
  obtain ⟨w, hw⟩ : ∃ w, w = a + r * b * Complex.I := ⟨_, rfl⟩
  have hwre : 0 < w.re := by simpa [hw] using one_pos.trans ha1
  have hwim : 0 < w.im := by simpa [hw] using mul_pos hr hb
  have h7 : 0 < w.arg := (Complex.arg_nonneg_iff.2 hwim.le).lt_of_ne' fun h =>
    hwim.ne' (Complex.arg_eq_zero_iff.1 h).2
  have h8 := (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hwre))).2
  have h9 := mul_pos hρ hq.1
  refine ⟨‖w‖ * (ρ i * q), ⟨mul_pos (norm_pos_iff.2 fun h => by simp [h] at hwre) h9, ?_⟩,
    markAngle (2 * (f i).1) 0 + w.arg, ⟨by linarith, by linarith [(markAngle_mem hi).2]⟩, ?_⟩
  · exact mul_le_mul (hw ▸ h6.le) (mul_le_of_le_one_right hρ.le hq.2.le) h9.le two_pos.le
  · rw [h1, h2, h0, hc.apply_eq, add_sub_cancel_left, hj] at h5
    convert h5 using 1
    have h10 : markDir (2 * (f i).1) 0 = Complex.exp (markAngle (2 * (f i).1) 0 * Complex.I) := rfl
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← h10]
    push_cast
    linear_combination (ρ i * q * markDir (2 * (f i).1) 0) * (Complex.norm_mul_exp_arg_mul_I w + hw)

/-- **The region next to the left side of a box is positive.** This side is turned down. If the box
has no marked points, it is assumed that it lies in a positive region. -/
theorem bottom_mem (hP : T.curves.IsCoherent (boxUnion T.size T.chart) P) {i : ι}
    (hi : (f i).1 = 0 → (closure P ∩ c i '' standardBox (f i).1).Nonempty) :
    v i - (2 * ρ i : ℝ) * Complex.I ∈ P := by
  have hρ := hS.pos i
  -- a positive point near the box, from which one gets to the bottom without crossing strings
  obtain ⟨R, hR, α, hα, hcone, h1⟩ : ∃ R ∈ Ioc 0 (2 * ρ i), ∃ α ≤ 3 * Real.pi / 2,
      (∀ β ∈ Icc α (3 * Real.pi / 2), ∀ r : ℝ, 0 < r →
        r * Complex.exp (β * Complex.I) ∉ cone (2 * (f i).1)) ∧
      v i + R * Complex.exp (α * Complex.I) ∈ P := by
    by_cases h0 : (f i).1 = 0
    · obtain ⟨z, hz, hzi⟩ := hi h0
      obtain ⟨a, ha, haP⟩ := mem_closure_iff_nhds.1 hz _
        (isOpen_ball.mem_nhds (hc.box_subset hρ hzi))
      have hav : a - v i ≠ 0 := sub_ne_zero.2 fun h => hP.1 haP (Or.inr ((hT.mem_boxUnion_iff
        (interior_subset (hS.subset i (closedBall_subset_closedBall (by linarith)
          (ball_subset_closedBall ha))))).2 ⟨i, centre _, interior_subset (ball_centre_subset _
            (mem_ball_self (by norm_num))), (hc.apply_centre i).trans h.symm⟩))
      refine ⟨‖a - v i‖, ⟨norm_pos_iff.2 hav, ?_⟩, (a - v i).arg, ?_, fun β _ r hr h => ?_, ?_⟩
      · linarith [mem_ball_iff_norm.1 ha]
      · linarith [Complex.arg_le_pi (a - v i), Real.pi_pos]
      · obtain h | ⟨j, hj, -⟩ := h
        · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _) h
        · omega
      · rwa [Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
    · obtain ⟨R, hR, α, hα, h1⟩ := exists_mem_left hS hc hT hP (i := i) (by omega)
      exact ⟨R, hR, α, hα.2, fun β hβ r hr => mul_exp_notMem_cone hr (hα.1.trans_le hβ.1) hβ.2, h1⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℂ, ∀ R β, F R β = v i + R * Complex.exp (β * Complex.I) :=
    ⟨_, fun _ _ => rfl⟩
  have hFn : ∀ R β, 0 < R → ‖F R β - v i‖ = R := fun R β hR => by
    rw [hF, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg hR.le]
  have hball : ∀ R ∈ Ioc 0 (2 * ρ i), ∀ β, F R β ∈ closedBall (v i) (2 * ρ i) := fun R hR β => by
    rw [mem_closedBall_iff_norm, hFn R β hR.1]
    exact hR.2
  have hfree : ∀ R ∈ Ioc 0 (2 * ρ i), ∀ β ∈ Icc α (3 * Real.pi / 2),
      F R β ∉ c i '' standardBox (f i).1 →
        F R β ∈ (T.curves.support ∪ boxUnion T.size T.chart)ᶜ := by
    intro R hR β hβ hbox
    have hz := hball R hR β
    rw [mem_compl_iff, mem_union, not_or, hT.mem_boxUnion_iff (interior_subset (hS.subset i hz))]
    refine ⟨fun h => hcone β hβ R hR.1 ?_, fun ⟨j, hj⟩ => ?_⟩
    · simpa [hF] using (sub_mem_cone hS hT hz h).1
    · obtain rfl | hij := eq_or_ne j i
      · exact hbox hj
      · exact disjoint_left.1 (hS.disjoint hij) (closedBall_subset_closedBall
          (by linarith [hS.pos j]) (ball_subset_closedBall (hc.box_subset (hS.pos j) hj))) hz
  -- away from the box
  rw [← hF] at h1
  have h2 : F (2 * ρ i) α ∈ P := by
    refine mem_of_path hP (γ := fun R => F R α) ?_ hR.2 (fun R' hR' => hfree R'
      ⟨hR.1.trans_le hR'.1, hR'.2⟩ α ⟨le_rfl, hα⟩ fun ⟨w, hw, hwz⟩ => ?_) h1
    · simp only [hF]
      fun_prop
    · obtain ⟨s, hs⟩ := hc.isTurn (f i).1
      have hR0 := hR.1.trans_le hR'.1
      refine hP.1 h1 (Or.inr ((hT.mem_boxUnion_iff (interior_subset (hS.subset i
        (hball R hR α)))).2 ⟨i, _, hs.symm_mul_mem hw (div_pos hR.1 hR0)
          ((div_le_one hR0).2 hR'.1), ?_⟩))
      rw [hc.apply_eq, hF, add_right_inj] at hwz
      rw [hc.apply_eq, (J _).apply_symm_apply, hF, mul_left_comm, hwz, Complex.ofReal_div,
        ← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hR0.ne')]
  -- around the box
  have h3 := mem_of_path hP (γ := F (2 * ρ i)) (by rw [funext (hF _)]; fun_prop) hα
    (fun β hβ => hfree _ ⟨by positivity, le_rfl⟩ β hβ fun h => by
      have h3 := mem_ball_iff_norm.1 (hc.box_subset hρ h)
      rw [hFn _ _ (by positivity)] at h3
      linarith) h2
  rwa [hF, exp_bottom, mul_neg, ← sub_eq_add_neg] at h3

/-- **A drawing from which a labelled tangle is cut out is a drawing of a valid list**, if the boxes
without marked points lie in positive regions. -/
theorem valid_of_consistsOf (hP : T.curves.IsCoherent (boxUnion T.size T.chart) P) (hP0 : 0 ∈ P)
    (h0 : ∀ i, (f i).1 = 0 → (closure P ∩ c i '' standardBox (f i).1).Nonempty) :
    Valid (fun i => (false, (f i).1)) false k u k := by
  have hruns := hS.isDrawing'.runs
  rw [ncard_places] at hruns
  refine valid_iff.2 ⟨hruns, fun g hg i hgi => ?_⟩
  have hi : i ∈ discs u := List.mem_filterMap.2 ⟨g, hg, hgi⟩
  have hρ := hS.pos i
  obtain ⟨δ, hδ, hD⟩ := hS.exists_height
  obtain ⟨X, hX, hD, hσ⟩ := exists_isShaded hD false
  have h1 := bottom_mem hS hc hT hP (h0 i)
  rw [hσ g hg i hgi, ← Bool.not_eq_true, ← isShadedAt_bottom hD hσ hi (R := 2 * ρ i) (by linarith)
    fun z hz => by rw [hX]; exact hS.mem_iff i z hz]
  refine (mem_iff_not_isShadedAt hD hσ (fun z hz => ?_) ?_ ?_ hP hP0 (hS.subset i ?_)
    (hP.1 h1)).1 h1
  · have hzk := interior_subset hz.1
    have hzc : ∀ j, z ∉ c j '' standardBox (f j).1 := fun j hj =>
      hz.2 ((hT.mem_boxUnion_iff hzk).2 ⟨j, hj⟩)
    refine ⟨?_, fun j _ h => hzc j ⟨centre _, interior_subset (ball_centre_subset _
      (mem_ball_self (by norm_num))), (hc.apply_centre j).trans h⟩⟩
    have h2 : z ∈ T.strings ↔ z ∈ T.curves.support := and_iff_left hzk
    rw [← h2, hT.1]
    exact ⟨fun h => h.1.1, fun h => ⟨⟨h, hzk⟩, fun j hj => hzc j (image_mono interior_subset hj)⟩⟩
  · exact fun h => lt_irrefl _ (hS.re_mem h).1
  · have h2 : ∀ y, leftCount S ⟨0, y⟩ = 0 := fun y => by
      rw [leftCount, eq_empty_of_forall_notMem (s := {p ∈ S | _}) ?_, ncard_empty]
      exact fun p hp => hp.2.2.not_gt (hS.re_mem hp.1).1
    simp only [IsShadedAt, Complex.zero_re, h2, eventually_const]
    simp [shade]
  · rw [mem_closedBall_iff_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg (by positivity)]

end CutOut

end Checks.BoxTangle
