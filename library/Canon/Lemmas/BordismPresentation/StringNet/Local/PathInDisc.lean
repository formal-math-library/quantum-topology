/-
A piecewise-linear path meets a closed disc in finitely many straight pieces.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscMove

/-!
# A path and a closed disc

Near each of its times a piecewise-linear path is, on either side, outside a given embedded disc
or straight in the coordinates of the disc.  By compactness the parameter interval is cut by
finitely many times into intervals of these two kinds.

## Main definitions

* `BordismPresentation.StringNets.IsTamePiece`: an interval of one of the two kinds.

## Main results

* `BordismPresentation.StringNets.exists_isTamePiece`: the pieces on either side of a time.
* `BordismPresentation.StringNets.exists_isTamePiece_partition`: the finitely many cuts.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology Function
open BordismPresentation.StringNet
open scoped Manifold

universe s

/-- A selection among affine maps on a convex set is homogeneous near each of its points. -/
theorem exists_homogeneous_of_selection {f : ℂ → ℂ} {Q : Set ℂ} (hQ : Convex ℝ Q) {z : ℂ}
    (hz : z ∈ Q) {r : ℝ} (hr : 0 < r) (hc : ContinuousOn f (Q ∩ Metric.ball z r))
    {A : Finset (ℂ →ᵃ[ℝ] ℂ)} (hA : ∀ w ∈ Q ∩ Metric.ball z r, ∃ a ∈ A, f w = a w) :
    ∃ ε ∈ Ioc (0 : ℝ) r, ∀ w ∈ Q ∩ Metric.ball z ε, ∀ x ∈ Icc (0 : ℝ) 1,
      z + x • (w - z) ∈ Q ∩ Metric.ball z ε ∧ f (z + x • (w - z)) = f z + x • (f w - f z) := by
  classical
  have hev : ∀ᶠ w in 𝓝[Q ∩ Metric.ball z r] z, ∀ a ∈ A, f z ≠ a z → f w ≠ a w := by
    rw [Finset.eventually_all]
    intro a _
    by_cases ha : f z = a z
    · exact Eventually.of_forall fun _ h => absurd ha h
    · filter_upwards [((hc z ⟨hz, Metric.mem_ball_self hr⟩).sub
        a.continuous_of_finiteDimensional.continuousWithinAt).eventually
          (isClosed_singleton.isOpen_compl.mem_nhds (sub_ne_zero.2 ha))] with w hw _
      exact fun e => hw (sub_eq_zero.2 e)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨min δ r, ⟨lt_min hδ hr, min_le_right _ _⟩, fun w hw x hx => ?_⟩
  have hseg : ∀ y ∈ Icc (0 : ℝ) 1, z + y • (w - z) ∈ Q ∩ Metric.ball z (min δ r) := fun y hy =>
    ⟨hQ.add_smul_sub_mem hz hw.1 hy, (convex_ball z (min δ r)).add_smul_sub_mem
      (Metric.mem_ball_self (lt_min hδ hr)) hw.2 hy⟩
  refine ⟨hseg x hx, ?_⟩
  have hsegr : ∀ y ∈ Icc (0 : ℝ) 1, z + y • (w - z) ∈ Q ∩ Metric.ball z r := fun y hy =>
    ⟨(hseg y hy).1, Metric.ball_subset_ball (min_le_right _ _) (hseg y hy).2⟩
  let q : ℝ → ℂ := fun y => y⁻¹ • (f (z + y • (w - z)) - f z)
  have hq : ∀ y ∈ Ioc (0 : ℝ) 1, ∃ a ∈ A, q y = a.linear (w - z) := by
    intro y hy
    obtain ⟨a, ha, e⟩ := hA _ (hsegr y ⟨hy.1.le, hy.2⟩)
    have hz' : f z = a z := by_contra fun h => hball
      ⟨Metric.ball_subset_ball (min_le_left _ _) (hseg y ⟨hy.1.le, hy.2⟩).2,
        hsegr y ⟨hy.1.le, hy.2⟩⟩ a ha h e
    refine ⟨a, ha, ?_⟩
    show y⁻¹ • (f (z + y • (w - z)) - f z) = _
    rw [e, hz', show a (z + y • (w - z)) = a.linear (y • (w - z)) + a z by
      rw [add_comm]; exact a.map_vadd z (y • (w - z)), add_sub_cancel_right, map_smul, smul_smul,
      inv_mul_cancel₀ hy.1.ne', one_smul]
  have hqc : ContinuousOn q (Ioc (0 : ℝ) 1) :=
    (continuousOn_inv₀.mono fun y hy => hy.1.ne').smul
      ((hc.comp (by fun_prop) fun y hy => hsegr y ⟨hy.1.le, hy.2⟩).sub continuousOn_const)
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  have hfin : (q '' Ioc 0 1).Finite :=
    (A.finite_toSet.image fun a : ℂ →ᵃ[ℝ] ℂ => a.linear (w - z)).subset fun _ ⟨y, hy, e⟩ => by
      obtain ⟨b, hb, h⟩ := hq y hy
      exact ⟨b, hb, h.symm.trans e⟩
  have := hfin.countable.isTotallyDisconnected _ Subset.rfl (isPreconnected_Ioc.image q hqc)
    (mem_image_of_mem q (show x ∈ Ioc (0 : ℝ) 1 from ⟨hx0, hx.2⟩))
    (mem_image_of_mem q (show (1 : ℝ) ∈ Ioc (0 : ℝ) 1 from ⟨one_pos, le_rfl⟩))
  simp only [q, inv_one, one_smul, add_sub_cancel] at this
  rw [← this, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul, add_sub_cancel]

variable {S : Type s} [TopologicalSpace S]

/-- Between the times `a` and `b` the path `γ` is outside the disc `h` or straight in its
coordinates. -/
def IsTamePiece (h : ℂ → S) (γ : ℝ → S) (a b : ℝ) : Prop :=
  (∀ x ∈ Ioo a b, γ x ∉ h '' unitSquare) ∨
    ∃ p q : ℂ, ∀ x ∈ Icc a b, p + x • q ∈ unitSquare ∧ γ x = h (p + x • q)

omit [TopologicalSpace S] in
/-- A part of a tame piece is tame. -/
theorem IsTamePiece.mono {h : ℂ → S} {γ : ℝ → S} {a b a' b' : ℝ} (ht : IsTamePiece h γ a b)
    (ha : a ≤ a') (hb : b' ≤ b) : IsTamePiece h γ a' b' := by
  rcases ht with ht | ⟨p, q, ht⟩
  · exact Or.inl fun x hx => ht x ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  · exact Or.inr ⟨p, q, fun x hx => ht x ⟨ha.trans hx.1, hx.2.trans hb⟩⟩

variable [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

/-- **The piece on either side of a time** (to the right when `0 < d`). -/
theorem exists_isTamePiece (hd : IsEmbeddedDisc σ U h) {γ : ℝ → S} (hγ : IsPLPath γ) {t d : ℝ}
    (hd0 : d ≠ 0) (hsub : uIcc t (t + d) ⊆ Icc 0 1) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, IsTamePiece h γ (min t (t + ε * d)) (max t (t + ε * d)) := by
  have hγc : ContinuousOn γ (Icc (0 : ℝ) 1) := continuousOn_iff_continuous_domRestrict.2 hγ.1
  have hI : ∀ x ∈ Icc (0 : ℝ) 1, t + x * d ∈ Icc (0 : ℝ) 1 := fun x hx => hsub (by
    rw [← segment_eq_uIcc]
    exact ⟨1 - x, x, by linarith [hx.2], hx.1, by ring, by simp only [smul_eq_mul]; ring⟩)
  have hcw : ContinuousWithinAt (fun x => γ (t + x * d)) (Icc (0 : ℝ) 1) 0 :=
    ContinuousWithinAt.comp (g := γ) (f := fun x => t + x * d) (hγc _ (hsub (by simp)))
      (by fun_prop) hI
  -- the times between `t` and `t + ε * d`
  have htime : ∀ {ε : ℝ}, ∀ x ∈ Icc (min t (t + ε * d)) (max t (t + ε * d)),
      ∃ s ∈ segment ℝ 0 ε, t + s * d = x := by
    intro ε x hx
    rw [← uIcc, ← segment_eq_uIcc] at hx
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hx
    exact ⟨q * ε, ⟨p, q, hp, hq, hpq, by simp⟩, by
      simp only [smul_eq_mul]; linear_combination (-t) * hpq⟩
  by_cases hin : γ t ∈ h '' unitSquare
  case neg =>
    have hev := hcw.eventually (((isCompact_unitSquare.image_of_continuousOn
      (continuousOn_disc hd)).isClosed.isOpen_compl).mem_nhds
        (show γ (t + 0 * d) ∈ (h '' unitSquare)ᶜ by simpa using hin))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    obtain ⟨ε, hε, hεδ, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε ≤ 1 :=
      ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδ),
        (min_le_right _ _).trans_lt (half_lt_self hδ), min_le_left _ _⟩
    refine ⟨ε, ⟨hε, hε1⟩, Or.inl fun x hx => ?_⟩
    obtain ⟨s, hs, rfl⟩ := htime x (Ioo_subset_Icc_self hx)
    rw [segment_eq_Icc hε.le] at hs
    exact hball ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]
                    exact hs.2.trans_lt hεδ, hs.1, hs.2.trans hε1⟩
  obtain ⟨z, hz, hzt⟩ := hin
  obtain ⟨e, he, hze⟩ := σ.exists_chart (h z)
  obtain ⟨r, hr, A, -, hA⟩ := exists_positive_selection hd hz he hze
  obtain ⟨ρ, ⟨hρ, hρr⟩, hhom⟩ := exists_homogeneous_of_selection isPiece_unitSquare.convex hz hr
    (f := e ∘ h)
    (e.continuousOn.comp ((continuousOn_disc hd).mono inter_subset_left) fun w hw => (hA w hw).1)
    (fun w hw => (hA w hw).2)
  -- near `t` the path is in the chart, and what is in the disc comes from near `z`
  have hev : ∀ᶠ x in 𝓝[Icc (0 : ℝ) 1] 0, γ (t + x * d) ∈ e.source ∧
      (γ (t + x * d) ∈ h '' unitSquare → γ (t + x * d) ∈ h '' (unitSquare ∩ Metric.ball z ρ)) := by
    refine hcw.eventually (p := fun y => y ∈ e.source ∧
      (y ∈ h '' unitSquare → y ∈ h '' (unitSquare ∩ Metric.ball z ρ))) ?_
    simp only [zero_mul, add_zero]
    rw [← hzt]
    exact (show ∀ᶠ y in 𝓝 (h z), y ∈ e.source from e.open_source.mem_nhds hze).and
      (eventually_mem_image_imp hd isPiece_unitSquare hz (Metric.ball_mem_nhds z hρ))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨δ', hδ', hδδ, hδ1⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' < δ ∧ δ' ≤ 1 :=
    ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδ),
      (min_le_right _ _).trans_lt (half_lt_self hδ), min_le_left _ _⟩
  have hnear : ∀ x ∈ Icc (0 : ℝ) δ', γ (t + x * d) ∈ e.source ∧
      (γ (t + x * d) ∈ h '' unitSquare → γ (t + x * d) ∈ h '' (unitSquare ∩ Metric.ball z ρ)) :=
    fun x hx => hball ⟨by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact hx.2.trans_lt hδδ, hx.1, hx.2.trans hδ1⟩
  -- the path is straight in the chart
  have hJ : ∀ y ∈ uIcc t (t + δ' * d), y ∈ Icc (0 : ℝ) 1 ∧ γ y ∈ e.source := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := htime y hy
    rw [segment_eq_Icc hδ'.le] at hs
    exact ⟨hI s ⟨hs.1, hs.2.trans hδ1⟩, (hnear s hs).1⟩
  obtain ⟨uP, huP, AP, hAP⟩ := hγ.2 e (σ.subset_maximalAtlas he)
    ⟨t, (hJ t left_mem_uIcc).1⟩ (hJ t left_mem_uIcc).2
  have hincl : Continuous fun y : uIcc t (t + δ' * d) => (⟨y.1, (hJ y.1 y.2).1⟩ : Icc (0 : ℝ) 1) :=
    continuous_subtype_val.subtype_mk _
  obtain ⟨ε₁, ⟨hε₁, hε₁1⟩, v, hv⟩ := exists_straight_of_selection
    (g := fun y => e (γ y)) (t := t) (d := δ' * d)
    (e.continuousOn.comp (hγc.mono fun y hy => (hJ y hy).1) fun y hy => (hJ y hy).2)
    ⟨_, hincl.continuousAt (x := ⟨t, left_mem_uIcc⟩) huP, AP, fun y hy => by
      simpa [Set.domRestrict] using hAP _ hy⟩
  by_cases hex : ∃ x₁ ∈ Ioc (0 : ℝ) (ε₁ * δ'), γ (t + x₁ * d) ∈ h '' unitSquare
  case neg =>
    push Not at hex
    refine ⟨ε₁ * δ', ⟨mul_pos hε₁ hδ', mul_le_one₀ hε₁1 hδ'.le hδ1⟩, Or.inl fun x hx => ?_⟩
    obtain ⟨s, hs, rfl⟩ := htime x (Ioo_subset_Icc_self hx)
    rw [segment_eq_Icc (mul_pos hε₁ hδ').le] at hs
    refine hex s ⟨hs.1.lt_of_ne ?_, hs.2⟩
    rintro rfl
    rcases hd0.lt_or_gt with h | h
    · have := hx.2
      rw [max_eq_left (by nlinarith [mul_pos hε₁ hδ'])] at this
      linarith
    · have := hx.1
      rw [min_eq_left (by nlinarith [mul_pos hε₁ hδ'])] at this
      linarith
  obtain ⟨x₁, hx₁, hx₁in⟩ := hex
  have hx₁δ : x₁ ≤ δ' := hx₁.2.trans (mul_le_of_le_one_left hδ'.le hε₁1)
  obtain ⟨w, hw, hwt⟩ := (hnear x₁ ⟨hx₁.1.le, hx₁δ⟩).2 hx₁in
  -- the point of the disc at the time `t + x * d`
  have key : ∀ x ∈ Icc (0 : ℝ) x₁, z + (x / x₁) • (w - z) ∈ unitSquare ∧
      γ (t + x * d) = h (z + (x / x₁) • (w - z)) := by
    intro x hx
    obtain ⟨hmem, heq⟩ := hhom w hw (x / x₁)
      ⟨div_nonneg hx.1 hx₁.1.le, (div_le_one hx₁.1).2 hx.2⟩
    refine ⟨hmem.1, e.injOn (hnear x ⟨hx.1, hx.2.trans hx₁δ⟩).1
      (hA _ ⟨hmem.1, Metric.ball_subset_ball hρr hmem.2⟩).1 ?_⟩
    have hγx : ∀ x' ∈ Icc (0 : ℝ) x₁, e (γ (t + x' * d)) = e (γ t) + (x' / δ') • v := by
      intro x' hx'
      have := hv (x' / δ') ⟨div_nonneg hx'.1 hδ'.le,
        (div_le_iff₀ hδ').2 (hx'.2.trans hx₁.2)⟩
      rwa [← mul_assoc, div_mul_cancel₀ _ hδ'.ne'] at this
    simp only [Function.comp_apply] at heq
    rw [heq, hwt, hγx x₁ ⟨hx₁.1.le, le_rfl⟩, hγx x hx, hzt, add_sub_cancel_left, smul_smul]
    congr 1
    congr 1
    field_simp [hx₁.1.ne']
  refine ⟨x₁, ⟨hx₁.1, hx₁δ.trans hδ1⟩, Or.inr ⟨z - (t / (x₁ * d)) • (w - z),
    (1 / (x₁ * d)) • (w - z), fun x hx => ?_⟩⟩
  obtain ⟨s, hs, rfl⟩ := htime x hx
  rw [segment_eq_Icc hx₁.1.le] at hs
  have e' : z - (t / (x₁ * d)) • (w - z) + (t + s * d) • (1 / (x₁ * d)) • (w - z) =
      z + (s / x₁) • (w - z) := by
    rw [smul_smul, sub_add, ← sub_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp [hx₁.1.ne']
    ring
  rw [e']
  exact key s hs

/-- **A path meets a disc in finitely many straight pieces**: finitely many times cut the
parameter interval into tame pieces. -/
theorem exists_isTamePiece_partition (hd : IsEmbeddedDisc σ U h) {γ : ℝ → S} (hγ : IsPLPath γ) :
    ∃ T : Finset ℝ, ↑T ⊆ Icc (0 : ℝ) 1 ∧ 0 ∈ T ∧ 1 ∈ T ∧
      ∀ a ∈ T, ∀ b ∈ T, a < b → (∀ c ∈ T, c ∉ Ioo a b) → IsTamePiece h γ a b := by
  classical
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ l r : ℝ, l < t ∧ t < r ∧
      IsTamePiece h γ (max 0 l) t ∧ IsTamePiece h γ t (min 1 r) := by
    intro t ht
    have hdeg : IsTamePiece h γ t t := Or.inl fun x hx => absurd (hx.1.trans hx.2) (lt_irrefl t)
    obtain ⟨l, hl, hlt⟩ : ∃ l < t, IsTamePiece h γ (max 0 l) t := by
      rcases ht.1.eq_or_lt with e | e
      · exact ⟨t - 1, by linarith, by rwa [max_eq_left (by linarith), e]⟩
      obtain ⟨ε, hε, hp⟩ := exists_isTamePiece hd hγ (d := -t) (neg_ne_zero.2 e.ne')
        (by rw [add_neg_cancel, uIcc_of_ge ht.1]; exact Icc_subset_Icc le_rfl ht.2)
      have hεt : 0 < ε * t := mul_pos hε.1 e
      rw [mul_neg, min_eq_right (by linarith), max_eq_left (by linarith)] at hp
      exact ⟨t + -(ε * t), by linarith, hp.mono (le_max_right _ _) le_rfl⟩
    obtain ⟨r, hr, hrt⟩ : ∃ r > t, IsTamePiece h γ t (min 1 r) := by
      rcases ht.2.eq_or_lt with e | e
      · exact ⟨t + 1, by linarith, by rwa [min_eq_left (by linarith), ← e]⟩
      obtain ⟨ε, hε, hp⟩ := exists_isTamePiece hd hγ (d := 1 - t) (sub_ne_zero.2 e.ne')
        (by rw [add_sub_cancel, uIcc_of_le ht.2]; exact Icc_subset_Icc ht.1 le_rfl)
      have hεt : 0 < ε * (1 - t) := mul_pos hε.1 (by linarith)
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hp
      exact ⟨t + ε * (1 - t), by linarith, hp.mono le_rfl (min_le_right _ _)⟩
    exact ⟨l, r, hl, hr, hlt, hrt⟩
  choose! l r hl hr hL hR using hloc
  obtain ⟨C, hC, hcover⟩ := isCompact_Icc.elim_nhds_subcover (fun t => Ioo (l t) (r t))
    fun t ht => Ioo_mem_nhds (hl t ht) (hr t ht)
  set T := insert (0 : ℝ) (insert 1 (C ∪ C.image (fun c => max 0 (l c)) ∪
    C.image fun c => min 1 (r c))) with hTdef
  have hIcc : ∀ x ∈ T, x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [hTdef, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | rfl | ((hx | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩)
    · exact left_mem_Icc.2 zero_le_one
    · exact right_mem_Icc.2 zero_le_one
    · exact hC x hx
    · exact ⟨le_max_left _ _, max_le zero_le_one ((hl c (hC c hc)).le.trans (hC c hc).2)⟩
    · exact ⟨le_min zero_le_one ((hC c hc).1.trans (hr c (hC c hc)).le), min_le_left _ _⟩
  refine ⟨T, hIcc, by simp [hTdef], by simp [hTdef], fun a ha b hb hab hgap => ?_⟩
  have hT : ∀ x ∈ T, x ≤ a ∨ b ≤ x := fun x hx => by
    by_contra hn
    push Not at hn
    exact hgap x hx hn
  obtain ⟨c, hc, hmid⟩ : ∃ c ∈ C, (a + b) / 2 ∈ Ioo (l c) (r c) := by
    obtain ⟨c, hc, h⟩ := mem_iUnion₂.1 (hcover (show (a + b) / 2 ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [(hIcc a ha).1, (hIcc b hb).1], by linarith [(hIcc a ha).2, (hIcc b hb).2]⟩))
    exact ⟨c, hc, h⟩
  have hcI := hC c hc
  have hla : max 0 (l c) ≤ a := by
    rcases hT (max 0 (l c)) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)))))
      with h | h
    · exact h
    · rcases le_max_iff.1 h with h' | h'
      · linarith [(hIcc a ha).1]
      · linarith [hmid.1]
  have hrb : b ≤ min 1 (r c) := by
    rcases hT (min 1 (r c)) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)))) with h | h
    · rcases min_le_iff.1 h with h' | h'
      · linarith [(hIcc b hb).2]
      · linarith [hmid.2]
    · exact h
  rcases hT c (by simp [hTdef, hc]) with h | h
  · exact (hR c hcI).mono h hrb
  · exact (hL c hcI).mono hla h

end BordismPresentation.StringNets
