/-
The jump of a periodic domain along a circle, and domains that jump nowhere along one family.
-/
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain

/-!
# Jumps of split functions

A split function of two sets `A`, `B` is removable at a point of `A` when near it the function
extends over `A` with steps along `B` alone.  Along a connected part of `A` this holds everywhere
or nowhere.

## Main results

* `FloerAnalysis.isRemovable_of_isPreconnected`: removability spreads along a connected part.
* `FloerAnalysis.eq_of_forall_exists_nhds_eq`: locally constant on a dense part, so constant.
-/

open Set Topology Metric Filter

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X]

/-- Near `p` the function `φ` extends over `A` with steps along `B` alone. -/
def IsRemovable (A B : Set X) (φ : X → ℤ) (p : X) : Prop :=
  ∃ V, IsOpen V ∧ p ∈ V ∧ ∃ g : X → ℤ, ContinuousOn g (V \ B) ∧ ∀ x ∈ V \ (A ∪ B), φ x = g x

/-- Every point of `A` has a chart in which `A` is the real axis and `B` lies in the imaginary
axis. -/
def HasAxisCharts (A B : Set X) : Prop :=
  ∀ p ∈ A, ∃ e : OpenPartialHomeomorph X ℂ, e.target = ball 0 1 ∧ e.symm 0 = p ∧
    ∀ z ∈ ball (0 : ℂ) 1, (e.symm z ∈ A ↔ z.im = 0) ∧ (e.symm z ∈ B → z.re = 0)

/-- Removability spreads along a preconnected part of `A`. -/
theorem isRemovable_of_isPreconnected {A B C : Set X} {φ : X → ℤ} (h : IsSplit A B φ)
    (hB : IsClosed B) (hax : HasAxisCharts A B) (hC : IsPreconnected C) (hCA : C ⊆ A) {p₀ : X}
    (h₀ : p₀ ∈ C) (hr₀ : IsRemovable A B φ p₀) : ∀ p ∈ C, IsRemovable A B φ p := by
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC
  suffices hclopen : IsClopen {p : C | IsRemovable A B φ p} by
    intro p hp
    have huniv := hclopen.eq_univ ⟨⟨p₀, h₀⟩, hr₀⟩
    exact (eq_univ_iff_forall.1 huniv) ⟨p, hp⟩
  refine ⟨?_, isOpen_iff_forall_mem_open.2 fun p ⟨V, hV, hpV, g, hg, hφ⟩ => ?_⟩
  swap
  · exact ⟨Subtype.val ⁻¹' V, fun q hq => ⟨V, hV, hq, g, hg, hφ⟩,
      hV.preimage continuous_subtype_val, hpV⟩
  refine ⟨isOpen_iff_forall_mem_open.2 fun p hp => ?_⟩
  obtain ⟨e, het, he0, heAB⟩ := hax p (hCA p.2)
  obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := h (p : X)
  have h0 : (0 : ℂ) ∈ e.target := by simp [het]
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (inter_mem
    ((e.continuousAt_symm h0).preimage_mem_nhds (hU.mem_nhds (he0 ▸ hpU)))
    (ball_mem_nhds (0 : ℂ) one_pos))
  have hcont : ContinuousOn e.symm (ball 0 r) := e.symm.continuousOn.mono fun w hw => by
    rw [e.symm_source, het]
    exact (hrU hw).2
  set Hp : Set ℂ := ball 0 r ∩ {z | 0 < z.im} with hHp
  set Hm : Set ℂ := ball 0 r ∩ {z | z.im < 0} with hHm
  have hconst : ∀ H : Set ℂ, Convex ℝ H → H ⊆ ball 0 r → (∀ z ∈ H, z.im ≠ 0) →
      ∀ z ∈ H, ∀ z' ∈ H, f (e.symm z) = f (e.symm z') := by
    intro H hH hHr hne z hz z' hz'
    refine eq_of_continuousOn_of_isPreconnected hf (hH.isPreconnected.image _ (hcont.mono hHr)) ?_
      (mem_image_of_mem _ hz) (mem_image_of_mem _ hz')
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(hrU (hHr hw)).1, fun hA => hne w hw ((heAB w (hrU (hHr hw)).2).1.1 hA)⟩
  have hp' := hconst Hp ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)) inter_subset_left
    fun z hz => ne_of_gt hz.2
  have hm' := hconst Hm ((convex_ball _ _).inter (convex_halfSpace_im_lt 0)) inter_subset_left
    fun z hz => ne_of_lt hz.2
  refine ⟨Subtype.val ⁻¹' (e.source ∩ e ⁻¹' ball 0 r), ?_,
    (e.isOpen_inter_preimage isOpen_ball).preimage continuous_subtype_val,
    ⟨he0 ▸ e.map_target h0, by
      change e (p : X) ∈ ball 0 r
      rw [← he0, e.right_inv h0]
      exact mem_ball_self hr⟩⟩
  rintro q ⟨hqs, hqr⟩ ⟨V, hV, hqV, g', hg', hφ⟩
  apply hp
  by_cases hq0 : e q = 0
  · have : (q : X) = p := by rw [← e.left_inv hqs, hq0, he0]
    exact ⟨V, hV, this ▸ hqV, g', hg', hφ⟩
  have hqim : (e q).im = 0 := by
    have := (heAB (e q) (hrU hqr).2).1
    rw [e.left_inv hqs] at this
    exact this.1 (hCA q.2)
  have hqre : (e q).re ≠ 0 := fun h => hq0 (Complex.ext (by simpa using h) (by simpa using hqim))
  -- a small disc about the point on the axis that misses `B`
  have hnb : e.symm ⁻¹' (V \ B) ∈ 𝓝 (e q) := by
    refine (e.continuousAt_symm (e.map_source hqs)).preimage_mem_nhds
      ((hV.sdiff hB).mem_nhds ?_)
    rw [e.left_inv hqs]
    refine ⟨hqV, fun hqB => hqre ?_⟩
    have := (heAB (e q) (hrU hqr).2).2
    rw [e.left_inv hqs] at this
    exact this hqB
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1
    (inter_mem hnb (isOpen_ball.mem_nhds (show e q ∈ ball (0 : ℂ) r from hqr)))
  have hpre : IsPreconnected (e.symm '' ball (e q) δ) :=
    (convex_ball _ _).isPreconnected.image _ (hcont.mono fun w hw => (hδs hw).2)
  have hsubV : e.symm '' ball (e q) δ ⊆ V \ B := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hδs hw).1
  have hsubU : e.symm '' ball (e q) δ ⊆ U \ B := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(hrU (hδs hw).2).1, (hδs hw).1.2⟩
  set zp : ℂ := e q + ((δ / 2 : ℝ) : ℂ) * Complex.I with hzp
  set zm : ℂ := e q - ((δ / 2 : ℝ) : ℂ) * Complex.I with hzm
  have hzpd : zp ∈ ball (e q) δ := by
    simp [hzp, abs_of_pos hδ]
    linarith
  have hzmd : zm ∈ ball (e q) δ := by
    simp [hzm, abs_of_pos hδ]
    linarith
  have hzpH : zp ∈ Hp := ⟨(hδs hzpd).2, show 0 < zp.im by simp [hzp, hqim, hδ]⟩
  have hzmH : zm ∈ Hm := ⟨(hδs hzmd).2, show zm.im < 0 by simp [hzm, hqim, hδ]⟩
  have hoff : ∀ z ∈ ball (e q) δ, z.im ≠ 0 → e.symm z ∉ A ∪ B := by
    rintro z hz hne (hA | hB)
    · exact hne ((heAB z (hrU (hδs hz).2).2).1.1 hA)
    · exact (hδs hz).1.2 hB
  have hφp : f (e.symm zp) + g (e.symm zp) = g' (e.symm zp) := by
    rw [← hfg _ ⟨(hrU (hδs hzpd).2).1, hoff zp hzpd (ne_of_gt hzpH.2)⟩]
    exact hφ _ ⟨(hδs hzpd).1.1, hoff zp hzpd (ne_of_gt hzpH.2)⟩
  have hφm : f (e.symm zm) + g (e.symm zm) = g' (e.symm zm) := by
    rw [← hfg _ ⟨(hrU (hδs hzmd).2).1, hoff zm hzmd (ne_of_lt hzmH.2)⟩]
    exact hφ _ ⟨(hδs hzmd).1.1, hoff zm hzmd (ne_of_lt hzmH.2)⟩
  have hgeq := eq_of_continuousOn_of_isPreconnected hg hpre hsubU (mem_image_of_mem _ hzpd)
    (mem_image_of_mem _ hzmd)
  have hgeq' := eq_of_continuousOn_of_isPreconnected hg' hpre hsubV (mem_image_of_mem _ hzpd)
    (mem_image_of_mem _ hzmd)
  have hc : f (e.symm zm) = f (e.symm zp) := by linarith
  refine ⟨e.source ∩ e ⁻¹' ball 0 r, e.isOpen_inter_preimage isOpen_ball,
    ⟨he0 ▸ e.map_target h0, by
      change e (p : X) ∈ ball 0 r
      rw [← he0, e.right_inv h0]
      exact mem_ball_self hr⟩, fun x => f (e.symm zp) + g x, ?_, ?_⟩
  · refine continuousOn_const.add (hg.mono ?_)
    rintro x ⟨⟨hxs, hxr⟩, hxB⟩
    exact ⟨e.left_inv hxs ▸ (hrU hxr).1, hxB⟩
  · rintro x ⟨⟨hxs, hxr⟩, hxAB⟩
    have hxU : x ∈ U := e.left_inv hxs ▸ (hrU hxr).1
    rw [hfg x ⟨hxU, hxAB⟩]
    have him : (e x).im ≠ 0 := fun h0 => by
      have := (heAB (e x) (hrU hxr).2).1.2 h0
      rw [e.left_inv hxs] at this
      exact hxAB (Or.inl this)
    rcases him.lt_or_gt with hlt | hgt
    · have := hm' _ ⟨hxr, hlt⟩ _ hzmH
      rw [e.left_inv hxs] at this
      rw [this, hc]
    · have := hp' _ ⟨hxr, hgt⟩ _ hzpH
      rw [e.left_inv hxs] at this
      rw [this]

/-- A function that is locally constant on a dense part of a preconnected set, near each point of
that set with one value, is constant on that part. -/
theorem eq_of_forall_exists_nhds_eq {K D : Set X} {φ : X → ℤ} (hK : IsPreconnected K)
    (hD : K ⊆ closure D) (h : ∀ x ∈ K, ∃ V ∈ 𝓝 x, ∃ c, ∀ y ∈ V ∩ D, φ y = c) {x y : X}
    (hx : x ∈ K ∩ D) (hy : y ∈ K ∩ D) : φ x = φ y := by
  choose! V hV c hc using h
  have huniq : ∀ x ∈ K, ∀ y ∈ K, y ∈ interior (V x) → c x = c y := by
    intro x hx y hy hyV
    obtain ⟨z, ⟨hz1, hz2⟩, hzD⟩ := mem_closure_iff_nhds.1 (hD hy) _
      (inter_mem (isOpen_interior.mem_nhds hyV) (hV y hy))
    rw [← hc x hx z ⟨interior_subset hz1, hzD⟩, hc y hy z ⟨hz2, hzD⟩]
  have hcont : ContinuousOn c K := by
    intro x hx
    refine (continuousWithinAt_const (b := c x)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (hV x hx))] with y hyK hyV
    exact (huniq x hx y hyK hyV).symm
  rw [hc x hx.1 x ⟨mem_of_mem_nhds (hV x hx.1), hx.2⟩,
    hc y hy.1 y ⟨mem_of_mem_nhds (hV y hy.1), hy.2⟩]
  exact hK.constant hcont hx.1 hy.1

end FloerAnalysis
