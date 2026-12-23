/-
Collapsing all but the orbits through a small disc of the surface of a diagram.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Brouwer.OnePoint
import Canon.Lemmas.Sutured.Slides.LowerKilled
import Mathlib.Analysis.Complex.Basic

/-!
# The collapse onto a disc of the surface

In the interior of a sutured manifold with a balanced diagram, the orbits through a closed disc of
the surface that misses the circles form a closed set: such an orbit comes from the bottom and goes
to the top, so it cannot pile up at a point that is not on one of them.  So the crossing point,
blown up to the plane, with everything else sent to infinity, is a continuous map to the sphere.
It restricts to the collapse of the disc, which is not null-homotopic.

## Main definitions

* `Sutured.discCollapse`: the collapse of the outside of the unit disc of the sphere.

## Main results

* `Sutured.not_nullhomotopic_discCollapse`: it is essential.
* `Sutured.BalancedDiagram.exists_orbitCollapse`: the collapse of the interior.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function Metric Topology

noncomputable section

namespace Sutured

/-- A map to the compactified plane tends to infinity if it is eventually outside each disc. -/
theorem tendsto_nhds_infty_of_norm {α : Type*} {l : Filter α} {f : α → OnePoint ℂ}
    (h : ∀ R : ℝ, ∀ᶠ x in l, ∀ z : ℂ, f x = z → R < ‖z‖) :
    Tendsto f l (𝓝 (OnePoint.infty : OnePoint ℂ)) := by
  refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun s hs => ?_
  obtain ⟨R, hR⟩ := hs.2.isBounded.exists_norm_le
  filter_upwards [h R] with x hx
  by_cases hf : f x = OnePoint.infty
  · exact .inr hf
  · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hf
    exact .inl ⟨z, fun hzs => (hx z hz.symm).not_ge (hR z hzs), hz⟩

open Classical in
/-- The family that grows the collapsed outside from the point at infinity to the outside of the
unit disc. -/
def discCollapseFamily (p : I × OnePoint ℂ) : OnePoint ℂ :=
  p.2.elim OnePoint.infty fun z =>
    if (p.1 : ℝ) * ‖z‖ < 1 then (((1 - (p.1 : ℝ) * ‖z‖)⁻¹ • z : ℂ) : OnePoint ℂ)
    else OnePoint.infty

/-- A value of the family at a finite point is at least as far out as the point. -/
theorem le_norm_of_discCollapseFamily {s : I} {z w : ℂ}
    (h : discCollapseFamily (s, (z : OnePoint ℂ)) = w) :
    ‖z‖ * (1 - (s : ℝ) * ‖z‖)⁻¹ = ‖w‖ ∧ 0 < 1 - (s : ℝ) * ‖z‖ := by
  simp only [discCollapseFamily, OnePoint.elim_some] at h
  split_ifs at h with hlt
  · rw [OnePoint.coe_eq_coe] at h
    subst h
    refine ⟨?_, sub_pos.2 hlt⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (sub_pos.2 hlt)), mul_comm]
  · exact absurd h (OnePoint.infty_ne_coe w)

/-- The family is continuous. -/
theorem continuous_discCollapseFamily : Continuous discCollapseFamily := by
  refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
  induction x using OnePoint.rec with
  | infty =>
    show Tendsto discCollapseFamily (𝓝 (s, OnePoint.infty))
      (𝓝 (discCollapseFamily (s, OnePoint.infty)))
    refine tendsto_nhds_infty_of_norm fun R => ?_
    have hev : ∀ᶠ p : I × OnePoint ℂ in 𝓝 (s, OnePoint.infty), ∀ z : ℂ, p.2 = z → R < ‖z‖ := by
      refine (continuous_snd.tendsto (s, OnePoint.infty)).eventually
        (p := fun y : OnePoint ℂ => ∀ z : ℂ, y = z → R < ‖z‖)
        (OnePoint.hasBasis_nhds_infty.mem_iff.2
        ⟨closedBall 0 R, ⟨isClosed_closedBall, isCompact_closedBall _ _⟩, ?_⟩)
      rintro _ (⟨y, hy, rfl⟩ | rfl) z hz
      · rw [OnePoint.coe_eq_coe] at hz
        subst hz
        exact not_le.1 fun hle => hy (mem_closedBall_zero_iff.2 hle)
      · exact absurd hz (OnePoint.infty_ne_coe z)
    filter_upwards [hev] with ⟨t, y⟩ hy w hw
    obtain ⟨z, rfl⟩ : ∃ z : ℂ, (z : OnePoint ℂ) = y := OnePoint.ne_infty_iff_exists.1 fun h => by
      subst h
      exact OnePoint.infty_ne_coe w hw
    obtain ⟨hn, hpos⟩ := le_norm_of_discCollapseFamily hw
    refine (hy z rfl).trans_le (hn ▸ le_mul_of_one_le_right (norm_nonneg z) ?_)
    exact (one_le_inv₀ hpos).2 (by linarith [mul_nonneg t.2.1 (norm_nonneg z)])
  | coe z =>
    have he : IsOpenEmbedding (fun p : I × ℂ => (p.1, (p.2 : OnePoint ℂ))) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    refine (he.continuousAt_iff (x := (s, z))).1 ?_
    have hc : Continuous fun p : I × ℂ => (p.1 : ℝ) * ‖p.2‖ :=
      (continuous_subtype_val.comp continuous_fst).mul continuous_snd.norm
    by_cases hlt : (s : ℝ) * ‖z‖ < 1
    · have hform : ContinuousAt
          (fun p : I × ℂ => (((1 - (p.1 : ℝ) * ‖p.2‖)⁻¹ • p.2 : ℂ) : OnePoint ℂ)) (s, z) :=
        OnePoint.continuous_coe.continuousAt.comp
          (((continuousAt_const.sub hc.continuousAt).inv₀ (sub_pos.2 hlt).ne').smul
            continuousAt_snd)
      refine hform.congr ?_
      filter_upwards [(hc.tendsto (s, z)).eventually (eventually_lt_nhds hlt)] with p hp
      simp [discCollapseFamily, hp]
    · have h0 : discCollapseFamily (s, (z : OnePoint ℂ)) = OnePoint.infty := by
        simp [discCollapseFamily, hlt]
      show Tendsto _ _ (𝓝 (discCollapseFamily (s, (z : OnePoint ℂ))))
      rw [h0]
      refine tendsto_nhds_infty_of_norm fun R => ?_
      have hz : 1 ≤ ‖z‖ := (not_lt.1 hlt).trans (mul_le_of_le_one_left (norm_nonneg z) s.2.2)
      set R' := |R| + 1
      have hR' : 0 < R' := by positivity
      filter_upwards [(hc.tendsto (s, z)).eventually (eventually_gt_nhds
          (show 1 - 1 / (2 * R') < (s : ℝ) * ‖z‖ by
            linarith [not_lt.1 hlt, div_pos one_pos (mul_pos two_pos hR')])),
        (continuous_snd.norm.tendsto (s, z)).eventually (eventually_gt_nhds
          (show (1 : ℝ) / 2 < ‖z‖ by linarith))] with p hp hp2 w hw
      obtain ⟨hn, hpos⟩ := le_norm_of_discCollapseFamily hw
      have hinv : 2 * R' < (1 - (p.1 : ℝ) * ‖p.2‖)⁻¹ := by
        rw [lt_inv_comm₀ (by positivity) hpos, ← one_div]
        linarith
      nlinarith [le_abs_self R]

/-- The collapse of the outside of the unit disc. -/
def discCollapse : C(OnePoint ℂ, OnePoint ℂ) :=
  ⟨fun x => discCollapseFamily (1, x),
    continuous_discCollapseFamily.comp (continuous_const.prodMk continuous_id)⟩

/-- Inside the disc the collapse blows the disc up to the plane. -/
theorem discCollapse_apply {z : ℂ} (hz : ‖z‖ < 1) :
    discCollapse (z : OnePoint ℂ) = (((1 - ‖z‖)⁻¹ • z : ℂ) : OnePoint ℂ) := by
  simp [discCollapse, discCollapseFamily, hz]

/-- Outside the disc the collapse is the point at infinity. -/
theorem discCollapse_eq_infty {x : OnePoint ℂ} (hx : ∀ z : ℂ, x = z → 1 ≤ ‖z‖) :
    discCollapse x = OnePoint.infty := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => simp [discCollapse, discCollapseFamily, not_lt.2 (hx z rfl)]

/-- The collapse is not null-homotopic. -/
theorem not_nullhomotopic_discCollapse : ¬ discCollapse.Nullhomotopic := by
  rintro ⟨y, ⟨H⟩⟩
  have G : (ContinuousMap.id (OnePoint ℂ)).Homotopy discCollapse :=
    { toFun := discCollapseFamily
      continuous_toFun := continuous_discCollapseFamily
      map_zero_left := fun x => by
        induction x using OnePoint.rec with
        | infty => rfl
        | coe z => simp [discCollapseFamily]
      map_one_left := fun x => rfl }
  exact Brouwer.not_nullhomotopic_id_onePoint ℂ ⟨y, ⟨G.trans H⟩⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace Slides.IsSideFlow

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {ι : S → M} {c : Fin d → Circle → S}
  {a : Fin d → M} {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}

/-- Below the surface the orbit of a point of the surface off the circles reaches every level. -/
theorem exists_time_below_eq (H : IsSideFlow ι c a v g Θ) {z : S} (hz : ∀ i, z ∉ range (c i))
    {r : ℝ} (h1 : -1 < r) (h2 : r ≤ 0) : ∃ t ≤ (0 : ℝ), g (Θ t (ι z)) = r := by
  obtain ⟨hzi, hz0⟩ : ι z ∈ (𝓡∂ 3).interior M ∧ g (ι z) = 0 := H.range_eq.subset (mem_range_self z)
  have hv : v (ι z) ≠ 0 := fun h => by
    obtain ⟨i, hi⟩ := H.mem_range _ h (by rw [hz0]; norm_num) hz0.le
    exact (H.height_neg i).ne (hi ▸ hz0)
  have hsub : {p | v p = 0 ∧ g p ∈ Icc r (g (ι z))} ⊆ range a := fun p hp =>
    H.mem_range p hp.1 (h1.trans_le hp.2.1) (hp.2.2.trans hz0.le)
  rcases H.flow.exists_time_or_tendsto_atBot hv (h2.trans hz0.ge) ((finite_range a).subset hsub)
    with ⟨t, ht⟩ | ⟨p, hp0, hp, hlim⟩
  · refine ⟨t, not_lt.1 fun h => ?_, ht⟩
    have h' := H.flow.strictMono_height hv h
    simp only [H.flow.map_zero, hz0, ht] at h'
    linarith
  · obtain ⟨i, rfl⟩ := hsub ⟨hp0, hp⟩
    obtain ⟨x, hx, hxz⟩ := (H.image_range i).superset ⟨hzi, hz0, hlim⟩
    exact absurd (H.isEmbedding.injective hxz ▸ hx) (hz i)

/-- The orbits through a compact set of the surface off the circles of the two sides are closed
in the interior, on the lower side. -/
theorem exists_time_mem_of_mem_closure (H : IsSideFlow ι c a v g Θ) {K : Set S} (hK : IsCompact K)
    (hKc : ∀ i, Disjoint K (range (c i))) {q : M} (hq : q ∈ (𝓡∂ 3).interior M)
    (hqc : q ∈ closure {x | g x ≤ 0 ∧ ∃ t, Θ t x ∈ ι '' K}) : ∃ t, Θ t q ∈ ι '' K := by
  have h := H.flow
  obtain ⟨r, hr1, hrq⟩ := exists_between (show -1 < g q from (abs_lt.1 (h.abs_lt_one q hq)).1)
  set r' := min r 0
  have hr' : -1 < r' := lt_min hr1 (by norm_num)
  have hrq' : r' < g q := (min_le_left _ _).trans_lt hrq
  have hgc := h.contMDiff_height.continuous
  -- a uniform time after which the points of the compact set are below the level
  obtain ⟨T, hT⟩ : ∃ T ≤ (0 : ℝ), ∀ z ∈ K, g (Θ T (ι z)) < g q := by
    choose τ hτ using fun z : K => H.exists_time_below_eq
      (fun i hi => disjoint_left.1 (hKc i) z.2 hi) hr' (min_le_right r 0)
    have hopen : ∀ z : K, IsOpen {x : S | g (Θ (τ z) (ι x)) < g q} := fun z =>
      isOpen_lt (hgc.comp ((h.continuous_time _).comp H.isEmbedding.continuous)) continuous_const
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover _ hopen fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, show g (Θ (τ ⟨x, hx⟩) (ι x)) < g q by rw [(hτ ⟨x, hx⟩).2]; exact hrq'⟩
    obtain ⟨T, hT⟩ := (F.image τ).bddBelow
    refine ⟨min T 0, min_le_right _ _, fun x hx => ?_⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hF hx)
    exact ((h.monotone_height (ι x) ((min_le_left _ _).trans
      (hT (Finset.mem_coe.2 (Finset.mem_image_of_mem τ hz)))))).trans_lt hxz
  have hC : IsCompact ((fun p : ℝ × S => Θ p.1 (ι p.2)) '' (Icc T 0 ×ˢ K)) :=
    (isCompact_Icc.prod hK).image
      (h.continuous_flow.comp
        (continuous_fst.prodMk (H.isEmbedding.continuous.comp continuous_snd)))
  have hmem : q ∈ closure ((fun p : ℝ × S => Θ p.1 (ι p.2)) '' (Icc T 0 ×ˢ K)) := by
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨T₁, hT₁⟩ : ∃ T₁, ∀ z ∈ K, g (Θ T (ι z)) ≤ T₁ ∧ T₁ < g q := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, fun z hz => absurd hz (notMem_empty z)⟩
      · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne
          (hgc.comp ((h.continuous_time T).comp H.isEmbedding.continuous)).continuousOn
        exact ⟨_, fun z hz => ⟨hmax hz, hT.2 z₀ hz₀⟩⟩
    obtain ⟨z₁, hz₁⟩ : K.Nonempty := by
      obtain ⟨x, -, -, t, z, hz, -⟩ := mem_closure_iff_nhds.1 hqc U hU
      exact ⟨z, hz⟩
    obtain ⟨x, ⟨hxU, hxT⟩, hx0, t, z, hz, hzx⟩ := mem_closure_iff_nhds.1 hqc _
      (inter_mem hU ((hgc.tendsto q).eventually (eventually_gt_nhds (hT₁ z₁ hz₁).2)))
    have hxeq : x = Θ (-t) (ι z) := by rw [hzx, h.flow_neg_flow]
    have hz0 : g (ι z) = 0 := (H.range_eq.subset (mem_range_self z)).2
    refine ⟨x, hxU, ⟨(-t, z), ⟨⟨?_, ?_⟩, hz⟩, hxeq.symm⟩⟩
    · refine not_lt.1 fun hlt => ?_
      have h' := h.monotone_height (ι z) hlt.le
      simp only [← hxeq] at h'
      exact absurd (show T₁ < g x from hxT) (not_lt.2 (h'.trans (hT₁ z hz).1))
    · refine not_lt.1 fun hlt => ?_
      have hv : v (ι z) ≠ 0 := fun h0 => by
        obtain ⟨i, hi⟩ := H.mem_range _ h0 (by rw [hz0]; norm_num) hz0.le
        exact (H.height_neg i).ne (hi ▸ hz0)
      have h' := h.strictMono_height hv hlt
      simp only [h.map_zero, ← hxeq, hz0] at h'
      exact h'.not_ge hx0
  obtain ⟨⟨s, z⟩, ⟨-, hz⟩, rfl⟩ := hC.isClosed.closure_eq.subset hmem
  exact ⟨-s, z, hz, (h.flow_neg_flow s _).symm⟩

end Slides.IsSideFlow

namespace BalancedDiagram

variable (D : BalancedDiagram γ)

/-- **The collapse of the orbits.**  For a closed disc of the surface off all the circles, the
interior maps to the sphere, the disc by the collapse of its boundary, and only the orbits through
the open disc to finite points. -/
theorem exists_orbitCollapse {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Θ : ℝ → M → M}
    (Hl : Slides.IsSideFlow D.inclusion D.lower D.lowerZero v D.height Θ)
    (Hu : Slides.IsSideFlow D.inclusion D.upper D.upperZero (fun q => -v q)
      (fun q => -D.height q) fun t q => Θ (-t) q)
    (e : C(closedBall (0 : ℂ) 1, D.Surface)) (he : Injective e)
    (hoff : ∀ z, e z ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) :
    ∃ κ : C(↥((𝓡∂ 3).interior M), OnePoint ℂ),
      (∀ (z : closedBall (0 : ℂ) 1) (q : ↥((𝓡∂ 3).interior M)), (q : M) = D.inclusion (e z) →
        κ q = discCollapse ((z : ℂ) : OnePoint ℂ)) ∧
      ∀ q : ↥((𝓡∂ 3).interior M), κ q ≠ OnePoint.infty →
        ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 ∧ ∃ t, Θ t q = D.inclusion (e z) := by
  classical
  have h := Hl.flow
  let A : Set ↥((𝓡∂ 3).interior M) :=
    {q | ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 ∧ ∃ t, Θ t q = D.inclusion (e z)}
  have hz0 : ∀ z, D.height (D.inclusion (e z)) = 0 ∧ v (D.inclusion (e z)) ≠ 0 := fun z => by
    have hm := Hl.range_eq.subset (mem_range_self (e z))
    refine ⟨hm.2, fun h0 => ?_⟩
    obtain ⟨i, hi⟩ := Hl.mem_range _ h0 (by rw [hm.2]; norm_num) hm.2.le
    exact (Hl.height_neg i).ne (hi ▸ hm.2)
  have huniq : ∀ {q : M} {t t' : ℝ} {z z'}, Θ t q = D.inclusion (e z) →
      Θ t' q = D.inclusion (e z') → z = z' := by
    intro q t t' z z' ht ht'
    have h1 : Θ (t' - t) (D.inclusion (e z)) = D.inclusion (e z') := by
      rw [← ht, ← h.map_add, sub_add_cancel, ht']
    have h2 : t' - t = 0 := (h.strictMono_height (hz0 z).2).injective
      (show D.height (Θ (t' - t) (D.inclusion (e z))) = D.height (Θ 0 (D.inclusion (e z))) by
        rw [h1, h.map_zero, (hz0 z).1, (hz0 z').1])
    rw [h2, h.map_zero] at h1
    exact he (D.isEmbedding.injective h1)
  -- the orbits through a closed part of the disc are closed
  have hclosed : ∀ K : Set ℂ, IsClosed K →
      IsClosed {q : ↥((𝓡∂ 3).interior M) | ∃ z : closedBall (0 : ℂ) 1,
        (z : ℂ) ∈ K ∧ ∃ t, Θ t q = D.inclusion (e z)} := by
    intro K hK
    have hKc : IsCompact (e '' (Subtype.val ⁻¹' K)) :=
      ((hK.preimage continuous_subtype_val).isCompact).image e.continuous
    refine isClosed_of_closure_subset fun q hq => ?_
    have hq' : (q : M) ∈ closure
        ({x | D.height x ≤ 0 ∧ ∃ t, Θ t x ∈ D.inclusion '' (e '' (Subtype.val ⁻¹' K))} ∪
          {x | -D.height x ≤ 0 ∧ ∃ t, Θ (-t) x ∈ D.inclusion '' (e '' (Subtype.val ⁻¹' K))}) :=
      map_mem_closure continuous_subtype_val hq fun x ⟨z, hz, t, ht⟩ => by
        rcases le_total (D.height (x : M)) 0 with h0 | h0
        · exact .inl ⟨h0, t, _, ⟨z, hz, rfl⟩, ht.symm⟩
        · exact .inr ⟨neg_nonpos.2 h0, -t, _, ⟨z, hz, rfl⟩, by rw [neg_neg]; exact ht.symm⟩
    rw [closure_union] at hq'
    obtain ⟨t, w, ⟨z, hz, rfl⟩, hw⟩ : ∃ t, Θ t q ∈ D.inclusion '' (e '' (Subtype.val ⁻¹' K)) := by
      rcases hq' with h1 | h1
      · refine Hl.exists_time_mem_of_mem_closure hKc (fun i => disjoint_left.2 ?_) q.2 h1
        rintro _ ⟨z, -, rfl⟩ hi
        exact hoff z (.inl (mem_iUnion.2 ⟨i, hi⟩))
      · obtain ⟨t, ht⟩ := Hu.exists_time_mem_of_mem_closure hKc (fun i => disjoint_left.2 (by
          rintro _ ⟨z, -, rfl⟩ hi
          exact hoff z (.inr (mem_iUnion.2 ⟨i, hi⟩)))) q.2 h1
        exact ⟨-t, ht⟩
    exact ⟨z, hz, t, hw.symm⟩
  -- the open disc is open in the surface
  have hopen : IsOpen A := by
    have himg : IsOpen (e '' {z | ‖(z : ℂ)‖ < 1}) :=
      Brouwer.isOpen_image_ball_of_continuous_of_injective (H := ℂ) (F := ℂ) rfl continuous_id
        injective_id (fun q => ⟨chartAt ℂ q, mem_chart_source ℂ q⟩) e.continuous he
    obtain ⟨O, hO, hOe⟩ := D.isEmbedding.isInducing.isOpen_iff.1 himg
    refine isOpen_iff_mem_nhds.2 fun q ⟨z, hz, t, ht⟩ => ?_
    have hex : ∃ t, D.height (Θ t q) = 0 := ⟨t, by rw [ht, (hz0 z).1]⟩
    have hv : v (q : M) ≠ 0 := fun h0 => (hz0 z).2 (by
      rw [← ht, h.flow_of_eq_zero h0]
      exact h0)
    have hlev : levelTime D.height Θ 0 (q : M) = t := h.levelTime_eq hv (by rw [ht, (hz0 z).1])
    have hqO : Θ (levelTime D.height Θ 0 (q : M)) q ∈ O := by
      rw [hlev, ht]
      exact hOe.superset ⟨z, hz, rfl⟩
    have hev := ((h.eventually_levelTime_mem hv hex one_pos).and
      ((h.continuousAt_flow_levelTime hv hex).eventually (hO.mem_nhds hqO)))
    filter_upwards [(continuous_subtype_val.tendsto q).eventually hev] with p ⟨⟨hpe, _⟩, hpO⟩
    obtain ⟨y, hy⟩ := Hl.range_eq.superset
      (show Θ (levelTime D.height Θ 0 (p : M)) p ∈ _ from
        ⟨(h.mem_interior_iff _ _).2 p.2, IsHeightFlow.apply_levelTime hpe⟩)
    obtain ⟨z', hz', rfl⟩ : y ∈ e '' {z | ‖(z : ℂ)‖ < 1} :=
      hOe ▸ (show y ∈ D.inclusion ⁻¹' O from show D.inclusion y ∈ O from hy ▸ hpO)
    exact ⟨z', hz', _, hy.symm⟩
  -- the crossing point in the disc
  let ζ : ↥((𝓡∂ 3).interior M) → closedBall (0 : ℂ) 1 := fun q =>
    if hq : ∃ z : closedBall (0 : ℂ) 1, ∃ t, Θ t q = D.inclusion (e z) then hq.choose
    else ⟨1, by simp⟩
  have hζ : ∀ {q : ↥((𝓡∂ 3).interior M)} {z t}, Θ t q = D.inclusion (e z) → ζ q = z := by
    intro q z t ht
    have hq : ∃ z : closedBall (0 : ℂ) 1, ∃ t, Θ t q = D.inclusion (e z) := ⟨z, t, ht⟩
    simp only [ζ, dif_pos hq]
    obtain ⟨t', ht'⟩ := hq.choose_spec
    exact huniq ht' ht
  have hcl : ∀ q ∈ A, ‖(ζ q : ℂ)‖ < 1 := fun q ⟨z, hz, t, ht⟩ => by rwa [hζ ht]
  have hζc : ∀ q ∈ A, ContinuousAt ζ q := fun q ⟨z, hz, t, ht⟩ => by
    have hemb := (D.isEmbedding.comp (e.continuous.isClosedEmbedding he).isEmbedding)
    refine hemb.isInducing.continuousAt_iff.2 ?_
    have hv : v (q : M) ≠ 0 := fun h0 => (hz0 z).2 (by
      rw [← ht, h.flow_of_eq_zero h0]
      exact h0)
    refine ((h.continuousAt_flow_levelTime hv ⟨t, by rw [ht, (hz0 z).1]⟩).comp
      continuous_subtype_val.continuousAt).congr ?_
    filter_upwards [hopen.mem_nhds (show q ∈ A from ⟨z, hz, t, ht⟩)] with p ⟨z', _, t', ht'⟩
    have hv' : v (p : M) ≠ 0 := fun h0 => (hz0 z').2 (by
      rw [← ht', h.flow_of_eq_zero h0]
      exact h0)
    simp only [comp_apply, hζ ht', ← ht', h.levelTime_eq hv' (by rw [ht', (hz0 z').1])]
  let κ : ↥((𝓡∂ 3).interior M) → OnePoint ℂ := fun q =>
    if q ∈ A then discCollapse ((ζ q : ℂ) : OnePoint ℂ) else OnePoint.infty
  have hκc : Continuous κ := continuous_iff_continuousAt.2 fun q => by
    by_cases hq : q ∈ A
    · refine (discCollapse.continuous.continuousAt.comp (OnePoint.continuous_coe.continuousAt.comp
        (continuous_subtype_val.continuousAt.comp (hζc q hq)))).congr ?_
      filter_upwards [hopen.mem_nhds hq] with p hp
      simp [κ, hp]
    · show Tendsto κ _ (𝓝 (κ q))
      rw [show κ q = OnePoint.infty from if_neg hq]
      refine tendsto_nhds_infty_of_norm fun R => ?_
      set r : ℝ := |R| / (|R| + 1)
      have hr : r < 1 := by rw [div_lt_one (by positivity)]; linarith
      filter_upwards [(hclosed _ (isClosed_closedBall (x := (0 : ℂ))
        (ε := r))).isOpen_compl.mem_nhds fun ⟨z, hz, ht⟩ =>
          hq ⟨z, lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz) hr, ht⟩]
        with p hp w hw
      by_cases hpA : p ∈ A
      · obtain ⟨z, hz, t, ht⟩ := hpA
        have hrz : r < ‖(z : ℂ)‖ := not_le.1 fun hle => hp ⟨z, mem_closedBall_zero_iff.2 hle, t, ht⟩
        simp only [κ, show p ∈ A from ⟨z, hz, t, ht⟩, if_true, hζ ht, discCollapse_apply hz,
          OnePoint.coe_eq_coe] at hw
        rw [← hw, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hz),
          inv_mul_eq_div, lt_div_iff₀ (sub_pos.2 hz)]
        rw [div_lt_iff₀ (by positivity)] at hrz
        nlinarith [le_abs_self R]
      · simp only [κ, hpA, if_false] at hw
        exact absurd hw (OnePoint.infty_ne_coe w)
  refine ⟨⟨κ, hκc⟩, fun z q hq => ?_, fun q hq => ?_⟩
  · have ht : Θ 0 q = D.inclusion (e z) := by rw [h.map_zero, hq]
    show κ q = _
    by_cases hz : ‖(z : ℂ)‖ < 1
    · simp [κ, show q ∈ A from ⟨z, hz, 0, ht⟩, hζ ht]
    · have hqA : q ∉ A := fun ⟨z', hz', t', ht'⟩ => hz (huniq ht ht' ▸ hz')
      simp only [κ, hqA, if_false]
      exact (discCollapse_eq_infty fun w hw => (OnePoint.coe_eq_coe.1 hw) ▸ not_lt.1 hz).symm
  · by_contra hn
    exact hq (if_neg hn)

end BalancedDiagram

end Sutured

end
