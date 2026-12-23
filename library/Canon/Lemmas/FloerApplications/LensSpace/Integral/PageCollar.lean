/-
The retraction of a closed page onto the page off a tube, and its collar.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Disc
import Canon.Lemmas.FloerApplications.LensSpace.Integral.PageTunnels
import Canon.Lemmas.Knot.TubeTopology

/-!
# The radial retraction and the collar of a cut page

In a tube of the binding a page of angle `π` is the negative half of each disc.  Pushing it
radially from the core embeds the closed page onto the page off the open tube, with the binding
going to the rim, and the radii just beyond one give the rim a collar.

## Main definitions

* `FarFloer.LensSpace.pageRetraction`: the radial push within radius `R`.
* `FarFloer.LensSpace.pageCollar`: the collar of width `ε` of the rim.
* `FarFloer.LensSpace.IsPagePush`: the closed page, the angle in the tube, and a radius.
-/

open Set Metric Function Knot Topology
open FarFloer.Contact.BandedDisc (continuousOn_image_of_comp)
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.LensSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1}

/-- The point at radius `s` of the page of angle `π` in a tube. -/
def radialPoint (T : Knot.Tube K) (p : ℝ × ℝ) : M :=
  T 0 (p.1, -(p.2 : ℂ))

/-- The radial push of the page, within radius `R`, off the open tube. -/
def pageRetraction (T : Knot.Tube K) (R : ℝ) (q : M) : M :=
  open scoped Classical in
  if h : ∃ p : ℝ × ℝ, p.2 ∈ Icc 0 R ∧ radialPoint T p = q then
    radialPoint T (h.choose.1, 1 + h.choose.2 * ((R - 1) / R))
  else q

/-- The collar of width `ε` of the rim, at the part `a.2` of the width over the point `a.1`. -/
def pageCollar (T : Knot.Tube K) (ε : ℝ) (a : M × ℝ) : M :=
  open scoped Classical in
  if h : ∃ t : ℝ, radialPoint T (t, 1) = a.1 then radialPoint T (h.choose, 1 + a.2 * ε) else a.1

/-- Radial points depend continuously on their coordinates. -/
theorem continuous_radialPoint (T : Knot.Tube K) : Continuous (radialPoint T) :=
  (T.continuous 0).comp (by fun_prop)

/-- Radial points agree exactly when the radii agree and the angles differ by turns. -/
theorem radialPoint_eq_iff {T : Knot.Tube K} {p q : ℝ × ℝ} :
    radialPoint T p = radialPoint T q ↔ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * π) := by
  rw [radialPoint, radialPoint, T.apply_eq_iff]
  simp

/-- Equal radial points stay equal at every radius. -/
theorem radialPoint_congr {T : Knot.Tube K} {p q : ℝ × ℝ} (h : radialPoint T p = radialPoint T q)
    (s : ℝ) : radialPoint T (p.1, s) = radialPoint T (q.1, s) :=
  radialPoint_eq_iff.2 ⟨rfl, (radialPoint_eq_iff.1 h).2⟩

/-- The angle of a radial point may be taken in one turn. -/
theorem exists_radialPoint_eq (T : Knot.Tube K) (p : ℝ × ℝ) :
    ∃ t ∈ Icc (0 : ℝ) (2 * π), radialPoint T (t, p.2) = radialPoint T p := by
  have hper : Periodic (fun t => radialPoint T (t, p.2)) (2 * π) := fun t => T.periodic 0 t _
  obtain ⟨t, ht, e⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos p.1
  exact ⟨t, Ico_subset_Icc_self ht, e.symm⟩

/-- The retraction on a radial point. -/
theorem pageRetraction_radialPoint {T : Knot.Tube K} {R : ℝ} {p : ℝ × ℝ} (hp : p.2 ∈ Icc 0 R) :
    pageRetraction T R (radialPoint T p) = radialPoint T (p.1, 1 + p.2 * ((R - 1) / R)) := by
  have h : ∃ r : ℝ × ℝ, r.2 ∈ Icc 0 R ∧ radialPoint T r = radialPoint T p := ⟨p, hp, rfl⟩
  rw [pageRetraction, dif_pos h, (radialPoint_eq_iff.1 h.choose_spec.2).1]
  exact radialPoint_congr h.choose_spec.2 _

/-- The collar over a point of the rim. -/
theorem pageCollar_radialPoint {T : Knot.Tube K} {ε t s : ℝ} :
    pageCollar T ε (radialPoint T (t, 1), s) = radialPoint T (t, 1 + s * ε) := by
  have h : ∃ u : ℝ, radialPoint T (u, 1) = radialPoint T (t, 1) := ⟨t, rfl⟩
  rw [pageCollar, dif_pos h]
  exact radialPoint_congr (p := (h.choose, 1)) (q := (t, 1)) h.choose_spec _

/-- The rim is the radial points of radius one. -/
theorem mem_pageRim_iff {T : Knot.Tube K} {q : M} :
    q ∈ pageRim T ↔ ∃ t, radialPoint T (t, 1) = q := by
  simp [pageRim, radialPoint]

/-- A radial point is on the rim exactly at radius one. -/
theorem radialPoint_mem_pageRim_iff {T : Knot.Tube K} {p : ℝ × ℝ} :
    radialPoint T p ∈ pageRim T ↔ p.2 = 1 := by
  rw [mem_pageRim_iff]
  refine ⟨fun ⟨t, ht⟩ => (radialPoint_eq_iff.1 ht).1.symm, fun h => ⟨p.1, ?_⟩⟩
  rw [← h]

/-- A radial point is on the binding exactly at radius zero. -/
theorem radialPoint_mem_range_iff {T : Knot.Tube K} {p : ℝ × ℝ} :
    radialPoint T p ∈ ⋃ j, range (K j) ↔ p.2 = 0 := by
  constructor
  · intro h
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
    rw [← T.core] at ht
    simpa using (T.injective ht).2.1
  · intro h
    exact mem_iUnion.2 ⟨0, p.1, by simp [radialPoint, h, ← T.core]⟩

/-- A radial point is in the open tube exactly at radius less than one. -/
theorem radialPoint_mem_openTube_iff {T : Knot.Tube K} {p : ℝ × ℝ} :
    radialPoint T p ∈ T.openTube ↔ |p.2| < 1 := by
  rw [radialPoint, T.apply_mem_openTube_iff, norm_neg, Complex.norm_real, Real.norm_eq_abs]

/-- The cut page lies in the closed page. -/
theorem cutPage_subset {θ : M → ℂ} {T : Knot.Tube K} :
    cutPage θ T ⊆ (⋃ j, range (K j)) ∪ {q | θ q = -1} :=
  fun _ hq => Or.inr hq.1

/-- The cut page is the closed page off the open tube. -/
theorem cutPage_eq {θ : M → ℂ} {T : Knot.Tube K} :
    cutPage θ T = ((⋃ j, range (K j)) ∪ {q | θ q = -1}) \ T.openTube :=
  Subset.antisymm (fun _ hq => ⟨Or.inr hq.1, hq.2⟩) fun q hq => by
    refine ⟨hq.1.resolve_left fun hm => hq.2 ?_, hq.2⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hm
    rw [← T.core, Fin.fin_one_eq_zero j, T.apply_mem_openTube_iff]
    simp

/-- The rim is compact. -/
theorem isCompact_pageRim {T : Knot.Tube K} : IsCompact (pageRim T) := by
  have e : pageRim T = radialPoint T '' (Icc 0 (2 * π) ×ˢ {1}) := by
    refine Subset.antisymm (fun q hq => ?_) ?_
    · obtain ⟨t, rfl⟩ := mem_pageRim_iff.1 hq
      obtain ⟨u, hu, eu⟩ := exists_radialPoint_eq T (t, 1)
      exact ⟨(u, 1), ⟨hu, rfl⟩, eu⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact radialPoint_mem_pageRim_iff.2 hp.2
  rw [e]
  exact (isCompact_Icc.prod isCompact_singleton).image (continuous_radialPoint T)

/-- The collar is continuous. -/
theorem continuousOn_pageCollar [T2Space M] {T : Knot.Tube K} (ε : ℝ) :
    ContinuousOn (pageCollar T ε) (pageRim T ×ˢ Icc 0 1) := by
  have e : pageRim T ×ˢ Icc (0 : ℝ) 1 =
      (fun p : ℝ × ℝ => (radialPoint T (p.1, 1), p.2)) '' (Icc 0 (2 * π) ×ˢ Icc 0 1) := by
    refine Subset.antisymm (fun a ha => ?_) ?_
    · obtain ⟨t, ht⟩ := mem_pageRim_iff.1 ha.1
      obtain ⟨u, hu, eu⟩ := exists_radialPoint_eq T (t, 1)
      exact ⟨(u, a.2), ⟨hu, ha.2⟩, Prod.ext (eu.trans ht) rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨radialPoint_mem_pageRim_iff.2 rfl, hp.2⟩
  rw [e]
  refine continuousOn_image_of_comp (isCompact_Icc.prod isCompact_Icc)
    ((continuous_radialPoint T).comp (by fun_prop) |>.prodMk continuous_snd).continuousOn
    (((continuous_radialPoint T).comp (show Continuous fun p : ℝ × ℝ =>
      (p.1, 1 + p.2 * ε) by fun_prop)).continuousOn.congr fun p _ => pageCollar_radialPoint)

/-- The collar is embedded. -/
theorem injOn_pageCollar {T : Knot.Tube K} {ε : ℝ} (hε : ε ≠ 0) :
    InjOn (pageCollar T ε) (pageRim T ×ˢ Icc 0 1) := fun a ha b hb e => by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨t, rfl⟩ := mem_pageRim_iff.1 ha.1
  obtain ⟨u, rfl⟩ := mem_pageRim_iff.1 hb.1
  rw [pageCollar_radialPoint, pageCollar_radialPoint] at e
  obtain ⟨h1, h2⟩ := radialPoint_eq_iff.1 e
  exact Prod.ext (radialPoint_eq_iff.2 ⟨rfl, h2⟩) (mul_right_cancel₀ hε (add_left_cancel h1))

/-- The closed page is closed, the angle is the direction of the disc coordinate in the tube,
and the radius `R` exceeds one. -/
structure IsPagePush (θ : M → ℂ) (T : Knot.Tube K) (R : ℝ) : Prop where
  /-- The radius exceeds one. -/
  one_lt : 1 < R
  /-- The closed page is closed. -/
  isClosed : IsClosed ((⋃ j, range (K j)) ∪ {q | θ q = -1})
  /-- In the tube the angle is the direction of the disc coordinate. -/
  angle_tube : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → θ (T 0 (t, w)) = w / (‖w‖ : ℂ)

namespace IsPagePush

variable {θ : M → ℂ} {T : Knot.Tube K} {R : ℝ} (h : IsPagePush θ T R)

include h

/-- Radial points of positive radius have angle `π`. -/
theorem angle_radialPoint {p : ℝ × ℝ} (hp : 0 < p.2) : θ (radialPoint T p) = -1 := by
  rw [radialPoint, h.angle_tube _ _ (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hp.ne')), norm_neg,
    Complex.norm_real, Real.norm_of_nonneg hp.le, neg_div,
    div_self (Complex.ofReal_ne_zero.2 hp.ne')]

/-- Radial points lie in the closed page. -/
theorem radialPoint_mem_closedPage {p : ℝ × ℝ} (hp : 0 ≤ p.2) :
    radialPoint T p ∈ (⋃ j, range (K j)) ∪ {q | θ q = -1} := by
  rcases hp.eq_or_lt with h0 | h0
  exacts [Or.inl (radialPoint_mem_range_iff.2 h0.symm), Or.inr (h.angle_radialPoint h0)]

/-- A point of the closed page in the tube is radial. -/
theorem exists_radialPoint {t : ℝ} {w : ℂ}
    (hq : T 0 (t, w) ∈ (⋃ j, range (K j)) ∪ {q | θ q = -1}) :
    radialPoint T (t, ‖w‖) = T 0 (t, w) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [radialPoint]
  · have hB : T 0 (t, w) ∉ ⋃ j, range (K j) := fun hm => by
      obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
      rw [← T.core] at hs
      exact hw (T.injective hs).2.1.symm
    have h1 : θ (T 0 (t, w)) = -1 := hq.resolve_left hB
    rw [h.angle_tube t w hw, div_eq_iff (by simpa using hw)] at h1
    show T 0 (t, -((‖w‖ : ℝ) : ℂ)) = T 0 (t, w)
    rw [show -((‖w‖ : ℝ) : ℂ) = w by rw [← neg_one_mul]; exact h1.symm]

/-- Radial points of radius at least one lie in the cut page. -/
theorem radialPoint_mem_cutPage {p : ℝ × ℝ} (hp : 1 ≤ p.2) : radialPoint T p ∈ cutPage θ T :=
  ⟨h.angle_radialPoint (zero_lt_one.trans_le hp), fun hm => by
    rw [radialPoint_mem_openTube_iff, abs_of_nonneg (zero_le_one.trans hp)] at hm
    linarith⟩

/-- The points of the closed page within radius `R` are the radial ones. -/
theorem closedPage_inter_tube (r : ℝ) :
    ((⋃ j, range (K j)) ∪ {q | θ q = -1}) ∩ T 0 '' (univ ×ˢ closedBall 0 r) =
      radialPoint T '' (Icc 0 (2 * π) ×ˢ Icc 0 r) := by
  ext q
  constructor
  · rintro ⟨hq, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    obtain ⟨u, hu, e⟩ := exists_radialPoint_eq T (t, ‖w‖)
    exact ⟨(u, ‖w‖), ⟨hu, norm_nonneg w, mem_closedBall_zero_iff.1 hw⟩,
      e.trans (h.exists_radialPoint hq)⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨h.radialPoint_mem_closedPage hp.2.1, _, ⟨mem_univ _, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hp.2.1]
    exact hp.2.2

/-- Outside radius `R` the retraction moves nothing. -/
theorem pageRetraction_of_notMem {q : M} (hq : q ∉ T 0 '' (univ ×ˢ ball 0 R)) :
    pageRetraction T R q = q := by
  by_cases hp : ∃ p : ℝ × ℝ, p.2 ∈ Icc 0 R ∧ radialPoint T p = q
  · obtain ⟨p, hp, rfl⟩ := hp
    have hR : p.2 = R := by
      refine le_antisymm hp.2 (not_lt.1 fun hlt => hq ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩)
      rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hp.1]
      exact hlt
    rw [pageRetraction_radialPoint hp, hR, mul_div_cancel₀ _ (zero_lt_one.trans h.one_lt).ne',
      add_sub_cancel, ← hR]
  · rw [pageRetraction, dif_neg hp]

/-- A point of the closed page is radial within radius `R` or is fixed. -/
theorem radial_or_fixed {q : M} (hq : q ∈ (⋃ j, range (K j)) ∪ {q | θ q = -1}) :
    (∃ p : ℝ × ℝ, p.2 ∈ Icc 0 R ∧ radialPoint T p = q) ∨
      (q ∉ T 0 '' (univ ×ˢ closedBall 0 R) ∧ pageRetraction T R q = q) := by
  by_cases hm : q ∈ T 0 '' (univ ×ˢ closedBall 0 R)
  · obtain ⟨p, hp, e⟩ := (h.closedPage_inter_tube R).le ⟨hq, hm⟩
    exact Or.inl ⟨p, hp.2, e⟩
  · exact Or.inr ⟨hm, h.pageRetraction_of_notMem fun hb =>
      hm (image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall) hb)⟩

/-- The retraction is continuous on the closed page. -/
theorem continuousOn_pageRetraction [T2Space M] :
    ContinuousOn (pageRetraction T R) ((⋃ j, range (K j)) ∪ {q | θ q = -1}) := by
  set C := (⋃ j, range (K j)) ∪ {q | θ q = -1}
  have hrad : ContinuousOn (pageRetraction T R) (radialPoint T '' (Icc 0 (2 * π) ×ˢ Icc 0 R)) :=
    continuousOn_image_of_comp (isCompact_Icc.prod isCompact_Icc)
      (continuous_radialPoint T).continuousOn
      (((continuous_radialPoint T).comp (show Continuous fun p : ℝ × ℝ =>
        (p.1, 1 + p.2 * ((R - 1) / R)) by fun_prop)).continuousOn.congr fun p hp =>
          pageRetraction_radialPoint hp.2)
  refine ContinuousOn.mono (ContinuousOn.union_of_isClosed hrad
    (continuousOn_id.congr fun q (hq : q ∈ C ∩ (T 0 '' (univ ×ˢ ball 0 R))ᶜ) =>
      h.pageRetraction_of_notMem hq.2) ?_ ?_) fun q hq => ?_
  · exact ((isCompact_Icc.prod isCompact_Icc).image (continuous_radialPoint T)).isClosed
  · exact h.isClosed.inter ((T.isOpenMap 0 _ (isOpen_univ.prod isOpen_ball)).isClosed_compl)
  · by_cases hm : q ∈ T 0 '' (univ ×ˢ ball 0 R)
    · exact Or.inl ((h.closedPage_inter_tube R).le
        ⟨hq, image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall) hm⟩)
    · exact Or.inr ⟨hq, hm⟩

/-- Exactly the binding is retracted onto the rim. -/
theorem pageRetraction_mem_pageRim_iff {q : M}
    (hq : q ∈ (⋃ j, range (K j)) ∪ {q | θ q = -1}) :
    pageRetraction T R q ∈ pageRim T ↔ q ∈ ⋃ j, range (K j) := by
  rcases h.radial_or_fixed hq with ⟨p, hp, rfl⟩ | ⟨hm, e⟩
  · have hc : (R - 1) / R ≠ 0 :=
      (div_pos (sub_pos.2 h.one_lt) (zero_lt_one.trans h.one_lt)).ne'
    rw [pageRetraction_radialPoint hp, radialPoint_mem_pageRim_iff, radialPoint_mem_range_iff]
    simp [hc]
  · rw [e]
    refine ⟨fun hr => ?_, fun hB => ?_⟩
    · obtain ⟨t, rfl⟩ := mem_pageRim_iff.1 hr
      exact absurd ⟨_, ⟨mem_univ _, by simpa [mem_closedBall_zero_iff] using h.one_lt.le⟩, rfl⟩ hm
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hB
      refine absurd ⟨(t, 0), ⟨mem_univ _, ?_⟩, ?_⟩ hm
      · simpa using (zero_le_one.trans h.one_lt.le)
      · rw [Fin.fin_one_eq_zero j, T.core]

/-- The closed page is retracted onto the cut page. -/
theorem image_pageRetraction :
    pageRetraction T R '' ((⋃ j, range (K j)) ∪ {q | θ q = -1}) = cutPage θ T := by
  have hR := zero_lt_one.trans h.one_lt
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨q, hq, rfl⟩
    rcases h.radial_or_fixed hq with ⟨p, hp, rfl⟩ | ⟨hm, e⟩
    · rw [pageRetraction_radialPoint hp]
      exact h.radialPoint_mem_cutPage (le_add_of_nonneg_right
        (mul_nonneg hp.1 (div_nonneg (sub_nonneg.2 h.one_lt.le) hR.le)))
    · rw [e, cutPage_eq]
      refine ⟨hq, fun ho => hm ?_⟩
      obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 ho
      rw [Fin.fin_one_eq_zero j]
      exact ⟨p, ⟨mem_univ _, closedBall_subset_closedBall h.one_lt.le
        (ball_subset_closedBall hp.2)⟩, rfl⟩
  · rcases h.radial_or_fixed (cutPage_subset hq) with ⟨p, hp, rfl⟩ | ⟨-, e⟩
    · have h1 : 1 ≤ p.2 := by
        by_contra hlt
        exact hq.2 (radialPoint_mem_openTube_iff.2 (by
          rw [abs_of_nonneg hp.1]; exact not_le.1 hlt))
      have hc := div_pos (sub_pos.2 h.one_lt) hR
      refine ⟨radialPoint T (p.1, (p.2 - 1) / ((R - 1) / R)),
        h.radialPoint_mem_closedPage (div_nonneg (sub_nonneg.2 h1) hc.le), ?_⟩
      rw [pageRetraction_radialPoint]
      · rw [div_mul_cancel₀ _ hc.ne', add_sub_cancel]
      · refine ⟨div_nonneg (sub_nonneg.2 h1) hc.le, (div_le_iff₀ hc).2 ?_⟩
        rw [mul_div_cancel₀ _ hR.ne']
        linarith [hp.2]
    · exact ⟨q, cutPage_subset hq, e⟩

/-- The retraction is injective on the closed page. -/
theorem injOn_pageRetraction :
    InjOn (pageRetraction T R) ((⋃ j, range (K j)) ∪ {q | θ q = -1}) := by
  have hR := zero_lt_one.trans h.one_lt
  have hc := div_pos (sub_pos.2 h.one_lt) hR
  have key : ∀ p : ℝ × ℝ, p.2 ∈ Icc 0 R →
      pageRetraction T R (radialPoint T p) ∈ T 0 '' (univ ×ˢ closedBall 0 R) := fun p hp => by
    rw [pageRetraction_radialPoint hp]
    refine ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg zero_le_one (mul_nonneg hp.1 hc.le))]
    calc 1 + p.2 * ((R - 1) / R) ≤ 1 + R * ((R - 1) / R) := by gcongr; exact hp.2
      _ = R := by rw [mul_div_cancel₀ _ hR.ne']; ring
  intro q hq r hr e
  rcases h.radial_or_fixed hq with ⟨p, hp, rfl⟩ | ⟨hm, eq⟩ <;>
    rcases h.radial_or_fixed hr with ⟨u, hu, rfl⟩ | ⟨hn, er⟩
  · rw [pageRetraction_radialPoint hp, pageRetraction_radialPoint hu] at e
    obtain ⟨h1, h2⟩ := radialPoint_eq_iff.1 e
    exact radialPoint_eq_iff.2 ⟨mul_right_cancel₀ hc.ne' (add_left_cancel h1), h2⟩
  · exact absurd (er ▸ e ▸ key p hp) hn
  · exact absurd (eq ▸ e.symm ▸ key u hu) hm
  · rwa [eq, er] at e

/-- The half open collar is the cut page inside the larger tube. -/
theorem image_pageCollar {ε : ℝ} (hε : 0 < ε) :
    pageCollar T ε '' (pageRim T ×ˢ Ico 0 1) =
      T 0 '' (univ ×ˢ ball 0 (1 + ε)) ∩ cutPage θ T := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩
    obtain ⟨t, rfl⟩ := mem_pageRim_iff.1 ha
    rw [pageCollar_radialPoint]
    have h0 : 0 ≤ 1 + s * ε := add_nonneg zero_le_one (mul_nonneg hs.1 hε.le)
    refine ⟨⟨_, ⟨mem_univ _, ?_⟩, rfl⟩,
      h.radialPoint_mem_cutPage (le_add_of_nonneg_right (mul_nonneg hs.1 hε.le))⟩
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg h0]
    linarith [mul_lt_mul_of_pos_right hs.2 hε]
  · obtain ⟨⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩, hc⟩ := hq
    have hw' : ‖w‖ < 1 + ε := mem_ball_zero_iff.1 hw
    have h1 : 1 ≤ ‖w‖ := not_lt.1 fun hlt => hc.2 (T.apply_mem_openTube_iff.2 hlt)
    refine ⟨(radialPoint T (t, 1), (‖w‖ - 1) / ε), ⟨radialPoint_mem_pageRim_iff.2 rfl,
      div_nonneg (sub_nonneg.2 h1) hε.le, (div_lt_one hε).2 (by linarith)⟩, ?_⟩
    rw [pageCollar_radialPoint, div_mul_cancel₀ _ hε.ne', add_sub_cancel,
      h.exists_radialPoint (cutPage_subset hc)]

end IsPagePush

end FarFloer.LensSpace

end
