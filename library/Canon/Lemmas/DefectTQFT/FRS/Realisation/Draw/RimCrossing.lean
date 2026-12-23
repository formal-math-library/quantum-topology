/-
The crossing of a drawn network with the circle of a zone.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.DefectTQFT.FRS.Net.Ray
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentExistence
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Ring
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.StrandVelocity

/-!
# A drawn network at the circle of a zone

A drawn network meets the circle of a zone in one simple ribbon point at most, and crosses it
there transversally.  So in a thin ring around the zone it is nothing or one graph over the
radius.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.plaque_ne_of_mem_rim`: coupons avoid the circles.
* `DefectTQFT.FRS.IsDrawnAlong.eventually_exit`: the network in a thin ring.
-/

open CategoryTheory MonoidalCategory Set Metric Filter
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u

namespace DefectTQFT

/-- Rays meet every circle around their apex in finitely many points only. -/
theorem Net.finite_rays_inter_sphere {n : ℕ} (c : Net.Plane) (θ : Fin n → ℝ → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (R : ℝ) : (Net.rays c θ R ∩ sphere c ρ).Finite := by
  refine (finite_range fun j => Net.polar c ρ (θ j ρ)).subset ?_
  rintro z ⟨hz, hzρ⟩
  simp only [Net.rays, mem_insert_iff, mem_iUnion, mem_image] at hz
  rcases hz with rfl | ⟨j, σ, hσ, rfl⟩
  · exact absurd (mem_sphere.1 hzρ) (by rw [dist_self]; exact hρ.ne)
  · have h := mem_sphere.1 hzρ
    rw [Net.dist_polar, abs_of_nonneg hσ.1] at h
    exact ⟨j, by simp [h]⟩

/-- An open set of the plane inside rays is empty. -/
theorem Net.eq_empty_of_isOpen_subset_rays {n : ℕ} {c : Net.Plane} {θ : Fin n → ℝ → ℝ} {R : ℝ}
    {S : Set Net.Plane} (hS : IsOpen S) (hsub : S ⊆ Net.rays c θ R) : S = ∅ := by
  by_contra hne
  obtain ⟨y, hy, hyc⟩ : ∃ y ∈ S, y ≠ c := by
    by_contra h
    push Not at h
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hne
    have heq : S = {c} := Subset.antisymm (fun z hz => h z hz) fun z hz => by
      rw [mem_singleton_iff.1 hz, ← h y hy]; exact hy
    exact not_isOpen_singleton c (heq ▸ hS)
  obtain ⟨t, ht⟩ := Net.exists_polar_eq c y
  have hρ : 0 < dist y c := dist_pos.2 hyc
  have hev : ∀ᶠ u in 𝓝 t, Net.polar c (dist y c) u ∈ S :=
    (show Continuous fun u => Net.polar c (dist y c) u by fun_prop).continuousAt.eventually_mem
      (hS.mem_nhds (by rw [ht]; exact hy))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.eventually_nhds_iff.1 hev
  have hpi := Real.pi_pos
  set δ' := min δ Real.pi with hδ'
  refine ((Ioo_infinite (show t < t + δ' by linarith [lt_min hδ hpi])).image ?_).not_finite
    ((Net.finite_rays_inter_sphere c θ hρ R).subset
      (show (fun u => Net.polar c (dist y c) u) '' Ioo t (t + δ') ⊆ _ from ?_))
  · intro u hu v hv e
    obtain ⟨k, hk⟩ := Net.dir_eq_dir_iff.1
      (smul_right_injective Net.Plane hρ.ne' (add_left_cancel (a := c) e))
    rcases lt_trichotomy k 0 with hneg | rfl | hpos
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith [hu.1, hu.2, hv.1, hv.2, min_le_right δ Real.pi]
    · simpa using hk.symm
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hpos
      nlinarith [hu.1, hu.2, hv.1, hv.2, min_le_right δ Real.pi]
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨hsub (hδsub ?_), mem_sphere.2 (by rw [Net.dist_polar, abs_of_pos hρ])⟩
    rw [Real.dist_eq, abs_of_pos (by linarith [hu.1])]
    linarith [hu.2, min_le_left δ Real.pi]

namespace FRS.IsDrawnAlong

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K : Network X}
  (hK : IsDrawnAlong P G V E disc K) {b : X.Bulk}

/-- The points of the circle of a zone lie in no open zone. -/
theorem _root_.DefectTQFT.FRS.Model.notMem_zones_of_mem_rim (P : Model D) {x : X.carrier}
    (hx : x ∈ (P.zone b).rim) : x ∉ ⋃ b, (P.zone b).openPart := by
  intro h
  obtain ⟨b', hb'⟩ := mem_iUnion.1 h
  rcases eq_or_ne b' b with rfl | hne
  · exact (mem_ball.1 hb'.2).ne (mem_sphere.1 hx.2)
  · exact Set.disjoint_left.1 (P.zone_disjoint b' b hne)
      ((P.zone b').openPart_subset_carrier hb') ((P.zone b).rim_subset_carrier hx)

include hK

/-- Outside the fixed part the ribbons are in the slice, framed vertically. -/
theorem slice_framing {r : Fin K.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hd : 1 / 2 ≤ P.depth (K.strand r s).1) (hZ : (K.strand r s).1 ∉ ⋃ b, (P.zone b).openPart) :
    (K.strand r s).2 = 0 ∧ K.framing r s = (0, 1) :=
  ⟨hK.planar.slice r s hs (P.mem_reach_compl_zones hd hZ),
    hK.planar.framing r s hs (P.mem_reach_compl_zones hd hZ)⟩

/-- Outside the zones and beyond the collar the ribbons carry the algebra. -/
theorem colour_eq {r : Fin K.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hd : 1 < P.depth (K.strand r s).1) (hZ : (K.strand r s).1 ∉ ⋃ b, (P.zone b).openPart) :
    K.colouring.ribbon r = A :=
  hK.planar.inner r s hs (P.mem_reach_compl_zones (by linarith) hZ) hd

/-- **Coupons avoid the circles of the zones.** -/
theorem plaque_ne_of_mem_rim {x : X.carrier} (hx : x ∈ (P.zone b).rim)
    (c : Fin K.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) :
    K.plaque c q ≠ x := by
  intro hqx
  obtain ⟨F, θ, hFc, hFp, hstar, -, -⟩ := (hK.zone_exit b).2.crossing x
    ⟨Or.inl (mem_iUnion.2 ⟨c, q, hq, hqx⟩), hx⟩
  have hqF : K.plaque c q ∈ F.openPart := by
    rw [hqx, ← hFp]
    exact F.centrePt_mem_openPart
  obtain ⟨T, hT, hTeq⟩ :=
    continuousOn_iff'.1 (K.plaque_contMDiffOn c).continuousOn F.openPart F.isOpen_openPart
  set Q := T ∩ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) with hQ
  have hQo : IsOpen Q := hT.inter (isOpen_Ioo.prod isOpen_Ioo)
  have hQsq : Q ⊆ RibbonGraphB.unitSquare := fun u hu =>
    ⟨Ioo_subset_Icc_self hu.2.1, Ioo_subset_Icc_self hu.2.2⟩
  have hQF : ∀ u ∈ Q, K.plaque c u ∈ F.openPart := fun u hu =>
    ((Set.ext_iff.1 hTeq u).2 ⟨hu.1, hQsq hu⟩).1
  have hQne : Q.Nonempty := by
    have hcl : q ∈ closure (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
      rw [closure_prod_eq, closure_Ioo zero_ne_one]
      exact hq
    exact mem_closure_iff.1 hcl T hT ((Set.ext_iff.1 hTeq q).1 ⟨hqF, hq⟩).1
  have hopen : IsOpen ((fun u => F.coord (K.plaque c u)) '' Q) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) hQo
      (F.continuousOn_coord.comp ((K.plaque_contMDiffOn c).continuousOn.mono hQsq)
        fun u hu => F.openPart_subset_carrier (hQF u hu)) fun u hu u' hu' e => ?_
    exact (K.plaque_injective c c u (hQsq hu) u' (hQsq hu') (F.coord.injOn
      (by rw [F.coord_source]; exact (hQF u hu).1) (by rw [F.coord_source]; exact (hQF u' hu').1)
      e)).2
  refine (hQne.image _).ne_empty (Net.eq_empty_of_isOpen_subset_rays (c := F.centre) (θ := θ)
    (R := F.radius) hopen ?_)
  rintro _ ⟨u, hu, rfl⟩
  exact (hstar.mem_iff (F.openPart_subset_carrier (hQF u hu))).1
    (Or.inl (mem_iUnion.2 ⟨c, u, hQsq hu, rfl⟩))

/-- Ribbons do not end on the circles of the zones. -/
theorem strand_level_notMem_rim (r : Fin K.graph.ribbons) (e : Bool) :
    (K.strand r (RibbonGraphB.level e)).1 ∉ (P.zone b).rim := by
  intro hx
  by_cases hfree : K.graph.IsFree (r, e)
  · rcases hK.free_end (r, e) hfree with h | h
    · have h1 := P.one_lt_depth_of_mem_zone ((P.zone b).rim_subset_carrier hx)
      have h2 : P.depth (K.strand r (RibbonGraphB.level e)).1 < 1 / 2 := h
      linarith
    · exact P.notMem_zones_of_mem_rim hx h
  · obtain ⟨c, q, hq, he⟩ := K.exists_plaque_eq_of_not_isFree hfree
    exact hK.plaque_ne_of_mem_rim hx c hq (congrArg Prod.fst he).symm

/-- **The network in a thin ring.** It is empty, or one graph over the radius, carrying the algebra
in the slice and run through in one direction. -/
theorem eventually_exit (b : X.Bulk) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    Disjoint K.trace (P.ring b (Icc (P.zone b).radius ((P.zone b).radius + δ))) ∨
    ∃ (φ : ℝ → ℝ) (dir : ℝ), (dir = 1 ∨ dir = -1) ∧
      ContDiffOn ℝ ∞ φ (Icc (P.zone b).radius ((P.zone b).radius + δ)) ∧
      K.trace ∩ P.ring b (Icc (P.zone b).radius ((P.zone b).radius + δ)) =
        (fun ρ => (P.zone b).coord.symm (Net.polar (P.zone b).centre ρ (φ ρ))) ''
          Icc (P.zone b).radius ((P.zone b).radius + δ) ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
        (K.strand r s).1 ∈ P.ring b (Icc (P.zone b).radius ((P.zone b).radius + δ)) →
          (K.strand r s).2 = 0 ∧ K.framing r s = (0, 1) ∧ K.colouring.ribbon r = A ∧
          s ∈ Ioo (0 : ℝ) 1 ∧ 0 < dir * derivWithin
            (fun s => dist ((P.zone b).coord (K.strand r s).1) (P.zone b).centre) (Icc 0 1) s := by
  classical
  set Z := P.zone b with hZdef
  have hcover : ∀ U : Set X.carrier, Z.rim ⊆ U → Z.carrier ⊆ U ∪ Z.openPart := fun U hU x hx => by
    rw [← Z.openPart_union_rim] at hx
    exact hx.symm.imp (fun h => hU h) id
  have hring : ∀ {δ : ℝ} {x : X.carrier}, x ∈ P.ring b (Icc Z.radius (Z.radius + δ)) →
      x ∉ Z.openPart := fun {δ x} hx h => not_lt.2 hx.2.1 (mem_ball.1 h.2)
  rcases (K.trace ∩ Z.rim).eq_empty_or_nonempty with hempty | ⟨p, hpT, hpR⟩
  · filter_upwards [P.eventually_ring b (U := K.traceᶜ ∪ Z.openPart)
      ((K.isCompact_trace.isClosed.isOpen_compl).union Z.isOpen_openPart)
      (hcover _ fun x hx hT => (Set.eq_empty_iff_forall_notMem.1 hempty x) ⟨hT, hx⟩)] with δ hδ
    refine Or.inl (Set.disjoint_left.2 fun x hT hx => ?_)
    rcases hδ.2 (P.ring_mono Icc_subset_Iic_self hx) with h | h
    exacts [h hT, hring hx h]
  obtain ⟨r₀, s₀, hs₀, hxs₀⟩ : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, (K.strand r s).1 = p := by
    rcases hpT with h | h
    · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 h
      exact absurd e (hK.plaque_ne_of_mem_rim hpR c hq)
    · obtain ⟨r, s, hs, e⟩ := mem_iUnion.1 h
      exact ⟨r, s, hs, e⟩
  set x : ℝ → X.carrier := fun u => (K.strand r₀ u).1 with hxdef
  have hx0 : x s₀ = p := hxs₀
  have hs₀' : s₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hs₀.1 fun e => hK.strand_level_notMem_rim r₀ false
      (show (K.strand r₀ 0).1 ∈ _ from e ▸ hxs₀ ▸ hpR),
      lt_of_le_of_ne hs₀.2 fun e => hK.strand_level_notMem_rim r₀ true
        (show (K.strand r₀ 1).1 ∈ _ from e ▸ hxs₀ ▸ hpR)⟩
  have hn : Icc (0 : ℝ) 1 ∈ 𝓝 s₀ := Icc_mem_nhds hs₀'.1 hs₀'.2
  -- a neighbourhood of the point beyond the collar and apart from the other zones
  set W₀ : Set X.carrier := ({y | 1 < P.depth y} ∩ Z.chart.source) ∩
    ⋂ b' ∈ {b' | b' ≠ b}, (P.zone b').carrierᶜ with hW₀
  have hW₀o : IsOpen W₀ := ((isOpen_lt continuous_const P.continuous_depth).inter
    Z.chart.open_source).inter ((Set.toFinite _).isOpen_biInter fun b' _ =>
      (P.zone b').isClosed_carrier.isOpen_compl)
  have hpW₀ : p ∈ W₀ := ⟨⟨P.one_lt_depth_of_mem_zone (Z.rim_subset_carrier hpR), hpR.1⟩,
    mem_iInter₂.2 fun b' hb' h =>
      Set.disjoint_left.1 (P.zone_disjoint b' b hb') h (Z.rim_subset_carrier hpR)⟩
  have hoff : ∀ y ∈ W₀, Z.radius ≤ dist (Z.coord y) Z.centre →
      y ∉ ⋃ b, (P.zone b).openPart := by
    intro y hy hd h
    obtain ⟨b', hb'⟩ := mem_iUnion.1 h
    rcases eq_or_ne b' b with rfl | hne
    · exact not_lt.2 hd (mem_ball.1 hb'.2)
    · exact mem_iInter₂.1 hy.2 b' hne ((P.zone b').openPart_subset_carrier hb')
  have hflat : ∀ ρ, ∀ u ∈ Icc (0 : ℝ) 1, (K.strand ρ u).1 = p → (K.strand ρ u).2 = 0 :=
    fun ρ u hu e => (hK.slice_framing hu
      (by rw [e]; linarith [P.one_lt_depth_of_mem_zone (Z.rim_subset_carrier hpR)])
      (by rw [e]; exact P.notMem_zones_of_mem_rim hpR)).1
  have hnear : ∀ {η : ℝ}, 0 < η → ∃ U : Set X.carrier, IsOpen U ∧ p ∈ U ∧
      K.trace ∩ U ⊆ x '' (Ioo (s₀ - η) (s₀ + η) ∩ Icc 0 1) := fun hη => by
    obtain ⟨U, hU, hpU, hsub⟩ := K.exists_isOpen_trace_subset (r := r₀) hs₀ hη
      (fun ρ u hu e => hflat ρ u hu (e.trans hxs₀))
      (fun c q hq => by rw [hxs₀]; exact hK.plaque_ne_of_mem_rim hpR c hq)
    exact ⟨U, hU, hxs₀ ▸ hpU, hsub⟩
  -- the star at the point
  obtain ⟨F, θ, hFc, hFp, hstar, hout, hin⟩ := (hK.zone_exit b).2.crossing p ⟨hpT, hpR⟩
  have hFcoord : F.coord = Z.coord := by rw [Net.Disc.coord, Net.Disc.coord, hFc]
  have hFcentre : F.centre = Z.coord p := by rw [← F.coord_centrePt, hFp, hFcoord]
  set n := Z.coord p - Z.centre with hndef
  have hnorm : ‖n‖ = Z.radius := by rw [hndef, ← dist_eq_norm]; exact mem_sphere.1 hpR.2
  -- the ribbon is in the slice at times arbitrarily near
  have hfreq : ∃ᶠ u in 𝓝[Icc 0 1 \ {s₀}] s₀, (K.strand r₀ u).2 = 0 := by
    rw [Filter.frequently_iff]
    intro S hS
    obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhdsWithin_iff.1 hS
    obtain ⟨U, hU, hpU, hUsub⟩ := hnear hη
    have h0 : F.rayCurve θ 0 0 = p := by
      rw [← hFp, Net.Disc.rayCurve, Net.polar_zero, Net.Disc.centrePt]
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), F.rayCurve θ 0 ρ ∈ U ∩ W₀ ∧ ρ ∈ Icc 0 F.radius ∧
        0 < ⟪Net.dir (θ 0 ρ), n⟫ ∧ 0 < ρ := by
      have hIoc : Ioc 0 F.radius ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT F.radius_pos
      have hc := (hstar.continuousOn_rayCurve 0 0 (left_mem_Icc.2 F.radius_pos.le)).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset hIoc Ioc_subset_Icc_self))
      have hc' : ContinuousAt (fun ρ => ⟪Net.dir (θ 0 ρ), n⟫) 0 :=
        (((Net.continuous_dir.comp (hstar.continuous 0)).inner continuous_const)).continuousAt
      filter_upwards [hc.eventually ((hU.inter hW₀o).mem_nhds (by rw [h0]; exact ⟨hpU, hpW₀⟩)),
        hIoc, (hc'.eventually_mem (Ioi_mem_nhds hout)).filter_mono nhdsWithin_le_nhds] with ρ a b' c
      exact ⟨a, Ioc_subset_Icc_self b', c, b'.1⟩
    obtain ⟨ρ, ⟨hρU, hρW⟩, hρI, hρn, hρ0⟩ := h1.exists
    obtain ⟨u, ⟨huη, huI⟩, hux⟩ := hUsub ⟨(hstar.rayCurve_mem hρI).1, hρU⟩
    have hcoord : Z.coord (x u) = Z.coord p + ρ • Net.dir (θ 0 ρ) := by
      rw [hux, ← hFcoord, hstar.coord_rayCurve hρI, Net.polar, hFcentre, hFcoord]
    have hfar : Z.radius < dist (Z.coord (x u)) Z.centre := by
      rw [hcoord, dist_eq_norm, ← hnorm,
        show Z.coord p + ρ • Net.dir (θ 0 ρ) - Z.centre = n + ρ • Net.dir (θ 0 ρ) by
          rw [hndef]; abel]
      refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul, Net.norm_dir]
      have : 0 < ρ * ⟪Net.dir (θ 0 ρ), n⟫ := mul_pos hρ0 hρn
      nlinarith [sq_nonneg (‖ρ‖ * 1)]
    have hne : u ≠ s₀ := fun e => hfar.ne' (by rw [e, hx0]; exact mem_sphere.1 hpR.2)
    have huW : x u ∈ W₀ := hux ▸ hρW
    refine ⟨u, hηsub ⟨?_, huI, hne⟩, (hK.slice_framing huI ?_ (hoff _ huW hfar.le)).1⟩
    · rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [huη.1], by linarith [huη.2]⟩
    · linarith [show 1 < P.depth (K.strand r₀ u).1 from huW.1.1]
  -- the coordinates of the ribbon
  set z : ℝ → Net.Plane := fun u => Z.coord (x u) with hzdef
  have hxsrc : ∀ᶠ u in 𝓝 s₀, x u ∈ W₀ :=
    ((K.continuousOn_fst_strand r₀).continuousAt hn).eventually_mem
      (hW₀o.mem_nhds (show x s₀ ∈ W₀ from hx0.symm ▸ hpW₀))
  have hzs : ∀ u, u ∈ Ioo (0 : ℝ) 1 → x u ∈ Z.chart.source → ContDiffAt ℝ ∞ z u := fun u hu hu' =>
    ((Z.chart.contMDiffAt_extend Z.chart_mem hu').comp u
      ((K.contMDiffOn_fst_strand r₀).contMDiffAt (Icc_mem_nhds hu.1 hu.2))).contDiffAt
  set w := deriv z s₀ with hwdef
  have hw : w ≠ 0 := Z.deriv_coord_comp_ne_zero hs₀' (K.contMDiffOn_fst_strand r₀)
    (show x s₀ ∈ _ from hx0.symm ▸ hpR.1)
    (K.mfderivWithin_fst_strand_ne_zero r₀ hs₀ (hflat r₀ s₀ hs₀ hxs₀) hfreq)
  have hz0 : z s₀ = Z.coord p := congrArg Z.coord hx0
  have hzd : HasDerivAt z w s₀ :=
    ((hzs s₀ hs₀' (hx0.symm ▸ hpR.1)).differentiableAt (by simp)).hasDerivAt
  -- transversality
  set m := min ⟪Net.dir (θ 0 0), n⟫ (-⟪Net.dir (θ 1 0), n⟫) / 2 with hmdef
  have hm : 0 < m := half_pos (lt_min hout (neg_pos.2 hin))
  have hwn : ⟪w, n⟫ ≠ 0 := by
    have hθ : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ j, m ≤ |⟪Net.dir (θ j ρ), n⟫| := eventually_all.2 fun j => by
      have hc : ContinuousAt (fun ρ => |⟪Net.dir (θ j ρ), n⟫|) 0 :=
        ((Net.continuous_dir.comp (hstar.continuous j)).inner continuous_const).abs.continuousAt
      refine (hc.eventually_mem (Ioi_mem_nhds (?_ : m < _))).mono fun ρ h => le_of_lt h
      fin_cases j
      · exact lt_of_lt_of_le (lt_of_lt_of_le (half_lt_self (lt_min hout (neg_pos.2 hin)))
          (min_le_left _ _)) (le_abs_self _)
      · exact lt_of_lt_of_le (lt_of_lt_of_le (half_lt_self (lt_min hout (neg_pos.2 hin)))
          (min_le_right _ _)) (neg_le_abs _)
    have hxF : ∀ᶠ u in 𝓝 s₀, x u ∈ F.openPart :=
      ((K.continuousOn_fst_strand r₀).continuousAt hn).eventually_mem
        (F.isOpen_openPart.mem_nhds
          (show x s₀ ∈ _ by rw [hx0, ← hFp]; exact F.centrePt_mem_openPart))
    have hdist : Tendsto (fun u => ‖z u - z s₀‖) (𝓝 s₀) (𝓝 0) := by
      simpa using (hzd.continuousAt.sub (continuousAt_const (y := z s₀))).norm.tendsto
    have hev : ∀ᶠ u in 𝓝[≠] s₀, m * ‖slope z s₀ u‖ ≤ |⟪slope z s₀ u, n⟫| := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [hxF, hdist.eventually hθ, hn] with u hu hθu hu01
      have hray := (hstar.mem_iff (F.openPart_subset_carrier hu)).1
        (Or.inr (mem_iUnion.2 ⟨r₀, u, hu01, rfl⟩))
      rw [hFcoord, hFcentre, ← hz0] at hray
      have hΔ : m * ‖z u - z s₀‖ ≤ |⟪z u - z s₀, n⟫| := by
        simp only [Net.rays, mem_insert_iff, mem_iUnion, mem_image] at hray
        rcases hray with h | ⟨j, ρ, hρ, h⟩
        · rw [show z u = z s₀ from h]; simp
        · have hd : z u - z s₀ = ρ • Net.dir (θ j ρ) := by
            rw [show z u = Net.polar (z s₀) ρ (θ j ρ) from h.symm, Net.polar, add_sub_cancel_left]
          have hnρ : ‖z u - z s₀‖ = ρ := by
            rw [hd, norm_smul, Net.norm_dir, Real.norm_eq_abs, abs_of_nonneg hρ.1, mul_one]
          rw [hnρ, hd, real_inner_smul_left, abs_mul, abs_of_nonneg hρ.1, mul_comm m]
          exact mul_le_mul_of_nonneg_left (hnρ ▸ hθu j) hρ.1
      rw [slope, vsub_eq_sub, norm_smul, real_inner_smul_left, abs_mul, Real.norm_eq_abs]
      calc m * (|(u - s₀)⁻¹| * ‖z u - z s₀‖) = |(u - s₀)⁻¹| * (m * ‖z u - z s₀‖) := by ring
        _ ≤ |(u - s₀)⁻¹| * |⟪z u - z s₀, n⟫| := mul_le_mul_of_nonneg_left hΔ (abs_nonneg _)
    have hsl := hasDerivAt_iff_tendsto_slope.1 hzd
    have hlim : m * ‖w‖ ≤ |⟪w, n⟫| := le_of_tendsto_of_tendsto (hsl.norm.const_mul m)
      ((hsl.inner tendsto_const_nhds).abs) hev
    intro h
    rw [h, abs_zero] at hlim
    exact absurd hlim (not_le.2 (mul_pos hm (norm_pos_iff.2 hw)))
  -- the radius along the ribbon
  set R : ℝ → ℝ := fun u => dist (z u) Z.centre with hRdef
  have hn0 : n ≠ 0 := norm_pos_iff.1 (hnorm ▸ Z.radius_pos)
  obtain ⟨α, hα, hαdir⟩ := Net.exists_smooth_angle hn0
  have hgood : ∀ᶠ u in 𝓝 s₀, u ∈ Ioo (0 : ℝ) 1 ∧ x u ∈ W₀ ∧ z u ≠ Z.centre ∧
      ContDiffAt ℝ ∞ α (z u - Z.centre) ∧
      ‖z u - Z.centre‖ • Net.dir (α (z u - Z.centre)) = z u - Z.centre := by
    have hc : Tendsto (fun u => z u - Z.centre) (𝓝 s₀) (𝓝 n) := by
      have := hzd.continuousAt.sub (continuousAt_const (y := Z.centre))
      rwa [ContinuousAt, Pi.sub_apply, hz0] at this
    filter_upwards [isOpen_Ioo.mem_nhds hs₀', hxsrc,
      hc.eventually (eventually_ne_nhds hn0), hc.eventually hα, hc.eventually hαdir]
      with u a b' c d e
    exact ⟨a, b', sub_ne_zero.1 c, d, e⟩
  obtain ⟨η₀, hη₀, hη₀sub⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  have hRs : ∀ u ∈ ball s₀ η₀, ContDiffAt ℝ ∞ R u := fun u hu => by
    obtain ⟨hu1, hu2, hu3, -, -⟩ := hη₀sub u hu
    simp only [hRdef, dist_eq_norm]
    exact (contDiffAt_norm ℝ (sub_ne_zero.2 hu3)).comp (f := fun v => z v - Z.centre) u
      ((hzs u hu1 hu2.1.2).sub contDiffAt_const)
  have hR0 : R s₀ = Z.radius := by
    show dist (z s₀) Z.centre = _
    rw [hz0]
    exact mem_sphere.1 hpR.2
  have hRd := ((hRs s₀ (mem_ball_self hη₀)).differentiableAt (by simp)).hasDerivAt
  have hR' : deriv R s₀ ≠ 0 := by
    have h1 := hRd.mul hRd
    have h2 := (hzd.sub_const Z.centre).norm_sq
    have heq : (R * R) = fun u => ‖z u - Z.centre‖ ^ 2 := funext fun u => by
      simp [hRdef, dist_eq_norm, sq]
    rw [heq] at h1
    have h := h1.unique h2
    rw [hR0, hz0, ← hndef, real_inner_comm] at h
    intro h0
    rw [h0] at h
    exact hwn (by linarith)
  obtain ⟨dir, hdir, hdirpos⟩ : ∃ dir : ℝ, (dir = 1 ∨ dir = -1) ∧ 0 < dir * deriv R s₀ :=
    (lt_or_gt_of_ne hR').elim (fun h => ⟨-1, Or.inr rfl, by linarith⟩)
      fun h => ⟨1, Or.inl rfl, by linarith⟩
  set e₀ := (hRs s₀ (mem_ball_self hη₀)).toOpenPartialHomeomorph R (hRd.hasFDerivAt_equiv hR')
    (by simp) with he₀
  have he₀s : s₀ ∈ e₀.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have he₀R : ⇑e₀ = R := rfl
  have hpos : ∀ᶠ u in 𝓝 s₀, u ∈ ball s₀ η₀ ∧ u ∈ e₀.source ∧ 0 < dir * deriv R u := by
    have hc : ContinuousOn (deriv R) (ball s₀ η₀) :=
      ContDiffOn.continuousOn_deriv_of_isOpen (fun u hu => (hRs u hu).contDiffWithinAt)
        isOpen_ball (by simp)
    filter_upwards [ball_mem_nhds _ hη₀, e₀.open_source.mem_nhds he₀s,
      ((continuousAt_const (y := dir)).mul (hc.continuousAt (ball_mem_nhds _ hη₀))).eventually_mem
        (Ioi_mem_nhds hdirpos)] with u a b' c
    exact ⟨a, b', c⟩
  obtain ⟨η, hη, hηsub⟩ := Metric.eventually_nhds_iff_ball.1 hpos
  set e := e₀.restrOpen (ball s₀ η) isOpen_ball with hedef
  have hes : ∀ {u}, u ∈ ball s₀ η → u ∈ e.source := fun {u} hu =>
    ⟨(hηsub u hu).2.1, hu⟩
  have heR : ∀ u, e u = R u := fun u => congrFun he₀R u
  have hrT : Z.radius ∈ e.target := by
    have := e.map_source (hes (mem_ball_self hη))
    rwa [heR, hR0] at this
  obtain ⟨δ₀, hδ₀, hδ₀sub⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds hrT)
  obtain ⟨U, hU, hpU, hUsub⟩ := hnear hη
  have hrim : Z.rim ⊆ (U ∩ W₀) ∪ K.traceᶜ := fun y hy => by
    by_cases hyT : y ∈ K.trace
    · exact Or.inl ((hK.zone_exit b).1 ⟨hyT, hy⟩ ⟨hpT, hpR⟩ ▸ ⟨hpU, hpW₀⟩)
    · exact Or.inr hyT
  filter_upwards [P.eventually_ring b
    (((hU.inter hW₀o).union K.isCompact_trace.isClosed.isOpen_compl).union Z.isOpen_openPart)
    (hcover _ hrim), Ioo_mem_nhdsGT hδ₀] with δ hδ hδsmall
  refine Or.inr ⟨fun ρ => α (z (e.symm ρ) - Z.centre), dir, hdir, ?_, ?_, ?_⟩
  all_goals
    have htarget : ∀ ρ ∈ Icc Z.radius (Z.radius + δ), ρ ∈ e.target := fun ρ hρ => hδ₀sub (by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hρ.1])]
      linarith [hρ.2, hδsmall.2])
    have hsrc : ∀ ρ ∈ Icc Z.radius (Z.radius + δ), e.symm ρ ∈ ball s₀ η ∧ R (e.symm ρ) = ρ :=
      fun ρ hρ => ⟨(e.map_target (htarget ρ hρ)).2,
        (heR _).symm.trans (e.right_inv (htarget ρ hρ))⟩
    have hkey : ∀ y ∈ K.trace, y ∈ P.ring b (Icc Z.radius (Z.radius + δ)) →
        y ∈ W₀ ∧ ∃ u ∈ ball s₀ η, x u = y := fun y hyT hy => by
      rcases hδ.2 (P.ring_mono Icc_subset_Iic_self hy) with (h | h) | h
      · obtain ⟨u, ⟨hu, -⟩, hux⟩ := hUsub ⟨hyT, h.1⟩
        refine ⟨h.2, u, ?_, hux⟩
        rw [mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · exact absurd hyT h
      · exact absurd h (hring hy)
    have hpol : ∀ ρ ∈ Icc Z.radius (Z.radius + δ),
        Net.polar Z.centre ρ (α (z (e.symm ρ) - Z.centre)) = z (e.symm ρ) := fun ρ hρ => by
      obtain ⟨hu, hRu⟩ := hsrc ρ hρ
      obtain ⟨-, -, -, -, hdirα⟩ := hη₀sub _ (hηsub _ hu).1
      have hρn : ρ = ‖z (e.symm ρ) - Z.centre‖ := hRu.symm.trans (dist_eq_norm _ _)
      refine (congrArg (fun r => Z.centre + r • Net.dir (α (z (e.symm ρ) - Z.centre))) hρn).trans ?_
      simp only [hdirα, add_sub_cancel]
  · intro ρ hρ
    obtain ⟨hu, -⟩ := hsrc ρ hρ
    obtain ⟨h01, hW, -, hαu, -⟩ := hη₀sub _ (hηsub _ hu).1
    have hsym : ContDiffAt ℝ ∞ e.symm ρ := e.contDiffAt_symm_deriv
      (f₀' := deriv R (e.symm ρ)) (fun h => by
        have := (hηsub _ hu).2.2
        simp [h] at this) (htarget ρ hρ)
      (((hRs _ (hηsub _ hu).1).differentiableAt (by simp)).hasDerivAt)
      (hRs _ (hηsub _ hu).1)
    exact (hαu.comp ρ (((hzs _ h01 hW.1.2).comp ρ hsym).sub contDiffAt_const)).contDiffWithinAt
  · ext y
    constructor
    · rintro ⟨hyT, hy⟩
      obtain ⟨-, u, hu, rfl⟩ := hkey y hyT hy
      refine ⟨R u, hy.2, ?_⟩
      have hinv : e.symm (R u) = u := by rw [← heR u]; exact e.left_inv (hes hu)
      show Z.coord.symm (Net.polar Z.centre (R u) (α (z (e.symm (R u)) - Z.centre))) = x u
      rw [hpol _ hy.2, hinv]
      exact Z.coord.left_inv (by rw [Z.coord_source]; exact hy.1)
    · rintro ⟨ρ, hρ, rfl⟩
      obtain ⟨hu, hRu⟩ := hsrc ρ hρ
      obtain ⟨h01, hW, -, -, -⟩ := hη₀sub _ (hηsub _ hu).1
      show Z.coord.symm (Net.polar Z.centre ρ (α (z (e.symm ρ) - Z.centre))) ∈ _
      rw [hpol ρ hρ, show Z.coord.symm (z (e.symm ρ)) = x (e.symm ρ) from
        Z.coord.left_inv (by rw [Z.coord_source]; exact hW.1.2)]
      refine ⟨Or.inr (mem_iUnion.2 ⟨r₀, _, Ioo_subset_Icc_self h01, rfl⟩), hW.1.2, ?_⟩
      show R (e.symm ρ) ∈ Icc _ _
      rw [hRu]
      exact hρ
  · intro r s hs hy
    obtain ⟨hyW, u, hu, hux⟩ := hkey _ (Or.inr (mem_iUnion.2 ⟨r, s, hs, rfl⟩)) hy
    obtain ⟨h01, hW, -, -, -⟩ := hη₀sub _ (hηsub _ hu).1
    have hZ := hoff _ hyW hy.2.1
    have hd : 1 < P.depth (K.strand r s).1 := hyW.1.1
    obtain ⟨ht, hfr⟩ := hK.slice_framing hs (by linarith) hZ
    have ht₀ : (K.strand r₀ u).2 = 0 := (hK.slice_framing (Ioo_subset_Icc_self h01)
      (by rw [show (K.strand r₀ u).1 = (K.strand r s).1 from hux]; linarith)
      (by rw [show (K.strand r₀ u).1 = (K.strand r s).1 from hux]; exact hZ)).1
    obtain ⟨rfl, rfl⟩ := K.strand_injective r r₀ s hs u (Ioo_subset_Icc_self h01)
      (Prod.ext hux.symm (ht.trans ht₀.symm))
    refine ⟨ht, hfr, hK.colour_eq hs hd hZ, h01, ?_⟩
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds h01.1 h01.2)]
    exact (hηsub _ hu).2.2

end FRS.IsDrawnAlong

end DefectTQFT

end
