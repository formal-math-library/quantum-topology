/-
Drawn networks in a model with a squeezed zone.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.ShrinkMotion
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Drawn

/-!
# Drawn networks after squeezing a zone

A network drawn along a divided net is carried by the squeeze of a zone to one drawn along the
same net, with the same discs, in the squeezed model.

## Main results

* `DefectTQFT.FRS.Model.IsShrinking.isDrawnAlong`: the moved network is drawn.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Metric DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Model

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  (P : Model D)

/-- The region over the complement of the zones: depth at least `1 / 2`, outside the zones. -/
theorem mem_reach_compl_zones_iff {x : X.carrier} :
    x ∈ P.reach (⋃ b, (P.zone b).openPart)ᶜ ↔
      1 / 2 ≤ P.depth x ∧ x ∉ ⋃ b, (P.zone b).openPart := by
  have hfix : ∀ z ∈ ⋃ b, (P.zone b).openPart, P.push z = z := fun z hz => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 hz
    exact P.push_zone b z ((P.zone b).openPart_subset_carrier hb)
  constructor
  · rintro (⟨z, hz, rfl⟩ | ⟨h1, h2, -⟩)
    · refine ⟨(by norm_num : (1 : ℝ) / 2 ≤ 1).trans (P.one_le_depth_push z), fun hU => hz ?_⟩
      exact P.injective_push (hfix _ hU) ▸ hU
    · exact ⟨h1, fun hU => h2.not_ge (hfix x hU ▸ P.one_le_depth_push x)⟩
  · rintro ⟨h1, h2⟩
    rcases lt_or_ge (P.depth x) 1 with hlt | hge
    · refine Or.inr ⟨h1, hlt, fun hU => ?_⟩
      obtain ⟨b, hb⟩ := mem_iUnion.1 hU
      exact disjoint_left.1 ModelWithCorners.disjoint_interior_boundary
        (P.zone_interior b ((P.zone b).openPart_subset_carrier hb)) (P.proj_mem_boundary hlt.le)
    · obtain ⟨z, rfl⟩ : x ∈ range P.push := by rw [P.range_push]; exact hge
      exact Or.inl ⟨z, fun hU => h2 ((hfix z hU).symm ▸ hU), rfl⟩

/-- The pushed set without the zones. -/
theorem mem_push_image_sdiff_zones_iff {S : Set X.carrier} {x : X.carrier} :
    x ∈ P.push '' (S \ ⋃ b, (P.zone b).openPart) ↔
      x ∈ P.push '' S ∧ x ∉ ⋃ b, (P.zone b).openPart := by
  have hfix : ∀ z ∈ ⋃ b, (P.zone b).openPart, P.push z = z := fun z hz => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 hz
    exact P.push_zone b z ((P.zone b).openPart_subset_carrier hb)
  constructor
  · rintro ⟨z, ⟨hzS, hzU⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hzS, fun hU => hzU (P.injective_push (hfix _ hU) ▸ hU)⟩
  · rintro ⟨⟨z, hzS, rfl⟩, hU⟩
    exact ⟨z, ⟨hzS, fun hzU => hU ((hfix z hzU).symm ▸ hzU)⟩, rfl⟩

variable {P} {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K : Network X}

/-- The insertions are among the vertices. -/
theorem _root_.DefectTQFT.FRS.IsDrawnAlong.bulkPt_mem (hK : IsDrawnAlong P G V E disc K)
    (b : X.Bulk) : X.bulkPt b ∈ V :=
  hK.division.marks (Or.inl (mem_range_self b))

/-- The points of the radii of the disc around an insertion, in the coordinates of the zone. -/
theorem _root_.DefectTQFT.FRS.IsDrawnAlong.symm_polar_mem (hK : IsDrawnAlong P G V E disc K)
    (b : X.Bulk) {ρ : ℝ} (hρ : ρ ∈ Icc 0 (disc (X.bulkPt b)).radius) (t : ℝ) :
    (P.zone b).coord.symm (Net.polar (P.zone b).centre ρ t) ∈ (disc (X.bulkPt b)).carrier ∧
      (P.zone b).coord ((P.zone b).coord.symm (Net.polar (P.zone b).centre ρ t)) =
        Net.polar (P.zone b).centre ρ t := by
  set W := disc (X.bulkPt b)
  obtain ⟨hchart, hcen⟩ := hK.zone_chart b
  have hcoord : (P.zone b).coord = W.coord := by unfold Net.Disc.coord; rw [hchart]
  have hW : W.radius < W.centre 0 := W.centred.resolve_left fun h0 => by
    have hb : (𝓡∂ 2).IsBoundaryPoint W.centrePt := W.isBoundaryPoint_centrePt_iff.2 h0
    rw [hK.centre _ (Or.inl (hK.bulkPt_mem b))] at hb
    exact disjoint_left.1 ModelWithCorners.disjoint_interior_boundary
      (P.zone_interior b ((P.zone b).openPart_subset_carrier (P.bulkPt_mem_zone b))) hb
  rw [hcoord, ← hcen]
  set z := Net.polar W.centre ρ t
  have hz : z ∈ closedBall W.centre W.radius := by
    rw [mem_closedBall, Net.dist_polar, abs_of_nonneg hρ.1]
    exact hρ.2
  have hup : z ∈ Net.upper := by
    have h2 := PiLp.dist_apply_le (p := 2) z W.centre 0
    rw [Real.dist_eq] at h2
    show 0 ≤ z 0
    linarith [(abs_le.1 h2).1, mem_closedBall.1 hz]
  have ht := W.mem_target hz hup
  refine ⟨⟨W.coord_source ▸ W.coord.map_target ht, ?_⟩, W.coord.right_inv ht⟩
  rw [mem_preimage, W.coord.right_inv ht]
  exact hz

namespace IsShrinking

variable {b₀ : X.Bulk} {c a b : ℝ} {ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier}
  (h : P.IsShrinking K b₀ c a b ψ) (hK : IsDrawnAlong P G V E disc K)
  (hsub : ψ.support ⊆ (disc (X.bulkPt b₀)).openPart) {ref : Network X}

include hK hsub in
/-- The discs of the other marked points miss the support. -/
theorem _root_.DefectTQFT.FRS.IsDrawnAlong.disjoint_support {q : X.carrier} (hq : q ∈ V ∪ E)
    (hne : q ≠ X.bulkPt b₀) : Disjoint ψ.support (disc q).carrier :=
  (hK.apart _ (Or.inl (hK.bulkPt_mem b₀)) _ hq hne.symm).mono_left
    (hsub.trans (disc _).openPart_subset_carrier)

include hK hsub in
/-- Each open disc holds the support or misses it. -/
theorem _root_.DefectTQFT.FRS.IsDrawnAlong.openPart_invariant {q : X.carrier} (hq : q ∈ V ∪ E) :
    ψ.support ⊆ (disc q).openPart ∨ Disjoint ψ.support (disc q).openPart := by
  rcases eq_or_ne q (X.bulkPt b₀) with rfl | hne
  exacts [Or.inl hsub, Or.inr ((hK.disjoint_support hsub hq hne).mono_right
    (disc q).openPart_subset_carrier)]

include hK hsub in
/-- Each disc holds the support or misses it. -/
theorem _root_.DefectTQFT.FRS.IsDrawnAlong.carrier_invariant {q : X.carrier} (hq : q ∈ V ∪ E) :
    ψ.support ⊆ (disc q).carrier ∨ Disjoint ψ.support (disc q).carrier := by
  rcases eq_or_ne q (X.bulkPt b₀) with rfl | hne
  exacts [Or.inl (hsub.trans (disc _).openPart_subset_carrier),
    Or.inr (hK.disjoint_support hsub hq hne)]

include h in
/-- The pushed discs without the zones go to those without the squeezed zones. -/
theorem mem_sdiff_iff {S : Set X.carrier} (hS : ψ.support ⊆ S ∨ Disjoint ψ.support S) {σ : ℝ}
    {x : X.carrier}
    (hx : ψ.toFun σ x ∈ h.squeeze.zone.openPart ↔ x ∈ (P.zone b₀).openPart) :
    ψ.toFun σ x ∈ (h.model ref).push '' (S \ ⋃ d, ((h.model ref).zone d).openPart) ↔
      x ∈ P.push '' (S \ ⋃ d, (P.zone d).openPart) := by
  rw [(h.model ref).mem_push_image_sdiff_zones_iff, P.mem_push_image_sdiff_zones_iff]
  exact and_congr (ψ.toFun_mem_iff (h.push_image_invariant hS) σ x)
    (not_congr (h.mem_zones_iff ref hx))

include h in
/-- The region over the complement of the zones goes to that of the squeezed zones. -/
theorem mem_reach_compl_iff {σ : ℝ} {x : X.carrier}
    (hx : ψ.toFun σ x ∈ h.squeeze.zone.openPart ↔ x ∈ (P.zone b₀).openPart) :
    ψ.toFun σ x ∈ (h.model ref).reach (⋃ d, ((h.model ref).zone d).openPart)ᶜ ↔
      x ∈ P.reach (⋃ d, (P.zone d).openPart)ᶜ := by
  rw [(h.model ref).mem_reach_compl_zones_iff, P.mem_reach_compl_zones_iff]
  refine and_congr ?_ (not_congr (h.mem_zones_iff ref hx))
  show (1 : ℝ) / 2 ≤ P.depth _ ↔ _
  rw [← not_lt, ← not_lt, h.depth_lt_iff (by norm_num) σ x]

include h in
/-- The moved network is planar at the shifted boundary of the squeezed model. -/
theorem isPlanarNearBoundary (hP : K.IsPlanarNearBoundary P (⋃ d, (P.zone d).openPart)ᶜ) :
    h.network.IsPlanarNearBoundary (h.model ref)
      (⋃ d, ((h.model ref).zone d).openPart)ᶜ where
  coupon (d : Fin K.graph.coupons) q hq hin := by
    have hin' := (h.mem_reach_compl_iff (h.apply_one_mem_zone_iff _)).1 hin
    rcases hP.coupon d q hq hin' with ⟨h1, h2⟩ | ⟨h1, x₀, hx₀, hcross, hproj, hdeep⟩
    · exact Or.inl ⟨h1, fun q' hq' => (h.lt_depth_iff le_rfl 1 _).2 (h2 q' hq')⟩
    refine Or.inr ⟨h1, x₀, hx₀, fun q' hq' => ⟨(h.depth_eq_one_iff 1 _).trans (hcross q' hq').1,
      (h.depth_lt_iff le_rfl 1 _).trans (hcross q' hq').2⟩, fun y hy => ?_,
      fun q' hq' => (h.lt_depth_iff (by norm_num) 1 _).2 (hdeep q' hq')⟩
    obtain ⟨t, ht, hpt⟩ := hproj y hy
    refine ⟨t, ht, ?_⟩
    show P.proj (ψ.toFun 1 (K.plaque d (x₀, t))) = _
    rwa [h.apply_of_depth_le 1 ((hcross _ ⟨Ioo_subset_Icc_self hx₀, ht⟩).1.2 rfl).le]
  slice (r : Fin K.graph.ribbons) s hs hin := by
    rw [h.network_strand] at hin ⊢
    exact hP.slice r s hs ((h.mem_reach_compl_iff (h.strand_mem_zone_iff r hs)).1 hin)
  framing (r : Fin K.graph.ribbons) s hs hin := by
    rw [h.network_strand] at hin
    have hin' := (h.mem_reach_compl_iff (h.strand_mem_zone_iff r hs)).1 hin
    have ht := hP.slice r s hs hin'
    show (mfderiv _ _ (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1)
      (K.strand r s) (K.framing r s) : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, 1)
    rw [hP.framing r s hs hin', mfderiv_slabLift_one ψ (contDiff_heightCutoff a b)
      (heightCutoff_eventuallyEq h.pos.le h.lt (by simpa [ht] using h.pos))]
    exact Prod.ext (ContinuousLinearMap.map_zero _) rfl
  inner (r : Fin K.graph.ribbons) s hs hin hd := by
    rw [h.network_strand] at hin hd
    exact hP.inner r s hs ((h.mem_reach_compl_iff (h.strand_mem_zone_iff r hs)).1 hin)
      ((h.lt_depth_iff le_rfl _ _).1 hd)
  line (r : Fin K.graph.ribbons) s hs hin hd := by
    rw [h.network_strand] at hin hd
    have hd' := (h.depth_eq_one_iff _ _).1 hd
    obtain ⟨h1, h2⟩ := hP.line r s hs
      ((h.mem_reach_compl_iff (h.strand_mem_zone_iff r hs)).1 hin) hd'
    refine ⟨h1, fun y hy => h2 y ?_⟩
    rw [h.network_strand] at hy
    exact (congrArg P.proj (h.apply_of_depth_le _ hd'.le)).symm.trans hy
  outer (r : Fin K.graph.ribbons) s hs hin hd := by
    rw [h.network_strand] at hin hd
    have hd' := (h.depth_lt_iff le_rfl _ _).1 hd
    obtain ⟨b', hb, hp⟩ := hP.outer r s hs
      ((h.mem_reach_compl_iff (h.strand_mem_zone_iff r hs)).1 hin) hd'
    refine ⟨b', hb, ?_⟩
    rw [h.network_strand]
    exact (congrArg P.proj (h.apply_of_depth_le _ hd'.le)).trans hp

include h in
/-- The squeezed circle is cut cleanly. -/
theorem cutsCleanly_zone (hcut : Net.CutsCleanly ∅ K.trace (P.zone b₀)) :
    Net.CutsCleanly ∅ h.network.trace h.squeeze.zone := by
  set T : Fin K.graph.ribbons → Set ℝ := fun r =>
    {s ∈ Icc (0 : ℝ) 1 | a ≤ |(K.strand r s).2| ∧ (K.strand r s).1 ∈ (P.zone b₀).carrier}
  set H : Set X.carrier := ⋃ r, ((fun s => (h.network.strand r s).1) '' T r ∪
    (fun s => ψ.toFun 1 (K.strand r s).1) '' T r)
  have hcont : ∀ r, ContinuousOn (fun s => K.strand r s) (Icc (0 : ℝ) 1) := fun r =>
    (K.strand_contMDiffOn r).continuousOn
  have hT : ∀ r, IsCompact (T r) := fun r => by
    have e : T r = Icc (0 : ℝ) 1 ∩ (fun s => K.strand r s) ⁻¹'
        ({p | a ≤ |p.2|} ∩ Prod.fst ⁻¹' (P.zone b₀).carrier) := rfl
    rw [e]
    refine isCompact_Icc.of_isClosed_subset ((hcont r).preimage_isClosed_of_isClosed isClosed_Icc
      ((isClosed_le continuous_const (continuous_abs.comp continuous_snd)).inter
        ((P.zone b₀).isClosed_carrier.preimage continuous_fst))) inter_subset_left
  have hHc : IsClosed H := by
    refine (isCompact_iUnion fun r => ?_).isClosed
    refine ((hT r).image_of_continuousOn ?_).union ((hT r).image_of_continuousOn ?_)
    · exact continuous_fst.comp_continuousOn
        ((h.network.strand_contMDiffOn r).continuousOn.mono fun s hs => hs.1)
    · exact (ψ.contMDiff 1).continuous.comp_continuousOn
        (continuous_fst.comp_continuousOn ((hcont r).mono fun s hs => hs.1))
  have hlow : ∀ r, ∀ s ∈ T r, (K.strand r s).1 ∈ (P.zone b₀).openPart := fun r s hs => by
    have ht : (K.strand r s).2 ≠ 0 := fun e => by
      have := hs.2.1
      rw [e, abs_zero] at this
      exact this.not_gt h.pos
    by_cases hb : (K.strand r s).1 ∈ range X.bulkPt
    · obtain ⟨d, hd⟩ := hb
      obtain rfl := P.zone_eq_of_mem (hd ▸ hs.2.2)
        ((P.zone d).openPart_subset_carrier (P.bulkPt_mem_zone d))
      exact hd ▸ P.bulkPt_mem_zone _
    · obtain ⟨d, hd, -⟩ := h.tidy.slab r s hs.1 ht hb
      obtain rfl := P.zone_eq_of_mem hs.2.2 ((P.zone d).openPart_subset_carrier hd)
      exact hd
  have hHsub : H ⊆ h.squeeze.zone.openPart := by
    refine iUnion_subset fun r => union_subset ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact mem_of_eq_of_mem (congrArg Prod.fst (h.network_strand r s))
        ((h.strand_mem_zone_iff r hs.1).2 (hlow r s hs))
    · rintro _ ⟨s, hs, rfl⟩
      exact h.squeeze.apply_one_mem_openPart (hlow r s hs)
  have hsame : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, s ∉ T r →
      (h.network.strand r s).1 = ψ.toFun 1 (K.strand r s).1 := fun r s hs hsT => by
    by_cases hy : (K.strand r s).1 ∈ (P.zone b₀).openPart
    · rw [h.network_strand]
      show ψ.toFun _ _ = _
      rw [heightCutoff_of_abs_le h.pos.le h.lt]
      exact (not_le.1 fun ha => hsT ⟨hs, ha, (P.zone b₀).openPart_subset_carrier hy⟩).le
    · exact h.strand_outside r hs hy
  refine (h.squeeze.cutsCleanly hcut).congr hHc.isOpen_compl ?_ ?_
  · exact fun x hx hxH => (mem_ball.1 (hHsub hxH).2).ne (mem_sphere.1 hx.2)
  ext x
  refine and_congr_left fun hxH => ?_
  simp only [mem_compl_iff, H, mem_iUnion, mem_union, mem_image, not_exists, not_or] at hxH
  simp only [Network.trace, mem_image, mem_union, mem_iUnion]
  constructor
  · rintro ⟨y, ⟨d, q, hq, rfl⟩ | ⟨r, s, hs, rfl⟩, rfl⟩
    · exact Or.inl ⟨d, q, hq, rfl⟩
    · exact Or.inr ⟨r, s, hs, hsame r s hs fun hT' => (hxH r).2 s ⟨hT', rfl⟩⟩
  · rintro (⟨d, q, hq, rfl⟩ | ⟨r, s, hs, rfl⟩)
    · exact ⟨_, Or.inl ⟨d, q, hq, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨r, s, hs, rfl⟩,
        (hsame r s hs fun hT' => (hxH r).1 s ⟨hT', rfl⟩).symm⟩

include h hK hsub in
/-- **Radii which miss the network miss the moved one** outside the squeezed zones. -/
theorem push_radius_notMem (d : X.Bulk) {t : ℝ}
    (hcut : ∀ ρ ∈ Icc (P.zone d).radius (disc (X.bulkPt d)).radius,
      P.push ((P.zone d).coord.symm (Net.polar (P.zone d).centre ρ t)) ∉ K.trace)
    {ρ : ℝ} (hρ : ρ ∈ Icc ((h.model ref).zone d).radius (disc (X.bulkPt d)).radius) :
    (h.model ref).push (((h.model ref).zone d).coord.symm
      (Net.polar ((h.model ref).zone d).centre ρ t)) ∉ h.network.trace := by
  rcases eq_or_ne d b₀ with rfl | hd
  · rw [h.zone_self] at hρ ⊢
    set Z := P.zone d
    set W := disc (X.bulkPt d)
    obtain ⟨g, R, -, hR, hRt, hsupp, hout, hin⟩ := h.squeeze.radial
    have hR0 : 0 ≤ R := Z.radius_pos.le.trans hR.le
    have hcoord : W.coord = Z.coord := by
      unfold Net.Disc.coord; rw [(hK.zone_chart d).1]
    have hRW : R ≤ W.radius := by
      have hp : Z.coord.symm (Net.polar Z.centre R 0) ∈ W.openPart := hsub (hsupp ▸
        mem_image_of_mem _ (mem_closedBall.2 (by rw [Net.dist_polar, abs_of_nonneg hR0])))
      have hd' := mem_ball.1 hp.2
      rw [hcoord, Z.coord.right_inv (hRt (mem_closedBall.2
        (by rw [Net.dist_polar, abs_of_nonneg hR0]))), (hK.zone_chart d).2, Net.dist_polar,
        abs_of_nonneg hR0] at hd'
      exact hd'.le
    have hmaps : MapsTo g (Icc (c * Z.radius) W.radius) (Icc Z.radius W.radius) := fun ρ hρ => by
      rcases le_total ρ R with h' | h'
      · exact Icc_subset_Icc_right hRW (hin ρ ⟨hρ.1, h'⟩).1
      · rw [hout ρ h']
        exact ⟨hR.le.trans h', hρ.2⟩
    have hρ0 : 0 ≤ ρ := (mul_pos h.squeeze.pos Z.radius_pos).le.trans hρ.1
    set x := Z.coord.symm (Net.polar Z.centre ρ t)
    set y := Z.coord.symm (Net.polar Z.centre (g ρ) t)
    have hy := hcut (g ρ) (hmaps hρ)
    have hxy : ψ.toFun 1 (P.push y) = P.push x := by
      rcases le_or_gt ρ R with h' | h'
      · obtain ⟨⟨hg1, hg2⟩, hmove⟩ := hin ρ ⟨hρ.1, h'⟩
        have hys : y ∈ ψ.support := hsupp ▸ mem_image_of_mem _ (mem_closedBall.2
          (by rw [Net.dist_polar, abs_of_nonneg (Z.radius_pos.le.trans hg1)]; exact hg2))
        have hxe : x = ψ.toFun 1 y := (hmove _).symm
        rw [h.push_eq y hys, hxe, h.push_eq _ (ψ.mapsTo_support 1 hys)]
      · have e : y = x := by simp only [x, y, hout ρ h'.le]
        rw [e]
        refine ψ.fixed 1 _ fun hs => ?_
        have hs' : x ∈ ψ.support := P.injective_push (h.push_eq _ hs) ▸ hs
        obtain ⟨z, hz, hzx⟩ := hsupp ▸ hs'
        have e2 := congrArg Z.coord hzx
        rw [Z.coord.right_inv (hRt hz), (hK.symm_polar_mem d ⟨hρ0, hρ.2⟩ _).2] at e2
        have := mem_closedBall.1 hz
        rw [e2, Net.dist_polar, abs_of_nonneg hρ0] at this
        exact this.not_gt h'
    show P.push x ∉ h.network.trace
    have hxZ : P.push x ∉ h.squeeze.zone.openPart := fun hz => by
      have hfix := P.push_zone d _ (h.squeeze.zone_carrier_subset
        (h.squeeze.zone.openPart_subset_carrier hz))
      have hxz : x ∈ h.squeeze.zone.openPart := P.injective_push hfix ▸ hz
      have := mem_ball.1 hxz.2
      change dist (Z.coord x) Z.centre < c * Z.radius at this
      rw [(hK.symm_polar_mem d ⟨hρ0, hρ.2⟩ _).2, Net.dist_polar, abs_of_nonneg hρ0] at this
      exact hρ.1.not_gt this
    rw [h.mem_trace_iff hxZ, ← hxy, ψ.left_inv]
    exact hy
  · rw [h.zone_of_ne ref hd] at hρ ⊢
    refine fun hmem => hcut ρ hρ ((h.mem_trace_iff_of_notMem fun hs => ?_).1 hmem)
    have hx := (hK.symm_polar_mem d ⟨(P.zone d).radius_pos.le.trans hρ.1, hρ.2⟩ t).1
    exact disjoint_left.1 (hK.disjoint_support hsub (Or.inl (hK.bulkPt_mem d))
      (X.bulkPt_injective.ne hd)) (P.injective_push (h.push_eq _ hs) ▸ hs) hx

include h hK hsub in
/-- **Straight cuts stay straight cuts.** -/
theorem hasStraightCuts (hst : P.HasStraightCuts G disc K) :
    (h.model ref).HasStraightCuts G disc h.network := fun d => by
  obtain ⟨t, htG, hcut⟩ := hst d
  refine ⟨t, ?_, fun ρ hρ => h.push_radius_notMem hK hsub d hcut hρ⟩
  rcases eq_or_ne d b₀ with rfl | hd
  · rw [h.zone_self]; exact htG
  · rw [h.zone_of_ne ref hd]; exact htG

include h hK hsub in
/-- **The moved network is drawn** in the squeezed model, along the same net. -/
theorem isDrawnAlong (hst : P.HasStraightCuts G disc K)
    (hagree : Network.AgreeOn D.height h.network ref (h.model ref).fixedPart) :
    IsDrawnAlong (h.model ref) G V E disc h.network where
  division := hK.division
  centre := hK.centre
  star := hK.star
  apart := hK.apart
  cuts := hK.cuts
  marks_centre := hK.marks_centre
  inner := hK.inner
  zone_subset d := (P.shrinkZone_carrier_subset _ _ ref d).trans (hK.zone_subset d)
  zone_chart d := by
    rcases eq_or_ne d b₀ with rfl | hd
    · rw [h.zone_self]; exact hK.zone_chart d
    · rw [h.zone_of_ne ref hd]; exact hK.zone_chart d
  zone_rest d := hK.zone_rest d
  zone_exit d := by
    rcases eq_or_ne d b₀ with rfl | hd
    · rw [h.zone_self]
      refine ⟨fun x hx y hy => ?_, h.cutsCleanly_zone (hK.zone_exit d).2⟩
      have key : ∀ z ∈ h.network.trace ∩ h.squeeze.zone.rim,
          ψ.invFun 1 z ∈ K.trace ∩ (P.zone d).rim := fun z hz =>
        ⟨(h.mem_trace_iff fun hz' => (mem_ball.1 hz'.2).ne (mem_sphere.1 hz.2.2)).1 hz.1,
          (h.squeeze.apply_one_mem_rim_iff _).1 ((ψ.right_inv 1 z).symm ▸ hz.2)⟩
      exact (Function.LeftInverse.injective (ψ.right_inv 1))
        ((hK.zone_exit d).1 (key x hx) (key y hy))
    · rw [h.zone_of_ne ref hd]
      have hr : ∀ x ∈ (P.zone d).rim, x ∉ ψ.support := fun x hx =>
        disjoint_right.1 (h.apart d hd) ((P.zone d).rim_subset_carrier hx)
      refine ⟨fun x hx y hy => (hK.zone_exit d).1 ⟨(h.mem_trace_iff_of_notMem (hr x hx.2)).1 hx.1,
        hx.2⟩ ⟨(h.mem_trace_iff_of_notMem (hr y hy.2)).1 hy.1, hy.2⟩,
        (hK.zone_exit d).2.congr ψ.isCompact_support.isClosed.isOpen_compl hr ?_⟩
      ext x
      exact and_congr_left fun hx => (h.mem_trace_iff_of_notMem hx).symm
  zone_cut d := by
    obtain ⟨t, htG, hcut⟩ := h.hasStraightCuts hK hsub hst (ref := ref) d
    exact ⟨fun _ => t, contDiffOn_const, fun ρ hρ =>
      ⟨hcut ρ hρ, htG ρ ⟨((h.model ref).zone d).radius_pos.trans_le hρ.1, hρ.2⟩⟩⟩
  fragment d := by
    obtain ⟨h1, h2, h3⟩ := hK.fragment d
    refine ⟨h1, h2, fun e he => ⟨(h3 e he).1, ?_⟩⟩
    rintro _ ⟨q, hq, rfl⟩
    have hy := (h3 e he).2 (mem_image_of_mem _ hq)
    rcases eq_or_ne d b₀ with rfl | hd
    · rw [h.zone_self]; exact h.squeeze.apply_one_mem_openPart hy
    · rw [h.zone_of_ne ref hd]
      exact (ψ.toFun_mem_iff
        (Or.inr ((h.apart d hd).mono_right (P.zone d).openPart_subset_carrier)) _ _).2 hy
  column d (r : Fin K.graph.ribbons) above hv s hs := by
    have hy := hK.column d r above hv s hs
    rw [h.network_strand]
    rcases eq_or_ne d b₀ with rfl | hd
    · rw [h.zone_self]; exact (h.strand_mem_zone_iff r hs).2 hy
    · rw [h.zone_of_ne ref hd]
      exact (ψ.toFun_mem_iff
        (Or.inr ((h.apart d hd).mono_right (P.zone d).openPart_subset_carrier)) _ _).2 hy
  agree := hagree
  planar := h.isPlanarNearBoundary hK.planar
  coupon_in_disc (e : Fin K.graph.coupons) he := by
    obtain ⟨q, hq, hsubq⟩ := hK.coupon_in_disc e fun hU => he (by
      rintro _ ⟨z, hz, rfl⟩
      exact (h.mem_zones_iff ref (h.apply_one_mem_zone_iff _)).2 (hU (mem_image_of_mem _ hz)))
    refine ⟨q, hq, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (ψ.toFun_mem_iff (h.reach_invariant (hK.openPart_invariant hsub hq)) _ _).2
      (hsubq (mem_image_of_mem _ hz))
  trace_eq x hx := by
    refine (h.mem_trace_iff_of_notMem fun hs => hx ?_).trans (hK.trace_eq x hx)
    exact mem_biUnion (Or.inl (hK.bulkPt_mem b₀))
      (hsub (P.injective_push (h.push_eq _ hs) ▸ hs))
  trace_near q hq x hx := by
    have hxs : x ∉ ψ.support := fun hs => by
      rcases eq_or_ne q (X.bulkPt b₀) with rfl | hne
      · exact (mem_ball.1 (hsub hs).2).ne (mem_sphere.1 hx.2)
      · exact disjoint_left.1 (hK.disjoint_support hsub hq hne) hs ((disc q).rim_subset_carrier hx)
    filter_upwards [hK.trace_near q hq x hx,
      ψ.isCompact_support.isClosed.isOpen_compl.mem_nhds hxs] with y hy hys
    exact (h.mem_trace_iff_of_notMem fun hs =>
      hys (mem_of_eq_of_mem (P.injective_push (h.push_eq _ hs)).symm hs)).trans hy
  outer x h1 h2 hx := by
    have hxs : x ∉ ψ.support := fun hs => (h.deep x hs).not_gt h2
    exact hK.outer x h1 h2 ((h.mem_trace_iff_of_notMem hxs).1 hx)
  covered x (hx : P.depth x = 1) :=
    (h.mem_trace_iff_of_notMem fun hs => (h.deep x hs).ne' hx).2 (hK.covered x hx)
  connected q hq := by
    have e : h.network.trace ∩ (h.model ref).push '' ((disc q).carrier \
          ⋃ d, ((h.model ref).zone d).openPart) =
        ψ.toFun 1 '' (K.trace ∩ P.push '' ((disc q).carrier \ ⋃ d, (P.zone d).openPart)) := by
      have key : ∀ y, ψ.toFun 1 y ∈ h.network.trace ∩ (h.model ref).push '' ((disc q).carrier \
            ⋃ d, ((h.model ref).zone d).openPart) ↔
          y ∈ K.trace ∩ P.push '' ((disc q).carrier \ ⋃ d, (P.zone d).openPart) := fun y => by
        simp only [mem_inter_iff,
          h.mem_sdiff_iff (hK.carrier_invariant hsub hq) (h.apply_one_mem_zone_iff y)]
        refine and_congr_left fun hy => ?_
        rw [h.mem_trace_iff, ψ.left_inv]
        exact fun hz => (P.mem_push_image_sdiff_zones_iff.1 hy).2
          (mem_iUnion.2 ⟨b₀, (h.apply_one_mem_zone_iff y).1 hz⟩)
      ext x
      constructor
      · exact fun hx => ⟨_, (key _).1 ((ψ.right_inv 1 x).symm ▸ hx), ψ.right_inv 1 x⟩
      · rintro ⟨y, hy, rfl⟩
        exact (key y).2 hy
    rw [e]
    exact (hK.connected q hq).image _ (ψ.contMDiff 1).continuous.continuousOn
  starts q hq (r : Fin K.graph.ribbons) s hs hA hin hd s' hs' hle := by
    rw [h.network_strand] at hin hd ⊢
    exact (ψ.toFun_mem_iff (h.reach_invariant (hK.carrier_invariant hsub (Or.inl hq))) _ _).2
      (hK.starts q hq r s hs hA
        ((h.mem_sdiff_iff (hK.carrier_invariant hsub (Or.inl hq))
          (h.strand_mem_zone_iff r hs)).1 hin)
        ((h.lt_depth_iff le_rfl _ _).1 hd) s' hs' hle)
  ends q hq (r : Fin K.graph.ribbons) s hs hin s' hs' hle := by
    rw [h.network_strand] at hin ⊢
    have hinv := h.push_image_invariant (hK.carrier_invariant hsub (Or.inr hq))
    exact (ψ.toFun_mem_iff hinv _ _).2
      (hK.ends q hq r s hs ((ψ.toFun_mem_iff hinv _ _).1 hin) s' hs' hle)
  interval q hq (r : Fin K.graph.ribbons) := by
    convert hK.interval q hq r using 1
    ext s
    refine and_congr_right fun _ => not_congr ?_
    rw [h.network_strand]
    exact ψ.toFun_mem_iff (h.reach_invariant (hK.openPart_invariant hsub hq)) _ _
  free_end (e : Fin K.graph.ribbons × Bool) he := by
    have hs : RibbonGraphB.level e.2 ∈ Icc (0 : ℝ) 1 := by cases e.2 <;> simp [RibbonGraphB.level]
    rw [h.network_strand]
    exact (h.mem_fixedPart_iff ref (h.strand_mem_zone_iff e.1 hs)).2 (hK.free_end e he)
  module_forward (r : Fin K.graph.ribbons) hr s hs := by
    have heq : EqOn (h.network.strand r) (K.strand r) (Icc 0 1) := fun u hu => by
      rw [h.network_strand]
      exact Prod.ext (h.apply_of_depth_le _ (hK.module_line r hr u hu).le) rfl
    have hv : curveVelocity (h.network.strand r) s = curveVelocity (K.strand r) s := by
      have hd := mfderivWithin_congr (I := 𝓘(ℝ, ℝ)) (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun u hu => heq hu) (heq hs)
      exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L 1) hd
    rw [hv, heq hs]
    exact hK.module_forward r hr s hs
  leg_line d (r : Fin K.graph.ribbons) hr := by
    have heq : ∀ u ∈ Icc (0 : ℝ) 1, (h.network.strand r u).1 = (K.strand r u).1 := fun u hu => by
      rw [h.network_strand]
      exact h.apply_of_depth_le _ (h.tidy.leg d r hr u hu).le
    obtain ⟨h1, h2⟩ := hK.leg_line d r hr
    exact ⟨h1.congr fun u hu => (congrArg P.depth (heq u hu)).symm,
      fun u hu => (congrArg P.proj (heq u hu)).trans (h2 u hu)⟩
  leg d := by
    obtain ⟨r, hr, e⟩ := hK.leg d
    refine ⟨r, hr, Prod.ext ?_ ?_⟩
    · rw [h.network_strand]
      exact (h.apply_of_depth_le _ (h.tidy.leg d r hr 0 (left_mem_Icc.2 zero_le_one)).le).trans
        (congrArg Prod.fst e)
    · rw [h.network_strand]
      show (K.strand r 0).2 = 0
      rw [e]
  leg_depth d (r : Fin K.graph.ribbons) hr s hs := by
    rw [h.network_strand]
    exact (h.depth_lt_iff le_rfl _ _).2 (hK.leg_depth d r hr s hs)
  field d := by
    obtain ⟨c, ⟨z, hz, hzc⟩, hiff⟩ := hK.field d
    have hd : P.depth (P.push (X.bdryPt d)) = 1 := (P.push_boundary _ (X.bdryPt_boundary d)).1
    refine ⟨c, ⟨z, hz, ?_⟩, hiff⟩
    show ψ.toFun 1 (K.plaque c z) = P.push (X.bdryPt d)
    rw [hzc]
    exact h.apply_of_depth_le _ hd.le
  module_line (r : Fin K.graph.ribbons) hr s hs := by
    rw [h.network_strand]
    exact (h.depth_eq_one_iff _ _).2 (hK.module_line r hr s hs)

end IsShrinking

end DefectTQFT.FRS.Model

end
