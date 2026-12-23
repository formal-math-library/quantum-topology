/-
Contents of discs inside the surface at vertices and edges.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Content
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Rays
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Region

/-!
# Contents inside the surface

A disc at an inner vertex or edge away from the marks and from the kept part holds one coupon, a
rectangle in polar coordinates with all rays on its outer side.

## Main results

* `DefectTQFT.FRS.nonempty_content_interior`: these discs have contents.
-/

open CategoryTheory MonoidalCategory Set Metric Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc polar)

/-- A disc inside the surface is off the boundary line of its chart. -/
theorem radius_lt_centre_of_interior {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {W : Disc X} (h : W.centrePt ∈ (𝓡∂ 2).interior X) :
    W.radius < W.centre 0 := by
  refine W.centred.resolve_left fun h0 => ?_
  rw [← ModelWithCorners.compl_boundary] at h
  exact h (W.isBoundaryPoint_centrePt_iff.2 h0)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- **The content of an inner vertex or edge.** -/
theorem nonempty_content_interior (P : Model D) {G E : Set X.carrier} (t : X.Bulk → ℝ → ℝ)
    {ε : ℝ} (hε : 0 < ε) {K₁ : Network X} {q : X.carrier} {W : Disc X.carrier} {n : ℕ}
    {θ : Fin n → ℝ → ℝ} (h : Net.IsStar G W θ)
    (hint : W.carrier ⊆ (𝓡∂ 2).interior X.carrier) (hq : q ∉ markSet X) (hE : q ∈ E → n = 2)
    (hfar : Disjoint (P.push '' W.carrier) (closure (P.inside ε)))
    (hfringe : Disjoint (P.push '' W.carrier) (P.fringe ε)) :
    Nonempty (Content P G E t ε K₁ q W θ) := by
  classical
  have hin := radius_lt_centre_of_interior
    (hint (W.openPart_subset_carrier W.centrePt_mem_openPart))
  obtain ⟨t₀, R, hR0, hR, hoff⟩ := exists_constant_cut h
  set τ : ℝ → ℝ := fun _ => t₀ with hτ'
  have hτ : ContDiffOn ℝ ∞ τ (Icc (R / 4) R) := contDiffOn_const
  have hr : 0 < R / 4 := by linarith
  have hrR : R / 4 < R := by linarith
  have hD := isDrawingMap_annulusMap (f := P.push) P.contMDiff_push P.injective_push
    P.injective_mfderiv_push hin hr hrR hR hτ
  obtain ⟨φ, hφ, heq, hinj, hmem⟩ := exists_rayAngles h hin hr hR hrR.le hτ
    fun ρ hρ => hoff ρ ⟨hr.le.trans hρ.1, hρ.2⟩
  obtain ⟨σ, hσ, hsign⟩ := hD.exists_sign X.orientation
  set a := R / 2 with ha'
  have ha : a ∈ Ioo (R / 4) R := ⟨by simp only [ha']; linarith, by simp only [ha']; linarith⟩
  have haI : a ∈ Icc (R / 4) R := Ioo_subset_Icc_self ha
  -- an interval of angles around all rays at this radius
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < Real.pi ∧ ∀ j, φ j a ∈ Ioo δ (2 * Real.pi - δ) := by
    refine ((eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds).and
      (eventually_all.2 fun j => ?_)
    obtain ⟨h1, h2⟩ := (hφ j).2 haI
    filter_upwards [(eventually_lt_nhds h1).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (sub_pos.2 h2)).filter_mono nhdsWithin_le_nhds] with δ hδ hδ'
    exact ⟨hδ, by linarith⟩
  obtain ⟨δ, ⟨hδπ, hφa⟩, hδ0 : (0 : ℝ) < δ⟩ := (hev.and self_mem_nhdsWithin).exists
  set top : Bool := decide (q ∉ E) with htop
  obtain ⟨o, u, v, hpos, hmaps, hplace, hleave⟩ := exists_rectangle hσ top
    (show δ < 2 * Real.pi - δ by linarith) ha.1
  choose x hx hxe using fun j => hplace (φ j a) (hφa j)
  have hU : MapsTo (affineSquare o u v) unitSquare (band (R / 4) R) := fun z hz => by
    obtain ⟨h0, h1⟩ := hmaps z hz
    exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, h1.1, h1.2.trans ha.2.le⟩
  -- the square lies over the open disc
  set Φ := annulusMap P.push W τ with hΦ
  have hsq : ∀ z ∈ unitSquare, ∃ y ∈ W.openPart, Φ (affineSquare o u v z) = P.push y := fun z hz =>
    by
    have hb := (hU hz).2
    have hp := polar_mem_disc hin hr.le hR hb (affineSquare o u v z 0 + t₀)
    refine ⟨W.coord.symm (polar W.centre (affineSquare o u v z 1) (affineSquare o u v z 0 + t₀)),
      ⟨W.coord_source ▸ W.coord.map_target (W.subset_target hp), ?_⟩, rfl⟩
    rw [mem_preimage, coord_symm_polar hin hr.le hR hb, mem_ball, Net.dist_polar,
      abs_of_pos (hr.trans_le hb.1)]
    linarith [(hmaps z hz).2.2, ha.2]
  have hdeep : ∀ z ∈ unitSquare, 1 < P.depth (Φ (affineSquare o u v z)) := fun z hz => by
    obtain ⟨y, hy, e⟩ := hsq z hz
    rw [e]
    exact P.one_lt_depth_push (hint (W.openPart_subset_carrier hy))
  have hintΦ : ∀ z ∈ unitSquare, Φ (affineSquare o u v z) ∈ (𝓡∂ 2).interior X.carrier := by
    intro z hz
    rw [← ModelWithCorners.compl_boundary]
    intro hb
    linarith [(P.isCollar.1.eq_zero_iff _).2 hb, hdeep z hz]
  have hout : ∀ j : Fin n, (fun _ : Fin n => top) j = top := fun _ => rfl
  set K : CouponKind X := if top then .vertex else .edge with hK
  set m : Arrow C := if top then Arrow.mk (FrobeniusNetwork.fan A (n - 1))
    else Arrow.mk (FrobeniusNetwork.pairing A) with hm
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel h.pos
  have hedge : top = false → n = 2 := fun e => hE (by simpa [htop] using e)
  set L := PlanePart.single (X := X) (σ := σ) (pt := fun j => !₂[φ j a, a])
    (vec := fun j => !₂[deriv (φ j) a, 1]) (out := fun _ : Fin n => top) (col := fun _ => A)
    o u v hpos hU top K m A (fun _ => rfl) hout x hx
    (fun i j e => hinj a haI (by
      have h2 := hxe i
      rw [e, hxe j] at h2
      simpa using (congrArg (fun z : Plane => z 0) h2).symm))
    (fun j => (hxe j).symm) (fun j => hleave _ (by simp))
    (by
      cases hT : top
      · simp [hm, hT, hedge hT]
        rfl
      · simp [hm, hT]
        rfl)
    (by
      cases hT : top
      · simp [hm, hT]
        rfl
      · simp [hm, hT, hn])
  set part := L.toLocalPart hD (fun z hz a b hab => (hsign z hz a b).2 hab) fun _ => hintΦ
  have himage : part.image = (fun z => Φ (affineSquare o u v z)) '' unitSquare := by
    refine (PlanePart.image_toLocalPart L hD _ _).trans ?_
    rw [show L.image = affineSquare o u v '' unitSquare from ?_, image_image]
    rw [PlanePart.image]
    have : IsEmpty L.Inner := inferInstanceAs (IsEmpty Empty)
    rw [iUnion_of_empty (fun r : L.Inner => L.core r '' Icc (0 : ℝ) 1), union_empty]
    have : Nonempty L.Coupon := ⟨()⟩
    show (⋃ _ : L.Coupon, affineSquare o u v '' unitSquare) = _
    exact iUnion_const _
  have hfar' : ∀ z ∈ unitSquare, Φ (affineSquare o u v z) ∈ P.push '' W.carrier := fun z hz => by
    obtain ⟨y, hy, e⟩ := hsq z hz
    exact ⟨y, W.openPart_subset_carrier hy, e.symm⟩
  have hcar : ∀ j, ∀ ρ ∈ Icc 0 W.radius, W.rayCurve θ j ρ ∈ (𝓡∂ 2).interior X.carrier :=
    fun j ρ hρ => hint (h.rayCurve_mem hρ).2
  have ha0 : a ∈ Ioo 0 W.radius := ⟨hr.trans ha.1, ha.2.trans_le hR⟩
  have hnb : ∀ j, W.rayCurve θ j a ∉ (𝓡∂ 2).boundary X.carrier := fun j hb => by
    rw [← ModelWithCorners.compl_interior] at hb
    exact hb (hcar j a (Ioo_subset_Icc_self ha0))
  refine ⟨{
    a := fun _ => a
    pt := fun j => Φ !₂[φ j a, a]
    vec := fun j => drawDeriv Φ (band (R / 4) R) !₂[φ j a, a] !₂[deriv (φ j) a, 1]
    out := fun _ => top
    col := fun _ => A
    part := part
    a_mem := fun _ => ha0
    pt_eq := fun j => heq P.push j a haI
    vec_eq := fun j => ⟨1, one_pos, ?_⟩
    out_interior := fun j _ => ⟨rfl, decide_eq_true_iff⟩
    out_boundary := fun j hb => absurd hb (hnb j)
    image_subset := ?_
    meet := ?_
    connected := ?_
    covered := fun y hy hb => absurd (hint (W.openPart_subset_carrier hy)) ?_
    coupon := fun c => ⟨?_, Or.inl ⟨?_, hdeep⟩⟩
    inner := fun r => r.elim
    module_bottom := ?_
    leg_bottom := ?_
    module_slot := fun j hb => absurd hb (hnb j)
    field := fun b hb => absurd ?_ hq
    free := fun r => r.elim
    inner_times := fun r => r.elim
    fringe_eq := ?_
    fringe_same := fun r => r.elim
    ring_lt := fun b hb => absurd (Or.inl ⟨b, hb.symm⟩) hq
    cut := fun b hb => absurd (Or.inl ⟨b, hb.symm⟩) hq }⟩
  · rw [one_smul]
    exact mfderivWithin_comp_rayCurve hin hr hR hτ P.contMDiff_push P.injective_push
      P.injective_mfderiv_push (hφ j).1 (hφ j).2 (heq P.push j) ha
  · rw [himage]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, e⟩ := hsq z hz
    refine ⟨Or.inl ⟨y, hy, e.symm⟩, fun hzone => ?_⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 hzone
    refine disjoint_left.1 hfar (hfar' z hz) (subset_closure (Or.inr (mem_iUnion.2 ⟨b, hb.1, ?_⟩)))
    exact (show dist _ _ < _ from hb.2).trans (by linarith)
  · intro y hy hyi
    rw [himage] at hyi
    obtain ⟨z, hz, e⟩ := hyi
    have e' := P.injective_push e
    obtain ⟨j, hj⟩ := hmem (affineSquare o u v z) (hU hz) (e' ▸ hy)
    refine Or.inr ⟨j, affineSquare o u v z 1, ⟨hr.trans_le (hU hz).2.1, (hmaps z hz).2.2⟩, ?_⟩
    refine P.injective_push (e.symm.trans ?_)
    rw [← heq P.push j _ (hU hz).2, ← hj]
    congr 1
  · rw [himage, inter_eq_left.2 (by rintro _ ⟨z, hz, rfl⟩; exact (hdeep z hz).le)]
    exact ((convex_Icc (0 : ℝ) 1).prod (convex_Icc 0 1)).isPreconnected.image _
      ((hD.smooth.continuousOn).comp (contDiff_affineSquare o u v).continuous.continuousOn hU)
  · rw [← ModelWithCorners.compl_boundary]
    exact fun hi => hi hb
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩
    exact disjoint_left.1 hfar (hfar' z hz)
  · rcases Bool.eq_false_or_eq_true top with hT | hT
    swap
    · refine Or.inr ?_
      obtain rfl := hedge hT
      exact ⟨.inr (Tuple.sort x 0), .inr (Tuple.sort x 1),
        by simp [part, L, PlanePart.toLocalPart, PlanePart.single, hK, hT],
        by simp [part, L, PlanePart.toLocalPart, PlanePart.single, hT, List.ofFn_succ],
        by simp [part, L, PlanePart.toLocalPart, PlanePart.single, hT],
        by simp [part, L, PlanePart.toLocalPart, PlanePart.single, hm, hT]⟩
    · refine Or.inl ⟨n - 1, ?_, ?_, ?_, ?_⟩ <;>
        simp [part, L, PlanePart.toLocalPart, PlanePart.single, hK, hm, hT, hn]
  · intro c y hk
    exfalso
    cases hT : top <;>
      simp [part, L, PlanePart.toLocalPart, PlanePart.single, hK, hT, CouponKind.IsBoundary] at hk
  · intro c b y hk
    exfalso
    cases hT : top <;>
      simp [part, L, PlanePart.toLocalPart, PlanePart.single, hK, hT] at hk
  · exact Or.inr ⟨b, hb.symm⟩
  · intro y hy hyr
    exfalso
    rcases hyr with ⟨z, hz, rfl⟩ | ⟨-, h1, hp⟩
    · rcases hy.1 with hi | hf
      · exact disjoint_left.1 hfar ⟨z, hz, rfl⟩ (subset_closure hi)
      · exact disjoint_left.1 hfringe ⟨z, hz, rfl⟩ hf
    · have hb := P.proj_mem_boundary h1.le
      rw [← ModelWithCorners.compl_interior] at hb
      exact hb (hint hp)

end DefectTQFT.FRS

end
