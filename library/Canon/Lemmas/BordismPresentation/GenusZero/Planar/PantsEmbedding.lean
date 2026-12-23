/-
Maps of the standard pair of pants into the plane which are injective on the open pair of pants.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsRotation
import Canon.Lemmas.Jordan.InnermostCurve
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Surface.GenusTwoPants
import Canon.Lemmas.BordismPresentation.GenusZero.Equivariance
import Canon.Lemmas.BordismPresentation.GenusZero.PlanarTransport
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# Pairs of pants in the plane

A continuous map of the closed standard pair of pants into the plane, injective on the open pair
of pants and on each circle, the circles going to curves of a disjoint family which the open part
avoids, is injective: two sheets cannot come to one side of one curve.  If the outer circle goes
to a Jordan curve with the open part inside it, the map extends to a homeomorphism of the plane.

## Main results

* `BordismPresentation.GenusZero.false_of_two_sheets`: two sheets at one side of a curve.
* `BordismPresentation.GenusZero.injOn_pants`: injectivity on the closed pair of pants.
* `BordismPresentation.GenusZero.exists_homeomorph_extend`: extension to the plane.
-/

open scoped Topology
open Metric Set Filter Jordan Surface

noncomputable section

namespace BordismPresentation.GenusZero

/-! ### Sides of a Jordan curve -/

/-- Near a point of a Jordan curve either side is connected, on arbitrarily small sets. -/
theorem exists_preconnected_sides {L : Set ℂ} (hL : IsJordanCurve L) {z : ℂ} (hz : z ∈ L)
    {O : Set ℂ} (hO : O ∈ 𝓝 z) :
    ∃ B ∈ 𝓝 z, B ⊆ O ∧ IsPreconnected (B ∩ inside L) ∧ IsPreconnected (B ∩ outside L) := by
  obtain ⟨Ψ, hΨ⟩ := hL.exists_homeomorph_image_eq_sphere
  have hw1 : ‖Ψ z‖ = 1 := mem_sphere_zero_iff_norm.1 (hΨ ▸ mem_image_of_mem Ψ hz)
  set w := Ψ z with hw
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw1
  set p : ℂ → ℂ := fun u => Ψ.symm (w * Complex.exp u) with hp
  have hpc : Continuous p := by fun_prop
  have hp0 : p 0 = z := by simp [p, w]
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1
    (hpc.continuousAt.preimage_mem_nhds (x := 0) (hp0.symm ▸ hO))
  have hopen : IsOpenMap p :=
    Ψ.symm.isOpenMap.comp ((Homeomorph.mulLeft₀ w hw0).isOpenMap.comp Complex.isOpenMap_exp)
  have hnorm : ∀ u, ‖Ψ (p u)‖ = Real.exp u.re := fun u => by
    simp [p, hw1, Complex.norm_exp]
  have hin : ∀ u, p u ∈ inside L ↔ u.re < 0 := fun u => by
    rw [← Ψ.injective.mem_set_image (s := inside L), ← inside_image, hΨ, inside_sphere one_pos,
      mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff]
  have hon : ∀ u, p u ∈ L ↔ u.re = 0 := fun u => by
    rw [← Ψ.injective.mem_set_image (s := L), hΨ, mem_sphere_zero_iff_norm, hnorm,
      Real.exp_eq_one_iff]
  have hout : ∀ u, p u ∈ outside L ↔ 0 < u.re := fun u => by
    constructor
    · intro h
      rcases lt_trichotomy u.re 0 with h' | h' | h'
      · exact absurd h (disjoint_left.1 (disjoint_inside_outside L) ((hin u).2 h'))
      · exact absurd ((hon u).2 h') h.1
      · exact h'
    · exact fun h => (mem_inside_or_mem_outside fun h' => h.ne' ((hon u).1 h')).resolve_left
        fun h' => h.not_gt ((hin u).1 h')
  refine ⟨p '' ball 0 ε, (hopen _ isOpen_ball).mem_nhds ⟨0, mem_ball_self hε, hp0⟩,
    fun y ⟨u, hu, e⟩ => e ▸ hεO hu, ?_, ?_⟩
  · rw [← image_inter_preimage, show p ⁻¹' inside L = {u | u.re < 0} from ext hin]
    exact ((convex_ball 0 ε).inter (convex_halfSpace_re_lt 0)).isPreconnected.image _
      hpc.continuousOn
  · rw [← image_inter_preimage, show p ⁻¹' outside L = {u | 0 < u.re} from ext hout]
    exact ((convex_ball 0 ε).inter (convex_halfSpace_re_gt 0)).isPreconnected.image _
      hpc.continuousOn

/-- A connected open set off a Jordan curve lies on one side, and near a point of the curve that
side is connected. -/
theorem exists_side {L G : Set ℂ} (hL : IsJordanCurve L) (hG : IsPreconnected G)
    (hGL : Disjoint G L) :
    ∃ V, IsOpen V ∧ G ⊆ V ∧ Disjoint V L ∧
      ∀ z ∈ L, ∀ O ∈ 𝓝 z, ∃ B ∈ 𝓝 z, B ⊆ O ∧ IsPreconnected (B ∩ V) := by
  by_cases h : ∃ a ∈ G, a ∈ inside L
  · obtain ⟨a, haG, ha⟩ := h
    refine ⟨inside L, hL.isOpen_inside, subset_inside_of_isPreconnected hG hGL haG ha,
      disjoint_inside L, fun z hz O hO => ?_⟩
    obtain ⟨B, h1, h2, h3, -⟩ := exists_preconnected_sides hL hz hO
    exact ⟨B, h1, h2, h3⟩
  · refine ⟨outside L, hL.isOpen_outside, fun a ha => ?_, disjoint_outside L,
      fun z hz O hO => ?_⟩
    · exact (mem_inside_or_mem_outside (disjoint_left.1 hGL ha)).resolve_left
        fun h' => h ⟨a, ha, h'⟩
    · obtain ⟨B, h1, h2, -, h4⟩ := exists_preconnected_sides hL hz hO
      exact ⟨B, h1, h2, h4⟩

/-- The sheet at a boundary point covers all nearby points of its side. -/
theorem sheet_mem_nhds {f : ℂ → ℂ} {W V L : Set ℂ} {p : ℂ} {δ : ℝ} (hδ : 0 < δ) (hW : IsOpen W)
    (hf : ContinuousOn f (closure W)) (hinj : InjOn f W) (hV : f '' W ⊆ V) (hVL : Disjoint V L)
    (hp : p ∈ closure W)
    (hbd : ∀ q ∈ closure W ∩ closedBall p δ, q ∉ W → f q ∈ L)
    (honly : ∀ q ∈ closure W ∩ closedBall p δ, f q = f p → q = p)
    (hV' : ∀ O ∈ 𝓝 (f p), ∃ B ∈ 𝓝 (f p), B ⊆ O ∧ IsPreconnected (B ∩ V)) :
    ∃ B ∈ 𝓝 (f p), B ∩ V ⊆ f '' (W ∩ ball p δ) := by
  set K := f '' (closure W ∩ sphere p δ) with hK
  have hKc : IsCompact K :=
    ((isCompact_sphere p δ).inter_left isClosed_closure).image_of_continuousOn
    (hf.mono inter_subset_left)
  have hKp : f p ∉ K := fun ⟨q, hq, e⟩ => by
    have := honly q ⟨hq.1, sphere_subset_closedBall hq.2⟩ e
    exact hδ.ne' (by simpa [this] using (mem_sphere.1 hq.2).symm)
  obtain ⟨B, hB, hBK, hBV⟩ := hV' Kᶜ (hKc.isClosed.isOpen_compl.mem_nhds hKp)
  refine ⟨B, hB, ?_⟩
  set G := f '' (W ∩ ball p δ) with hG
  have hsub : W ∩ ball p δ ⊆ W := inter_subset_left
  have hGo : IsOpen G := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hW.inter isOpen_ball)
    (hf.mono (hsub.trans subset_closure)) (hinj.mono hsub)
  have hcl : closure G ⊆ G ∪ K ∪ L := by
    have hc : IsCompact (closure W ∩ closedBall p δ) :=
      (isCompact_closedBall p δ).inter_left isClosed_closure
    refine (closure_minimal (image_mono fun q (hq : q ∈ W ∩ ball p δ) =>
      (⟨subset_closure hq.1, ball_subset_closedBall hq.2⟩ : q ∈ closure W ∩ closedBall p δ))
      (hc.image_of_continuousOn (hf.mono inter_subset_left)).isClosed).trans ?_
    rintro _ ⟨q, hq, rfl⟩
    by_cases hqW : q ∈ W
    · rcases (mem_closedBall.1 hq.2).lt_or_eq with h | h
      · exact Or.inl (Or.inl ⟨q, ⟨hqW, h⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨q, ⟨hq.1, h⟩, rfl⟩)
    · exact Or.inr (hbd q hq hqW)
  have hpG : f p ∈ closure G := by
    have hp' : p ∈ closure (W ∩ ball p δ) :=
      isOpen_ball.closure_inter ⟨hp, mem_ball_self hδ⟩
    exact ((hf p hp).mono (hsub.trans subset_closure)).mem_closure_image hp'
  obtain ⟨y, hyB, hyG⟩ := mem_closure_iff_nhds.1 hpG B hB
  refine hBV.subset_left_of_subset_union hGo isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun v hv => ?_)
    ⟨y, ⟨hyB, hV (image_mono hsub hyG)⟩, hyG⟩
  by_cases hvG : v ∈ closure G
  · rcases hcl hvG with (h | h) | h
    · exact Or.inl h
    · exact absurd h (hBK hv.1)
    · exact absurd h (disjoint_left.1 hVL hv.2)
  · exact Or.inr hvG

/-- Two different boundary points of the sheet of an injective map cannot go to one point of a
Jordan curve. -/
theorem false_of_two_sheets {f : ℂ → ℂ} {W L : Set ℂ} {p q : ℂ} (hW : IsOpen W)
    (hWp : IsPreconnected W) (hf : ContinuousOn f (closure W)) (hinj : InjOn f W)
    (hL : IsJordanCurve L) (hWL : Disjoint (f '' W) L) (hpq : p ≠ q) (hp : p ∈ closure W)
    (hq : q ∈ closure W) (hfpq : f p = f q) (hfp : f p ∈ L)
    (hbd : ∀ r ∈ ({p, q} : Set ℂ), ∀ᶠ u in 𝓝 r,
      u ∈ closure W → (u ∉ W → f u ∈ L) ∧ (f u = f r → u = r)) : False := by
  obtain ⟨V, hVo, hV, hVL, hV'⟩ := exists_side hL
    (hWp.image f (hf.mono subset_closure)) hWL
  have h2 : ∀ r ∈ ({p, q} : Set ℂ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u ∈ closedBall r δ,
      u ∈ closure W → (u ∉ W → f u ∈ L) ∧ (f u = f r → u = r) := by
    intro r hr
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (hbd r hr)
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ u hu
    exact hb ((mem_closedBall.1 hu).trans_lt hδ.2)
  have hd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < dist p q / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (half_pos (dist_pos.2 hpq)))
  obtain ⟨δ, ⟨⟨hδp, hδq⟩, hδd⟩, hδ⟩ :=
    ((((h2 p (mem_insert _ _)).and (h2 q (mem_insert_of_mem _ rfl))).and hd).and
      eventually_mem_nhdsWithin).exists
  obtain ⟨B, hB, hBs⟩ := sheet_mem_nhds hδ hW hf hinj hV hVL hp
    (fun u hu => (hδp u hu.2 hu.1).1) (fun u hu => (hδp u hu.2 hu.1).2) (hV' _ hfp)
  obtain ⟨B', hB', hBs'⟩ := sheet_mem_nhds hδ hW hf hinj hV hVL hq
    (fun u hu => (hδq u hu.2 hu.1).1) (fun u hu => (hδq u hu.2 hu.1).2)
    (hV' _ (hfpq ▸ hfp))
  have hcl : f p ∈ closure (f '' W) :=
    ((hf p hp).mono subset_closure).mem_closure_image hp
  obtain ⟨y, ⟨hyB, hyB'⟩, hy⟩ := mem_closure_iff_nhds.1 hcl _ (inter_mem hB (hfpq ▸ hB'))
  obtain ⟨u, ⟨hu, hu'⟩, e⟩ := hBs ⟨hyB, hV hy⟩
  obtain ⟨v, ⟨hv, hv'⟩, e'⟩ := hBs' ⟨hyB', hV hy⟩
  obtain rfl := hinj hu hv (e.trans e'.symm)
  rw [mem_ball] at hu' hv'
  have := dist_triangle p u q
  rw [dist_comm p u] at this
  linarith

/-! ### The standard pair of pants -/


/-- A boundary circle of the standard pair of pants is round, with centre `0`, `-1` or `1`. -/
theorem mem_pantsCircles {C : Set ℂ} :
    C ∈ Planar.circles 2 Planar.pantsHoles ↔
      C = sphere 0 2 ∨ C = sphere (-1) (1 / 2) ∨ C = sphere 1 (1 / 2) := by
  simp [Planar.circles, Planar.pantsHoles, eq_comm]

/-- The closed pair of pants is its interior and its three circles. -/
theorem mem_pants_iff {z : ℂ} :
    z ∈ (Planar.holedDisc 2 Planar.pantsHoles) ↔
      z ∈ (Planar.openHoledDisc 2 Planar.pantsHoles) ∨
        ∃ C ∈ Planar.circles 2 Planar.pantsHoles, z ∈ C := by
  have h := Set.ext_iff.1 pants_boundary_eq z
  have hsub : (Planar.openHoledDisc 2 Planar.pantsHoles) ⊆ (Planar.holedDisc 2 Planar.pantsHoles) :=
    openHoledDisc_subset _ _
  simp only [Set.mem_sdiff, mem_union] at h
  refine ⟨fun hz => ?_, ?_⟩
  · by_cases hW : z ∈ (Planar.openHoledDisc 2 Planar.pantsHoles)
    · exact Or.inl hW
    rcases h.1 ⟨hz, hW⟩ with (h' | h') | h'
    · exact Or.inr ⟨_, mem_pantsCircles.2 (Or.inl rfl), h'⟩
    · exact Or.inr ⟨_, mem_pantsCircles.2 (Or.inr (Or.inl rfl)), h'⟩
    · exact Or.inr ⟨_, mem_pantsCircles.2 (Or.inr (Or.inr rfl)), h'⟩
  · rintro (hz | ⟨C, hC, hz⟩)
    · exact hsub hz
    · rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
      · exact (h.2 (Or.inl (Or.inl hz))).1
      · exact (h.2 (Or.inl (Or.inr hz))).1
      · exact (h.2 (Or.inr hz)).1

/-- The circles do not meet the open pair of pants. -/
theorem notMem_open_of_mem_circle {C : Set ℂ} (hC : C ∈ Planar.circles 2 Planar.pantsHoles)
    {z : ℂ} (hz : z ∈ C) : z ∉ (Planar.openHoledDisc 2 Planar.pantsHoles) := by
  intro h
  have hb := Set.ext_iff.1 pants_boundary_eq z
  simp only [Set.mem_sdiff, mem_union] at hb
  rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
  · exact (hb.2 (Or.inl (Or.inl hz))).2 h
  · exact (hb.2 (Or.inl (Or.inr hz))).2 h
  · exact (hb.2 (Or.inr hz)).2 h

/-- The closed pair of pants is the closure of the open one. -/
theorem closure_pants :
    closure (Planar.openHoledDisc 2 Planar.pantsHoles) =
      (Planar.holedDisc 2 Planar.pantsHoles) := by
  refine Subset.antisymm (closure_minimal (openHoledDisc_subset _ _)
    (isCompact_holedDisc _ _).isClosed) fun z hz => ?_
  rcases mem_pants_iff.1 hz with h | ⟨C, hC, hzC⟩
  · exact subset_closure h
  obtain ⟨c, r, rfl, hr⟩ : ∃ c : ℂ, ∃ r : ℝ, C = sphere c r ∧
      ((c = 0 ∧ r = 2) ∨ ((c = -1 ∨ c = 1) ∧ r = 1 / 2)) := by
    rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
    exacts [⟨0, 2, rfl, Or.inl ⟨rfl, rfl⟩⟩, ⟨-1, _, rfl, Or.inr ⟨Or.inl rfl, rfl⟩⟩,
      ⟨1, _, rfl, Or.inr ⟨Or.inr rfl, rfl⟩⟩]
  rw [mem_sphere_iff_norm] at hzC
  have hcont : Continuous fun t : ℝ => c + (t : ℂ) * (z - c) := by fun_prop
  have key : ∀ t : ℝ, 0 < t →
      ((c = 0 ∧ 3 / 4 < t ∧ t < 1) ∨ ((c = -1 ∨ c = 1) ∧ 1 < t ∧ t < 2)) →
      c + (t : ℂ) * (z - c) ∈ (Planar.openHoledDisc 2 Planar.pantsHoles) := by
    intro t ht hcase
    set u := (t : ℂ) * (z - c) with hu
    have hn : ‖u‖ = t * r := by
      rw [hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, hzC]
    simp only [Planar.openHoledDisc, Planar.pantsHoles, Set.mem_sdiff, mem_ball, mem_iUnion,
      mem_closedBall, dist_eq_norm, Finset.mem_insert, Finset.mem_singleton, exists_prop,
      exists_eq_or_imp, exists_eq_left, sub_zero, not_or, not_le, sub_neg_eq_add]
    have hr' : r = 2 ∧ c = 0 ∨ r = 1 / 2 ∧ (c = -1 ∨ c = 1) := hr.imp And.symm And.symm
    rcases hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      rcases hcase with ⟨hc, h1, h2⟩ | ⟨hc, h1, h2⟩ <;> norm_num at hc
    · have e1 := norm_sub_le (u + 1) 1
      have e2 := norm_add_le (u - 1) 1
      rw [add_sub_cancel_right, norm_one] at e1
      rw [sub_add_cancel, norm_one] at e2
      rw [zero_add]
      exact ⟨by linarith, by linarith, by linarith⟩
    · have e1 := norm_add_le (-1 : ℂ) u
      have e2 := norm_add_le (-1 + u - 1) (-u)
      rw [norm_neg, norm_one] at e1
      rw [show -1 + u - 1 + -u = (-2 : ℂ) by ring, norm_neg, norm_neg] at e2
      norm_num at e2
      refine ⟨by linarith, ?_, by linarith⟩
      rw [neg_add_cancel_comm]
      linarith
    · have e1 := norm_add_le (1 : ℂ) u
      have e2 := norm_add_le (1 + u + 1) (-u)
      rw [norm_one] at e1
      rw [show 1 + u + 1 + -u = (2 : ℂ) by ring, norm_neg] at e2
      norm_num at e2
      refine ⟨by linarith, by linarith, ?_⟩
      rw [add_sub_cancel_left]
      linarith
  rcases hr with ⟨rfl, rfl⟩ | ⟨hc, rfl⟩
  · refine mem_closure_of_tendsto (b := 𝓝[<] (1 : ℝ))
      ((hcont.tendsto' 1 z (by simp)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (3 / 4 : ℝ) < 1 by norm_num)] with t ht
    exact key t (by linarith [ht.1]) (Or.inl ⟨rfl, ht.1, ht.2⟩)
  · refine mem_closure_of_tendsto (b := 𝓝[>] (1 : ℝ))
      ((hcont.tendsto' 1 z (by simp)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with t ht
    exact key t (by linarith [ht.1]) (Or.inr ⟨hc, ht.1, ht.2⟩)

/-- The circles of the standard pair of pants are pairwise disjoint. -/
theorem eq_of_mem_pantsCircles {C D : Set ℂ} (hC : C ∈ Planar.circles 2 Planar.pantsHoles)
    (hD : D ∈ Planar.circles 2 Planar.pantsHoles) {z : ℂ} (h : z ∈ C) (h' : z ∈ D) : C = D := by
  have e1 := norm_le_norm_sub_add z (-1 : ℂ)
  have e2 := norm_le_norm_sub_add z (1 : ℂ)
  have e3 := norm_sub_le (z - -1) (z - 1)
  rw [norm_neg, norm_one] at e1
  rw [norm_one] at e2
  rw [show z - -1 - (z - 1) = 2 by ring, Complex.norm_ofNat] at e3
  rcases mem_pantsCircles.1 hC with rfl | rfl | rfl <;>
    rcases mem_pantsCircles.1 hD with rfl | rfl | rfl <;> try rfl
  all_goals
    rw [mem_sphere_iff_norm] at h h'
    try simp only [sub_zero] at h h'
    exfalso
    linarith

/-- **Injectivity.**  A map of the closed pair of pants, injective inside and on each circle,
whose circles go to members of a disjoint family of Jordan curves avoided by the open part, is
injective. -/
theorem injOn_pants {f : ℂ → ℂ} {𝒞 : Set (Set ℂ)}
    (hf : ContinuousOn f (Planar.holedDisc 2 Planar.pantsHoles))
    (hinj : InjOn f (Planar.openHoledDisc 2 Planar.pantsHoles))
    (h𝒞 : 𝒞.PairwiseDisjoint id) (hJ : ∀ L ∈ 𝒞, IsJordanCurve L)
    (hW : ∀ L ∈ 𝒞, Disjoint (f '' (Planar.openHoledDisc 2 Planar.pantsHoles)) L)
    (hC : ∀ C ∈ Planar.circles 2 Planar.pantsHoles, InjOn f C ∧ f '' C ∈ 𝒞) :
    InjOn f (Planar.holedDisc 2 Planar.pantsHoles) := by
  intro p hp q hq e
  by_contra hne
  rcases mem_pants_iff.1 hp with hpW | ⟨C, hCm, hpC⟩ <;>
    rcases mem_pants_iff.1 hq with hqW | ⟨D, hDm, hqD⟩
  · exact hne (hinj hpW hqW e)
  · exact disjoint_left.1 (hW _ (hC D hDm).2) (mem_image_of_mem f hpW)
      (e ▸ mem_image_of_mem f hqD)
  · exact disjoint_left.1 (hW _ (hC C hCm).2) (mem_image_of_mem f hqW)
      (e.symm ▸ mem_image_of_mem f hpC)
  · have hCD : f '' C = f '' D := h𝒞.elim_set (hC C hCm).2 (hC D hDm).2 (f p)
      (mem_image_of_mem f hpC) (e ▸ mem_image_of_mem f hqD)
    refine false_of_two_sheets (L := f '' C) (isOpen_openHoledDisc _ _) ?_
      (closure_pants ▸ hf) hinj (hJ _ (hC C hCm).2) (hW _ (hC C hCm).2) hne (closure_pants ▸ hp)
      (closure_pants ▸ hq) e (mem_image_of_mem f hpC) ?_
    · rw [← PantsModel.inner_eq]
      exact PantsModel.isPreconnected_inner
    · have aux : ∀ r C', C' ∈ Planar.circles 2 Planar.pantsHoles → r ∈ C' → f '' C' = f '' C →
          ∀ᶠ u in 𝓝 r, u ∈ closure (Planar.openHoledDisc 2 Planar.pantsHoles) →
            (u ∉ (Planar.openHoledDisc 2 Planar.pantsHoles) → f u ∈ f '' C) ∧
              (f u = f r → u = r) := by
        intro r C' hC' hr himg
        have hfar : ∀ᶠ u in 𝓝 r, ∀ D' ∈ Planar.circles 2 Planar.pantsHoles, u ∈ D' → D' = C' := by
          have hfin : (Planar.circles 2 Planar.pantsHoles).Finite :=
            ((Finset.finite_toSet _).image _).insert _
          refine (eventually_all_finite hfin).2 fun D' hD' => ?_
          by_cases hDC : D' = C'
          · exact Eventually.of_forall fun _ _ => hDC
          · have hcl : IsClosed D' := by
              rcases mem_pantsCircles.1 hD' with rfl | rfl | rfl <;> exact isClosed_sphere
            filter_upwards [hcl.isOpen_compl.mem_nhds fun h =>
              hDC (eq_of_mem_pantsCircles hD' hC' h hr)] with u hu h
            exact absurd h hu
        filter_upwards [hfar] with u hu huc
        rw [closure_pants] at huc
        refine ⟨fun huW => ?_, fun hur => ?_⟩
        · obtain ⟨D', hD', huD⟩ := (mem_pants_iff.1 huc).resolve_left huW
          exact himg ▸ mem_image_of_mem f (hu D' hD' huD ▸ huD)
        · rcases mem_pants_iff.1 huc with huW | ⟨D', hD', huD⟩
          · exact absurd (hur ▸ mem_image_of_mem f hr)
              (disjoint_left.1 (hW _ (hC C' hC').2) (mem_image_of_mem f huW))
          · exact (hC C' hC').1 (hu D' hD' huD ▸ huD) hr hur
      rintro r (rfl | rfl)
      exacts [aux r C hCm hpC rfl, aux r D hDm hqD hCD.symm]

/-- **Extension.**  An embedding of the closed pair of pants in the plane with the open part
inside the image of the outer circle extends to a homeomorphism of the plane. -/
theorem exists_homeomorph_extend {f : ℂ → ℂ}
    (hf : ContinuousOn f (Planar.holedDisc 2 Planar.pantsHoles))
    (hinj : InjOn f (Planar.holedDisc 2 Planar.pantsHoles))
    (hins : f '' (Planar.openHoledDisc 2 Planar.pantsHoles) ⊆ inside (f '' sphere 0 2)) :
    ∃ g : ℂ ≃ₜ ℂ, EqOn g f (Planar.holedDisc 2 Planar.pantsHoles) := by
  classical
  have hcm : ∀ c r, sphere c r ∈ Planar.circles 2 Planar.pantsHoles →
      sphere c r ⊆ (Planar.holedDisc 2 Planar.pantsHoles) :=
    fun c r h z hz => mem_pants_iff.2 (Or.inr ⟨_, h, hz⟩)
  have h0 := mem_pantsCircles.2 (Or.inl (rfl : sphere (0 : ℂ) 2 = sphere 0 2))
  have hl := mem_pantsCircles.2 (Or.inr (Or.inl (rfl : sphere (-1 : ℂ) (1 / 2) = sphere _ _)))
  have hr := mem_pantsCircles.2 (Or.inr (Or.inr (rfl : sphere (1 : ℂ) (1 / 2) = sphere _ _)))
  have hj : ∀ c r, 0 < r → sphere c r ∈ Planar.circles 2 Planar.pantsHoles →
      IsJordanCurve (f '' sphere c r) := by
    intro c r hr hm
    obtain ⟨γ, hγ, hγi, hγr⟩ := Surface.GenusTwo.isJordanCurve_sphere_center c hr
    refine ⟨f ∘ γ, (hf.mono (hcm c r hm)).comp_continuous hγ fun x => hγr ▸ mem_range_self x,
      fun x y e => hγi (hinj (hcm c r hm (hγr ▸ mem_range_self x))
        (hcm c r hm (hγr ▸ mem_range_self y)) e), by rw [range_comp, hγr]⟩
  set J := f '' sphere 0 2 with hJdef
  set A := f '' sphere (-1) (1 / 2) with hAdef
  set B := f '' sphere 1 (1 / 2) with hBdef
  have hJ : IsJordanCurve J := hj 0 2 two_pos h0
  have hA : IsJordanCurve A := hj _ _ (by norm_num) hl
  have hB : IsJordanCurve B := hj _ _ (by norm_num) hr
  have hWP : (Planar.openHoledDisc 2 Planar.pantsHoles) ⊆ (Planar.holedDisc 2 Planar.pantsHoles) :=
    openHoledDisc_subset _ _
  have hWc : IsPreconnected (f '' (Planar.openHoledDisc 2 Planar.pantsHoles)) :=
    (PantsModel.inner_eq ▸ PantsModel.isPreconnected_inner).image f (hf.mono hWP)
  have hdisj : ∀ {C D : Set ℂ}, C ⊆ (Planar.holedDisc 2 Planar.pantsHoles) →
      D ⊆ (Planar.holedDisc 2 Planar.pantsHoles) → Disjoint C D →
      Disjoint (f '' C) (f '' D) := fun hC hD h => disjoint_left.2 <| by
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    exact disjoint_left.1 h hu (hinj (hD hv) (hC hu) e ▸ hv)
  have hWC : ∀ c r, sphere c r ∈ Planar.circles 2 Planar.pantsHoles →
      Disjoint (f '' (Planar.openHoledDisc 2 Planar.pantsHoles)) (f '' sphere c r) :=
    fun c r h => hdisj hWP (hcm c r h)
    (disjoint_left.2 fun z hz hzC => notMem_open_of_mem_circle h hzC hz)
  have hcl : ∀ c r, sphere c r ∈ Planar.circles 2 Planar.pantsHoles →
      f '' sphere c r ⊆ closure (f '' (Planar.openHoledDisc 2 Planar.pantsHoles)) := by
    rintro c r hm _ ⟨z, hz, rfl⟩
    exact ((hf z (hcm c r hm hz)).mono hWP).mem_closure_image (closure_pants ▸ hcm c r hm hz)
  have hAJ : Disjoint A J := hdisj (hcm _ _ hl) (hcm _ _ h0) (disjoint_left.2 fun z hz hz' =>
    absurd (eq_of_mem_pantsCircles hl h0 hz hz') fun e => by
      have : (-1 + (1 / 2 : ℝ) : ℂ) ∈ sphere (0 : ℂ) 2 := e ▸ by norm_num
      norm_num at this)
  have hBJ : Disjoint B J := hdisj (hcm _ _ hr) (hcm _ _ h0) (disjoint_left.2 fun z hz hz' =>
    absurd (eq_of_mem_pantsCircles hr h0 hz hz') fun e => by
      have : (1 + (1 / 2 : ℝ) : ℂ) ∈ sphere (0 : ℂ) 2 := e ▸ by norm_num
      norm_num at this)
  have hAB : Disjoint A B := hdisj (hcm _ _ hl) (hcm _ _ hr) (disjoint_left.2 fun z hz hz' =>
    absurd (eq_of_mem_pantsCircles hl hr hz hz') fun e => by
      have : (-1 + (1 / 2 : ℝ) : ℂ) ∈ sphere (1 : ℂ) (1 / 2) := e ▸ by norm_num
      norm_num at this)
  -- the two small curves lie inside the large one and outside each other
  have hin : ∀ c r, sphere c r ∈ Planar.circles 2 Planar.pantsHoles →
      Disjoint (f '' sphere c r) J → f '' sphere c r ⊆ inside J := fun c r hm hd y hy => by
    have := closure_mono hins (hcl c r hm hy)
    rw [hJ.closure_inside] at this
    exact this.resolve_right (disjoint_left.1 hd hy)
  have hAin := hin _ _ hl hAJ
  have hBin := hin _ _ hr hBJ
  have hout : ∀ c r, sphere c r ∈ Planar.circles 2 Planar.pantsHoles →
      IsJordanCurve (f '' sphere c r) → f '' sphere c r ⊆ inside J →
      J ⊆ outside (f '' sphere c r) ∧ inside (f '' sphere c r) ⊆ inside J ∧
        f '' (Planar.openHoledDisc 2 Planar.pantsHoles) ⊆ outside (f '' sphere c r) := by
    intro c r hm hL hLJ
    set L := f '' sphere c r
    have hoJ : outside J ⊆ outside L := by
      obtain ⟨a, ha⟩ := hJ.isConnected_outside.nonempty
      have hd : Disjoint (outside J) L :=
        (disjoint_inside_outside J).symm.mono_right hLJ
      intro y hy
      refine (mem_inside_or_mem_outside (disjoint_left.1 hd hy)).resolve_left fun h => ?_
      exact not_isBounded_outside hJ.isCompact ((isBounded_inside hL.isCompact).subset
        (subset_inside_of_isPreconnected hJ.isConnected_outside.isPreconnected hd hy h))
    have hJL : J ⊆ outside L := fun y hy => by
      have := closure_mono hoJ (hJ.frontier_outside ▸ hy).1
      rw [hL.closure_outside] at this
      exact this.resolve_right fun h => disjoint_left.1 (disjoint_inside J) (hLJ h) hy
    have hiJ : inside L ⊆ inside J := fun y hy => by
      have hyJ : y ∉ J := fun h => disjoint_left.1 (disjoint_inside_outside L) hy (hJL h)
      exact (mem_inside_or_mem_outside hyJ).resolve_right fun h =>
        disjoint_left.1 (disjoint_inside_outside L) hy (hoJ h)
    refine ⟨hJL, hiJ, fun y hy => (mem_inside_or_mem_outside
      (disjoint_left.1 (hWC c r hm) hy)).resolve_left fun h => ?_⟩
    have hsub := closure_mono (subset_inside_of_isPreconnected hWc (hWC c r hm) hy h)
    obtain ⟨x, hx⟩ := hJ.nonempty
    have := hsub (hcl 0 2 h0 hx)
    rw [hL.closure_inside] at this
    rcases this with h' | h'
    · exact disjoint_left.1 (disjoint_inside_outside L) h' (hJL hx)
    · exact (hJL hx).1 h'
  obtain ⟨hJA, hAJ', hWA⟩ := hout _ _ hl hA hAin
  obtain ⟨hJB, hBJ', hWB⟩ := hout _ _ hr hB hBin
  have hBA : B ⊆ outside A := fun y hy => by
    have := closure_mono hWA (hcl _ _ hr hy)
    rw [hA.closure_outside] at this
    exact this.resolve_right fun h => disjoint_left.1 hAB h hy
  have hABo : A ⊆ outside B := fun y hy => by
    have := closure_mono hWB (hcl _ _ hl hy)
    rw [hB.closure_outside] at this
    exact this.resolve_right fun h => disjoint_left.1 hAB hy h
  have hcells : cell A ⊆ outside B := hA.cell_subset_outside hABo hBA
  -- extensions over the two holes and over the outside
  obtain ⟨FA, hFAc, hFAi, hFAimg, hFAeq⟩ := exists_homeomorph_cell
    (Surface.GenusTwo.isJordanCurve_sphere_center (-1) (by norm_num : (0 : ℝ) < 1 / 2)) hA
    (hf.mono (hcm _ _ hl)) (hinj.mono (hcm _ _ hl)) rfl
  obtain ⟨FB, hFBc, hFBi, hFBimg, hFBeq⟩ := exists_homeomorph_cell
    (Surface.GenusTwo.isJordanCurve_sphere_center 1 (by norm_num : (0 : ℝ) < 1 / 2)) hB
    (hf.mono (hcm _ _ hr)) (hinj.mono (hcm _ _ hr)) rfl
  obtain ⟨G, hG⟩ := exists_homeomorph_plane (isJordanCurve_sphere two_pos) hJ
    (hf.mono (hcm _ _ h0)) (hinj.mono (hcm _ _ h0)) rfl
  have hcellball : ∀ c : ℂ, cell (sphere c (1 / 2)) = closedBall c (1 / 2) := fun c => by
    rw [cell, Surface.GenusTwo.inside_sphere_center c (by norm_num), ball_union_sphere]
  rw [hcellball] at hFAc hFAi hFAimg hFBc hFBi hFBimg
  have hGout : ∀ z : ℂ, 2 < ‖z‖ → G z ∈ outside J := fun z hz => by
    refine (mem_inside_or_mem_outside ?_).resolve_left ?_
    · rintro ⟨w, hw, e⟩
      rw [← hG hw] at e
      exact hz.ne' (G.injective e ▸ mem_sphere_zero_iff_norm.1 hw)
    · rw [show J = G '' sphere 0 2 from (hG.image_eq).symm, inside_image,
        G.injective.mem_set_image, inside_sphere two_pos, mem_ball_zero_iff]
      exact hz.not_gt
  let k : ℂ → ℂ := fun z =>
    if z ∈ closedBall (-1 : ℂ) (1 / 2) then FA z
    else if z ∈ closedBall (1 : ℂ) (1 / 2) then FB z
    else if 2 ≤ ‖z‖ then G z else f z
  have hfar : ∀ z : ℂ, z ∈ closedBall (-1 : ℂ) (1 / 2) →
      z ∉ closedBall (1 : ℂ) (1 / 2) ∧ ‖z‖ < 2 := fun z hz => by
    rw [mem_closedBall_iff_norm, sub_neg_eq_add] at hz
    refine ⟨fun h => ?_, ?_⟩
    · rw [mem_closedBall_iff_norm] at h
      have := norm_sub_le (z + 1) (z - 1)
      ring_nf at this h hz
      norm_num at this h hz
      linarith
    · have := norm_sub_le (z + 1) (1 : ℂ)
      norm_num at this
      linarith
  have hfarB : ∀ z : ℂ, z ∈ closedBall (1 : ℂ) (1 / 2) → ‖z‖ < 2 := fun z hz => by
    rw [mem_closedBall_iff_norm] at hz
    have := norm_le_norm_sub_add z (1 : ℂ)
    norm_num at this
    linarith
  have kA : EqOn k FA (closedBall (-1) (1 / 2)) := fun z hz => if_pos hz
  have kB : EqOn k FB (closedBall 1 (1 / 2)) := fun z hz => by
    simp only [k, if_neg fun h => (hfar z h).1 hz, if_pos hz]
  have kG : EqOn k G {z | 2 ≤ ‖z‖} := fun z (hz : 2 ≤ ‖z‖) => by
    simp only [k, if_neg fun h => (hfar z h).2.not_ge hz, if_neg fun h => (hfarB z h).not_ge hz,
      if_pos hz]
  have kW : EqOn k f (Planar.openHoledDisc 2 Planar.pantsHoles) := fun z hz => by
    have h1 : z ∉ closedBall (-1 : ℂ) (1 / 2) := fun h =>
      hz.2 (mem_iUnion₂.2 ⟨-1, by simp [Planar.pantsHoles], h⟩)
    have h2 : z ∉ closedBall (1 : ℂ) (1 / 2) := fun h =>
      hz.2 (mem_iUnion₂.2 ⟨1, by simp [Planar.pantsHoles], h⟩)
    simp only [k, if_neg h1, if_neg h2, if_neg (mem_ball_zero_iff.1 hz.1).not_ge]
  have kP : EqOn k f (Planar.holedDisc 2 Planar.pantsHoles) := fun z hz => by
    rcases mem_pants_iff.1 hz with h | ⟨C, hC, hzC⟩
    · exact kW h
    · rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
      · exact (kG (mem_sphere_zero_iff_norm.1 hzC).ge).trans (hG hzC)
      · exact (kA (sphere_subset_closedBall hzC)).trans (hFAeq hzC)
      · exact (kB (sphere_subset_closedBall hzC)).trans (hFBeq hzC)
  have hcover : ∀ z : ℂ, (z ∈ closedBall (-1 : ℂ) (1 / 2) ∨ z ∈ closedBall (1 : ℂ) (1 / 2)) ∨
      (2 ≤ ‖z‖ ∨ z ∈ (Planar.openHoledDisc 2 Planar.pantsHoles)) := fun z => by
    by_contra h
    simp only [not_or, not_le] at h
    refine h.2.2 ⟨mem_ball_zero_iff.2 h.2.1, fun hz => ?_⟩
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
    simp only [Planar.pantsHoles, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    exacts [h.1.1 hzc, h.1.2 hzc]
  have hclosedG : IsClosed {z : ℂ | 2 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have hkc : Continuous k := by
    have huniv : (univ : Set ℂ) =
        closedBall (-1) (1 / 2) ∪ closedBall 1 (1 / 2) ∪
          ({z | 2 ≤ ‖z‖} ∪ (Planar.holedDisc 2 Planar.pantsHoles)) := by
      refine (eq_univ_of_forall fun z => ?_).symm
      exact (hcover z).imp id (Or.imp id fun h => hWP h)
    rw [← continuousOn_univ, huniv]
    exact ((hFAc.congr kA).union_of_isClosed (hFBc.congr kB) isClosed_closedBall
      isClosed_closedBall).union_of_isClosed
      ((G.continuous.continuousOn.congr kG).union_of_isClosed (hf.congr kP) hclosedG
        (isCompact_holedDisc _ _).isClosed) (isClosed_closedBall.union isClosed_closedBall)
      (hclosedG.union (isCompact_holedDisc _ _).isClosed)
  -- the four images
  have iA : ∀ z ∈ closedBall (-1 : ℂ) (1 / 2), k z ∈ cell A := fun z hz => by
    rw [kA hz, ← hFAimg]
    exact mem_image_of_mem _ hz
  have iB : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), k z ∈ cell B := fun z hz => by
    rw [kB hz, ← hFBimg]
    exact mem_image_of_mem _ hz
  have iG : ∀ z : ℂ, 2 ≤ ‖z‖ → k z ∈ outside J ∪ J := fun z hz => by
    rw [kG hz]
    rcases hz.lt_or_eq with h | h
    · exact Or.inl (hGout z h)
    · exact Or.inr (hG (mem_sphere_zero_iff_norm.2 h.symm) ▸ mem_image_of_mem _
        (mem_sphere_zero_iff_norm.2 h.symm))
  have iW : ∀ z ∈ (Planar.openHoledDisc 2 Planar.pantsHoles),
      k z ∈ inside J ∩ (outside A ∩ outside B) := fun z hz => by
    rw [kW hz]
    exact ⟨hins (mem_image_of_mem _ hz), hWA (mem_image_of_mem _ hz), hWB (mem_image_of_mem _ hz)⟩
  have hcellin : ∀ {L : Set ℂ}, inside L ⊆ inside J → L ⊆ inside J →
      ∀ {y}, y ∈ cell L → y ∈ inside J := fun h h' y hy => hy.elim (fun a => h a) fun a => h' a
  have hki : Function.Injective k := by
    have nAB : ∀ {y}, y ∈ cell A → y ∉ cell B := fun hy hy' => by
      have := hcells hy
      rcases hy' with h | h
      · exact disjoint_left.1 (disjoint_inside_outside B) h this
      · exact this.1 h
    have nG : ∀ {y}, y ∈ inside J → y ∉ outside J ∪ J := fun hy h => h.elim
      (fun h => disjoint_left.1 (disjoint_inside_outside J) hy h) fun h => hy.1 h
    have nW : ∀ {L : Set ℂ} {y}, y ∈ outside L → y ∉ cell L := fun hy h => h.elim
      (fun h => disjoint_left.1 (disjoint_inside_outside _) h hy) fun h => hy.1 h
    intro u v e
    rcases hcover u with (hu | hu) | (hu | hu) <;> rcases hcover v with (hv | hv) | (hv | hv)
    · exact hFAi hu hv (by rwa [kA hu, kA hv] at e)
    · exact absurd (e ▸ iB v hv) (nAB (iA u hu))
    · exact absurd (e ▸ iG v hv) (nG (hcellin hAJ' hAin (iA u hu)))
    · exact absurd (e ▸ iA u hu) (nW (iW v hv).2.1)
    · exact absurd (e.symm ▸ iB u hu) (nAB (iA v hv))
    · exact hFBi hu hv (by rwa [kB hu, kB hv] at e)
    · exact absurd (e ▸ iG v hv) (nG (hcellin hBJ' hBin (iB u hu)))
    · exact absurd (e ▸ iB u hu) (nW (iW v hv).2.2)
    · exact absurd (e.symm ▸ iG u hu) (nG (hcellin hAJ' hAin (iA v hv)))
    · exact absurd (e.symm ▸ iG u hu) (nG (hcellin hBJ' hBin (iB v hv)))
    · exact G.injective (by rwa [kG hu, kG hv] at e)
    · exact absurd (e ▸ iG u hu) (nG (iW v hv).1)
    · exact absurd (e.symm ▸ iA v hv) (nW (iW u hu).2.1)
    · exact absurd (e.symm ▸ iB v hv) (nW (iW u hu).2.2)
    · exact absurd (e.symm ▸ iG v hv) (nG (iW u hu).1)
    · exact hinj (hWP hu) (hWP hv) (by rwa [kW hu, kW hv] at e)
  have hks : Function.Surjective k := by
    rw [← range_eq_univ]
    have hopen : IsOpen (range k) := by
      rw [← image_univ]
      exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_univ hkc.continuousOn hki.injOn
    have hclosed : IsClosed (range k) := by
      have e : range k = k '' closedBall 0 2 ∪ G '' {z | 2 ≤ ‖z‖} := by
        rw [← kG.image_eq, ← image_univ, ← image_union]
        congr 1
        refine (eq_univ_of_forall fun z => ?_).symm
        exact (le_total ‖z‖ 2).imp mem_closedBall_zero_iff.2 id
      rw [e]
      exact ((isCompact_closedBall 0 2).image hkc).isClosed.union (G.isClosedMap _ hclosedG)
    exact IsClopen.eq_univ ⟨hclosed, hopen⟩ (range_nonempty k)
  obtain ⟨g, hg⟩ := exists_homeomorph_of_bijective hkc ⟨hki, hks⟩
  exact ⟨g, fun z hz => (hg z).trans (kP hz)⟩

end BordismPresentation.GenusZero
