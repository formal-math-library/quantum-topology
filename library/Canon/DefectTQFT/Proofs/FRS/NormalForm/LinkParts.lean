/-
The parts of the pulled net between the centres.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.NormalNet

/-!
# Links

Cut at circles between the cores and the small discs, a ribbon beyond the line of depth `1` gives
with the rays to its two ends a connected part of the starred points, which reaches from the
centre of a vertex or insertion to that of an edge.  These parts are apart and cover all deep
starred points save the centres.

## Main definitions

* `DefectTQFT.FRS.Network.RayData.rayPoint`: the points of the rays.
* `DefectTQFT.FRS.Network.RayData.IsSizing.linkSet`: the part of one ribbon.

## Main results

* `DefectTQFT.FRS.Network.IsNormal.exists_linkSet`: the parts are as said.
* `DefectTQFT.FRS.Network.IsNormal.exists_mem_linkSet`: they cover.
* `DefectTQFT.FRS.Network.IsNormal.eq_of_mem_linkSet`: they are apart.
-/

open CategoryTheory MonoidalCategory Set Metric Filter Function
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.Net

/-- A curve which starts well inside a concentric disc, stays in it up to each of its times
there and leaves it, meets its circle for the first time when leaving it, if the distance is
injective along the curve outside a smaller disc. -/
theorem Disc.exists_exit_time {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [T2Space X] (V : Disc X) {γ : ℝ → X}
    (hc : ContinuousOn γ (Icc 0 1)) {κ ρ : ℝ} (hκ : κ < ρ) (hρ : ρ < V.radius) (hρ0 : 0 < ρ)
    (h0 : γ 0 ∈ V.carrier ∧ dist (V.coord (γ 0)) V.centre < κ) (h1 : γ 1 ∉ V.within ρ)
    (hdown : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ V.within ρ → ∀ v ∈ Icc 0 u, γ v ∈ V.within ρ)
    (hinj : ∀ a b, Icc a b ⊆ Icc (0 : ℝ) 1 →
      (∀ u ∈ Icc a b, γ u ∈ V.carrier ∧ κ ≤ dist (V.coord (γ u)) V.centre) →
        InjOn (fun u => dist (V.coord (γ u)) V.centre) (Icc a b)) :
    ∃ s ∈ Ioo (0 : ℝ) 1, (∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ V.within ρ ↔ u ≤ s) ∧
      dist (V.coord (γ s)) V.centre = ρ ∧
      ∀ u ∈ Icc 0 s, dist (V.coord (γ u)) V.centre = ρ → u = s := by
  set T := Icc (0 : ℝ) 1 ∩ γ ⁻¹' V.within ρ with hT
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc
      ((V.within_eq_shrink hρ0 hρ.le).symm ▸ (V.shrink ρ hρ0 hρ.le).isClosed_carrier))
    inter_subset_left
  have h0T : (0 : ℝ) ∈ T :=
    ⟨left_mem_Icc.2 zero_le_one, h0.1.1, mem_closedBall.2 (h0.2.trans hκ).le⟩
  obtain ⟨hs, hsin⟩ := hTc.sSup_mem ⟨0, h0T⟩
  set s := sSup T
  have hiff : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ V.within ρ ↔ u ≤ s := fun u hu =>
    ⟨fun h => le_csSup hTc.bddAbove ⟨hu, h⟩, fun h => hdown s hs hsin u ⟨hu.1, h⟩⟩
  have hs1 : s < 1 := hs.2.lt_of_ne fun e =>
    h1 ((hiff 1 (right_mem_Icc.2 zero_le_one)).2 e.ge)
  have hsd : dist (V.coord (γ s)) V.centre = ρ := by
    refine le_antisymm (mem_closedBall.1 hsin.2) (not_lt.1 fun hlt => ?_)
    have hev : ∀ᶠ u in 𝓝[Icc 0 1] s, γ u ∈ (V.shrink ρ hρ0 hρ.le).openPart :=
      (hc s hs).eventually_mem ((Disc.isOpen_openPart _).mem_nhds ⟨hsin.1, hlt⟩)
    have : ∀ᶠ u in 𝓝[Ioi s] s, u ≤ s := by
      refine (eventually_nhdsWithin_iff.1 hev).filter_mono nhdsWithin_le_nhds |>.mp ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs1)]
        with u (hu : s < u) (hu1 : u < 1) h
      have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hu.le, hu1.le⟩
      exact (hiff u hu01).1 ⟨(h hu01).1, ball_subset_closedBall (h hu01).2⟩
    obtain ⟨u, hu, hu'⟩ := (this.and self_mem_nhdsWithin).exists
    exact not_lt.2 hu (show s < u from hu')
  have hs0 : 0 < s := hs.1.lt_of_ne fun e => by
    rw [← e] at hsd
    linarith [h0.2]
  refine ⟨s, ⟨hs0, hs1⟩, hiff, hsd, fun u hu hud => ?_⟩
  by_contra hne
  have hus : u < s := hu.2.lt_of_ne hne
  have hu0 : 0 < u := hu.1.lt_of_ne fun e => by
    rw [← e] at hud
    linarith [h0.2]
  -- the distance has an inner maximum at the time `u`
  have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, hus.le.trans hs.2⟩
  have huw : γ u ∈ V.within ρ := (hiff u hu01).2 hus.le
  have hcar : ∀ v ∈ Icc (0 : ℝ) s, γ v ∈ V.carrier := fun v hv =>
    V.within_subset_carrier hρ.le ((hiff v ⟨hv.1, hv.2.trans hs.2⟩).2 hv.2)
  have hdc : ContinuousOn (fun v => dist (V.coord (γ v)) V.centre) (Icc 0 s) :=
    (continuous_id.dist continuous_const).comp_continuousOn
      (V.continuousOn_coord.comp (hc.mono (Icc_subset_Icc_right hs.2)) hcar)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (Icc_mem_nhds hu0 hus)
      ((hdc.continuousAt (Icc_mem_nhds hu0 hus)).preimage_mem_nhds
        (Ioi_mem_nhds (show κ < dist (V.coord (γ u)) V.centre by rw [hud]; exact hκ))))
  set a := u - δ / 2 with ha
  set b := u + δ / 2 with hb
  have hab : Icc a b ⊆ ball u δ := fun v hv => by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hI : ∀ v ∈ Icc a b, v ∈ Icc 0 s ∧ κ < dist (V.coord (γ v)) V.centre :=
    fun v hv => hball (hab hv)
  have hi := hinj a b (fun v hv => ⟨(hI v hv).1.1, (hI v hv).1.2.trans hs.2⟩)
    fun v hv => ⟨hcar v (hI v hv).1, (hI v hv).2.le⟩
  have hle : ∀ v ∈ Icc a b, dist (V.coord (γ v)) V.centre ≤ ρ := fun v hv =>
    mem_closedBall.1 ((hiff v ⟨(hI v hv).1.1, (hI v hv).1.2.trans hs.2⟩).2 (hI v hv).1.2).2
  have hab' : a < b := by linarith
  have huab : u ∈ Icc a b := ⟨by linarith, by linarith⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hab'.le
    (hdc.mono fun v hv => (hI v hv).1) hi with hm | hm
  · linarith [hm huab (right_mem_Icc.2 hab'.le) (by linarith : u < b),
      hle b (right_mem_Icc.2 hab'.le)]
  · linarith [hm (left_mem_Icc.2 hab'.le) huab (by linarith : a < u),
      hle a (left_mem_Icc.2 hab'.le)]

end DefectTQFT.Net

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {N : Network X} {P : Model D} {W : X.Bulk → Net.Disc X.carrier}
  {U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier} {r : X.Bulk → ℝ} {R : RayData N U}
  {size : N.Centre W → ℝ}

/-- The point at radius `ρ` on the ray `m` of a centre. -/
def RayData.rayPoint (R : RayData N U) (i : N.Centre W) (m : Fin (R.count i)) (ρ : ℝ) :
    X.carrier :=
  (centreDisc U i).coord.symm (Net.polar (centreDisc U i).centre ρ (R.angle i m ρ))

namespace RayData.IsSizing

variable (hS : R.IsSizing P size)

/-- Radii between those of the cores and of the small discs. -/
def cut (_ : R.IsSizing P size) (i : N.Centre W) : ℝ :=
  (R.core i + size i) / 2

include hS in
theorem core_lt_cut (i : N.Centre W) : R.core i < hS.cut i := by
  unfold cut; linarith [hS.core_lt i]

include hS in
theorem cut_lt_size (i : N.Centre W) : hS.cut i < size i := by
  unfold cut; linarith [hS.core_lt i]

include hS in
theorem cut_lt_radius (i : N.Centre W) : hS.cut i < (centreDisc U i).radius :=
  (hS.cut_lt_size i).trans (hS.lt_radius i)

include hS in
theorem cut_pos (i : N.Centre W) : 0 < hS.cut i :=
  (R.hasRays i).radius.trans (hS.core_lt_cut i)

/-- The point lies outside the cutting circles. -/
def Beyond (y : X.carrier) : Prop :=
  ∀ i, y ∈ (centreDisc U i).carrier →
    hS.cut i ≤ dist ((centreDisc U i).coord y) (centreDisc U i).centre

theorem Beyond.outside {y : X.carrier} (hy : hS.Beyond y) : R.Outside y := fun i hi =>
  (hS.core_lt_cut i).le.trans (hy i hi)

/-- The part of the starred points which belongs to the ribbon `l`. -/
def linkSet (l : Fin N.graph.ribbons) : Set X.carrier :=
  {y | (hS.Beyond y ∧ ∃ u ∈ Icc (0 : ℝ) 1, (N.strand l u).1 = y) ∨
    ∃ i m, ∃ ρ ∈ Ioo 0 (hS.cut i), R.rayPoint i m ρ = y ∧
      ∃ u ∈ Icc (0 : ℝ) 1, (N.strand l u).1 = R.rayPoint i m (hS.cut i)}

end RayData.IsSizing

namespace IsNormal

variable (h : N.IsNormal P W U r) (hS : R.IsSizing P size)

theorem rayPoint_spec {i : N.Centre W} (m : Fin (R.count i)) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 (centreDisc U i).radius) :
    R.rayPoint i m ρ ∈ (centreDisc U i).carrier ∧
      (centreDisc U i).coord (R.rayPoint i m ρ) =
        Net.polar (centreDisc U i).centre ρ (R.angle i m ρ) ∧
      dist ((centreDisc U i).coord (R.rayPoint i m ρ)) (centreDisc U i).centre = ρ ∧
      R.rayPoint i m ρ ∈ N.starred (centreDisc U) R.angle := by
  have hz : Net.polar (centreDisc U i).centre ρ (R.angle i m ρ) ∈
      Net.rays (centreDisc U i).centre (R.angle i) (centreDisc U i).radius :=
    mem_insert_of_mem _ (mem_iUnion.2 ⟨m, ρ, hρ, rfl⟩)
  have hst : R.rayPoint i m ρ ∈ (centreDisc U i).starSet (R.angle i) := mem_image_of_mem _ hz
  have he := (centreDisc U i).coord.right_inv ((centreDisc U i).mem_target
    (Net.rays_subset_closedBall _ _ (centreDisc U i).radius_pos.le hz)
    ((R.hasRays i).rays_subset_upper hz))
  refine ⟨(R.hasRays i).starSet_subset hst, he, ?_, Or.inr (mem_iUnion.2 ⟨i, hst⟩)⟩
  rw [RayData.rayPoint, he, Net.dist_polar, abs_of_nonneg hρ.1]

theorem continuousOn_rayPoint (i : N.Centre W) (m : Fin (R.count i)) :
    ContinuousOn (R.rayPoint i m) (Icc 0 (centreDisc U i).radius) := by
  refine (centreDisc U i).continuousOn_coord_symm.comp
    (Net.continuous_polar _ continuous_id ((R.hasRays i).smooth m).continuous).continuousOn
    fun ρ hρ => ?_
  have hz : Net.polar (centreDisc U i).centre ρ (R.angle i m ρ) ∈
      Net.rays (centreDisc U i).centre (R.angle i) (centreDisc U i).radius :=
    mem_insert_of_mem _ (mem_iUnion.2 ⟨m, ρ, hρ, rfl⟩)
  exact ⟨Net.rays_subset_closedBall _ _ (centreDisc U i).radius_pos.le hz,
    (R.hasRays i).rays_subset_upper hz⟩

theorem rayPoint_zero (i : N.Centre W) (m : Fin (R.count i)) :
    R.rayPoint i m 0 = (centreDisc U i).centrePt := by
  rw [RayData.rayPoint, Net.polar_zero]
  rfl

theorem rayPoint_injective {i : N.Centre W} {m m' : Fin (R.count i)} {ρ ρ' : ℝ}
    (hρ : ρ ∈ Ioc 0 (centreDisc U i).radius) (hρ' : ρ' ∈ Ioc 0 (centreDisc U i).radius)
    (he : R.rayPoint i m ρ = R.rayPoint i m' ρ') : ρ = ρ' ∧ m = m' := by
  obtain ⟨-, h1, h2, -⟩ := rayPoint_spec m (Ioc_subset_Icc_self hρ)
  obtain ⟨-, h1', h2', -⟩ := rayPoint_spec m' (Ioc_subset_Icc_self hρ')
  obtain rfl : ρ = ρ' := by rw [← h2, ← h2', he]
  refine ⟨rfl, (R.hasRays i).separated ρ ?_⟩
  rw [he] at h1
  have := h1.symm.trans h1'
  simpa [Net.polar, smul_right_inj hρ.1.ne'] using this

include h

theorem beyond_rayPoint (i : N.Centre W) (m : Fin (R.count i)) :
    hS.Beyond (R.rayPoint i m (hS.cut i)) := by
  obtain ⟨h1, -, h3, -⟩ := rayPoint_spec m ⟨(hS.cut_pos i).le, (hS.cut_lt_radius i).le⟩
  intro j hj
  by_cases hij : i = j
  · subst hij; exact h3.ge
  · exact absurd hj (disjoint_left.1 (h.disjoint_centreDisc hij) h1)

omit h in
theorem rayPoint_mem_trace (i : N.Centre W) (m : Fin (R.count i)) :
    R.rayPoint i m (hS.cut i) ∈ N.trace := by
  obtain ⟨h1, h2, h3, -⟩ := rayPoint_spec m ⟨(hS.cut_pos i).le, (hS.cut_lt_radius i).le⟩
  refine ((R.hasRays i).trace_iff _ h1 (h3.symm ▸ (hS.core_lt_cut i).le)).2 ⟨m, ?_⟩
  rw [h3, h2, (R.hasRays i).straight m _ (hS.core_lt_cut i).le]

/-- Moving along a ray keeps being beyond the line of depth `1`. -/
theorem one_lt_depth_rayPoint {i : N.Centre W} (m : Fin (R.count i)) {ρ ρ' : ℝ}
    (hρ : ρ ∈ Ioc 0 (centreDisc U i).radius) (hρ' : ρ' ∈ Ioc 0 (centreDisc U i).radius)
    (hd : 1 < P.depth (R.rayPoint i m ρ')) : 1 < P.depth (R.rayPoint i m ρ) := by
  obtain ⟨h1, h2, -, -⟩ := rayPoint_spec m (Ioc_subset_Icc_self hρ)
  obtain ⟨h1', h2', -, -⟩ := rayPoint_spec m (Ioc_subset_Icc_self hρ')
  rcases i with c | b
  swap
  · exact h.settled.disc_deep b _ h1
  by_cases hc : N.IsLineCoupon c.1
  swap
  · exact h.one_lt_depth hc h1
  have hconst := R.constant (Sum.inl c) (fun c' e => by
    obtain rfl := Sum.inl.inj e
    rcases hc with ⟨b, hb⟩ | ⟨z, hz⟩ <;> simp [*]) m
  refine h.starred.one_lt_depth_of_smul h.settled c h1 h1' (s := ρ / ρ')
    (div_pos hρ.1 hρ'.1) ?_ hd
  show (U c).coord _ - (U c).centre = (ρ / ρ') • ((U c).coord _ - (U c).centre)
  rw [show (U c).coord (R.rayPoint (Sum.inl c) m ρ) = _ from h2,
    show (U c).coord (R.rayPoint (Sum.inl c) m ρ') = _ from h2', hconst ρ, hconst ρ']
  simp [Net.polar, smul_smul, div_mul_cancel₀ _ hρ'.1.ne']

variable (hR : R.Fits r)
include hR

/-- **Ribbons near a centre** stay near it back to their start or on to their end. -/
theorem near (i : N.Centre W) {ρ : ℝ} (hρ : R.core i ≤ ρ) (hρR : ρ < (centreDisc U i).radius)
    {l : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hin : (N.strand l s).1 ∈ (centreDisc U i).within ρ) :
    (∀ u ∈ Icc 0 s, (N.strand l u).1 ∈ (centreDisc U i).within ρ) ∨
      ∀ u ∈ Icc s 1, (N.strand l u).1 ∈ (centreDisc U i).within ρ := by
  rcases i with c | b
  · exact (R.confine h.settled h.starred c hρ hρR hs hin).imp And.right And.right
  · refine Or.inl fun u hu => ?_
    obtain ⟨ρ₀, hρ₀, -, hord⟩ := hR.order b
    obtain ⟨h1, h2⟩ := hord ρ ⟨hρ₀.le.trans hρ, hρR.le⟩ l s hs
      ((W b).within_subset_carrier hρR.le hin) (mem_closedBall.1 hin.2) u
      ⟨hu.1, hu.2.trans hs.2⟩ hu.2
    exact ⟨h1.1, mem_closedBall.2 h2⟩

/-- Along a ribbon outside a core the distance from the centre is injective. -/
theorem injOn_dist {i : N.Centre W} {l : Fin N.graph.ribbons} {a b : ℝ}
    (hab : Icc a b ⊆ Icc (0 : ℝ) 1)
    (hm : ∀ u ∈ Icc a b, (N.strand l u).1 ∈ (centreDisc U i).carrier ∧
      R.core i ≤ dist ((centreDisc U i).coord (N.strand l u).1) (centreDisc U i).centre) :
    InjOn (fun u => dist ((centreDisc U i).coord (N.strand l u).1) (centreDisc U i).centre)
      (Icc a b) := by
  have hout : ∀ u ∈ Icc a b, R.Outside (N.strand l u).1 := fun u hu j hj => by
    by_cases hij : i = j
    · subst hij; exact (hm u hu).2
    · exact absurd hj (disjoint_left.1 (h.disjoint_centreDisc hij) (hm u hu).1)
  refine (centreDisc U i).injOn_dist_of_rays (t := fun m => R.angle i m (R.core i))
    isPreconnected_Icc ((N.continuousOn_fst_strand l).mono hab) (fun u hu w hw e => ?_)
    (fun u hu => (hm u hu).1) fun u hu => ⟨fun e => ?_, ?_⟩
  · exact (h.settled.eq_of_fst_eq (h.isPlanar_of_outside hR (hab hu) (hout u hu))
      (h.isPlanar_of_outside hR (hab hw) (hout w hw)) (hab hu) (hab hw) e).2
  · have := (hm u hu).2
    rw [e, dist_self] at this
    linarith [(R.hasRays i).radius]
  · exact ((R.hasRays i).trace_iff _ (hm u hu).1 (hm u hu).2).1
      (Or.inr (mem_iUnion.2 ⟨l, u, hab hu, rfl⟩))

/-- **Two parts are apart.** -/
theorem eq_of_mem_linkSet {l l' : Fin N.graph.ribbons} {y : X.carrier}
    (hy : y ∈ hS.linkSet l) (hy' : y ∈ hS.linkSet l') : l = l' := by
  have key : ∀ {u u'}, u ∈ Icc (0 : ℝ) 1 → u' ∈ Icc (0 : ℝ) 1 → hS.Beyond (N.strand l u).1 →
      (N.strand l' u').1 = (N.strand l u).1 → l = l' := fun hu hu' hb e =>
    (h.settled.eq_of_fst_eq (h.isPlanar_of_outside hR hu hb.outside)
      (h.isPlanar_of_outside hR hu' (e ▸ hb.outside)) hu hu' e.symm).1
  have mixed : ∀ {z : X.carrier} {i m ρ}, hS.Beyond z → ρ ∈ Ioo 0 (hS.cut i) →
      R.rayPoint i m ρ ≠ z := by
    rintro z i m ρ hb hρ rfl
    obtain ⟨h1, -, h3, -⟩ := rayPoint_spec m ⟨hρ.1.le, (hρ.2.trans (hS.cut_lt_radius i)).le⟩
    linarith [hb i h1, hρ.2]
  rcases hy with ⟨hb, u, hu, hue⟩ | ⟨i, m, ρ, hρ, he, u, hu, hue⟩ <;>
    rcases hy' with ⟨hb', u', hu', hue'⟩ | ⟨i', m', ρ', hρ', he', u', hu', hue'⟩
  · exact key hu hu' (hue ▸ hb) (hue'.trans hue.symm)
  · exact absurd he' (mixed hb hρ')
  · exact absurd he (mixed hb' hρ)
  · have hI : ρ ∈ Ioc 0 (centreDisc U i).radius := ⟨hρ.1, (hρ.2.trans (hS.cut_lt_radius i)).le⟩
    have hI' : ρ' ∈ Ioc 0 (centreDisc U i').radius :=
      ⟨hρ'.1, (hρ'.2.trans (hS.cut_lt_radius i')).le⟩
    obtain rfl : i = i' := by
      by_contra hne
      exact disjoint_left.1 (h.disjoint_centreDisc hne)
        (he ▸ (rayPoint_spec m (Ioc_subset_Icc_self hI)).1)
        (he' ▸ (rayPoint_spec m' (Ioc_subset_Icc_self hI')).1)
    obtain ⟨-, rfl⟩ := rayPoint_injective hI hI' (he.trans he'.symm)
    exact key hu hu' (hue ▸ h.beyond_rayPoint hS i m) (hue'.trans hue.symm)

/-- **The parts cover** the deep starred points save the centres. -/
theorem exists_mem_linkSet {y : X.carrier} (hy : y ∈ N.starred (centreDisc U) R.angle)
    (hd : 1 < P.depth y) (hne : ∀ i, (centreDisc U i).centrePt ≠ y) :
    ∃ l, ∃ u ∈ Icc (0 : ℝ) 1, hS.Beyond (N.strand l u).1 ∧ 1 < P.depth (N.strand l u).1 ∧
      y ∈ hS.linkSet l := by
  by_cases hb : hS.Beyond y
  · obtain ⟨l, u, hu, hue, -, -⟩ := h.exists_strand hR hb.outside
      ((mem_starred_iff R.hasRays h.disjoint_centreDisc hb.outside).1 hy)
    exact ⟨l, u, hu, hue ▸ hb, hue ▸ hd, Or.inl ⟨hb, u, hu, hue⟩⟩
  simp only [RayData.IsSizing.Beyond, not_forall, not_le] at hb
  obtain ⟨i, hi, hlt⟩ := hb
  have hs : y ∈ (centreDisc U i).starSet (R.angle i) := by
    rw [← starred_inter_carrier R.hasRays h.disjoint_centreDisc i]
    exact ⟨hy, hi⟩
  rcases mem_insert_iff.1 (((R.hasRays i).mem_starSet_iff hi).1 hs) with hc | hr
  · exact absurd ((centreDisc U i).coord.injOn (by rw [(centreDisc U i).coord_source]; exact hi.1)
      (by rw [(centreDisc U i).coord_source]; exact (centreDisc U i).centrePt_mem_source)
      (hc.trans (centreDisc U i).coord_centrePt.symm)).symm (hne i)
  obtain ⟨m, ρ, hρ, he⟩ := mem_iUnion.1 hr
  have hye : R.rayPoint i m ρ = y := by
    rw [RayData.rayPoint, show Net.polar _ ρ (R.angle i m ρ) = _ from he,
      (centreDisc U i).coord.left_inv (by rw [(centreDisc U i).coord_source]; exact hi.1)]
  have hρ0 : 0 < ρ := hρ.1.lt_of_ne fun h0 => hne i (by rw [← hye, ← h0, rayPoint_zero])
  have hρc : ρ < hS.cut i := by rwa [← he, Net.dist_polar, abs_of_nonneg hρ.1] at hlt
  have hzd : 1 < P.depth (R.rayPoint i m (hS.cut i)) :=
    h.one_lt_depth_rayPoint m ⟨hS.cut_pos i, (hS.cut_lt_radius i).le⟩ ⟨hρ0, hρ.2⟩ (hye ▸ hd)
  obtain ⟨l, u, hu, hue, -, -⟩ := h.exists_strand hR (h.beyond_rayPoint hS i m).outside
    (rayPoint_mem_trace hS i m)
  exact ⟨l, u, hu, hue ▸ h.beyond_rayPoint hS i m, hue ▸ hzd,
    Or.inr ⟨i, m, ρ, ⟨hρ0, hρc⟩, hye, u, hu, hue⟩⟩

/-- **The part of a deep ribbon** runs from a vertex or insertion to an edge. -/
theorem exists_linkSet {l : Fin N.graph.ribbons} {u₁ : ℝ} (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (hb₁ : hS.Beyond (N.strand l u₁).1) (hd₁ : 1 < P.depth (N.strand l u₁).1) :
    ∃ (i : N.Centre W) (e : {c // N.IsOuterCoupon W c}),
      (∀ c, i = Sum.inl c → N.kind c.1 ≠ .edge) ∧ N.kind e.1 = .edge ∧
      IsPreconnected (hS.linkSet l) ∧
      closure (hS.linkSet l) = insert (centreDisc U i).centrePt
        (insert (centreDisc U (Sum.inl e)).centrePt (hS.linkSet l)) ∧
      ∀ y ∈ hS.linkSet l, y ∈ N.starred (centreDisc U) R.angle ∧ 1 < P.depth y ∧
        ∀ j, (centreDisc U j).centrePt ≠ y := by
  obtain ⟨-, ⟨e, he, hel⟩, -⟩ := h.link hR hu₁ hb₁.outside hd₁
  have hp := h.isPlanar_of_outside hR hu₁ hb₁.outside
  obtain ⟨c, hc⟩ : ∃ c, (l, false) ∈ N.graph.legs c true := by
    rcases h.settled.source hp false with ⟨-, b, hb⟩ | hc
    · linarith [((h.legs.line b l hb).2 u₁ hu₁).1]
    · exact hc
  obtain ⟨i, hi, -⟩ := h.plaque_mem_core (R := R) c
  obtain ⟨q₀, hq₀, hq₀e⟩ := point_mem_plaque_of_mem_legs hc
  have hst : (N.strand l 0).1 ∈ (centreDisc U i).carrier ∧
      dist ((centreDisc U i).coord (N.strand l 0).1) (centreDisc U i).centre < R.core i :=
    hq₀e ▸ hi q₀ hq₀
  have hnedge : ∀ c', i = Sum.inl c' → N.kind c'.1 ≠ .edge := by
    rintro c' rfl hk
    obtain rfl : c = c'.1 := by
      by_contra hne
      exact disjoint_left.1 ((h.starred.star c').only c hne) (mem_image_of_mem _ hq₀)
        (hi q₀ hq₀).1
    obtain ⟨_, _, hl, -⟩ := h.settled.edge c'.1 hk
    rw [hl.2] at hc
    simp at hc
  obtain ⟨ie, hie, hie'⟩ := h.plaque_mem_core (R := R) e.1
  obtain rfl : ie = Sum.inl e := hie' e.2
  obtain ⟨q₁, hq₁, hq₁e⟩ := point_mem_plaque_of_mem_legs hel
  have hen : (N.strand l 1).1 ∈ (centreDisc U (Sum.inl e)).carrier ∧
      dist ((centreDisc U (Sum.inl e)).coord (N.strand l 1).1) (centreDisc U (Sum.inl e)).centre <
        R.core (Sum.inl e) :=
    hq₁e ▸ hie q₁ hq₁
  have hij : i ≠ Sum.inl e := fun hh => hnedge e hh he
  have hdis := h.disjoint_centreDisc
  -- a disc near a time is that of an end
  have hends : ∀ j {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
      (N.strand l u).1 ∈ (centreDisc U j).within (hS.cut j) →
      (j = i ∧ ∀ v ∈ Icc 0 u, (N.strand l v).1 ∈ (centreDisc U j).within (hS.cut j)) ∨
        (j = Sum.inl e ∧ ∀ v ∈ Icc u 1, (N.strand l v).1 ∈ (centreDisc U j).within (hS.cut j)) := by
    intro j u hu hin
    have hc' := (centreDisc U j).within_subset_carrier (hS.cut_lt_radius j).le
    refine (h.near hR j (hS.core_lt_cut j).le (hS.cut_lt_radius j) hu hin).imp
      (fun h' => ⟨?_, h'⟩) fun h' => ⟨?_, h'⟩
    · by_contra hne
      exact disjoint_left.1 (hdis hne) (hc' (h' 0 ⟨le_rfl, hu.1⟩)) hst.1
    · by_contra hne
      exact disjoint_left.1 (hdis hne) (hc' (h' 1 ⟨hu.2, le_rfl⟩)) hen.1
  set γ := fun u => (N.strand l u).1 with hγ
  obtain ⟨s₀, hs₀, hiff₀, hd₀, hu₀⟩ := (centreDisc U i).exists_exit_time
    (γ := γ) (N.continuousOn_fst_strand l) (hS.core_lt_cut i) (hS.cut_lt_radius i) (hS.cut_pos i)
    hst
    (fun hh => disjoint_left.1 (hdis hij)
      ((centreDisc U i).within_subset_carrier (hS.cut_lt_radius i).le hh) hen.1)
    (fun u hu hin => ((hends i hu hin).resolve_right fun hh => hij hh.1).2)
    fun a b hab hm => h.injOn_dist hR hab hm
  obtain ⟨t₁, ht₁, hiff₁, hd₁', hu₁'⟩ := (centreDisc U (Sum.inl e)).exists_exit_time
    (γ := fun u => γ (1 - u))
    ((N.continuousOn_fst_strand l).comp (continuousOn_const.sub continuousOn_id)
      fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    (hS.core_lt_cut _) (hS.cut_lt_radius _) (hS.cut_pos _)
    (by rw [sub_zero]; exact hen)
    (fun hh => disjoint_left.1 (hdis hij) hst.1
      ((centreDisc U (Sum.inl e)).within_subset_carrier (hS.cut_lt_radius _).le
        (by simpa using hh)))
    (fun u hu hin v hv => ((hends _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ hin).resolve_left
      fun hh => hij hh.1.symm).2 (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩)
    fun a b hab hm => by
      have hsub : Icc (1 - b) (1 - a) ⊆ Icc (0 : ℝ) 1 := fun v hv => by
        have h3 := hab (show 1 - v ∈ Icc a b from ⟨by linarith [hv.2], by linarith [hv.1]⟩)
        exact ⟨by linarith [h3.2], by linarith [h3.1]⟩
      have hi' := h.injOn_dist hR hsub (i := Sum.inl e) fun v hv => by
        simpa [hγ] using hm (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
      intro v hv w hw hvw
      have := hi' (show 1 - v ∈ Icc (1 - b) (1 - a) from ⟨by linarith [hv.2], by linarith [hv.1]⟩)
        (show 1 - w ∈ Icc (1 - b) (1 - a) from ⟨by linarith [hw.2], by linarith [hw.1]⟩) hvw
      linarith
  set s₁ := 1 - t₁ with hs₁
  have hs01 : s₀ < s₁ := by
    by_contra hcon
    rw [not_lt] at hcon
    exact disjoint_left.1 (hdis hij)
      ((centreDisc U i).within_subset_carrier (hS.cut_lt_radius i).le
        ((hiff₀ s₁ ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩).2 hcon))
      ((centreDisc U (Sum.inl e)).within_subset_carrier (hS.cut_lt_radius _).le
        ((hiff₁ t₁ (Ioo_subset_Icc_self ht₁)).2 le_rfl))
  have hmid : ∀ u ∈ Icc s₀ s₁, u ∈ Ioo (0 : ℝ) 1 ∧ hS.Beyond (γ u) := by
    intro u hu
    have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hs₀.1.trans_le hu.1, by linarith [hu.2, ht₁.1]⟩
    refine ⟨hu01, fun j hj => not_lt.1 fun hlt => ?_⟩
    have hin : γ u ∈ (centreDisc U j).within (hS.cut j) := ⟨hj.1, mem_closedBall.2 hlt.le⟩
    rcases hends j (Ioo_subset_Icc_self hu01) hin with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have : u = s₀ := le_antisymm ((hiff₀ u (Ioo_subset_Icc_self hu01)).1 hin) hu.1
      exact hlt.ne (this ▸ hd₀)
    · have h3 := (hiff₁ (1 - u) ⟨by linarith [hu01.2], by linarith [hu01.1]⟩).1 (by simpa using hin)
      have : u = s₁ := le_antisymm hu.2 (by linarith)
      exact hlt.ne (this ▸ hd₁')
  -- the rays at the two times
  have hray : ∀ j u, u ∈ Icc (0 : ℝ) 1 → γ u ∈ (centreDisc U j).within (hS.cut j) →
      dist ((centreDisc U j).coord (γ u)) (centreDisc U j).centre = hS.cut j →
      ∃ m, γ u = R.rayPoint j m (hS.cut j) := by
    intro j u hu hin hd
    have hm := (centreDisc U j).within_subset_carrier (hS.cut_lt_radius j).le hin
    obtain ⟨m, hm'⟩ := ((R.hasRays j).trace_iff _ hm (hd ▸ (hS.core_lt_cut j).le)).1
      (Or.inr (mem_iUnion.2 ⟨l, u, hu, rfl⟩))
    refine ⟨m, ?_⟩
    rw [hd, ← (R.hasRays j).straight m _ (hS.core_lt_cut j).le] at hm'
    rw [RayData.rayPoint, ← hm',
      (centreDisc U j).coord.left_inv (by rw [(centreDisc U j).coord_source]; exact hm.1)]
  have hs₁I : s₁ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hmid s₁ ⟨hs01.le, le_rfl⟩).1
  obtain ⟨m₀, hm₀⟩ := hray i s₀ (Ioo_subset_Icc_self hs₀)
    ((hiff₀ s₀ (Ioo_subset_Icc_self hs₀)).2 le_rfl) hd₀
  obtain ⟨m₁, hm₁⟩ := hray (Sum.inl e) s₁ hs₁I
    ((hiff₁ t₁ (Ioo_subset_Icc_self ht₁)).2 le_rfl) hd₁'
  set B₀ := R.rayPoint i m₀ '' Ioc 0 (hS.cut i)
  set B₁ := R.rayPoint (Sum.inl e) m₁ '' Ioc 0 (hS.cut (Sum.inl e))
  set M := γ '' Icc s₀ s₁
  have heq : hS.linkSet l = B₀ ∪ M ∪ B₁ := by
    have hpos : ∀ u ∈ Icc (0 : ℝ) 1, hS.Beyond (γ u) → u ∈ Icc s₀ s₁ := fun u hu hb => by
      refine ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
      · have hin := (hiff₀ u hu).2 hlt.le
        exact hlt.ne (hu₀ u ⟨hu.1, hlt.le⟩ (le_antisymm (mem_closedBall.1 hin.2)
          (hb i ((centreDisc U i).within_subset_carrier (hS.cut_lt_radius i).le hin))))
      · have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        have hin := (hiff₁ (1 - u) hu').2 (by linarith)
        simp only [sub_sub_cancel] at hin
        have := hu₁' (1 - u) ⟨hu'.1, by linarith⟩ (by
          simp only [sub_sub_cancel]
          exact le_antisymm (mem_closedBall.1 hin.2) (hb _
            ((centreDisc U (Sum.inl e)).within_subset_carrier (hS.cut_lt_radius _).le hin)))
        linarith
    ext y
    constructor
    · rintro (⟨hb, u, hu, rfl⟩ | ⟨j, m, ρ, hρ, rfl, u, hu, hue⟩)
      · exact Or.inl (Or.inr (mem_image_of_mem γ (hpos u hu hb)))
      obtain ⟨h1, -, h3, -⟩ := rayPoint_spec m ⟨(hS.cut_pos j).le, (hS.cut_lt_radius j).le⟩
      have hu' := hpos u hu (by
        show hS.Beyond (N.strand l u).1
        rw [hue]
        exact h.beyond_rayPoint hS j m)
      have hin : γ u ∈ (centreDisc U j).within (hS.cut j) := by
        show (N.strand l u).1 ∈ _
        rw [hue]
        exact ⟨h1.1, mem_closedBall.2 h3.le⟩
      rcases hends j hu hin with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · obtain rfl : u = s₀ := le_antisymm ((hiff₀ u hu).1 hin) hu'.1
        obtain ⟨-, rfl⟩ := rayPoint_injective ⟨hS.cut_pos _, (hS.cut_lt_radius _).le⟩
          ⟨hS.cut_pos _, (hS.cut_lt_radius _).le⟩ (hue.symm.trans hm₀)
        exact Or.inl (Or.inl (mem_image_of_mem _ (Ioo_subset_Ioc_self hρ)))
      · have h3' := (hiff₁ (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).1 (by simpa using hin)
        obtain rfl : u = s₁ := le_antisymm hu'.2 (by linarith)
        obtain ⟨-, rfl⟩ := rayPoint_injective ⟨hS.cut_pos _, (hS.cut_lt_radius _).le⟩
          ⟨hS.cut_pos _, (hS.cut_lt_radius _).le⟩ (hue.symm.trans hm₁)
        exact Or.inr (mem_image_of_mem _ (Ioo_subset_Ioc_self hρ))
    · have hB : ∀ j m u, u ∈ Icc (0 : ℝ) 1 → hS.Beyond (γ u) →
          γ u = R.rayPoint j m (hS.cut j) →
            R.rayPoint j m '' Ioc 0 (hS.cut j) ⊆ hS.linkSet l := by
        rintro j m u hu hb hue _ ⟨ρ, hρ, rfl⟩
        rcases hρ.2.eq_or_lt with h' | h'
        · exact Or.inl ⟨by rw [h', ← hue]; exact hb, u, hu, by rw [h']; exact hue⟩
        · exact Or.inr ⟨j, m, ρ, ⟨hρ.1, h'⟩, rfl, u, hu, hue⟩
      rintro ((h' | ⟨u, hu, rfl⟩) | h')
      · exact hB i m₀ s₀ (Ioo_subset_Icc_self hs₀) (hmid s₀ ⟨le_rfl, hs01.le⟩).2 hm₀ h'
      · exact Or.inl ⟨(hmid u hu).2, u, Ioo_subset_Icc_self (hmid u hu).1, rfl⟩
      · exact hB _ m₁ s₁ hs₁I (hmid s₁ ⟨hs01.le, le_rfl⟩).2 hm₁ h'
  have hrc : ∀ j m, ContinuousOn (R.rayPoint j m) (Icc 0 (hS.cut j)) := fun j m =>
    (continuousOn_rayPoint j m).mono (Icc_subset_Icc_right (hS.cut_lt_radius j).le)
  have hMc : IsCompact M :=
    isCompact_Icc.image_of_continuousOn ((N.continuousOn_fst_strand l).mono fun u hu =>
      Ioo_subset_Icc_self (hmid u hu).1)
  have hclB : ∀ j m, closure (R.rayPoint j m '' Ioc 0 (hS.cut j)) =
      insert (centreDisc U j).centrePt (R.rayPoint j m '' Ioc 0 (hS.cut j)) := by
    intro j m
    have hI : insert (centreDisc U j).centrePt (R.rayPoint j m '' Ioc 0 (hS.cut j)) =
        R.rayPoint j m '' Icc 0 (hS.cut j) := by
      rw [← rayPoint_zero j m, ← image_insert_eq, Ioc_insert_left (hS.cut_pos j).le]
    rw [hI]
    refine Subset.antisymm (closure_minimal (image_mono Ioc_subset_Icc_self)
      (isCompact_Icc.image_of_continuousOn (hrc j m)).isClosed) ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    refine ((hrc j m ρ hρ).mono Ioc_subset_Icc_self).mem_closure_image ?_
    rwa [closure_Ioc (hS.cut_pos j).ne]
  refine ⟨i, e, hnedge, he, ?_, ?_, ?_⟩
  · rw [heq]
    refine IsPreconnected.union (γ s₁) (Or.inr (mem_image_of_mem γ ⟨hs01.le, le_rfl⟩))
      ⟨hS.cut (Sum.inl e), ⟨hS.cut_pos _, le_rfl⟩, hm₁.symm⟩
      (IsPreconnected.union (γ s₀) ⟨hS.cut i, ⟨hS.cut_pos _, le_rfl⟩, hm₀.symm⟩
        (mem_image_of_mem γ ⟨le_rfl, hs01.le⟩)
        (isPreconnected_Ioc.image _ ((hrc i m₀).mono Ioc_subset_Icc_self))
        (isPreconnected_Icc.image _ ((N.continuousOn_fst_strand l).mono fun u hu =>
          Ioo_subset_Icc_self (hmid u hu).1)))
      (isPreconnected_Ioc.image _ ((hrc _ m₁).mono Ioc_subset_Icc_self))
  · rw [heq, closure_union, closure_union, hclB, hclB, hMc.isClosed.closure_eq]
    simp only [insert_union, union_insert]
    exact insert_comm _ _ _
  · intro y hy
    rw [heq] at hy
    have hmd : ∀ u ∈ Icc s₀ s₁, 1 < P.depth (γ u) := by
      intro u hu
      obtain ⟨hu', hb⟩ := hmid u hu
      by_contra hcon
      rcases h.settled.collar_cases (Ioo_subset_Icc_self hu') (not_lt.1 hcon) with
        h' | ⟨b, h'⟩ | ⟨c', -, e', -, hse⟩
      · linarith [h.settled.shifted.2.1 l h' u₁ hu₁]
      · linarith [((h.legs.line b l h').2 u₁ hu₁).1]
      · cases e' <;> simp [RibbonGraphB.level] at hse <;> linarith [hu'.1, hu'.2]
    have hB : ∀ j m u, u ∈ Icc s₀ s₁ → γ u = R.rayPoint j m (hS.cut j) →
        ∀ y ∈ R.rayPoint j m '' Ioc 0 (hS.cut j), y ∈ N.starred (centreDisc U) R.angle ∧
          1 < P.depth y ∧ ∀ j', (centreDisc U j').centrePt ≠ y := by
      rintro j m u hu hue _ ⟨ρ, hρ, rfl⟩
      have hI : ρ ∈ Ioc 0 (centreDisc U j).radius :=
        ⟨hρ.1, hρ.2.trans (hS.cut_lt_radius j).le⟩
      obtain ⟨h1, -, h3, h4⟩ := rayPoint_spec m (Ioc_subset_Icc_self hI)
      refine ⟨h4, h.one_lt_depth_rayPoint m hI ⟨hS.cut_pos j, (hS.cut_lt_radius j).le⟩
        (hue ▸ hmd u hu), fun j' hj' => ?_⟩
      have hc' := (centreDisc U j').openPart_subset_carrier
        (centreDisc U j').centrePt_mem_openPart
      rw [hj'] at hc'
      obtain rfl : j = j' := by
        by_contra hne
        exact disjoint_left.1 (hdis hne) h1 hc'
      rw [← hj', Net.Disc.coord_centrePt, dist_self] at h3
      linarith [hρ.1]
    rcases hy with (hy | ⟨u, hu, rfl⟩) | hy
    · exact hB i m₀ s₀ ⟨le_rfl, hs01.le⟩ hm₀ y hy
    · obtain ⟨hu', hb⟩ := hmid u hu
      refine ⟨(mem_starred_iff R.hasRays hdis hb.outside).2
        (Or.inr (mem_iUnion.2 ⟨l, u, Ioo_subset_Icc_self hu', rfl⟩)), hmd u hu, fun j hj => ?_⟩
      have := hb j (hj ▸ (centreDisc U j).openPart_subset_carrier
        (centreDisc U j).centrePt_mem_openPart)
      rw [← hj, Net.Disc.coord_centrePt, dist_self] at this
      linarith [hS.cut_pos j]
    · exact hB _ m₁ s₁ ⟨hs01.le, le_rfl⟩ hm₁ y hy

end IsNormal

end DefectTQFT.FRS.Network

end
