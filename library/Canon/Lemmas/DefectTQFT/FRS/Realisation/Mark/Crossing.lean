/-
Drawn networks which cross a cut once at most.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Cut
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Drawn

/-!
# Crossings of cuts

Where the net is a circle arc around the centre, in a sector free of the small discs, and meets a
cut only there, a drawn network crosses the cut once: it runs along the circle, so across
the cut, and without the crossing point the network is connected, as the net is without the sector.

## Main results

* `DefectTQFT.FRS.IsAnnulusPart.crossesOnceAtMost_of_disjoint`: a cut which is missed.
* `DefectTQFT.FRS.IsDrawnAlong.crossesOnceAtMost`: a cut met in a sector.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K : Network X}
  {b : X.Bulk} {W : Net.Disc X.carrier}

/-- A cut which is missed is crossed once at most. -/
theorem IsAnnulusPart.crossesOnceAtMost_of_disjoint {N : Network X} {r₀ : ℝ} {hr₀ : 0 < r₀}
    {hr : r₀ ≤ W.radius} {t : ℝ → ℝ} (h : IsAnnulusPart N W r₀ hr₀ hr)
    (hd : Disjoint N.trace (W.cut r₀ t)) : CrossesOnceAtMost N W r₀ hr₀ hr t := by
  refine ⟨?_, fun c => hd.mono_left fun x hx => Or.inl (mem_iUnion.2 ⟨c, hx⟩),
    fun x hx => absurd hx.2 (disjoint_left.1 hd hx.1), ?_⟩
  · rintro x ⟨h1, h2⟩
    exact absurd h2 (disjoint_left.1 hd h1)
  · rw [(hd.mono_left inter_subset_left).sdiff_eq_left]
    exact h.connected

/-- **A cut met in a sector is crossed once.** In a sector off the small discs the net is a circle
arc around the centre, without it the net in the disc is connected, and the network meets the cut
there only. -/
theorem IsDrawnAlong.crossesOnceAtMost (hK : IsDrawnAlong P G V E disc K)
    (hoff : W.radius < W.centre 0) (hfix : ∀ x ∈ W.carrier, P.push x = x)
    (hzone : ∀ b', b' ≠ b → Disjoint (P.zone b').carrier W.carrier)
    (hsep : ∀ q ∈ V ∪ E, (disc q).carrier ⊆ W.openPart ∨ Disjoint (disc q).carrier W.carrier)
    (hch : W.chart = (P.zone b).chart) (hce : W.centre = (P.zone b).centre)
    (hlt : (P.zone b).radius < W.radius) {t : ℝ → ℝ} {d η : ℝ}
    (hd : d ∈ Ioo (P.zone b).radius W.radius) (hη : 0 < η) (hη1 : η < 1)
    (hdiscs : ∀ q ∈ V ∪ E, Disjoint (disc q).carrier (W.sector d (t d) η))
    (harc : G ∩ W.carrier ∩ W.sector d (t d) η =
      (fun α => W.coord.symm (Net.polar W.centre d α)) '' Ioo (t d - η) (t d + η))
    (hconn : _root_.IsPreconnected ((G ∩ W.carrier) \ W.sector d (t d) η))
    (hcirc : ∀ᶠ y in 𝓝 (W.coord.symm (Net.polar W.centre d (t d))),
      y ∈ G ↔ dist (W.coord y) W.centre = d)
    (hpts : ∀ ρ ∈ Icc (P.zone b).radius W.radius,
      W.coord.symm (Net.polar W.centre ρ (t ρ)) ∈ K.trace → ρ = d) :
    CrossesOnceAtMost K W (P.zone b).radius (P.zone b).radius_pos hlt.le t := by
  have hint := Model.subset_interior_of_lt_centre (X := X) hoff
  have hd0 : 0 < d := (P.zone b).radius_pos.trans hd.1
  have hdIcc : d ∈ Icc 0 W.radius := ⟨hd0.le, hd.2.le⟩
  set γ : ℝ → X.carrier := fun α => W.coord.symm (Net.polar W.centre d α) with hγ
  set x₀ := γ (t d) with hx₀def
  set H : Set X.carrier := K.trace ∩ (W.carrier \ (P.zone b).openPart) with hH
  have hx₀ : x₀ ∈ G ∩ W.carrier ∩ W.sector d (t d) η :=
    harc ▸ mem_image_of_mem _ ⟨by linarith, by linarith⟩
  have hout : ∀ y ∈ W.sector d (t d) η, ∀ q ∈ V ∪ E, y ∉ (disc q).openPart := fun y hy q hq h =>
    disjoint_left.1 (hdiscs q hq) ((disc q).openPart_subset_carrier h) hy
  have hnz : ∀ y ∈ W.sector d (t d) η, y ∉ (P.zone b).openPart := fun y hy h =>
    hout y hy _ (hK.bulkPt_mem_union b) (hK.zone_subset b ((P.zone b).openPart_subset_carrier h))
  have htr : ∀ y ∈ W.carrier ∩ W.sector d (t d) η, y ∈ K.trace ↔ y ∈ G := fun y hy => by
    have := (hK.eventually_trace_iff (hout y hy.2)).self_of_nhds
    rwa [hfix y hy.1] at this
  have hmeet : K.trace ∩ W.cut (P.zone b).radius t ⊆ {x₀} := by
    rintro _ ⟨hx, ρ, hρ, rfl⟩
    obtain rfl := hpts ρ hρ hx
    rfl
  refine ⟨subsingleton_singleton.anti hmeet, fun c => disjoint_left.2 fun x hx hxc => ?_,
    fun x hx => ?_, ?_⟩
  · obtain rfl := hmeet ⟨Or.inl (mem_iUnion.2 ⟨c, hx⟩), hxc⟩
    exact hK.push_notMem_plaque_of_off (hout _ hx₀.2) c (by rwa [hfix _ hx₀.1.2])
  · obtain rfl := hmeet hx
    rw [show W.coord x₀ = Net.polar W.centre d (t d) from (Net.Disc.polar_point hoff hdIcc (t d)).2,
      Net.dist_polar, abs_of_pos hd0]
    filter_upwards [hK.eventually_trace_iff (hout _ hx₀.2), hcirc,
      W.isOpen_openPart.mem_nhds hx₀.2.1] with y h1 h3 h2
    rw [hfix y (W.openPart_subset_carrier h2)] at h1
    exact h1.trans h3
  · -- without the crossing the network is connected, as it is without the sector
    have hHc : IsClosed H :=
      K.isClosed_trace.inter (W.isClosed_carrier.sdiff (P.zone b).isOpen_openPart)
    have hHS : ∀ y, y ∈ W.sector d (t d) η → (y ∈ H ↔ y ∈ G ∩ W.carrier) := fun y hy =>
      ⟨fun h => ⟨(htr y ⟨h.2.1, hy⟩).1 h.1, h.2.1⟩,
        fun h => ⟨(htr y ⟨h.2, hy⟩).2 h.1, h.2, hnz y hy⟩⟩
    have hopen : γ '' Ioo (t d - η) (t d + η) = H ∩ W.sector d (t d) η := by
      rw [← harc]
      ext y
      exact and_congr_left fun hy => (hHS y hy).symm
    have hsub : γ '' Icc (t d - η) (t d + η) ⊆ H := by
      rw [← closure_Ioo (by linarith : t d - η ≠ t d + η)]
      exact (image_closure_subset_closure_image
        (Net.Disc.continuous_circlePoint hoff hdIcc)).trans
        (closure_minimal (hopen ▸ inter_subset_left) hHc)
    have hset : H \ γ '' Ioo (t d - η) (t d + η) =
        ((P.push ⁻¹' K.trace ∩ W.carrier) \ P.zones) \ W.sector d (t d) η := by
      rw [hopen, sdiff_self_inter]
      ext y
      refine and_congr_left fun _ => ⟨fun h => ⟨⟨?_, h.2.1⟩, fun hz => ?_⟩,
        fun h => ⟨?_, h.1.2, fun hz => h.2 (mem_iUnion.2 ⟨b, hz⟩)⟩⟩
      · rw [mem_preimage, hfix y h.2.1]; exact h.1
      · obtain ⟨b', hb'⟩ := mem_iUnion.1 hz
        rcases eq_or_ne b' b with rfl | hne
        exacts [h.2.2 hb',
          disjoint_left.1 (hzone b' hne) ((P.zone b').openPart_subset_carrier hb') h.2.1]
      · have := h.1.1
        rwa [mem_preimage, hfix y h.1.2] at this
    have hconn' : _root_.IsPreconnected (H \ {x₀}) :=
      Net.isPreconnected_sdiff_singleton (Net.Disc.continuous_circlePoint hoff hdIcc).continuousOn
        (Net.Disc.injOn_circlePoint hoff ⟨hd0, hd.2.le⟩ (by linarith [Real.pi_gt_three])) hsub
        (hset ▸ hK.isPreconnected_outside_zones_sdiff W (Net.Disc.isOpen_sector W d (t d) η) hdiscs
          hsep hconn) ⟨by linarith, by linarith⟩
    rw [P.shrink_eq_zone hch hce]
    suffices H \ W.cut (P.zone b).radius t = H \ {x₀} from this ▸ hconn'
    ext y
    refine ⟨fun h => ⟨h.1, fun hy => h.2 ?_⟩, fun h => ⟨h.1, fun hy => h.2 (hmeet ⟨h.1.1, hy⟩)⟩⟩
    obtain rfl := mem_singleton_iff.1 hy
    exact ⟨d, ⟨hd.1.le, hd.2.le⟩, rfl⟩

end DefectTQFT.FRS

end
