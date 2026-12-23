/-
The ends of a punctured closed surface are its punctures.
-/
import Canon.HomologyTheories.Proofs.Surface.Completion
import Canon.Lemmas.Covering.Annulus
import Canon.Lemmas.Surface.FlatCover.SphereDevelopment
import Mathlib.Analysis.Complex.Basic

/-!
# Punctures and ends

Let a space be embedded in a compact space as the complement of finitely many points, each the
centre of a disc, the discs being disjoint.  Maps constant off the unit discs kill every loop, as
the space is pushed off them, and the completion at any system of end charts is the compact space.

## Main results

* `CyclicSurgery.homotopic_refl_of_punctured`, `CyclicSurgery.preconnectedSpace_of_punctured`
* `CyclicSurgery.exists_homeomorph_endCompletion`
-/

noncomputable section

open Set Metric Function Filter Topology
open HomologyTheories (EndCompletion)
open scoped unitInterval

namespace CyclicSurgery

/-- The punctured plane pushed off the unit disc. -/
def radialPush (s : ℝ) (z : ℂ) : ℂ := ((1 + s * max (‖z‖⁻¹ - 1) 0 : ℝ) : ℂ) * z

theorem radialPush_ne_zero {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : z ≠ 0) : radialPush s z ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2
    (by nlinarith [le_max_right (‖z‖⁻¹ - 1) 0] : (0 : ℝ) < _).ne') hz

theorem radialPush_zero (z : ℂ) : radialPush 0 z = z := by simp [radialPush]

theorem radialPush_eq_self (s : ℝ) {z : ℂ} (hz : 1 ≤ ‖z‖) : radialPush s z = z := by
  simp [radialPush, max_eq_right (sub_nonpos.2 (inv_le_one_of_one_le₀ hz))]

theorem one_le_norm_radialPush_one {z : ℂ} (hz : z ≠ 0) : 1 ≤ ‖radialPush 1 z‖ := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [radialPush, norm_mul, Complex.norm_real, one_mul,
    Real.norm_of_nonneg (by linarith [le_max_right (‖z‖⁻¹ - 1) 0])]
  calc (1 : ℝ) = ‖z‖⁻¹ * ‖z‖ := (inv_mul_cancel₀ h0.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [le_max_left (‖z‖⁻¹ - 1) 0]) h0.le

theorem continuousAt_radialPush {s : ℝ} {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun p : ℝ × ℂ => radialPush p.1 p.2) (s, z) := by
  have h : ContinuousAt (fun p : ℝ × ℂ => ‖p.2‖⁻¹) (s, z) :=
    (continuous_norm.comp continuous_snd).continuousAt.inv₀ (norm_ne_zero_iff.2 hz)
  exact (Complex.continuous_ofReal.continuousAt.comp
    (continuousAt_const.add (continuousAt_fst.mul
      ((h.sub continuousAt_const).max continuousAt_const)))).mul continuousAt_snd

variable {Z : Type*} [TopologicalSpace Z] {κ : Type*} [Finite κ] {d : κ → ℂ → Z}
  (hd : ∀ k, IsOpenEmbedding (d k)) (hdd : Pairwise fun k l => Disjoint (range (d k)) (range (d l)))
  {X : Type*} [TopologicalSpace X] {i : X → Z} (hi : IsOpenEmbedding i)
  (hiR : range i = (range fun k => d k 0)ᶜ)

omit [Finite κ] in
omit [TopologicalSpace X] in
include hd hdd hiR in
/-- A punctured disc lies in the space. -/
theorem exists_preimage_disc (k : κ) {z : ℂ} (hz : z ≠ 0) : ∃ x, i x = d k z :=
  hiR.superset fun ⟨l, hl⟩ => by
    rcases eq_or_ne l k with rfl | hlk
    · exact hz ((hd l).injective hl).symm
    · exact disjoint_left.1 (hdd hlk) (mem_range_self 0) ⟨z, hl.symm⟩

/-- The space without the unit discs. -/
def outerPart (d : κ → ℂ → Z) (i : X → Z) : Set X := i ⁻¹' (⋃ k, d k '' ball 0 1)ᶜ

omit [Finite κ] in
include hd hi hiR in
/-- The space without the unit discs is compact. -/
theorem isCompact_outerPart [CompactSpace Z] : IsCompact (outerPart d i) :=
  hi.isInducing.isCompact_preimage'
    (isOpen_iUnion fun k => (hd k).isOpenMap _ isOpen_ball).isClosed_compl.isCompact
    (hiR.symm ▸ compl_subset_compl.2 (range_subset_iff.2 fun k =>
      mem_iUnion.2 ⟨k, 0, mem_ball_self one_pos, rfl⟩))

include hd hdd hi hiR in
/-- **Punctured surfaces.**  A map constant off the unit discs kills every loop. -/
theorem homotopic_refl_of_punctured [T2Space Z] {Y : Type*} [TopologicalSpace Y] (f : C(X, Y))
    (y : Y) (hf : ∀ x ∈ outerPart d i, f x = y) (x : X) (q : Path x x) :
    (q.map f.continuous).Homotopic (Path.refl (f x)) := by
  classical
  have : Nonempty X := ⟨x⟩
  have : ∀ k : κ, Nonempty ℂ := fun _ => inferInstance
  let φ := hi.toOpenPartialHomeomorph i
  have hφ : ∀ w, φ.symm (i w) = w := fun w => φ.left_inv (mem_univ w)
  have hφ' : ∀ {k z}, z ≠ 0 → i (φ.symm (d k z)) = d k z := fun {k z} hz => by
    obtain ⟨w, hw⟩ := exists_preimage_disc hd hdd hiR k hz
    rw [← hw, hφ]
  let ψ := fun k => (hd k).toOpenPartialHomeomorph (d k)
  have hψ : ∀ k z, (ψ k).symm (d k z) = z := fun k z => (ψ k).left_inv (mem_univ z)
  -- the push
  let R : ℝ × X → X := fun p => if h : ∃ k, i p.2 ∈ range (d k) then
    φ.symm (d h.choose (radialPush p.1 ((ψ h.choose).symm (i p.2)))) else p.2
  have hR : ∀ k s w z, d k z = i w → R (s, w) = φ.symm (d k (radialPush s z)) := fun k s w z h => by
    have he : ∃ l, i w ∈ range (d l) := ⟨k, z, h⟩
    have hk : he.choose = k := by_contra fun hne =>
      disjoint_left.1 (hdd hne) he.choose_spec ⟨z, h⟩
    simp only [R, dif_pos he]
    rw [hk, ← h, hψ]
  have hR' : ∀ s w, (∀ k z, d k z = i w → 1 ≤ ‖z‖) → R (s, w) = w := fun s w hw => by
    by_cases h : ∃ k, i w ∈ range (d k)
    · obtain ⟨k, z, hz⟩ := h
      rw [hR k s w z hz, radialPush_eq_self s (hw k z hz), hz, hφ]
    · exact dif_neg h
  have hne : ∀ {k z w}, d k z = i w → z ≠ 0 := fun {k z w} h hz =>
    hiR.subset (mem_range_self w) ⟨k, hz ▸ h⟩
  have hcont : ∀ s ∈ Ici (0 : ℝ), ∀ w, ContinuousAt R (s, w) := fun s hs w => by
    by_cases h : ∃ k, i w ∈ range (d k)
    · obtain ⟨k, z, hz⟩ := h
      have hev : (fun p : ℝ × X => φ.symm (d k (radialPush p.1 ((ψ k).symm (i p.2))))) =ᶠ[𝓝 (s, w)]
          R := eventually_of_mem ((((hd k).isOpen_range.preimage hi.continuous).preimage
            continuous_snd).mem_nhds (⟨z, hz⟩ : i w ∈ range (d k))) fun p hp => by
        obtain ⟨z', hz'⟩ := hp
        rw [hR k p.1 p.2 z' hz']
        simp only
        rw [← hz', hψ]
      refine ContinuousAt.congr ?_ hev
      have h1 : ContinuousAt (fun p : ℝ × X => (p.1, (ψ k).symm (i p.2))) (s, w) :=
        continuousAt_fst.prodMk (((ψ k).continuousAt_symm (by
          rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact ⟨z, hz⟩)).comp
            (hi.continuous.comp continuous_snd).continuousAt)
      have h2 : ContinuousAt (fun p : ℝ × ℂ => φ.symm (d k (radialPush p.1 p.2)))
          (s, (ψ k).symm (i w)) := by
        rw [← hz, hψ]
        refine (φ.continuousAt_symm ?_).comp ((hd k).continuous.continuousAt.comp
          (continuousAt_radialPush (hne hz)))
        rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact exists_preimage_disc hd hdd hiR k (radialPush_ne_zero hs (hne hz))
      exact ContinuousAt.comp (f := fun p : ℝ × X => (p.1, (ψ k).symm (i p.2))) h2 h1
    · have hw : i w ∈ (⋃ k, d k '' closedBall 0 1)ᶜ := fun hw => by
        obtain ⟨k, z, -, hz⟩ := mem_iUnion.1 hw
        exact h ⟨k, z, hz⟩
      refine continuousAt_snd.congr (eventually_of_mem ((((isCompact_iUnion fun k =>
        (isCompact_closedBall (0 : ℂ) 1).image (hd k).continuous).isClosed.isOpen_compl.preimage
          hi.continuous).preimage continuous_snd).mem_nhds hw) fun p hp => ?_)
      refine (hR' p.1 p.2 fun k z hz => le_of_lt (lt_of_not_ge fun h1 => hp ?_)).symm
      exact mem_iUnion.2 ⟨k, z, mem_closedBall_zero_iff.2 h1, hz⟩
  have hR0 : ∀ w, R (0, w) = w := fun w => by
    by_cases h : ∃ k, i w ∈ range (d k)
    · obtain ⟨k, z, hz⟩ := h
      rw [hR k 0 w z hz, radialPush_zero, hz, hφ]
    · exact dif_neg h
  have hR1 : ∀ w, R (1, w) ∈ outerPart d i := fun w hmem => by
    obtain ⟨l, u, hu, hlu⟩ := mem_iUnion.1 hmem
    by_cases h : ∃ k, i w ∈ range (d k)
    · obtain ⟨k, z, hz⟩ := h
      rw [hR k 1 w z hz, hφ' (radialPush_ne_zero zero_le_one (hne hz))] at hlu
      rcases eq_or_ne l k with rfl | hlk
      · have := one_le_norm_radialPush_one (hne hz)
        rw [← (hd l).injective hlu] at this
        exact this.not_gt (mem_ball_zero_iff.1 hu)
      · exact disjoint_left.1 (hdd hlk) ⟨u, rfl⟩ ⟨_, hlu.symm⟩
    · rw [show R (1, w) = w from dif_neg h] at hlu
      exact h ⟨l, u, hlu⟩
  refine Separation.homotopic_refl_of_square (Φ := fun p : I × I => f (R ((p.1 : ℝ), q p.2))) ?_
    (fun t => ?_) _ (Path.refl y) (fun s => ?_) (fun s => ?_) (Path.Homotopic.refl _)
  · exact f.continuous.comp (continuous_iff_continuousAt.2 fun p => ContinuousAt.comp
      (f := fun p : I × I => ((p.1 : ℝ), q p.2)) (hcont _ p.1.2.1 _)
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (q.continuous.comp continuous_snd)).continuousAt)
  · rw [q.source, q.target]
  · simp [hR0]
  · simp only [Path.refl_apply]
    exact (hf _ (by simpa using hR1 (q s))).symm

omit [Finite κ] in
include hd hdd hi hiR in
/-- **Completion at the ends.**  The completion of the space at any system of end charts is the
compact space. -/
theorem exists_homeomorph_endCompletion [T2Space Z] [CompactSpace Z] {ι : Type*} [Finite ι]
    {e : ι → OpenPartialHomeomorph ℂ X} (he : Surface.IsEndCharts e) :
    ∃ g : EndCompletion e ≃ₜ Z, ∀ x, g (EndCompletion.inclusion e x) = i x := by
  have hsmall : ∀ ε > 0, ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ j, i (e j z) ∈ ⋃ k, d k '' ball 0 ε := by
    intro ε hε
    obtain ⟨r, hr, hr'⟩ := he.exists_disjoint (i ⁻¹' (⋃ k, d k '' ball 0 ε)ᶜ)
      (hi.isInducing.isCompact_preimage'
        (isOpen_iUnion fun k => (hd k).isOpenMap _ isOpen_ball).isClosed_compl.isCompact
        (hiR.symm ▸ compl_subset_compl.2 (range_subset_iff.2 fun k =>
          mem_iUnion.2 ⟨k, 0, mem_ball_self hε, rfl⟩)))
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with z hz hz0 j
    by_contra h
    exact disjoint_left.1 (hr' j) h ⟨z, ⟨hz, hz0⟩, rfl⟩
  -- the puncture at each end
  have hend : ∀ j, ∃ k, ∃ r > 0, i ∘ e j '' (ball (0 : ℂ) r \ {0}) ⊆ d k '' ball 0 1 := fun j => by
    obtain ⟨r, hr, hsub⟩ := mem_nhdsWithin_iff.1 (hsmall 1 one_pos)
    set S := i ∘ e j '' (ball (0 : ℂ) r \ {0})
    have hcont : ContinuousOn (i ∘ e j) (ball (0 : ℂ) r \ {0}) :=
      hi.continuous.comp_continuousOn ((e j).continuousOn.mono fun z hz => he.mem_source hz.2)
    have hS : IsPreconnected S :=
      (Complex.isPreconnected_ball_diff_center hr).image _ hcont
    have hSsub : S ⊆ ⋃ k, d k '' ball 0 1 := by
      rintro _ ⟨z, hz, rfl⟩
      exact hsub hz j
    obtain ⟨z, hz⟩ : (ball (0 : ℂ) r \ {0}).Nonempty :=
      ⟨(r / 2 : ℝ), by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]; exact half_lt_self hr,
        fun h => (half_pos hr).ne' (Complex.ofReal_eq_zero.1 h)⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hSsub (mem_image_of_mem _ hz))
    refine ⟨k, r, hr, hS.subset_left_of_subset_union ((hd k).isOpenMap _ isOpen_ball)
      (isOpen_iUnion fun l : {l // l ≠ k} => (hd l).isOpenMap _
        (isOpen_ball (x := (0 : ℂ)) (ε := 1))) ?_ ?_
      ⟨_, mem_image_of_mem _ hz, hk⟩⟩
    · refine disjoint_iUnion_right.2 fun l => ?_
      exact (hdd l.2.symm).mono (image_subset_range _ _) (image_subset_range _ _)
    · intro w hw
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hSsub hw)
      rcases eq_or_ne l k with rfl | hlk
      exacts [.inl hl, .inr (mem_iUnion.2 ⟨⟨l, hlk⟩, hl⟩)]
  choose c r hr hc using hend
  have htend : ∀ j, Tendsto (fun z => i (e j z)) (𝓝[≠] 0) (𝓝 (d (c j) 0)) := fun j U hU => by
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 ((hd (c j)).continuous.continuousAt hU)
    rw [Filter.mem_map]
    filter_upwards [hsmall ε hε, nhdsWithin_le_nhds (ball_mem_nhds 0 (hr j)),
      self_mem_nhdsWithin] with z hz hzr hz0
    obtain ⟨k, w, hw, hkw⟩ := mem_iUnion.1 (hz j)
    obtain ⟨w', -, hw'⟩ := hc j ⟨z, ⟨hzr, hz0⟩, rfl⟩
    obtain rfl : k = c j := by_contra fun hne =>
      disjoint_left.1 (hdd hne) ⟨w, hkw⟩ ⟨w', hw'⟩
    show i (e j z) ∈ U
    rw [← hkw]
    exact hεU hw
  let g : EndCompletion e → Z := Sum.elim i fun j => d (c j) 0
  have hg : Continuous g := continuous_def.2 fun U hU => EndCompletion.isOpen_iff.2
    ⟨hU.preimage hi.continuous, fun j hj => htend j (hU.mem_nhds hj)⟩
  have hpt : ∀ j, d (c j) 0 ∉ range i := fun j => hiR ▸ fun h => h ⟨c j, rfl⟩
  -- the punctures are taken once
  have hcinj : Injective c := fun j l hjl => by
    have hK : IsCompact (i '' (⋃ m, e m '' (ball (0 : ℂ) 1 \ {0}))ᶜ) :=
      (he.isCompact_compl 1 one_pos).image hi.continuous
    obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.1 ((hd (c j)).continuous.continuousAt
      (hK.isClosed.isOpen_compl.mem_nhds fun ⟨x, _, hx⟩ => hpt j ⟨x, hx⟩))
    have hA : i ⁻¹' (d (c j) '' (ball (0 : ℂ) ε \ {0})) ⊆ ⋃ m, (e m).target := fun x hx => by
      obtain ⟨w, hw, hwx⟩ := hx
      by_contra hxt
      exact hεK hw.1 ⟨x, fun hx' => hxt (by
        obtain ⟨m, u, hu, rfl⟩ := mem_iUnion.1 hx'
        exact mem_iUnion.2 ⟨m, he.mem_target hu.2⟩), hwx.symm⟩
    have hAc : IsPreconnected (i ⁻¹' (d (c j) '' (ball (0 : ℂ) ε \ {0}))) := by
      refine hi.isEmbedding.isInducing.isPreconnected_image.1 ?_
      rw [image_preimage_eq_inter_range, inter_eq_left.2 ?_]
      · exact (Complex.isPreconnected_ball_diff_center hε).image _ (hd _).continuous.continuousOn
      · rintro _ ⟨w, hw, rfl⟩
        exact exists_preimage_disc hd hdd hiR _ hw.2
    have hmeet : ∀ m, c m = c j →
        (i ⁻¹' (d (c j) '' (ball (0 : ℂ) ε \ {0})) ∩ (e m).target).Nonempty := fun m hm => by
      obtain ⟨z, hz, hz0⟩ := ((htend m).eventually (((hd (c m)).isOpenMap _ isOpen_ball).mem_nhds
        ⟨0, mem_ball_self hε, rfl⟩) |>.and self_mem_nhdsWithin).exists
      refine ⟨e m z, ?_, he.mem_target hz0⟩
      obtain ⟨w, hw, hwz⟩ := hz
      rw [hm] at hwz
      refine ⟨w, ⟨hw, fun hw0 => hpt j ⟨e m z, ?_⟩⟩, hwz⟩
      rw [← hwz, mem_singleton_iff.1 hw0]
    by_contra hne
    refine (hmeet l hjl.symm).elim fun x hx => disjoint_left.1 (he.pairwise_disjoint hne)
      ((hAc.subset_left_of_subset_union (e j).open_target
        (isOpen_iUnion fun m : {m // m ≠ j} => (e m).open_target)
        (disjoint_iUnion_right.2 fun m => he.pairwise_disjoint m.2.symm) ?_ (hmeet j rfl)) hx.1)
        hx.2
    intro w hw
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hA hw)
    rcases eq_or_ne m j with rfl | hmj
    exacts [.inl hm, .inr (mem_iUnion.2 ⟨⟨m, hmj⟩, hm⟩)]
  have hginj : Injective g := by
    rintro (x | j) (y | l) h
    · exact congrArg Sum.inl (hi.injective h)
    · exact absurd ⟨x, h⟩ (hpt l)
    · exact absurd ⟨y, h.symm⟩ (hpt j)
    · exact congrArg Sum.inr (hcinj (by_contra fun hne =>
        disjoint_left.1 (hdd hne) (mem_range_self 0) ⟨0, h.symm⟩))
  have := EndCompletion.compactSpace he
  have hgsurj : Surjective g := by
    rw [← range_eq_univ, ← (isCompact_range hg).isClosed.closure_eq]
    refine eq_univ_of_subset (closure_mono (range_subset_iff.2 fun x => ⟨Sum.inl x, rfl⟩ :
      range i ⊆ range g)) (eq_univ_of_forall fun p => ?_)
    by_cases hp : p ∈ range i
    · exact subset_closure hp
    rw [hiR, notMem_compl_iff] at hp
    obtain ⟨k, rfl⟩ := hp
    refine mem_closure_iff.2 fun U hU hkU => ?_
    obtain ⟨z, hz, hz0⟩ := (((hd k).continuous.continuousWithinAt (s := {0}ᶜ) (x := 0)).eventually
      (hU.mem_nhds hkU) |>.and self_mem_nhdsWithin).exists
    exact ⟨_, hz, exists_preimage_disc hd hdd hiR k hz0⟩
  exact ⟨(show Continuous (Equiv.ofBijective g ⟨hginj, hgsurj⟩) from hg).homeoOfEquivCompactToT2,
    fun x => rfl⟩

omit [Finite κ] in
include hd hdd hi hiR in
/-- A connected space stays connected without finitely many centres of discs. -/
theorem preconnectedSpace_of_punctured [ConnectedSpace Z] : PreconnectedSpace X := by
  have hdisc : ∀ k, IsPreconnected (i ⁻¹' (d k '' (ball (0 : ℂ) 1 \ {0}))) ∧
      (i ⁻¹' (d k '' (ball (0 : ℂ) 1 \ {0}))).Nonempty := fun k => by
    refine ⟨hi.isEmbedding.isInducing.isPreconnected_image.1 ?_, ?_⟩
    · rw [image_preimage_eq_inter_range, inter_eq_left.2 ?_]
      · exact (Complex.isPreconnected_ball_diff_center one_pos).image _
          (hd _).continuous.continuousOn
      · rintro _ ⟨w, hw, rfl⟩
        exact exists_preimage_disc hd hdd hiR _ hw.2
    · obtain ⟨x, hx⟩ := exists_preimage_disc hd hdd hiR k (z := 1 / 2) (by norm_num)
      exact ⟨x, 1 / 2, ⟨by simp; norm_num, by norm_num⟩, hx.symm⟩
  -- a clopen set with the punctures at which it holds the punctured disc
  let ext : Set X → Set Z := fun A => i '' A ∪
    {p | ∃ k, p = d k 0 ∧ i ⁻¹' (d k '' (ball (0 : ℂ) 1 \ {0})) ⊆ A}
  have hopen : ∀ A, IsOpen A → IsOpen (ext A) := fun A hA => isOpen_iff_mem_nhds.2 fun p hp => by
    rcases hp with hp | ⟨k, rfl, hk⟩
    · exact mem_of_superset ((hi.isOpenMap A hA).mem_nhds hp) subset_union_left
    refine mem_of_superset (((hd k).isOpenMap _ isOpen_ball).mem_nhds
      ⟨0, mem_ball_self one_pos, rfl⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · exact .inr ⟨k, rfl, hk⟩
    · obtain ⟨x, hx⟩ := exists_preimage_disc hd hdd hiR k hw0
      exact .inl ⟨x, hk ⟨w, ⟨hw, hw0⟩, hx.symm⟩, hx⟩
  refine preconnectedSpace_iff_clopen.2 fun A hA => ?_
  have hpt : ∀ k, d k 0 ∉ range i := fun k => hiR ▸ fun h => h ⟨k, rfl⟩
  have hpre : ∀ A, i ⁻¹' ext A = A := fun A => by
    ext x
    refine ⟨?_, fun h => .inl ⟨x, h, rfl⟩⟩
    rintro (⟨y, hy, hyx⟩ | ⟨k, hk, -⟩)
    exacts [hi.injective hyx ▸ hy, absurd ⟨x, hk⟩ (hpt k)]
  have hcompl : (ext A)ᶜ = ext Aᶜ := by
    ext p
    by_cases hp : p ∈ range i
    · obtain ⟨x, rfl⟩ := hp
      show x ∈ (i ⁻¹' ext A)ᶜ ↔ x ∈ i ⁻¹' ext Aᶜ
      rw [hpre, hpre]
    have hp' := hp
    rw [hiR, notMem_compl_iff] at hp'
    obtain ⟨k, rfl⟩ := hp'
    have hmem : ∀ B, d k 0 ∈ ext B ↔ i ⁻¹' (d k '' (ball (0 : ℂ) 1 \ {0})) ⊆ B := fun B => by
      refine ⟨?_, fun h => .inr ⟨k, rfl, h⟩⟩
      rintro (⟨y, -, hy⟩ | ⟨l, hl, h⟩)
      · exact absurd ⟨y, hy⟩ hp
      · obtain rfl : k = l := by_contra fun hne =>
          disjoint_left.1 (hdd hne) ⟨0, rfl⟩ ⟨0, hl.symm⟩
        exact h
    simp only [mem_compl_iff, hmem]
    obtain ⟨hc, x, hx⟩ := hdisc k
    by_cases hxA : x ∈ A
    · exact iff_of_false (fun h => h (hc.subset_isClopen hA ⟨x, hx, hxA⟩)) fun h => h hx hxA
    · exact iff_of_true (fun h => hxA (h hx)) (hc.subset_isClopen hA.compl ⟨x, hx, hxA⟩)
  have hcl : IsClopen (ext A) :=
    ⟨isOpen_compl_iff.1 (hcompl ▸ hopen _ hA.compl.2), hopen _ hA.2⟩
  exact (isClopen_iff.1 hcl).imp (fun h => by simpa [h] using (hpre A).symm)
    fun h => by simpa [h] using (hpre A).symm

end CyclicSurgery

end
