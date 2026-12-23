/-
Lemmas only: coordinates of the parts that fill the discs.
-/
import Canon.Lemmas.BareCurves.Regluing.Parts
import Canon.Lemmas.Surface.CapOff.OpenPart

/-!
# Coordinates of the parts that fill the discs

A compact Riemann surface that contains another one without small discs consists of this part and of
one part for each disc.  In the disc of radius one the given map is a coordinate `z` near the rim,
and the part has a coordinate that differs from `z` by a small Laurent tail.

## Main definition

* `BareCurves.IsFilled`: the parts and their coordinates.

## Main result

* `BareCurves.IsMost.exists_isFilled`: their existence.
-/

open Function Manifold Metric Set Topology TopologicalSpace
open StableMappingClass.Moduli (ring)

noncomputable section

namespace BareCurves

variable {T D : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [TopologicalSpace D]
  [ChartedSpace ℂ D] {P : Type}

/-- What remains of the surface `D` off the image of `ψ` consists of the parts `C p`, with the
coordinates `F p`; in the disc `φ p` this is `z + k p (r / z)`. -/
structure IsFilled (r : ℝ) (φ : P → ℂ → T) (ψ : T → D) (C : P → Set D) (F : P → D → ℂ)
    (k : P → ℂ → ℂ) : Prop where
  isOpen : ∀ p, IsOpen (C p)
  isPreconnected : ∀ p, IsPreconnected (C p)
  disjoint : Pairwise (Disjoint on C)
  iUnion_eq : ⋃ p, C p = (ψ '' (⋃ p, φ p '' ball 0 1)ᶜ)ᶜ
  apply_mem : ∀ p, ∀ z ∈ ring r 1, ψ (φ p z) ∈ C p
  isEndCoordinate : ∀ p, IsEndCoordinate r (C p) (fun u => ψ (φ p (r / u))) (F p) (k p)
  injOn : ∀ p, InjOn (F p) (C p)
  norm_le : ∀ p u, ‖u‖ ≤ 1 / 2 → ‖k p u‖ ≤ 1284 * r
  mem_image_iff : ∀ p w, w ∈ F p '' C p ↔ ∀ u, 0 < ‖u‖ → ‖u‖ ≤ r → w ≠ r / u + k p u
  unique : ∀ p F' k', IsEndCoordinate r (C p) (fun u => ψ (φ p (r / u))) F' k' →
    EqOn F' (F p) (C p)

/-- The inversion of an annulus. -/
theorem div_mem_ring {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : u ∈ ring r 1) : (r : ℂ) / u ∈ ring r 1 := by
  have h0 : 0 < ‖u‖ := hr.trans hu.1
  have h1 : ‖(r : ℂ) / u‖ = r / ‖u‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine ⟨?_, ?_⟩
  · rw [h1, lt_div_iff₀ h0]
    nlinarith [hu.2]
  · rw [h1, div_lt_one h0]
    exact hu.1

/-- A map on a surface is holomorphic where it is on an open part. -/
theorem mdifferentiableAt_comp_val_iff {U : Opens D} {F : D → T} {x : U} :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y : U => F y) x ↔ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x :=
  ((differentiableWithinAt_localInvariantProp).liftPropAt_iff_comp_subtype_val F x).symm

variable [RiemannSurface T] [RiemannSurface D] [CompactSpace T] [CompactSpace D] [Finite P] {r : ℝ}
  {φ : P → ℂ → T} {ψ : T → D}

/-- **The parts that fill the discs have coordinates.** -/
theorem IsMost.exists_isFilled (hφ : IsDiscs φ) (hr : 0 < r) (hr1 : r < 1) (h : IsMost r φ ψ) :
    ∃ C F k, IsFilled r φ ψ C F k := by
  obtain ⟨hBo, C, hC, hd, hU⟩ := h.exists_parts hφ hr hr1 rfl
  have hsub : ring r 1 ⊆ ball (0 : ℂ) 1 := fun u hu => mem_ball_zero_iff.2 hu.2
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hn (u : ℂ) : ‖(r : ℂ) / u‖ = r / ‖u‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hinv {u : ℂ} (hu : u ∈ ring r 1) : (r : ℂ) / u ∈ ring r 1 := div_mem_ring hr hu
  have hA {x : T} {t : ℝ} (ht : r ≤ t) (hx : x ∈ (⋃ p, φ p '' closedBall 0 t)ᶜ) :
      x ∈ (⋃ p, φ p '' closedBall 0 r)ᶜ :=
    fun h => hx (iUnion_mono (fun p => image_mono (closedBall_subset_closedBall ht)) h)
  have hAr (p : P) {t : ℝ} (ht : t < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz' : t < ‖z‖) :
      φ p z ∈ (⋃ p, φ p '' closedBall 0 t)ᶜ := fun h1 => by
    obtain ⟨q, w, hw, hwz⟩ := mem_iUnion.1 h1
    rw [(hφ.eq (closedBall_subset_ball ht hw) hz hwz).2] at hw
    exact hz'.not_ge (mem_closedBall_zero_iff.1 hw)
  have hmem {x : T} (hx : x ∈ (⋃ p, φ p '' closedBall 0 r)ᶜ) {p : P} (hp : ψ x ∈ C p) :
      ∃ z ∈ ring r 1, φ p z = x := by
    have h1 : x ∈ ⋃ p, φ p '' ball 0 1 := by_contra fun h1 => hU.le (mem_iUnion.2 ⟨p, hp⟩)
      ⟨x, h1, rfl⟩
    obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 h1
    have h2 : z ∈ ring r 1 := ⟨not_le.1 fun h2 => hx (mem_iUnion.2
      ⟨q, z, mem_closedBall_zero_iff.2 h2, rfl⟩), mem_ball_zero_iff.1 hz⟩
    obtain rfl : q = p := by_contra fun h3 => disjoint_left.1 (hd h3) ((hC q).2.2.2.1 z h2) hp
    exact ⟨z, h2, rfl⟩
  have key (p : P) : ∃ (F : D → ℂ) (k : ℂ → ℂ),
      IsEndCoordinate r (C p) (fun u => ψ (φ p (r / u))) F k ∧ InjOn F (C p) ∧
      (∀ u, ‖u‖ ≤ 1 / 2 → ‖k u‖ ≤ 1284 * r) ∧
      (∀ w, w ∈ F '' C p ↔ ∀ u, 0 < ‖u‖ → ‖u‖ ≤ r → w ≠ r / u + k u) ∧
      ∀ F' k', IsEndCoordinate r (C p) (fun u => ψ (φ p (r / u))) F' k' → EqOn F' F (C p) := by
    obtain ⟨hCo, hCc, hCB, hCr, ⟨N, hN⟩, hχ, -⟩ := hC p
    let Y : Opens D := ⟨C p, hCo⟩
    have : ConnectedSpace Y := isConnected_iff_connectedSpace.1 hCc
    obtain ⟨y₀⟩ : Nonempty Y := inferInstance
    obtain ⟨s, hrs, hs⟩ := exists_between hr1
    have hs0 : 0 < s := hr.trans hrs
    have hrt : r < r / s := (lt_div_iff₀ hs0).2 (by nlinarith)
    have ht1 : r / s < 1 := (div_lt_one hs0).2 hrs
    classical
    let Φ : ℂ → Y := fun u => if h : ψ (φ p (r / u)) ∈ C p then ⟨_, h⟩ else y₀
    have hv {u : ℂ} (hu : u ∈ ring r 1) : (Φ u : D) = ψ (φ p (r / u)) :=
      congrArg Subtype.val (dif_pos (hCr _ (hinv hu)))
    have hΦ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (ring r 1) := fun u hu => by
      refine (Surface.CapOff.mdifferentiableAt_of_comp_val ?_).mdifferentiableWithinAt
      have h1 : DifferentiableAt ℂ (fun u : ℂ => (r : ℂ) / u) u :=
        (differentiableAt_const _).div differentiableAt_id (norm_pos_iff.1 (hr.trans hu.1))
      have h2 := ((hφ.mdifferentiableOn p).mdifferentiableAt
        (isOpen_ball.mem_nhds (hsub (hinv hu)))).comp u h1.mdifferentiableAt
      refine ((h.mdifferentiableOn.mdifferentiableAt ((hφ.isClosed hr1).isOpen_compl.mem_nhds
        (hAr p hr1 (hsub (hinv hu)) (hinv hu).1))).comp u h2).congr_of_eventuallyEq ?_
      filter_upwards [(StableMappingClass.Moduli.isOpen_ring r 1).mem_nhds hu] with v hv'
        using hv hv'
    have hΦi : InjOn Φ (ring r 1) := fun u hu v hv' huv => by
      have h1 := congrArg Subtype.val huv
      rw [hv hu, hv hv'] at h1
      have h2 := h.injOn (hAr p hr1 (hsub (hinv hu)) (hinv hu).1)
        (hAr p hr1 (hsub (hinv hv')) (hinv hv').1) h1
      have h3 := (hφ.eq (hsub (hinv hu)) (hsub (hinv hv')) h2).2
      rw [← div_div_cancel₀ hr0 (b := u), h3, div_div_cancel₀ hr0]
    have hv' {z : ℂ} (hz : z ∈ ring r 1) {y : Y} (h1 : ψ (φ p z) = y) : Φ (r / z) = y :=
      Subtype.ext (by rw [hv (hinv hz), div_div_cancel₀ hr0, h1])
    have hcl : IsClosed (Φ '' {u | r < ‖u‖ ∧ ‖u‖ ≤ s}) := by
      have h1 {x : T} (hx : x ∈ (⋃ q, φ q '' ball 0 (r / s))ᶜ) :
          x ∈ (⋃ p, φ p '' closedBall 0 r)ᶜ :=
        fun h2 => hx (iUnion_mono (fun q => image_mono (closedBall_subset_ball hrt)) h2)
      have h2 : IsClosed (ψ '' (⋃ q, φ q '' ball 0 (r / s))ᶜ) :=
        ((isOpen_iUnion fun q => hφ.isOpen_image q isOpen_ball (ball_subset_ball
          ht1.le)).isClosed_compl.isCompact.image_of_continuousOn
            (h.mdifferentiableOn.continuousOn.mono fun x hx => h1 hx)).isClosed
      convert h2.preimage (continuous_subtype_val (p := (· ∈ Y))) using 1
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu' : u ∈ ring r 1 := ⟨hu.1, hu.2.trans_lt hs⟩
        refine ⟨φ p (r / u), fun h3 => ?_, (hv hu').symm⟩
        obtain ⟨q, w, hw, hwz⟩ := mem_iUnion.1 h3
        rw [(hφ.eq (ball_subset_ball ht1.le hw) (hsub (hinv hu')) hwz).2, mem_ball_zero_iff,
          hn] at hw
        exact hw.not_ge (div_le_div_of_nonneg_left hr.le (hr.trans hu.1) hu.2)
      · rintro ⟨x, hx, hxy⟩
        obtain ⟨z, hz, rfl⟩ := hmem (h1 hx) (p := p) (hxy ▸ y.2)
        refine ⟨r / z, ⟨(hinv hz).1, ?_⟩, hv' hz hxy⟩
        have h3 : r / s ≤ ‖z‖ := not_lt.1 fun h3 => hx
          (mem_iUnion.2 ⟨p, z, mem_ball_zero_iff.2 h3, rfl⟩)
        rw [hn, div_le_iff₀ (hr.trans hz.1)]
        rwa [div_le_iff₀' hs0] at h3
    have hK : IsCompact (Φ '' ring r s)ᶜ := by
      have h1 : IsOpen (ψ '' (⋃ q, φ q '' closedBall 0 (r / s))ᶜ) :=
        RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn
          (hφ.isClosed ht1).isOpen_compl (h.mdifferentiableOn.mono fun x hx => hA hrt.le hx)
            (h.injOn.mono fun x hx => hA hrt.le hx)
      have h2 : IsOpen (⋃ q : {q // q ≠ p}, C q) := isOpen_iUnion fun q => (hC q).1
      rw [IsEmbedding.subtypeVal.isCompact_iff]
      convert (h1.union h2).isClosed_compl.isCompact using 1
      ext y
      constructor
      · rintro ⟨y, hy, rfl⟩ (⟨x, hx, hxy⟩ | h3)
        · obtain ⟨z, hz, rfl⟩ := hmem (hA hrt.le hx) (p := p) (hxy ▸ y.2)
          refine hy ⟨r / z, ⟨(hinv hz).1, ?_⟩, hv' hz hxy⟩
          have h3 : r / s < ‖z‖ := not_le.1 fun h3 => hx
            (mem_iUnion.2 ⟨p, z, mem_closedBall_zero_iff.2 h3, rfl⟩)
          rw [hn, div_lt_iff₀ (hr.trans hz.1)]
          rwa [div_lt_iff₀' hs0] at h3
        · obtain ⟨q, hq⟩ := mem_iUnion.1 h3
          exact disjoint_left.1 (hd q.2) hq y.2
      · intro hy
        have h3 : y ∈ ⋃ q, C q := hU.ge fun h3 => hy (.inl (image_mono (compl_subset_compl.2
          (iUnion_mono fun q => image_mono (closedBall_subset_ball ht1))) h3))
        obtain ⟨q, hq⟩ := mem_iUnion.1 h3
        obtain rfl : q = p := by_contra fun h4 => hy (.inr (mem_iUnion.2 ⟨⟨q, h4⟩, hq⟩))
        refine ⟨⟨y, hq⟩, ?_, rfl⟩
        rintro ⟨u, hu, huy⟩
        have hu' : u ∈ ring r 1 := ⟨hu.1, hu.2.trans hs⟩
        refine hy (.inl ⟨φ q (r / u), hAr q ht1 (hsub (hinv hu')) ?_, ?_⟩)
        · rw [hn]
          exact div_lt_div_of_pos_left hr (hr.trans hu.1) hu.2
        · rw [← hv hu', huy]
    obtain ⟨F, k, hF, hFi, hk, hFr, hFu⟩ := exists_isEndCoordinate (Y := Y) (Φ := Φ) hr hrs hs
      hΦ hΦi hcl hK hN hχ
    let G : D → ℂ := extend (Subtype.val : Y → D) F 0
    have hG (y : Y) : G y = F y := Subtype.val_injective.extend_apply F 0 y
    refine ⟨G, k, ⟨fun y hy => ?_, hF.differentiableOn, hF.apply_zero, fun u hu => ?_⟩,
      fun y hy y' hy' h1 => ?_, hk, fun w => ?_, fun F' k' hF' y hy => ?_⟩
    · have h1 : (fun y : Y => G y) = F := funext hG
      exact (mdifferentiableAt_comp_val_iff (x := (⟨y, hy⟩ : Y))).1
        (h1 ▸ hF.mdifferentiableAt ⟨y, hy⟩ (mem_univ _))
    · rw [← hv hu, hG]
      exact hF.apply_end u hu
    · exact congrArg Subtype.val (hFi ((hG ⟨y, hy⟩).symm.trans (h1.trans (hG ⟨y', hy'⟩))))
    · rw [← hFr]
      exact ⟨fun ⟨y, hy, h1⟩ => ⟨⟨y, hy⟩, (hG _).symm.trans h1⟩,
        fun ⟨y, h1⟩ => ⟨y, y.2, (hG y).trans h1⟩⟩
    · have h1 := hFu (fun y => F' y) k' ⟨fun y _ => mdifferentiableAt_comp_val_iff.2
        (hF'.mdifferentiableAt y y.2), hF'.differentiableOn, hF'.apply_zero, fun u hu => by
          rw [hv hu]
          exact hF'.apply_end u hu⟩
      exact (congrFun h1 ⟨y, hy⟩).trans (hG ⟨y, hy⟩).symm
  choose F k hF using key
  exact ⟨C, F, k, fun p => (hC p).1, fun p => (hC p).2.1.isPreconnected, hd, hU,
    fun p => (hC p).2.2.2.1, fun p => (hF p).1, fun p => (hF p).2.1, fun p => (hF p).2.2.1,
    fun p => (hF p).2.2.2.1, fun p => (hF p).2.2.2.2⟩

end BareCurves
