/-
The pieces of a surgery at a crossing.
-/
import Canon.Bridge.Proofs.Skein.Marked.BandWindows
import Canon.Bridge.Proofs.Skein.Marked.PieceBands
import Canon.Bridge.Proofs.Skein.Marked.SmoothingCorners
import Canon.Skein.Relative

/-!
# The pieces of a surgery at a crossing

A crossing of bands in a ball and a choice of smoothing give pieces: the windows of the bands at
the lengths whose middle is outside the middle of the ball, and the two corners of the smoothing.
Two sections which meet are one section, and near every middle point of the smoothed system one
piece carries all of them.

## Main definitions and results

* `Skein.MarkedBridge.IsBallCrossing`: the crossing, in a chart of either orientation.
* `Skein.MarkedBridge.surgeryPiece`, `surgeryLengths`, `smoothedCores`, `smoothedSet`.
* `Skein.MarkedBridge.IsBallCrossing.isPieceFamily`, `IsBallCrossing.cover`,
  `IsBallCrossing.iUnion_sections`.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

open KRel
open KauffmanSphere (crossBox)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ} {φ : (EuclideanSpace ℝ (Fin 3))
      → F × ℝ}
  {η : Bool}

/-- The middle of the ball, with the closed one. -/
def midBox : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ i, |p i| < 7 / 4}

theorem isOpen_openBox (b : ℝ) : IsOpen {p : (EuclideanSpace ℝ (Fin 3)) | ∀ i, |p i| < b} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous) continuous_const

theorem isCompact_closedBox (b : ℝ) : IsCompact {p : (EuclideanSpace ℝ (Fin 3)) | ∀ i, |p i| ≤ b}
    := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : (EuclideanSpace ℝ (Fin 3)))) (r := √(3 * b ^
      2))).subset fun p hp => ?_
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp only [Fin.sum_univ_three, Real.norm_eq_abs]
    have h : ∀ i, |p i| ^ 2 ≤ b ^ 2 := fun i =>
      pow_le_pow_left₀ (abs_nonneg _) (hp i) 2
    linarith [h 0, h 1, h 2]

/-- Bands crossing exactly in a chart of the thickened surface: their part in the ball of the chart
is the standard crossing, and each of its two strands is a piece of a band.  The chart may keep or
reverse an orientation of the thickened surface, so this does not tell a crossing from its mirror
image. -/
structure IsBallCrossing (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ)
    (φ : (EuclideanSpace ℝ (Fin 3)) → F × ℝ) : Prop where
  bands : IsBandSystem thickeningModel c a
  emb : Topology.IsOpenEmbedding φ
  smooth : ContMDiff (𝓡 3) thickeningModel ∞ φ
  bijective : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel φ p)
  interior : ∀ p, (𝓡∂ 2).IsInteriorPoint (φ p).1
  strip : ∀ w, IsCrossStrip c φ (crossStrip w) ∨ IsArcCrossStrip a φ (crossStrip w)
  inter : bandSystemSet c a ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)

/-- The pieces of the surgery. -/
def surgeryPiece (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (φ : (EuclideanSpace ℝ
    (Fin 3)) → F × ℝ)
    (η : Bool) : ((Fin n × Fin 4) ⊕ Fin m) ⊕ Fin 2 → ℝ × ℝ → F × ℝ :=
  Sum.elim (bandWindow c a) fun l => φ ∘ smoothingCorner η l

/-- The allowed lengths of the pieces. -/
def surgeryLengths (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (φ : (EuclideanSpace ℝ
    (Fin 3)) → F × ℝ) :
    ((Fin n × Fin 4) ⊕ Fin m) ⊕ Fin 2 → Set ℝ :=
  Sum.elim (fun k => {z | z ∈ Icc (0 : ℝ) 1 ∧ bandWindow c a k (z, 0) ∉ φ '' midBox})
    fun _ => Icc 0 1

/-- The middle points of the smoothed system. -/
def smoothedCores (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (φ : (EuclideanSpace ℝ
    (Fin 3)) → F × ℝ)
    (η : Bool) : Set (F × ℝ) :=
  (middleSet c a \ φ '' standardBall) ∪ φ '' (smoothingAxisCores η ∩ standardBall)

/-- The points of the smoothed system. -/
def smoothedSet (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (φ : (EuclideanSpace ℝ (Fin
    3)) → F × ℝ)
    (η : Bool) : Set (F × ℝ) :=
  (bandSystemSet c a \ φ '' standardBall) ∪ φ '' (smoothingPicture η ∩ standardBall)

namespace IsBallCrossing

variable (H : IsBallCrossing c a φ)

include H

/-- The parameters of the two strands. -/
theorem exists_strand (w : Fin 2) : ∃ (x : Fin n ⊕ Fin m) (t₀ v e : ℝ), v ≠ 0 ∧ |e| = 1 ∧
    ∀ X ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, t₀ + v * X ∈ coreDom (n := n) (m := m) x ∧
      Sum.elim c a x (t₀ + v * X, e * s) = φ (crossStrip w (X, s)) := by
  rcases H.strip w with ⟨i, t₀, v, e, hv, he, h⟩ | ⟨j, t₀, v, e, hv, he, h⟩
  · exact ⟨.inl i, t₀, v, e, hv, he, fun X hX s hs => ⟨mem_univ _, h X hX s hs⟩⟩
  · exact ⟨.inr j, t₀, v, e, hv, he, fun X hX s hs =>
      ⟨⟨(h X hX s hs).1, (h X hX s hs).2.1⟩, (h X hX s hs).2.2⟩⟩

/-- **A section of a band which reaches into the ball** is a section of a strand. -/
theorem exists_section_eq {x : Fin n ⊕ Fin m} {s t : ℝ} (hs : s ∈ coreDom (n := n) (m := m) x)
    (ht : t ∈ Icc (-1 : ℝ) 1) (hb : Sum.elim c a x (s, t) ∈ φ '' standardBall) :
    ∃ (w : Fin 2) (X ε : ℝ), |X| ≤ 3 ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ r ∈ Icc (-1 : ℝ) 1, Sum.elim c a x (s, r) = φ (crossStrip w (X, ε * r)) := by
  obtain ⟨p, ⟨hc, hpb⟩, hp⟩ : Sum.elim c a x (s, t) ∈ φ '' (crossingTangle ∩ standardBall) :=
    H.inter ▸ ⟨RibbonSurgery.elim_mem_bandSystemSet hs ht, hb⟩
  obtain ⟨w, X, u, hX, hu, rfl⟩ : ∃ (w : Fin 2) (X u : ℝ), |X| ≤ 3 ∧ u ∈ Icc (-1 : ℝ) 1 ∧
      crossStrip w (X, u) = p := by
    rcases hc with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · refine ⟨0, p 0, 4 * p 1, hpb 0, by constructor <;> linarith [abs_le.1 h1], ?_⟩
      ext i
      fin_cases i <;> simp [crossStrip, overStrip, h2]
    · refine ⟨1, p 1, 4 * p 0, hpb 1, by constructor <;> linarith [abs_le.1 h0], ?_⟩
      ext i
      fin_cases i <;> simp [crossStrip, underStrip, h2]
  obtain ⟨xw, t₀, v, e, -, he, hw⟩ := H.exists_strand w
  have he1 : e = 1 ∨ e = -1 := (abs_eq zero_le_one).1 he
  obtain ⟨hd, he2⟩ := hw X (abs_le.1 hX) u hu
  refine ⟨w, X, e, hX, he1, fun r hr => ?_⟩
  obtain ⟨hsp, -⟩ := (H.bands.elim_eq_iff hs hd ht (sign_mul_mem_Icc he1 hu)).1
    (hp.symm.trans he2.symm)
  rw [RibbonSurgery.elim_eq_of_sameParam H.bands.1.2.1 hsp r,
    show r = e * (e * r) by rcases he1 with rfl | rfl <;> ring,
    (hw X (abs_le.1 hX) (e * r) (sign_mul_mem_Icc he1 hr)).2]
  congr 3
  rcases he1 with rfl | rfl <;> ring

omit H in
theorem le_abs_of_notMem_midBox {w : Fin 2} {X : ℝ} (h : crossStrip w (X, 0) ∉ midBox) :
    7 / 4 ≤ |X| := by
  by_contra hlt
  exact h fun i => abs_crossStrip_lt (by norm_num) (not_le.1 hlt) (by simp) i

/-- Outside the middle such a section is also a section of a corner. -/
theorem exists_corner_section (η : Bool) {k : (Fin n × Fin 4) ⊕ Fin m} {z : ℝ}
    (hz : z ∈ surgeryLengths c a φ (.inl k)) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hb : bandWindow c a k (z, t) ∈ φ '' standardBall) :
    ∃ l, ∃ y ∈ Icc (0 : ℝ) 1, ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
      ∀ r ∈ Icc (-1 : ℝ) 1, bandWindow c a k (z, r) = φ (smoothingCorner η l (y, δ * r)) := by
  obtain ⟨hz, hmid⟩ := hz
  obtain ⟨w, X, ε, hX, hε, hsec⟩ := H.exists_section_eq (windowParam_mem hz) ht hb
  have hX' : 7 / 4 ≤ |X| := le_abs_of_notMem_midBox fun hm => hmid ⟨_, hm, by
    rw [show bandWindow c a k (z, 0) = _ from hsec 0 (by norm_num), mul_zero]⟩
  obtain ⟨l, y, hy, δ, hδ, hc⟩ := exists_smoothingCorner_eq_crossStrip η w hX' hX
  refine ⟨l, y, hy, δ * ε, by rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> simp,
    fun r hr => ?_⟩
  rw [show bandWindow c a k (z, r) = _ from hsec r hr, mul_assoc,
    hc _ (sign_mul_mem_Icc hε hr)]

/-- **The pieces form a family.** -/
theorem isPieceFamily [IsManifold (𝓡∂ 2) ∞ F] (η : Bool) :
    IsPieceFamily (surgeryPiece c a φ η) (surgeryLengths c a φ) := by
  have hcorner : ∀ l, IsPiece (φ ∘ smoothingCorner η l) := fun l =>
    isPiece_comp_ball H.smooth (fun p => (H.bijective p).1) (contDiff_smoothingCorner η l)
      fun p hp v hv => injective_fderiv_smoothingCorner η l hp (hv.trans (map_zero _).symm)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (k | l)
    exacts [fun z hz => hz.1, subset_rfl]
  · rintro (k | l)
    exacts [(isPiece_bandWindow H.bands k).smooth, (hcorner l).smooth]
  · rintro (k | l)
    · exact injOn_bandWindow H.bands k
    · exact fun p hp q hq e => (smoothingCorner_inj hp hq (H.emb.injective e)).2
  · rintro (k | l)
    exacts [(isPiece_bandWindow H.bands k).immersion, (hcorner l).immersion]
  · have mixed : ∀ (k : (Fin n × Fin 4) ⊕ Fin m) (l : Fin 2), ∀ x ∈ surgeryLengths c a φ (.inl k),
        ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        bandWindow c a k (x, s) = φ (smoothingCorner η l (y, t)) →
        ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ ∀ r ∈ Icc (-1 : ℝ) 1,
          bandWindow c a k (x, r) = φ (smoothingCorner η l (y, δ * r)) := by
      intro k l x hx y hy s hs t ht e
      obtain ⟨l', y', hy', δ, hδ, hsec⟩ := H.exists_corner_section η hx hs
        ⟨_, (smoothingCorner_mem η l (p := (y, t)) ⟨hy, ht⟩).1, e.symm⟩
      obtain ⟨rfl, hp⟩ := smoothingCorner_inj (p := (y', δ * s)) (p' := (y, t))
        ⟨hy', sign_mul_mem_Icc hδ hs⟩ ⟨hy, ht⟩ (H.emb.injective ((hsec s hs).symm.trans e))
      obtain rfl : y' = y := congrArg Prod.fst hp
      exact ⟨δ, hδ, hsec⟩
    rintro (k | l) (k' | l') x hx y hy s hs t ht e
    · exact ⟨1, .inl rfl, fun r _ => by
        rw [one_mul]; exact bandWindow_agree H.bands hx.1 hy.1 hs ht e r⟩
    · exact mixed k l' x hx y hy s hs t ht e
    · obtain ⟨δ, hδ, hsec⟩ := mixed k' l y hy x hx t ht s hs e.symm
      refine ⟨δ, hδ, fun r hr => ?_⟩
      show φ (smoothingCorner η l (x, r)) = bandWindow c a k' (y, δ * r)
      rw [hsec _ (sign_mul_mem_Icc hδ hr)]
      congr 3
      rcases hδ with rfl | rfl <;> ring
    · obtain ⟨rfl, hp⟩ := smoothingCorner_inj (p := (x, s)) (p' := (y, t)) ⟨hx, hs⟩ ⟨hy, ht⟩
        (H.emb.injective e)
      obtain rfl : x = y := congrArg Prod.fst hp
      exact ⟨1, .inl rfl, fun r _ => by rw [one_mul]⟩

/-- Outside the middle of the ball middle points of the smoothed system are middle points of
bands. -/
theorem mem_middleSet {y : F × ℝ} (hy : y ∈ smoothedCores c a φ η)
    (hout : y ∉ φ '' {p | ∀ i, |p i| ≤ 7 / 4}) : y ∈ middleSet c a := by
  rcases hy with hy | ⟨p, ⟨hp, hpb⟩, rfl⟩
  · exact hy.1
  · obtain ⟨i, hi⟩ : ∃ i, 7 / 4 ≤ |p i| := by
      by_contra h
      push Not at h
      exact hout ⟨p, fun i => (h i).le, rfl⟩
    obtain ⟨w, X, -, hX, rfl⟩ := exists_crossStrip_of_mem_cores hp hpb hi
    obtain ⟨x, t₀, v, e, -, -, hw⟩ := H.exists_strand w
    obtain ⟨hd, he⟩ := hw X (abs_le.1 hX) 0 (by norm_num)
    exact ⟨x, _, hd, by rwa [mul_zero] at he⟩

omit H in
/-- Inside the box of the strips the middle lines are middle lines of corners. -/
theorem exists_corner_core {p : (EuclideanSpace ℝ (Fin 3))} (hp : p ∈ smoothingAxisCores η) (hb : p
    ∈ crossBox) :
    ∃ l, ∃ x ∈ Icc (0 : ℝ) 1, smoothingCorner η l (x, 0) = p := by
  rw [smoothingAxisCores_eq, mem_iUnion] at hp
  obtain ⟨l, hl⟩ := hp
  obtain ⟨T, hT, rfl⟩ :=
    (KauffmanSphere.image_smoothingStrip_core (cornerDir_adjacent η l)).ge ⟨hl, hb⟩
  refine ⟨l, (T + 11 / 4) / (11 / 2), ⟨div_nonneg (by linarith [hT.1]) (by norm_num),
    (div_le_one (by norm_num)).2 (by linarith [hT.2])⟩, ?_⟩
  rw [smoothingCorner, show (11 / 2 * ((T + 11 / 4) / (11 / 2)) - 11 / 4 : ℝ) = T by ring]

/-- **Covering**: near a point of the smoothed middle lines one piece carries all of them. -/
theorem cover [T2Space F] {y : F × ℝ} (hy : y ∈ smoothedCores c a φ η) :
    ∃ k, ∀ᶠ z in 𝓝 y, z ∈ smoothedCores c a φ η →
      ∃ x ∈ surgeryLengths c a φ k, surgeryPiece c a φ η k (x, 0) = z := by
  by_cases hm : y ∈ φ '' {p | ∀ i, |p i| ≤ 7 / 4}
  · obtain ⟨p, hp, rfl⟩ := hm
    have hp' : ∀ i, |p i| < 5 / 2 := fun i => (hp i).trans_lt (by norm_num)
    have hbox : {q : (EuclideanSpace ℝ (Fin 3)) | ∀ i, |q i| < 5 / 2} ⊆ standardBall ∩ crossBox :=
      fun q hq => ⟨fun i => ((hq i).trans (by norm_num)).le, fun i => (hq i).le⟩
    have hin : ∀ q, (∀ i, |q i| < 5 / 2) → φ q ∈ smoothedCores c a φ η →
        ∃ l, ∃ x ∈ Icc (0 : ℝ) 1, smoothingCorner η l (x, 0) = q := fun q hq hc => by
      rcases hc with h | ⟨q', hq', e⟩
      · exact absurd (mem_image_of_mem φ (hbox hq).1) h.2
      · obtain rfl := H.emb.injective e
        exact exists_corner_core hq'.1 (hbox hq).2
    obtain ⟨l, x, hx, he⟩ := hin p hp' hy
    refine ⟨.inr l, ?_⟩
    have hC : IsClosed (⋃ l' : {l' // l' ≠ l}, (φ ∘ smoothingCorner η l'.1) '' bandRect) :=
      isClosed_iUnion_of_finite fun l' => ((isCompact_Icc.prod isCompact_Icc).image
        (H.smooth.continuous.comp (contDiff_smoothingCorner η l'.1).continuous)).isClosed
    have hnot : φ p ∉ ⋃ l' : {l' // l' ≠ l}, (φ ∘ smoothingCorner η l'.1) '' bandRect := by
      intro h
      obtain ⟨l', r, hr, e⟩ := mem_iUnion.1 h
      exact l'.2 (smoothingCorner_inj hr (p' := (x, 0)) ⟨hx, by norm_num⟩
        ((H.emb.injective e).trans he.symm)).1
    filter_upwards [(H.emb.isOpenMap _ (isOpen_openBox (5 / 2))).mem_nhds
      (mem_image_of_mem φ hp'), hC.isOpen_compl.mem_nhds hnot] with z hz hzC hzc
    obtain ⟨q, hq, rfl⟩ := hz
    obtain ⟨l', x', hx', rfl⟩ := hin q hq hzc
    rcases eq_or_ne l' l with rfl | hne
    · exact ⟨x', hx', rfl⟩
    · exact (hzC (mem_iUnion_of_mem (⟨l', hne⟩ : {l'' // l'' ≠ l})
        ⟨(x', 0), ⟨hx', by norm_num⟩, rfl⟩)).elim
  · obtain ⟨x, s, hs, rfl⟩ := H.mem_middleSet hy hm
    obtain ⟨k, -, -, -, hev⟩ := exists_bandWindow H.bands hs
    refine ⟨.inl k, ?_⟩
    filter_upwards [hev, (((isCompact_closedBox (7 / 4)).image H.smooth.continuous).isClosed
      ).isOpen_compl.mem_nhds hm] with z hz hzm hzc
    obtain ⟨z', hz', rfl⟩ := hz (H.mem_middleSet hzc hzm)
    exact ⟨z', ⟨hz', fun h => hzm (image_mono (fun p hp i => (hp i).le) h)⟩, rfl⟩

/-- **The sections over the smoothed middle lines** make up the smoothed system. -/
theorem iUnion_sections [T2Space F] :
    {z | ∃ k, ∃ x ∈ surgeryLengths c a φ k, surgeryPiece c a φ η k (x, 0) ∈
      smoothedCores c a φ η ∧ ∃ s ∈ Icc (-1 : ℝ) 1, surgeryPiece c a φ η k (x, s) = z} =
      smoothedSet c a φ η := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  ext z
  constructor
  · rintro ⟨k | l, x, hx, -, s, hs, rfl⟩
    · by_cases hb : bandWindow c a k (x, s) ∈ φ '' standardBall
      · obtain ⟨l, y, hy, δ, hδ, hsec⟩ := H.exists_corner_section η hx hs hb
        obtain ⟨h1, h2, -⟩ := smoothingCorner_mem η l (p := (y, δ * s))
          ⟨hy, sign_mul_mem_Icc hδ hs⟩
        exact .inr ⟨_, ⟨h2, h1⟩, (hsec s hs).symm⟩
      · exact .inl ⟨RibbonSurgery.elim_mem_bandSystemSet (windowParam_mem hx.1) hs, hb⟩
    · obtain ⟨h1, h2, -⟩ := smoothingCorner_mem η l (p := (x, s)) ⟨hx, hs⟩
      exact .inr ⟨_, ⟨h2, h1⟩, rfl⟩
  · rintro (⟨hz, hzb⟩ | ⟨p, ⟨hp, hpb⟩, rfl⟩)
    · obtain ⟨x, s, t, hs, ht, rfl⟩ : ∃ x s t, s ∈ coreDom (n := n) (m := m) x ∧
          t ∈ Icc (-1 : ℝ) 1 ∧ Sum.elim c a x (s, t) = z := by
        rcases hz with ⟨i, s, t, ht, rfl⟩ | hz
        · exact ⟨.inl i, s, t, mem_univ _, abs_le.1 ht, rfl⟩
        · obtain ⟨j, ⟨s, t⟩, hst, rfl⟩ := mem_iUnion.1 hz
          exact ⟨.inr j, s, t, hst.1, hst.2, rfl⟩
      have hy : Sum.elim c a x (s, 0) ∉ φ '' standardBall := fun hb => by
        obtain ⟨w, X, ε, hX, hε, hsec⟩ := H.exists_section_eq hs h0 hb
        refine hzb ⟨_, fun i => ?_, (hsec t ht).symm⟩
        have := hill_nonneg X
        have := hill_le_one X
        have := abs_le.1 hX
        have := sign_mul_mem_Icc hε ht
        fin_cases w <;> fin_cases i <;>
          simp [crossStrip, overStrip, underStrip, abs_le] <;> constructor <;>
          linarith [this.1, this.2]
      obtain ⟨k, z, hz, hsec, -⟩ := exists_bandWindow H.bands hs
      refine ⟨.inl k, z, ⟨hz, fun h => hy ?_⟩, .inl ⟨⟨x, s, hs, (hsec 0).symm⟩, ?_⟩, t, ht,
        hsec t⟩
      · rw [← hsec 0]
        exact image_mono (fun p hp i => ((hp i).trans (by norm_num)).le) h
      · show bandWindow c a k (z, 0) ∉ _
        rwa [hsec 0]
    · obtain ⟨l, ⟨x, t⟩, hr, rfl⟩ := exists_smoothingCorner_eq hp hpb
      obtain ⟨h1, -, h3⟩ := smoothingCorner_mem η l hr
      exact ⟨.inr l, x, hr.1, .inr ⟨_, ⟨h3, (smoothingCorner_mem η l (p := (x, 0))
        ⟨hr.1, h0⟩).1⟩, rfl⟩, t, hr.2, rfl⟩

end IsBallCrossing

end Skein.MarkedBridge
