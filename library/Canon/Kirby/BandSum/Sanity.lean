/-
Tests for bands and band sums of knots.
-/
import Canon.Kirby.BandSum
import Canon.Knot.Complement
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Kirby.BandSumChart
import Canon.Lemmas.Kirby.BandSumLinking
import Canon.Lemmas.Kirby.CircleBandSum
import Canon.Lemmas.Kirby.HopfPushOff
import Canon.Lemmas.Kirby.HopfSlide
import Canon.Lemmas.Kirby.PushOffLinking
import Canon.Lemmas.Kirby.EasedBand
import Canon.Lemmas.Kirby.RoughBand
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# Tests for `Kirby.IsBandSum`

* Examples: the strips between the facing arcs of two coplanar unit circles are bands; the
  stadium around the two circles is a band sum of them along the strip of half-width `π/3`; a
  band whose two edges follow the parametrizations of the knots always carries a band sum.
* Non-examples: the stadium is not a band sum along a wider strip, whose open edges it meets; the
  stadium lifted off the plane over the strip is not a band sum along the strip; a band sum
  misses neither of the two knots and is never one of them; a band does not join a knot to itself
  and is directed; a strip of width zero is not a band and carries no band sum; a smooth injective
  map of the square that is not an immersion carries no band sum.
* Properties: a band sum passes through the four corners of the band; it meets each knot exactly
  outside the open edge of the band; outside the band it is the union of the two knots; it
  crosses the band twice; it is symmetric in the two knots, the band being run through in the
  opposite direction; it depends only on the sets of points of the knots, not on their
  orientations; in `ℝ³` and in the 3-sphere the linking number of a band sum with a knot that
  misses the band is the sum of the linking numbers of the two knots with it, when the band sum
  runs along both knots in their directions.
* Band sums with a push-off along a framing, the case of the handle slide: in the complex Hopf
  link whose first circle carries the framing `k`, the second circle has a band sum with the
  push-off of the first circle along this framing (`Kirby.isBandSum_hopf_parallel`); for
  components `L_i`, `L_j` of a link with framings `n_i`, `n_j`, a band sum of `L_i` and the
  push-off of `L_j` has linking number `n_i + n_j + 2 lk(L_i, L_j)` with its own push-off, a
  band sum of push-offs of the two components
  (`Kirby.IsBandSum.sphereLinkingNumber_pushOff_eq_framing`), and `n_i + n_j - 2 lk(L_i, L_j)`
  if the band sums run against the orientation of one of the two components
  (`Kirby.IsBandSum.sphereLinkingNumber_pushOff_sub`); in the Hopf link with the framings
  `0` and `k` this push-off is constructed, and the number is `0 + k + 2 · 1`
  (`Kirby.sphereLinkingNumber_hopfSlidePair`).
-/

namespace Kirby

open scoped Manifold ContDiff
open Real

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {b : ℝ × ℝ → M} {K₁ K₂ K : Knot.Link I M 1}

/-! ### Bands -/

/-- A band does not join a knot to itself: its two opposite edges lie on different knots. -/
theorem not_isBand_self : ¬ IsBand b K K := by
  rintro ⟨-, -, -, h0, h1⟩
  have hmem : ((0, 0) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 :=
    ⟨⟨le_refl _, le_refl _⟩, ⟨zero_le_one, zero_le_one⟩⟩
  exact zero_ne_one ((h1 _ hmem).1 ((h0 _ hmem).2 rfl))

/-- A band is directed: a band from `K₁` to `K₂` is not a band from `K₂` to `K₁`. -/
theorem IsBand.not_swap (h : IsBand b K₁ K₂) : ¬ IsBand b K₂ K₁ := by
  rintro ⟨-, -, -, h0, -⟩
  have hmem : ((0, 0) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 :=
    ⟨⟨le_refl _, le_refl _⟩, ⟨zero_le_one, zero_le_one⟩⟩
  exact zero_ne_one ((h.2.2.2.2 _ hmem).1 ((h0 _ hmem).2 rfl))

/-- A band run through in the opposite direction is a band from the second knot to the first. -/
theorem IsBand.reflect (h : IsBand b K₁ K₂) :
    IsBand (fun p : ℝ × ℝ => b (1 - p.1, p.2)) K₂ K₁ := by
  obtain ⟨hs, hinj, hd, h0, h1⟩ := h
  have hsm : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((1 - q.1, q.2) : ℝ × ℝ)) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  refine ⟨hs.comp (contMDiff_iff_contDiff.2 hsm), ?_, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    have h := hinj (reflect_mem_unitSquare hp) (reflect_mem_unitSquare hq) hpq
    have h1 : 1 - p.1 = 1 - q.1 := (Prod.mk.inj h).1
    exact Prod.ext (by linarith) (Prod.mk.inj h).2
  · intro p hp
    have hb : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I b (1 - p.1, p.2) :=
      (hs _).mdifferentiableAt (by simp)
    have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun q : ℝ × ℝ => ((1 - q.1, q.2) : ℝ × ℝ)) p :=
      (hasFDerivAt_reflect p).differentiableAt.mdifferentiableAt
    have hcomp := mfderiv_comp p hb hf
    rw [mfderiv_eq_fderiv, (hasFDerivAt_reflect p).fderiv] at hcomp
    change Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I
      (b ∘ fun q : ℝ × ℝ => ((1 - q.1, q.2) : ℝ × ℝ)) p)
    rw [hcomp]
    refine (hd _ (reflect_mem_unitSquare hp)).comp ?_
    intro x y hxy
    have h1 : -x.1 = -y.1 := (Prod.ext_iff.1 hxy).1
    have h2 : x.2 = y.2 := (Prod.ext_iff.1 hxy).2
    exact Prod.ext (neg_inj.1 h1) h2
  · intro p hp
    rw [h1 _ (reflect_mem_unitSquare hp)]
    constructor <;> intro h <;> linarith
  · intro p hp
    rw [h0 _ (reflect_mem_unitSquare hp)]
    constructor <;> intro h <;> linarith

/-! ### Band sums: general properties -/

/-- A band sum passes through the four corners of the band. -/
theorem IsBandSum.corner_mem (h : IsBandSum b K₁ K₂ K) {s t : ℝ} (hs : s = 0 ∨ s = 1)
    (ht : t = 0 ∨ t = 1) : b (s, t) ∈ K.carrier := by
  obtain ⟨hb, -, -, h1, h2, -⟩ := h
  have ht' : (0 : ℝ) ≤ t ∧ t ≤ 1 := by
    rcases ht with rfl | rfl
    · exact ⟨le_refl _, zero_le_one⟩
    · exact ⟨zero_le_one, le_refl _⟩
  have hedge : ∀ p : ℝ × ℝ, p.1 = s → p.2 ∈ Set.Ioo (0 : ℝ) 1 → b p ≠ b (s, t) := by
    intro p hp1 hp2 hp
    have hpm : p ∈ Set.Icc (0 : ℝ × ℝ) 1 := by
      rcases hs with rfl | rfl
      · exact ⟨⟨hp1.ge, hp2.1.le⟩, ⟨hp1.le.trans zero_le_one, hp2.2.le⟩⟩
      · exact ⟨⟨hp1.symm ▸ zero_le_one, hp2.1.le⟩, ⟨hp1.le, hp2.2.le⟩⟩
    have hsm : ((s, t) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 := by
      rcases hs with rfl | rfl
      · exact ⟨⟨le_refl _, ht'.1⟩, ⟨zero_le_one, ht'.2⟩⟩
      · exact ⟨⟨zero_le_one, ht'.1⟩, ⟨le_refl _, ht'.2⟩⟩
    have e2 : p.2 = t := congrArg Prod.snd (hb.2.1 hpm hsm hp)
    rcases ht with rfl | rfl
    · exact hp2.1.ne' e2
    · exact hp2.2.ne e2
  rcases hs with rfl | rfl
  · refine h1 ⟨(hb.2.2.2.1 (0, t) ⟨⟨le_refl _, ht'.1⟩, ⟨zero_le_one, ht'.2⟩⟩).2 rfl, ?_⟩
    rintro ⟨p, ⟨hp1, hp2⟩, hp⟩
    exact hedge p hp1 hp2 hp
  · refine h2 ⟨(hb.2.2.2.2 (1, t) ⟨⟨zero_le_one, ht'.1⟩, ⟨le_refl _, ht'.2⟩⟩).2 rfl, ?_⟩
    rintro ⟨p, ⟨hp1, hp2⟩, hp⟩
    exact hedge p hp1 hp2 hp

/-- A band sum meets the first knot exactly outside the open edge of the band. -/
theorem IsBandSum.inter_left (h : IsBandSum b K₁ K₂ K) :
    K.carrier ∩ K₁.carrier = K₁.carrier \ b '' {p | p.1 = 0 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1} := by
  obtain ⟨-, -, -, h1, -, h3⟩ := h
  ext x
  constructor
  · rintro ⟨hx, hx1⟩
    refine ⟨hx1, ?_⟩
    rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact Set.disjoint_left.1 h3 hx ⟨p, ⟨Or.inl hp1, hp2⟩, rfl⟩
  · intro hx
    exact ⟨h1 hx, hx.1⟩

/-- A band sum meets the second knot exactly outside the open edge of the band. -/
theorem IsBandSum.inter_right (h : IsBandSum b K₁ K₂ K) :
    K.carrier ∩ K₂.carrier = K₂.carrier \ b '' {p | p.1 = 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1} := by
  obtain ⟨-, -, -, -, h2, h3⟩ := h
  ext x
  constructor
  · rintro ⟨hx, hx2⟩
    refine ⟨hx2, ?_⟩
    rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact Set.disjoint_left.1 h3 hx ⟨p, ⟨Or.inr hp1, hp2⟩, rfl⟩
  · intro hx
    exact ⟨h2 hx, hx.1⟩

/-- Outside the band, a band sum is the union of the two knots. -/
theorem IsBandSum.diff_image (h : IsBandSum b K₁ K₂ K) :
    K.carrier \ b '' Set.Icc 0 1 = (K₁.carrier ∪ K₂.carrier) \ b '' Set.Icc 0 1 := by
  obtain ⟨-, -, h0, h1, h2, -⟩ := h
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    rcases h0 hx with (hx1 | hxb) | hx2
    · exact ⟨Or.inl hx1, hx'⟩
    · exact absurd hxb hx'
    · exact ⟨Or.inr hx2, hx'⟩
  · rintro ⟨hx | hx, hx'⟩
    · refine ⟨h1 ⟨hx, ?_⟩, hx'⟩
      rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      exact hx' ⟨p, ⟨⟨hp1.ge, hp2.1.le⟩, ⟨hp1.le.trans zero_le_one, hp2.2.le⟩⟩, rfl⟩
    · refine ⟨h2 ⟨hx, ?_⟩, hx'⟩
      rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      exact hx' ⟨p, ⟨⟨hp1.symm ▸ zero_le_one, hp2.1.le⟩, ⟨hp1.le, hp2.2.le⟩⟩, rfl⟩

/-- Two band sums of the same knots along the same band agree outside the band. -/
theorem IsBandSum.diff_image_eq {K' : Knot.Link I M 1} (h : IsBandSum b K₁ K₂ K)
    (h' : IsBandSum b K₁ K₂ K') : K.carrier \ b '' Set.Icc 0 1 = K'.carrier \ b '' Set.Icc 0 1 :=
  h.diff_image.trans h'.diff_image.symm

/-- A band sum of `K₁` and `K₂` is not the knot `K₁`. -/
theorem not_isBandSum_left : ¬ IsBandSum b K₁ K₂ K₁ := by
  intro h
  have hmem : ((1, 0) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 :=
    ⟨⟨zero_le_one, le_refl _⟩, ⟨le_refl _, zero_le_one⟩⟩
  exact one_ne_zero ((h.1.2.2.2.1 _ hmem).1 (h.corner_mem (Or.inr rfl) (Or.inl rfl)))

/-- A band sum of `K₁` and `K₂` is not the knot `K₂`. -/
theorem not_isBandSum_right : ¬ IsBandSum b K₁ K₂ K₂ := by
  intro h
  have hmem : ((0, 0) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 :=
    ⟨⟨le_refl _, le_refl _⟩, ⟨zero_le_one, zero_le_one⟩⟩
  exact zero_ne_one ((h.1.2.2.2.2 _ hmem).1 (h.corner_mem (Or.inl rfl) (Or.inl rfl)))

/-- No band sum joins a knot to itself: the two knots of a band sum are different. -/
theorem not_isBandSum_self {K' : Knot.Link I M 1} : ¬ IsBandSum b K K K' :=
  fun h => not_isBand_self h.1

/-- A band sum is directed by its band: a band that carries a band sum of `K₁` and `K₂` carries
no band sum of `K₂` and `K₁`. -/
theorem IsBandSum.not_swap {K' : Knot.Link I M 1} (h : IsBandSum b K₁ K₂ K) :
    ¬ IsBandSum b K₂ K₁ K' :=
  fun h' => h.1.not_swap h'.1

/-- A band sum is symmetric in the two knots: a band sum of `K₁` and `K₂` along a band is a band
sum of `K₂` and `K₁` along the same band run through in the opposite direction. -/
theorem isBandSum_reflect_iff :
    IsBandSum (fun p : ℝ × ℝ => b (1 - p.1, p.2)) K₂ K₁ K ↔ IsBandSum b K₁ K₂ K := by
  have key : ∀ {b : ℝ × ℝ → M} {K₁ K₂ : Knot.Link I M 1},
      IsBandSum b K₁ K₂ K → IsBandSum (fun p : ℝ × ℝ => b (1 - p.1, p.2)) K₂ K₁ K := by
    rintro b K₁ K₂ ⟨hb, hdisj, hsub, h1, h2, havoid⟩
    refine ⟨hb.reflect, hdisj.symm, ?_, ?_, ?_, ?_⟩
    · rw [image_reflect_unitSquare]
      intro x hx
      rcases hsub hx with (hx | hx) | hx
      · exact Or.inr hx
      · exact Or.inl (Or.inr hx)
      · exact Or.inl (Or.inl hx)
    · rw [image_reflect_edge, sub_zero]
      exact h2
    · rw [image_reflect_edge, sub_self]
      exact h1
    · have hsplit : {p : ℝ × ℝ | (p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1} =
          {p | p.1 = 0 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1} ∪ {p | p.1 = 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        tauto
      rw [hsplit, Set.image_union, image_reflect_edge, image_reflect_edge, sub_zero, sub_self,
        Set.union_comm, ← Set.image_union, ← hsplit]
      exact havoid
  refine ⟨fun h => ?_, key⟩
  have h' := key h
  have e : (fun p : ℝ × ℝ => b (1 - (1 - p.1), p.2)) = b := by
    funext p
    simp
  rwa [e] at h'

/-- A band sum crosses the band twice: it meets every cross-section `{s} × [0,1]` of the band,
`0 < s < 1`, in at least two points. -/
theorem IsBandSum.exists_pair_section [T2Space M] (h : IsBandSum b K₁ K₂ K) {s : ℝ} (hs : 0 < s)
    (hs' : s < 1) :
    ∃ t₁ ∈ Set.Icc (0 : ℝ) 1, ∃ t₂ ∈ Set.Icc (0 : ℝ) 1, t₁ ≠ t₂ ∧ b (s, t₁) ∈ K.carrier ∧
      b (s, t₂) ∈ K.carrier := by
  have hb : Continuous b := h.1.1.continuous
  have hmem0 : ((0, 0) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 :=
    ⟨⟨le_refl _, le_refl _⟩, ⟨zero_le_one, zero_le_one⟩⟩
  have hmem1 : ((1, 0) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 :=
    ⟨⟨zero_le_one, le_refl _⟩, ⟨le_refl _, zero_le_one⟩⟩
  -- the two parts of the band cut off by the cross-section, each with the knot that it touches
  have hP : IsClosed (K₁.carrier ∪ b '' Set.Icc (0 : ℝ × ℝ) (s, 1)) :=
    K₁.isClosed_carrier.union (isCompact_Icc.image hb).isClosed
  have hQ : IsClosed (K₂.carrier ∪ b '' Set.Icc ((s, 0) : ℝ × ℝ) 1) :=
    K₂.isClosed_carrier.union (isCompact_Icc.image hb).isClosed
  have hcover : K.carrier ⊆ (K₁.carrier ∪ b '' Set.Icc (0 : ℝ × ℝ) (s, 1)) ∪
      (K₂.carrier ∪ b '' Set.Icc ((s, 0) : ℝ × ℝ) 1) := by
    intro x hx
    rcases h.2.2.1 hx with (hx1 | ⟨p, hp, rfl⟩) | hx2
    · exact Or.inl (Or.inl hx1)
    · rcases le_total p.1 s with hps | hps
      · exact Or.inl (Or.inr ⟨p, ⟨hp.1, ⟨hps, hp.2.2⟩⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨p, ⟨⟨hps, hp.1.2⟩, hp.2⟩, rfl⟩)
    · exact Or.inr (Or.inl hx2)
  have hkey : ∀ x, x ∈ K₁.carrier ∪ b '' Set.Icc (0 : ℝ × ℝ) (s, 1) →
      x ∈ K₂.carrier ∪ b '' Set.Icc ((s, 0) : ℝ × ℝ) 1 →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, b (s, t) = x := by
    rintro x (hx1 | ⟨p, hp, rfl⟩) (hx2 | ⟨q, hq, hqp⟩)
    · exact absurd hx2 (Set.disjoint_left.1 h.2.1 hx1)
    · have hq' : q ∈ Set.Icc (0 : ℝ × ℝ) 1 := ⟨⟨hs.le.trans hq.1.1, hq.1.2⟩, hq.2⟩
      have := (h.1.2.2.2.1 q hq').1 (hqp ▸ hx1)
      linarith [hq.1.1]
    · have hp' : p ∈ Set.Icc (0 : ℝ × ℝ) 1 := ⟨hp.1, ⟨hp.2.1.trans hs'.le, hp.2.2⟩⟩
      have := (h.1.2.2.2.2 p hp').1 hx2
      linarith [hp.2.1]
    · have hp' : p ∈ Set.Icc (0 : ℝ × ℝ) 1 := ⟨hp.1, ⟨hp.2.1.trans hs'.le, hp.2.2⟩⟩
      have hq' : q ∈ Set.Icc (0 : ℝ × ℝ) 1 := ⟨⟨hs.le.trans hq.1.1, hq.1.2⟩, hq.2⟩
      have hqp' : q = p := h.1.2.1 hq' hp' hqp
      subst hqp'
      have h1 : q.1 = s := le_antisymm hp.2.1 hq.1.1
      exact ⟨q.2, ⟨hq.1.2, hp.2.2⟩, by rw [← h1]⟩
  -- a connected part of the sum that contains a corner on each knot meets the cross-section
  have hstep : ∀ A : Set M, A ⊆ K.carrier → IsPreconnected A → b (0, 0) ∈ A → b (1, 0) ∈ A →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, b (s, t) ∈ A := by
    intro A hA hconn h0 h1
    obtain ⟨x, hxA, hx1, hx2⟩ := isPreconnected_closed_iff.1 hconn _ _ hP hQ
      (hA.trans hcover) ⟨b (0, 0), h0, Or.inl ((h.1.2.2.2.1 _ hmem0).2 rfl)⟩
      ⟨b (1, 0), h1, Or.inl ((h.1.2.2.2.2 _ hmem1).2 rfl)⟩
    obtain ⟨t, ht, rfl⟩ := hkey x hx1 hx2
    exact ⟨t, ht, hxA⟩
  have hconn : IsPreconnected K.carrier := by
    rw [carrier_knot]
    exact isPreconnected_range (K.contMDiff 0).continuous
  obtain ⟨t₁, ht₁, hx₁⟩ := hstep K.carrier subset_rfl hconn
    (h.corner_mem (Or.inl rfl) (Or.inl rfl)) (h.corner_mem (Or.inr rfl) (Or.inl rfl))
  have hst : ((s, t₁) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 := ⟨⟨hs.le, ht₁.1⟩, ⟨hs'.le, ht₁.2⟩⟩
  have hne0 : b (0, 0) ≠ b (s, t₁) := fun heq =>
    hs.ne (congrArg Prod.fst (h.1.2.1 hmem0 hst heq))
  have hne1 : b (1, 0) ≠ b (s, t₁) := fun heq =>
    hs'.ne' (congrArg Prod.fst (h.1.2.1 hmem1 hst heq))
  -- the sum with the first crossing point removed is still connected
  obtain ⟨t₂, ht₂, hx₂⟩ := hstep (K.carrier \ {b (s, t₁)}) Set.sdiff_subset
    (isPreconnected_carrier_diff_singleton K _)
    ⟨h.corner_mem (Or.inl rfl) (Or.inl rfl), hne0⟩ ⟨h.corner_mem (Or.inr rfl) (Or.inl rfl), hne1⟩
  exact ⟨t₁, ht₁, t₂, ht₂, fun heq => hx₂.2 (by rw [heq]; rfl), hx₁, hx₂.1⟩

/-- Band sums see only the sets of points of the three knots: knots with the same points may be
exchanged, whatever their parametrizations and their directions. -/
theorem isBandSum_congr {K₁' K₂' K' : Knot.Link I M 1} (h₁ : K₁'.carrier = K₁.carrier)
    (h₂ : K₂'.carrier = K₂.carrier) (h : K'.carrier = K.carrier) :
    IsBandSum b K₁' K₂' K' ↔ IsBandSum b K₁ K₂ K := by
  simp only [IsBandSum, IsBand, h₁, h₂, h]

/-- Band sums do not depend on the orientations of the three knots: each of them may be
reversed. -/
theorem isBandSum_reverse_iff :
    (IsBandSum b K₁.reverse K₂ K ↔ IsBandSum b K₁ K₂ K) ∧
      (IsBandSum b K₁ K₂.reverse K ↔ IsBandSum b K₁ K₂ K) ∧
      (IsBandSum b K₁ K₂ K.reverse ↔ IsBandSum b K₁ K₂ K) :=
  ⟨isBandSum_congr K₁.carrier_reverse rfl rfl, isBandSum_congr rfl K₂.carrier_reverse rfl,
    isBandSum_congr rfl rfl K.carrier_reverse⟩

/-- A band whose edges follow the parametrizations of the two knots, `b (0, y) = K₁ (π y)` and
`b (1, y) = K₂ (c - π y)`, carries a band sum of the two knots. -/
theorem exists_isBandSum (hb : IsBand b K₁ K₂) (hdisj : Disjoint K₁.carrier K₂.carrier) {c : ℝ}
    (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) :
    ∃ K : Knot.Link I M 1, IsBandSum b K₁ K₂ K :=
  ⟨_, isBandSum_bandSumKnot hb hdisj h₀ h₁⟩

end General

/-! ### The stadium around two coplanar circles

The examples are stated in coordinates.  The two circles are `t ↦ (cos t, sin t, 0)` and
`t ↦ (3 + cos t, sin t, 0)`.  The strip of half-width `a` between them is
`(s, t) ↦ (cos α + s (3 - 2 cos α), sin α, 0)` with `α = a (2 t - 1)`: it consists of the segments
from the points of the first circle at the angles `α ∈ [-a, a]` to the points of the second circle
at the angles `π - α`.  The stadium is `θ ↦ (-cos ψ + σ (3 + 2 cos ψ), -sin ψ, 0)` with
`ψ = (5π/6) sin θ` and `σ = smoothTransition ((5 cos θ + 3) / 6)`: it follows the first circle
while `cos θ ≤ -3/5`, the second circle while `cos θ ≥ 3/5`, and crosses the strip in between. -/

section Circles

variable (b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
  (K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)

/-- The strip of half-width `a` between the facing arcs of the unit circles of the plane `z = 0`
with centres `(0, 0, 0)` and `(3, 0, 0)` is a band from the first circle to the second when
`0 < a < π/2`. -/
theorem isBand_strip (a : ℝ) (ha : 0 < a) (ha' : a < π / 2)
    (hb : ∀ s t, b (s, t) = !₂[cos (a * (2 * t - 1)) + s * (3 - 2 * cos (a * (2 * t - 1))),
      sin (a * (2 * t - 1)), 0])
    (hK₁ : ∀ t, K₁ 0 t = !₂[cos t, sin t, 0]) (hK₂ : ∀ t, K₂ 0 t = !₂[3 + cos t, sin t, 0]) :
    IsBand b K₁ K₂ := by
  obtain rfl := CircleBand.eq_band hb
  refine ⟨CircleBand.contMDiff_band a, CircleBand.injOn_band ha ha',
    fun p hp => CircleBand.mfderiv_band_injective ha ha' hp, fun p hp => ?_, fun p hp => ?_⟩
  · rw [CircleBand.carrier_eq_range_xyCircle_zero hK₁]
    exact CircleBand.band_mem_range_xyCircle_zero_iff ha ha' hp
  · rw [CircleBand.carrier_eq_range_xyCircle_three hK₂]
    exact CircleBand.band_mem_range_xyCircle_three_iff ha ha' hp

/-- The strip of width zero, the segment `s ↦ (1 + s, 0, 0)` between the two circles, is not a
band, whatever the two knots are. -/
theorem not_isBand_segment (hb : ∀ s t, b (s, t) = !₂[1 + s, 0, 0]) : ¬ IsBand b K₁ K₂ := by
  rintro ⟨-, hinj, -, -, -⟩
  have h0 : ((0, 0) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 :=
    ⟨⟨le_refl _, le_refl _⟩, ⟨zero_le_one, zero_le_one⟩⟩
  have h1 : ((0, 1) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 :=
    ⟨⟨le_refl _, zero_le_one⟩, ⟨zero_le_one, le_refl _⟩⟩
  exact zero_ne_one (congrArg Prod.snd (hinj h0 h1 ((hb 0 0).trans (hb 0 1).symm)))

/-- The strip of half-width `π/3` run across by `s ↦ (1 + 2 s + x |x| ^ (2 n + 1)) / 4`,
`x = 2 s - 1`, an increasing bijection of the unit interval with positive derivative that has
`2 n + 1` derivatives and no more, is not a band, whatever the number `n`: a band is smooth. -/
theorem not_isBand_roughStrip (n : ℕ)
    (hb : ∀ s t, b (s, t) = !₂[cos (π / 3 * (2 * t - 1)) +
      (1 + 2 * s + (2 * s - 1) * |2 * s - 1| ^ (2 * n + 1)) / 4 *
        (3 - 2 * cos (π / 3 * (2 * t - 1))), sin (π / 3 * (2 * t - 1)), 0]) :
    ¬ IsBand b K₁ K₂ := by
  obtain rfl : b = CircleBand.roughBand n := funext fun p =>
    (hb p.1 p.2).trans (CircleBand.band_eq (π / 3) (CircleBand.roughStep n p.1, p.2)).symm
  exact fun h => CircleBand.not_contDiff_roughBand n (contMDiff_iff_contDiff.1 h.1)

/-- A band is immersed along its edges: the strip between the two circles, run across by the
smooth step `3 s² - 2 s³`, which has derivative zero at `s = 0` and `s = 1`, is no band, whatever
the knots are, although it is smooth, injective on the square and immersed inside it. -/
theorem not_isBand_easedStrip
    (hb : ∀ s t, b (s, t) = !₂[cos (π / 3 * (2 * t - 1)) +
      (3 * s ^ 2 - 2 * s ^ 3) * (3 - 2 * cos (π / 3 * (2 * t - 1))),
      sin (π / 3 * (2 * t - 1)), 0]) :
    ¬ IsBand b K₁ K₂ := by
  obtain rfl : b = CircleBand.easedBand :=
    funext fun p => (hb p.1 p.2).trans
      (CircleBand.band_eq (π / 3) (CircleBand.easeStep p.1, p.2)).symm
  exact fun h => CircleBand.not_injective_mfderiv_easedBand (h.2.2.1 0 (by simp))

/-- The segment `s ↦ (1 + s, 0, 0)` carries no band sum. -/
theorem not_isBandSum_segment (hb : ∀ s t, b (s, t) = !₂[1 + s, 0, 0]) :
    ¬ IsBandSum b K₁ K₂ K :=
  fun h => not_isBand_segment b K₁ K₂ hb h.1

/-- The strip run across by a step that has only finitely many derivatives carries no band sum,
whatever their number and the knots are. -/
theorem not_isBandSum_roughStrip (n : ℕ)
    (hb : ∀ s t, b (s, t) = !₂[cos (π / 3 * (2 * t - 1)) +
      (1 + 2 * s + (2 * s - 1) * |2 * s - 1| ^ (2 * n + 1)) / 4 *
        (3 - 2 * cos (π / 3 * (2 * t - 1))), sin (π / 3 * (2 * t - 1)), 0]) :
    ¬ IsBandSum b K₁ K₂ K :=
  fun h => not_isBand_roughStrip b K₁ K₂ n hb h.1

/-- The strip run across by the smooth step `3 s² - 2 s³`, which is not immersed along its edges,
carries no band sum, whatever the knots are. -/
theorem not_isBandSum_easedStrip
    (hb : ∀ s t, b (s, t) = !₂[cos (π / 3 * (2 * t - 1)) +
      (3 * s ^ 2 - 2 * s ^ 3) * (3 - 2 * cos (π / 3 * (2 * t - 1))),
      sin (π / 3 * (2 * t - 1)), 0]) :
    ¬ IsBandSum b K₁ K₂ K :=
  fun h => not_isBand_easedStrip b K₁ K₂ hb h.1

/-- The strip of half-width `π/3` between the two circles, run through with vanishing speed in the
middle: `t` is replaced by `1/2 + 4 (t - 1/2)³`, so that the angle is `(8π/3) (t - 1/2)³`.  This
map is smooth and injective on the unit square, and it meets the two circles exactly in the edges
`s = 0` and `s = 1`, but its differential is not injective on the line `t = 1/2`.  It is not an
embedded band, and it carries no band sum. -/
theorem not_isBandSum_cubic
    (hb : ∀ s t, b (s, t) = !₂[cos (8 * π / 3 * (t - 1 / 2) ^ 3) +
      s * (3 - 2 * cos (8 * π / 3 * (t - 1 / 2) ^ 3)), sin (8 * π / 3 * (t - 1 / 2) ^ 3), 0])
    (hK₁ : ∀ t, K₁ 0 t = !₂[cos t, sin t, 0]) (hK₂ : ∀ t, K₂ 0 t = !₂[3 + cos t, sin t, 0]) :
    (ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ b ∧ Set.InjOn b (Set.Icc 0 1) ∧
      (∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b p ∈ K₁.carrier ↔ p.1 = 0) ∧
      ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b p ∈ K₂.carrier ↔ p.1 = 1) ∧
    ∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ¬ IsBandSum b K₁ K₂ K := by
  obtain rfl : b = fun p : ℝ × ℝ => CircleBand.band (π / 3) (p.1, 1 / 2 + 4 * (p.2 - 1 / 2) ^ 3) :=
    funext fun p => by
      rw [show p = (p.1, p.2) from rfl, hb, CircleBand.band_eq]
      have e : π / 3 * (2 * (1 / 2 + 4 * (p.2 - 1 / 2) ^ 3) - 1) =
          8 * π / 3 * (p.2 - 1 / 2) ^ 3 := by ring
      simp only [e]
  rw [CircleBand.carrier_eq_range_xyCircle_zero hK₁, CircleBand.carrier_eq_range_xyCircle_three hK₂]
  have hpi := Real.pi_pos
  have ha : (0 : ℝ) < π / 3 := by positivity
  have ha' : π / 3 < π / 2 := by linarith
  -- the change of parameter maps the unit interval to itself, injectively
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 / 2 + 4 * (t - 1 / 2) ^ 3 ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    constructor
    · nlinarith [sq_nonneg (t - 1 / 2), ht.1, ht.2, mul_nonneg ht.1 (sq_nonneg (t - 1 / 2))]
    · nlinarith [sq_nonneg (t - 1 / 2), ht.1, ht.2,
        mul_nonneg (sub_nonneg.2 ht.2) (sq_nonneg (t - 1 / 2))]
  have hginj : ∀ t u : ℝ, 1 / 2 + 4 * (t - 1 / 2) ^ 3 = 1 / 2 + 4 * (u - 1 / 2) ^ 3 → t = u := by
    intro t u h
    have h3 : (t - 1 / 2) ^ 3 = (u - 1 / 2) ^ 3 := by linarith
    have := (Odd.strictMono_pow (by decide : Odd 3)).injective h3
    linarith
  have hsq : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1,
      ((p.1, 1 / 2 + 4 * (p.2 - 1 / 2) ^ 3) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 := by
    intro p hp
    rw [mem_unitSquare] at hp ⊢
    exact ⟨hp.1, hg p.2 ⟨hp.2.1, hp.2.2⟩⟩
  have hsm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((p.1, 1 / 2 + 4 * (p.2 - 1 / 2) ^ 3) : ℝ × ℝ)) := by
    fun_prop
  refine ⟨⟨((CircleBand.contDiff_band _).comp hsm).contMDiff, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp q hq h
    have h' := CircleBand.injOn_band ha ha' (hsq p hp) (hsq q hq) h
    exact Prod.ext (Prod.mk.inj h').1 (hginj _ _ (Prod.mk.inj h').2)
  · intro p hp
    exact CircleBand.band_mem_range_xyCircle_zero_iff ha ha' (hsq p hp)
  · intro p hp
    exact CircleBand.band_mem_range_xyCircle_three_iff ha ha' (hsq p hp)
  · rintro K ⟨⟨-, -, hd, -, -⟩, -⟩
    -- the curve `t ↦ b (0, t)` has velocity zero at `t = 1/2`
    have hmem : ((0, 1 / 2) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 := by
      rw [mem_unitSquare]
      norm_num
    have hinj := hd _ hmem
    rw [mfderiv_eq_fderiv] at hinj
    have h1 : HasDerivAt (fun t : ℝ => 1 / 2 + 4 * (t - 1 / 2) ^ 3) 0 (1 / 2) := by
      have h := ((((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).pow 3).const_mul
        (4 : ℝ)).const_add (1 / 2 : ℝ)
      simpa using h
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => 1 / 2 + 4 * (p.2 - 1 / 2) ^ 3)
        ((0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1 / 2) :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ => 1 / 2 + 4 * (t - 1 / 2) ^ 3) (0, 1 / 2) h1
        hasFDerivAt_snd
    have hφ : HasFDerivAt (fun p : ℝ × ℝ => ((p.1, 1 / 2 + 4 * (p.2 - 1 / 2) ^ 3) : ℝ × ℝ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))
        (0, 1 / 2) :=
      hasFDerivAt_fst.prodMk h2
    have hβ : DifferentiableAt ℝ (CircleBand.band (π / 3))
        ((0 : ℝ), 1 / 2 + 4 * ((1 / 2 : ℝ) - 1 / 2) ^ 3) :=
      ((CircleBand.contDiff_band _).differentiable (by simp)).differentiableAt
    have hcomp := (hβ.hasFDerivAt.comp (0, 1 / 2) hφ).fderiv
    have hzero : fderiv ℝ
        (fun p : ℝ × ℝ => CircleBand.band (π / 3) (p.1, 1 / 2 + 4 * (p.2 - 1 / 2) ^ 3))
        (0, 1 / 2) (0, 1) = 0 := by
      change fderiv ℝ (CircleBand.band (π / 3) ∘
        fun p : ℝ × ℝ => ((p.1, 1 / 2 + 4 * (p.2 - 1 / 2) ^ 3) : ℝ × ℝ)) (0, 1 / 2) (0, 1) = 0
      rw [hcomp, ContinuousLinearMap.comp_apply]
      have h0 : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))
          ((0, 1) : ℝ × ℝ) = 0 := by
        simp
      rw [h0, map_zero]
    have h01 : ((0, 1) : ℝ × ℝ) = 0 := hinj (hzero.trans (map_zero _).symm)
    exact one_ne_zero (Prod.mk.inj h01).2

/-- The strip swept by the arc of the first circle around `(-1, 0, 0)` when it is moved to the
right onto the second circle: `(s, t) ↦ (3 s - cos ψ, sin ψ, 0)` with `ψ = 2 t - 1`.  It is a
smooth embedding of the unit square, its edge `s = 0` lies on the first circle, and it meets the
second circle exactly in its edge `s = 1`; but on its way it passes through the first circle
again: its point `(2/3, 1/2)` is the point `(1, 0, 0)` of the first circle.  A band meets the
first knot in its edge `s = 0` and nowhere else, so this strip is not a band, and it carries no
band sum. -/
theorem not_isBandSum_crossing
    (hb : ∀ s t, b (s, t) = !₂[3 * s - cos (2 * t - 1), sin (2 * t - 1), 0])
    (hK₁ : ∀ t, K₁ 0 t = !₂[cos t, sin t, 0]) (hK₂ : ∀ t, K₂ 0 t = !₂[3 + cos t, sin t, 0]) :
    (ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ b ∧ Set.InjOn b (Set.Icc 0 1) ∧
      (∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1,
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b p)) ∧
      (∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, p.1 = 0 → b p ∈ K₁.carrier) ∧
      ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b p ∈ K₂.carrier ↔ p.1 = 1) ∧
    b (2 / 3, 1 / 2) ∈ K₁.carrier ∧ ¬ IsBand b K₁ K₂ ∧
    ∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ¬ IsBandSum b K₁ K₂ K := by
  obtain rfl : b = fun p : ℝ × ℝ =>
      (!₂[3 * p.1 - cos (2 * p.2 - 1), sin (2 * p.2 - 1), 0] : EuclideanSpace ℝ (Fin 3)) :=
    funext fun p => hb p.1 p.2
  rw [CircleBand.carrier_eq_range_xyCircle_zero hK₁, CircleBand.carrier_eq_range_xyCircle_three hK₂]
  have hpi := Real.pi_gt_three
  -- the angle `2 t - 1` stays where the cosine is positive
  have hcos : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, 0 < cos (2 * p.2 - 1) := by
    intro p hp
    rw [mem_unitSquare] at hp
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (!₂[3 * p.1 - cos (2 * p.2 - 1), sin (2 * p.2 - 1), 0] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ fun p : ℝ × ℝ => 3 * p.1 - cos (2 * p.2 - 1)
      fun_prop
    · change ContDiff ℝ ∞ fun p : ℝ × ℝ => sin (2 * p.2 - 1)
      fun_prop
    · exact contDiff_const
  -- the point `(2/3, 1/2)` of the strip lies on the first circle
  have hcross : (!₂[3 * (2 / 3 : ℝ) - cos (2 * (1 / 2 : ℝ) - 1), sin (2 * (1 / 2 : ℝ) - 1), 0] :
      EuclideanSpace ℝ (Fin 3)) ∈ Set.range (Knot.xyCircle 0) := by
    rw [CircleBand.mem_range_xyCircle]
    refine ⟨?_, rfl⟩
    change (3 * (2 / 3 : ℝ) - cos (2 * (1 / 2 : ℝ) - 1) - 0) ^ 2 + sin (2 * (1 / 2 : ℝ) - 1) ^ 2 = 1
    norm_num
  have hnot : ¬ IsBand (fun p : ℝ × ℝ =>
      (!₂[3 * p.1 - cos (2 * p.2 - 1), sin (2 * p.2 - 1), 0] : EuclideanSpace ℝ (Fin 3)))
      K₁ K₂ := by
    rintro ⟨-, -, -, h0, -⟩
    have hmem : ((2 / 3, 1 / 2) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 := by
      rw [mem_unitSquare]
      norm_num
    have h := (h0 _ hmem).1
    rw [CircleBand.carrier_eq_range_xyCircle_zero hK₁] at h
    have := h hcross
    norm_num at this
  refine ⟨⟨hsm.contMDiff, ?_, ?_, ?_, ?_⟩, hcross, hnot, fun K h => hnot h.1⟩
  · -- injective on the square
    intro p hp q hq h
    have h0 : 3 * p.1 - cos (2 * p.2 - 1) = 3 * q.1 - cos (2 * q.2 - 1) :=
      congrFun (congrArg WithLp.ofLp h) 0
    have h1 : sin (2 * p.2 - 1) = sin (2 * q.2 - 1) := congrFun (congrArg WithLp.ofLp h) 1
    rw [mem_unitSquare] at hp hq
    have hp' : 2 * p.2 - 1 ∈ Set.Icc (-(π / 2)) (π / 2) :=
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hq' : 2 * q.2 - 1 ∈ Set.Icc (-(π / 2)) (π / 2) :=
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    have h2 := Real.injOn_sin hp' hq' h1
    have e2 : p.2 = q.2 := by linarith
    rw [e2] at h0
    exact Prod.ext (by linarith) e2
  · -- the differential is injective on the square
    intro p hp
    have hc := hcos p hp
    have hdiff := (hsm.differentiable (by simp) p).hasFDerivAt
    have hψ : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 p.2 := by
      simpa using ((hasDerivAt_id p.2).const_mul (2 : ℝ)).sub_const 1
    have hsin : HasFDerivAt (fun q : ℝ × ℝ => sin (2 * q.2 - 1))
        ((cos (2 * p.2 - 1) * 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ => sin (2 * t - 1)) p
        ((Real.hasDerivAt_sin _).comp p.2 hψ) hasFDerivAt_snd
    have hcs : HasFDerivAt (fun q : ℝ × ℝ => cos (2 * q.2 - 1))
        ((-sin (2 * p.2 - 1) * 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ => cos (2 * t - 1)) p
        ((Real.hasDerivAt_cos _).comp p.2 hψ) hasFDerivAt_snd
    have hx : HasFDerivAt (fun q : ℝ × ℝ => 3 * q.1 - cos (2 * q.2 - 1))
        ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (-sin (2 * p.2 - 1) * 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hasFDerivAt_fst.const_mul (3 : ℝ)).sub hcs
    have e0 := ((EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p hdiff).unique hx
    have e1 := ((EuclideanSpace.proj (1 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p hdiff).unique hsin
    -- the two coordinates of the differential that do not vanish identically
    have d0 : ∀ v : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ =>
        (!₂[3 * p.1 - cos (2 * p.2 - 1), sin (2 * p.2 - 1), 0] : EuclideanSpace ℝ (Fin 3))) p v 0 =
        3 * v.1 - -sin (2 * p.2 - 1) * 2 * v.2 :=
      fun v => congrArg (fun φ : ℝ × ℝ →L[ℝ] ℝ => φ v) e0
    have d1 : ∀ v : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ =>
        (!₂[3 * p.1 - cos (2 * p.2 - 1), sin (2 * p.2 - 1), 0] : EuclideanSpace ℝ (Fin 3))) p v 1 =
        cos (2 * p.2 - 1) * 2 * v.2 :=
      fun v => congrArg (fun φ : ℝ × ℝ →L[ℝ] ℝ => φ v) e1
    have key : Function.Injective (fderiv ℝ (fun p : ℝ × ℝ =>
        (!₂[3 * p.1 - cos (2 * p.2 - 1), sin (2 * p.2 - 1), 0] : EuclideanSpace ℝ (Fin 3))) p) := by
      intro v w hvw
      have a0 := d0 v
      have a1 := d1 v
      rw [hvw, d0 w] at a0
      rw [hvw, d1 w] at a1
      have e2 : w.2 = v.2 := mul_left_cancel₀ (show cos (2 * p.2 - 1) * 2 ≠ 0 by positivity) a1
      rw [e2] at a0
      exact Prod.ext (by linarith) e2.symm
    rw [mfderiv_eq_fderiv]
    exact key
  · -- the edge `s = 0` runs along the first circle
    intro p hp h0
    refine ⟨π - (2 * p.2 - 1), ?_⟩
    ext i
    fin_cases i
    · change 0 + cos (π - (2 * p.2 - 1)) = 3 * p.1 - cos (2 * p.2 - 1)
      rw [Real.cos_pi_sub, h0]
      ring
    · change sin (π - (2 * p.2 - 1)) = sin (2 * p.2 - 1)
      rw [Real.sin_pi_sub]
    · rfl
  · -- the strip meets the second circle exactly in the edge `s = 1`
    intro p hp
    have hc := hcos p hp
    rw [mem_unitSquare] at hp
    constructor
    · intro h
      obtain ⟨h1, -⟩ := CircleBand.mem_range_xyCircle.1 h
      change (3 * p.1 - cos (2 * p.2 - 1) - 3) ^ 2 + sin (2 * p.2 - 1) ^ 2 = 1 at h1
      have h2 := Real.sin_sq_add_cos_sq (2 * p.2 - 1)
      have h3 : (3 * p.1 - 3) * (3 * p.1 - 3 - 2 * cos (2 * p.2 - 1)) = 0 := by nlinarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · linarith [hp.1.2]
    · intro h1
      refine ⟨π - (2 * p.2 - 1), ?_⟩
      ext i
      fin_cases i
      · change 3 + cos (π - (2 * p.2 - 1)) = 3 * p.1 - cos (2 * p.2 - 1)
        rw [Real.cos_pi_sub, h1]
        ring
      · change sin (π - (2 * p.2 - 1)) = sin (2 * p.2 - 1)
        rw [Real.sin_pi_sub]
      · rfl

/-- The stadium is a band sum of the two circles along the strip of half-width `π/3` between
them. -/
theorem isBandSum_stadium
    (hb : ∀ s t, b (s, t) = !₂[cos (π / 3 * (2 * t - 1)) +
      s * (3 - 2 * cos (π / 3 * (2 * t - 1))), sin (π / 3 * (2 * t - 1)), 0])
    (hK₁ : ∀ t, K₁ 0 t = !₂[cos t, sin t, 0]) (hK₂ : ∀ t, K₂ 0 t = !₂[3 + cos t, sin t, 0])
    (hK : ∀ θ, K 0 θ = !₂[-cos (5 * π / 6 * sin θ) +
      Real.smoothTransition ((5 * cos θ + 3) / 6) * (3 + 2 * cos (5 * π / 6 * sin θ)),
      -sin (5 * π / 6 * sin θ), 0]) :
    IsBandSum b K₁ K₂ K := by
  refine ⟨isBand_strip b K₁ K₂ (π / 3) (by positivity) (by linarith [Real.pi_pos]) hb hK₁ hK₂,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    obtain rfl := CircleBand.eq_band hb
    simp only [CircleBand.carrier_eq_range_xyCircle_zero hK₁,
      CircleBand.carrier_eq_range_xyCircle_three hK₂, CircleBand.carrier_eq_range hK]
  · exact CircleBand.disjoint_range_xyCircle
  · exact CircleBand.range_curve_subset
  · exact CircleBand.range_xyCircle_zero_diff_subset
  · exact CircleBand.range_xyCircle_three_diff_subset
  · exact CircleBand.disjoint_range_curve

/-- The unit circles of the plane `z = 0` with centres `(0, 0, 0)` and `(3, 0, 0)` have a band
sum. -/
theorem exists_isBandSum_circles (hK₁ : ∀ t, K₁ 0 t = !₂[cos t, sin t, 0])
    (hK₂ : ∀ t, K₂ 0 t = !₂[3 + cos t, sin t, 0]) :
    ∃ (b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      IsBandSum b K₁ K₂ K :=
  ⟨CircleBand.band (π / 3), CircleBand.knot,
    isBandSum_stadium _ K₁ K₂ _ (fun s t => CircleBand.band_eq (π / 3) (s, t)) hK₁ hK₂
      fun _ => rfl⟩

/-- The example in closed form, with nothing assumed: there are knots `K₁`, `K₂`, `K` of `ℝ³` and
a map `b` of the plane, namely the two unit circles with centres `(0, 0, 0)` and `(3, 0, 0)`, the
stadium and the strip of half-width `π/3`, given by the formulas below, such that `K` is a band
sum of `K₁` and `K₂` along `b`. -/
theorem exists_isBandSum_stadium :
    ∃ (b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      (∀ s t, b (s, t) = !₂[cos (π / 3 * (2 * t - 1)) +
        s * (3 - 2 * cos (π / 3 * (2 * t - 1))), sin (π / 3 * (2 * t - 1)), 0]) ∧
      (∀ t, K₁ 0 t = !₂[cos t, sin t, 0]) ∧ (∀ t, K₂ 0 t = !₂[3 + cos t, sin t, 0]) ∧
      (∀ θ, K 0 θ = !₂[-cos (5 * π / 6 * sin θ) +
        Real.smoothTransition ((5 * cos θ + 3) / 6) * (3 + 2 * cos (5 * π / 6 * sin θ)),
        -sin (5 * π / 6 * sin θ), 0]) ∧
      IsBandSum b K₁ K₂ K :=
  ⟨CircleBand.band (π / 3), (Knot.unlink 2).component 0, (Knot.unlink 2).component 1,
    CircleBand.knot, fun s t => CircleBand.band_eq (π / 3) (s, t), CircleBand.unlink_zero_apply,
    CircleBand.unlink_one_apply, fun _ => rfl,
    isBandSum_stadium _ _ _ _ (fun s t => CircleBand.band_eq (π / 3) (s, t))
      CircleBand.unlink_zero_apply CircleBand.unlink_one_apply fun _ => rfl⟩

/-- The stadium lifted off the plane of the circles where it crosses the strip, to the height
`σ (1 - σ)`, joins the two circles outside the strip: it is not a band sum along the strip. -/
theorem not_isBandSum_lift
    (hb : ∀ s t, b (s, t) = !₂[cos (π / 3 * (2 * t - 1)) +
      s * (3 - 2 * cos (π / 3 * (2 * t - 1))), sin (π / 3 * (2 * t - 1)), 0])
    (hK₁ : ∀ t, K₁ 0 t = !₂[cos t, sin t, 0]) (hK₂ : ∀ t, K₂ 0 t = !₂[3 + cos t, sin t, 0])
    (hK : ∀ θ, K 0 θ = !₂[-cos (5 * π / 6 * sin θ) +
      Real.smoothTransition ((5 * cos θ + 3) / 6) * (3 + 2 * cos (5 * π / 6 * sin θ)),
      -sin (5 * π / 6 * sin θ),
      Real.smoothTransition ((5 * cos θ + 3) / 6) *
        (1 - Real.smoothTransition ((5 * cos θ + 3) / 6))]) :
    ¬ IsBandSum b K₁ K₂ K := by
  rintro ⟨-, -, h, -, -, -⟩
  obtain rfl := CircleBand.eq_band hb
  have hK' : ∀ θ, K 0 θ = CircleBand.lift θ := hK
  have hpos := CircleBand.lift_pi_div_two_apply_two_pos
  have hx : CircleBand.lift (π / 2) ∈ K.carrier := by
    rw [CircleBand.carrier_eq_range hK']
    exact Set.mem_range_self _
  rw [CircleBand.carrier_eq_range_xyCircle_zero hK₁,
    CircleBand.carrier_eq_range_xyCircle_three hK₂] at h
  rcases h hx with (h1 | ⟨p, -, hp⟩) | h1
  · rw [(CircleBand.mem_range_xyCircle.1 h1).2] at hpos
    exact lt_irrefl _ hpos
  · rw [← hp] at hpos
    exact lt_irrefl _ hpos
  · rw [(CircleBand.mem_range_xyCircle.1 h1).2] at hpos
    exact lt_irrefl _ hpos

/-- A knot that misses the first knot is no band sum: a band sum passes through the corners of
the band on it.  In particular a band is embedded: if it could wind more than once around a circle,
its open edge would swallow that circle and the sum could avoid it altogether. -/
theorem not_isBandSum_of_disjoint (hd : Disjoint K.carrier K₁.carrier) :
    ¬ IsBandSum b K₁ K₂ K := fun h =>
  Set.disjoint_left.1 hd (h.corner_mem (s := 0) (t := 0) (Or.inl rfl) (Or.inl rfl))
    ((h.1.2.2.2.1 (0, 0) ⟨⟨le_rfl, le_rfl⟩, ⟨zero_le_one, zero_le_one⟩⟩).2 rfl)

/-- A knot that misses the second knot is no band sum: a band sum passes through the corners of the
band on it too. -/
theorem not_isBandSum_of_disjoint_right (hd : Disjoint K.carrier K₂.carrier) :
    ¬ IsBandSum b K₁ K₂ K := fun h =>
  Set.disjoint_left.1 hd (h.corner_mem (s := 1) (t := 0) (Or.inr rfl) (Or.inl rfl))
    ((h.1.2.2.2.2 (1, 0) ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩).2 rfl)

/-- The non-example in closed form, with nothing assumed: there are knots `K₁`, `K₂`, `K` of `ℝ³`
and a map `b` of the plane, namely the two unit circles with centres `(0, 0, 0)` and `(3, 0, 0)`,
the lifted stadium and the strip of half-width `π/3`, given by the formulas below, such that `b`
is a band from `K₁` to `K₂` and `K` is not a band sum of `K₁` and `K₂` along `b`. -/
theorem exists_not_isBandSum_lift :
    ∃ (b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      (∀ s t, b (s, t) = !₂[cos (π / 3 * (2 * t - 1)) +
        s * (3 - 2 * cos (π / 3 * (2 * t - 1))), sin (π / 3 * (2 * t - 1)), 0]) ∧
      (∀ t, K₁ 0 t = !₂[cos t, sin t, 0]) ∧ (∀ t, K₂ 0 t = !₂[3 + cos t, sin t, 0]) ∧
      (∀ θ, K 0 θ = !₂[-cos (5 * π / 6 * sin θ) +
        Real.smoothTransition ((5 * cos θ + 3) / 6) * (3 + 2 * cos (5 * π / 6 * sin θ)),
        -sin (5 * π / 6 * sin θ),
        Real.smoothTransition ((5 * cos θ + 3) / 6) *
          (1 - Real.smoothTransition ((5 * cos θ + 3) / 6))]) ∧
      IsBand b K₁ K₂ ∧ ¬ IsBandSum b K₁ K₂ K :=
  ⟨CircleBand.band (π / 3), (Knot.unlink 2).component 0, (Knot.unlink 2).component 1,
    CircleBand.liftKnot, fun s t => CircleBand.band_eq (π / 3) (s, t), CircleBand.unlink_zero_apply,
    CircleBand.unlink_one_apply, fun _ => rfl,
    isBand_strip _ _ _ (π / 3) (by positivity) (by linarith [Real.pi_pos])
      (fun s t => CircleBand.band_eq (π / 3) (s, t)) CircleBand.unlink_zero_apply
      CircleBand.unlink_one_apply,
    not_isBandSum_lift _ _ _ _ (fun s t => CircleBand.band_eq (π / 3) (s, t))
      CircleBand.unlink_zero_apply CircleBand.unlink_one_apply fun _ => rfl⟩

/-- The stadium is not a band sum of the two circles along the wider strip of half-width `5π/12`:
it meets the open edges of that strip on the circles. -/
theorem not_isBandSum_stadium_wide
    (hb : ∀ s t, b (s, t) = !₂[cos (5 * π / 12 * (2 * t - 1)) +
      s * (3 - 2 * cos (5 * π / 12 * (2 * t - 1))), sin (5 * π / 12 * (2 * t - 1)), 0])
    (hK : ∀ θ, K 0 θ = !₂[-cos (5 * π / 6 * sin θ) +
      Real.smoothTransition ((5 * cos θ + 3) / 6) * (3 + 2 * cos (5 * π / 6 * sin θ)),
      -sin (5 * π / 6 * sin θ), 0]) :
    ¬ IsBandSum b K₁ K₂ K := by
  rintro ⟨-, -, -, -, -, h⟩
  obtain rfl := CircleBand.eq_band hb
  have hK' : ∀ θ, K 0 θ = CircleBand.curve θ := hK
  rw [CircleBand.carrier_eq_range hK'] at h
  exact Set.disjoint_left.1 h CircleBand.band_wide_mem_range_curve
    ⟨(0, 1 / 10), ⟨Or.inl rfl, by norm_num, by norm_num⟩, rfl⟩

end Circles

/-! ### Linking with a band sum -/

section Linking

variable {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **Linking numbers add under band sums.** Let `L`, `L₁` and `L₂` be links with two components
in `ℝ³` with the same second component `C`, and let the first component `K` of `L` be a band sum
of the first components `K₁` of `L₁` and `K₂` of `L₂` along the band `b` that runs along both
knots in their directions: at every common point the velocity of `K` is a positive multiple of
the velocity of `K₁`, respectively of `K₂`.  If `C` misses the band, then the linking number of
`K` and `C` is the sum of the linking numbers of `K₁` and `C` and of `K₂` and `C`. -/
theorem IsBandSum.linkingNumber_add {L L₁ L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (h : IsBandSum b (L₁.component 0) (L₂.component 0) (L.component 0))
    (hd₁ : ∀ s t, L 0 s = L₁ 0 t → ∃ c : ℝ, 0 < c ∧ deriv (L 0) s = c • deriv (L₁ 0) t)
    (hd₂ : ∀ s t, L 0 s = L₂ 0 t → ∃ c : ℝ, 0 < c ∧ deriv (L 0) s = c • deriv (L₂ 0) t)
    (hC₁ : L₁ 1 = L 1) (hC₂ : L₂ 1 = L 1) (hCb : ∀ u, L 1 u ∉ b '' Set.Icc 0 1) :
    L.linkingNumber 0 1 = L₁.linkingNumber 0 1 + L₂.linkingNumber 0 1 := by
  have hL : L 0 = (L.component 0) 0 := rfl
  have hL₁ : L₁ 0 = (L₁.component 0) 0 := rfl
  have hL₂ : L₂ 0 = (L₂.component 0) 0 := rfl
  generalize L.component 0 = K at h hL
  generalize L₁.component 0 = K₁ at h hL₁
  generalize L₂.component 0 = K₂ at h hL₂
  rw [hL, hL₁] at hd₁
  rw [hL, hL₂] at hd₂
  obtain ⟨⟨hbs, hbi, -, hb₁, hb₂⟩, hdisj, hsub, h₁, h₂, -⟩ := h
  rw [carrier_knot] at hb₁ hdisj hsub h₁
  rw [carrier_knot] at hb₂ hdisj hsub h₂
  rw [carrier_knot] at hsub h₁ h₂
  have hQ : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((x, t) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 := fun x hx t ht =>
    ⟨Prod.mk_le_mk.2 ⟨hx.1, ht.1⟩, Prod.mk_le_mk.2 ⟨hx.2, ht.2⟩⟩
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have key := linkingIntegral_bandSum (C := L 1) (K := K 0) (K₁ := K₁ 0) (K₂ := K₂ 0) (b := b)
    ((L.contDiff 1).of_le (by simp)) (L.periodic 1) ((K.contDiff 0).of_le (by simp))
    (K.periodic 0) (fun s t h => (K.injective h).2) ((K₁.contDiff 0).of_le (by simp))
    (K₁.periodic 0) (fun s t h => (K₁.injective h).2) ((K₂.contDiff 0).of_le (by simp))
    (K₂.periodic 0) (fun s t h => (K₂.injective h).2) hbs.continuous.continuousOn hbi
    (fun t ht => (hb₁ _ (hQ 0 h01 t ht)).2 rfl) (fun t ht => (hb₂ _ (hQ 1 h11 t ht)).2 rfl)
    hdisj hsub h₁ h₂
    (fun μ ν hμ hν hνm hμν => le_of_comp_eq_of_deriv_eq_smul
      ((K.contDiff 0).differentiable (by simp)) ((K₁.contDiff 0).differentiable (by simp))
      (K₁.deriv_ne_zero 0) hd₁ hμ hν hνm hμν)
    (fun μ ν hμ hν hνm hμν => le_of_comp_eq_of_deriv_eq_smul
      ((K.contDiff 0).differentiable (by simp)) ((K₂.contDiff 0).differentiable (by simp))
      (K₂.deriv_ne_zero 0) hd₂ hμ hν hνm hμν)
    (fun u t hut => hne (L₁.injective (by rw [hC₁, hL₁]; exact hut)).1)
    (fun u t hut => hne (L₂.injective (by rw [hC₂, hL₂]; exact hut)).1) hCb
  have e := L.linkingNumber_cast hne
  have e₁ := L₁.linkingNumber_cast hne
  have e₂ := L₂.linkingNumber_cast hne
  rw [hL] at e
  rw [hC₁, hL₁] at e₁
  rw [hC₂, hL₂] at e₂
  rw [L.linkingNumber_symm 0 1, L₁.linkingNumber_symm 0 1, L₂.linkingNumber_symm 0 1]
  have : (L.linkingNumber 1 0 : ℝ) = (L₁.linkingNumber 1 0 : ℝ) + (L₂.linkingNumber 1 0 : ℝ) := by
    rw [e, e₁, e₂, key, add_div]
  exact_mod_cast this

end Linking

section SphereLinking

variable {b : ℝ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **Linking numbers add under band sums in the 3-sphere.** Let `L`, `L₁` and `L₂` be links with
two components in the 3-sphere with the same second component `C`, and let the first component
`K` of `L` be a band sum of the first components `K₁` of `L₁` and `K₂` of `L₂` along the band `b`
that runs along both knots in their directions: at every common point the velocity of `K` is a
positive multiple of the velocity of `K₁`, respectively of `K₂`.  If `C` misses the band, then the
linking number of `K` and `C` is the sum of the linking numbers of `K₁` and `C` and of `K₂` and
`C`. -/
theorem IsBandSum.sphereLinkingNumber_add
    {L L₁ L₂ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : IsBandSum b (L₁.component 0) (L₂.component 0) (L.component 0))
    (hd₁ : ∀ s t, L 0 s = L₁ 0 t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L 0) s (1 : ℝ) = c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L₁ 0) t (1 : ℝ))
    (hd₂ : ∀ s t, L 0 s = L₂ 0 t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L 0) s (1 : ℝ) = c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L₂ 0) t (1 : ℝ))
    (hC₁ : L₁ 1 = L 1) (hC₂ : L₂ 1 = L 1) (hCb : ∀ u, L 1 u ∉ b '' Set.Icc 0 1) :
    L.sphereLinkingNumber 0 1 = L₁.sphereLinkingNumber 0 1 + L₂.sphereLinkingNumber 0 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hL : L 0 = (L.component 0) 0 := rfl
  have hL₁ : L₁ 0 = (L₁.component 0) 0 := rfl
  have hL₂ : L₂ 0 = (L₂.component 0) 0 := rfl
  generalize L.component 0 = K at h hL
  generalize L₁.component 0 = K₁ at h hL₁
  generalize L₂.component 0 = K₂ at h hL₂
  obtain ⟨⟨hbs, hbi, -, hb₁, hb₂⟩, hdisj, hsub, h₁, h₂, -⟩ := h
  rw [carrier_knot] at hb₁ hdisj hsub h₁
  rw [carrier_knot] at hb₂ hdisj hsub h₂
  rw [carrier_knot] at hsub h₁ h₂
  rw [← hL₁] at hb₁ hdisj hsub h₁
  rw [← hL₂] at hb₂ hdisj hsub h₂
  rw [← hL] at hsub h₁ h₂
  have hQ : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((x, t) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 := fun x hx t ht =>
    ⟨Prod.mk_le_mk.2 ⟨hx.1, ht.1⟩, Prod.mk_le_mk.2 ⟨hx.2, ht.2⟩⟩
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hdir : ∀ P : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ s t, L 0 s = P 0 t → ∃ c : ℝ, 0 < c ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L 0) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 0) t (1 : ℝ)) →
      ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Set.Icc 0 1) → ContinuousOn ν (Set.Icc 0 1) →
        StrictMonoOn ν (Set.Icc 0 1) → (∀ t ∈ Set.Icc (0 : ℝ) 1, L 0 (μ t) = P 0 (ν t)) →
        μ 0 ≤ μ 1 := fun P hco μ ν hμ hν hνm hμν =>
    le_of_comp_eq_of_mfderiv_eq_smul
      (f := ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)))
      (fun x => Manifold.mdifferentiableAt_coe_sphere (n := 3) x) Subtype.val_injective
      (fun x => injective_mvfderiv_subtypeVal_sphere x)
      (fun t => (L.contMDiff 0).mdifferentiableAt (by simp))
      (fun t => (P.contMDiff 0).mdifferentiableAt (by simp))
      (fun t h => P.mfderiv_ne_zero 0 t (ContinuousLinearMap.ext_ring h)) hco hμ hν hνm hμν
  exact sphereLinkingNumber_bandSum hC₁ hC₂
    ((contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hbs)).of_le (by simp)) hbi
    (fun t ht => (hb₁ _ (hQ 0 h01 t ht)).2 rfl) (fun t ht => (hb₂ _ (hQ 1 h11 t ht)).2 rfl)
    hdisj hsub h₁ h₂ (hdir L₁ hd₁) (hdir L₂ hd₂) hCb

end SphereLinking

/-! ### Band sums with a push-off along a framing -/

section PushOff

open Metric

/-- **A band sum with a push-off along a framing.**  Let the first circle of the complex Hopf
link carry the framing `k`: the tube `hopfTube k` pushes it off to the parallel
`L̃ = (hopfTube k).parallel 0`, the curve `t ↦ (e^{it}, e^{ikt}) / √2`, which has linking number
`k` with it.  Then `hopfBand k` is a band from the second circle to `L̃`, and the second
component of the link `hopfSlide k` is a band sum of the second circle and `L̃` along this band;
it runs along both in their directions. -/
theorem isBandSum_hopf_parallel (k : ℤ) :
    ((hopfTube k).corePair 0).sphereLinkingNumber 0 1 = k ∧
      IsBandSum (hopfBand k) (complexHopf.component 1) ((hopfTube k).parallel 0)
        ((hopfSlide k).component 1) ∧
      (∀ s t, hopfSlide k 1 s = complexHopf 1 t → ∃ c : ℝ, 0 < c ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (hopfSlide k 1) s (1 : ℝ) =
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (complexHopf 1) t (1 : ℝ)) ∧
      ∀ s t, hopfSlide k 1 s = (hopfTube k).parallel 0 0 t → ∃ c : ℝ, 0 < c ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (hopfSlide k 1) s (1 : ℝ) =
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((hopfTube k).parallel 0 0) t (1 : ℝ) :=
  ⟨sphereLinkingNumber_corePair_hopfTube' k, isBandSum_hopfSlide k, hopfSlide_codirected_left k,
    hopfSlide_codirected_right k⟩

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {b b' : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The linking number of a band sum with its push-off.**  Let `T` be a tube of a link `L` of
the 3-sphere and `L_i`, `L_j` two different components.  Let `K` be a band sum of `L_i` and the
push-off `T.parallel j` of `L_j`, along a band `b`.  Let `K'` be a band sum of push-offs of the
same two components with respect to `T`, the curves `t ↦ T i (t, w)` with `w ≠ 0` and
`t ↦ T j (t, z)` with `z ≠ 1`, along a band `b'`.  Both band sums run along their two knots in
the directions of these.  If `K'` misses the band `b`, and the band `b'` misses `L_i` and the
push-off `T.parallel j`, then the linking number of `K` and `K'`, the components `0` and `1` of
the link `P`, is the sum of the linking numbers of `L_i` and of `L_j` with their parallels and of
twice the linking number of `L_i` and `L_j`. -/
theorem IsBandSum.sphereLinkingNumber_pushOff (T : Knot.Tube L) {i j : Fin n} (hij : i ≠ j)
    {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 1)
    {P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : IsBandSum b (L.component i) (T.parallel j) (P.component 0))
    (h' : IsBandSum b' (T.pushOff i w) (T.pushOff j z) (P.component 1))
    (hd₁ : ∀ s t, P 0 s = L i t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 0) s (1 : ℝ) = c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ))
    (hd₂ : ∀ s t, P 0 s = T.parallel j 0 t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 0) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.parallel j 0) t (1 : ℝ))
    (hd₁' : ∀ s t, P 1 s = T.pushOff i w 0 t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 1) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.pushOff i w 0) t (1 : ℝ))
    (hd₂' : ∀ s t, P 1 s = T.pushOff j z 0 t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 1) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.pushOff j z 0) t (1 : ℝ))
    (hPb : ∀ u, P 1 u ∉ b '' Set.Icc 0 1)
    (hb'i : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b' p ∉ (L.component i).carrier)
    (hb'j : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b' p ∉ (T.parallel j).carrier) :
    P.sphereLinkingNumber 0 1 =
      (T.corePair i).sphereLinkingNumber 0 1 + (T.corePair j).sphereLinkingNumber 0 1 +
        2 * L.sphereLinkingNumber i j := by
  obtain ⟨⟨hbs, hbi, -, hb₁, hb₂⟩, -, hsub, h₁, h₂, -⟩ := h
  obtain ⟨⟨hbs', hbi', -, hb₁', hb₂'⟩, -, hsub', h₁', h₂', -⟩ := h'
  simp only [carrier_knot] at hb₁ hb₂ hsub h₁ h₂ hb₁' hb₂' hsub' h₁' h₂' hb'i hb'j
  exact sphereLinkingNumber_bandSum_pushOff T hij hw hz hbs hbi hb₁ hb₂ hsub h₁ h₂ hd₁ hd₂ hbs'
    hbi' hb₁' hb₂' hsub' h₁' h₂' hd₁' hd₂' hPb hb'i hb'j

/-- **The framing of a band sum with a push-off.**  Let `L` be a link of the 3-sphere with a tube
`T` in which the components `L_i` and `L_j`, `i ≠ j`, have the linking numbers `n_i` and `n_j`
with their parallels: `T` pushes the two components off along the framings `n_i` and `n_j`.  Let
`K` be a band sum of `L_i` and the push-off `L̃_j = T.parallel j`, and let `K'` be a band sum of
push-offs of `L_i` and `L_j` with respect to `T` along a second band, as in
`Kirby.IsBandSum.sphereLinkingNumber_pushOff`: the band sum `K` pushed off itself.  Then the
linking number of `K` and `K'` is `n_i + n_j + 2 lk(L_i, L_j)`. -/
theorem IsBandSum.sphereLinkingNumber_pushOff_eq_framing (T : Knot.Tube L) {i j : Fin n}
    (hij : i ≠ j) {nᵢ nⱼ : ℤ} (hnᵢ : (T.corePair i).sphereLinkingNumber 0 1 = nᵢ)
    (hnⱼ : (T.corePair j).sphereLinkingNumber 0 1 = nⱼ) {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 1)
    {P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : IsBandSum b (L.component i) (T.parallel j) (P.component 0))
    (h' : IsBandSum b' (T.pushOff i w) (T.pushOff j z) (P.component 1))
    (hd₁ : ∀ s t, P 0 s = L i t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 0) s (1 : ℝ) = c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ))
    (hd₂ : ∀ s t, P 0 s = T.parallel j 0 t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 0) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.parallel j 0) t (1 : ℝ))
    (hd₁' : ∀ s t, P 1 s = T.pushOff i w 0 t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 1) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.pushOff i w 0) t (1 : ℝ))
    (hd₂' : ∀ s t, P 1 s = T.pushOff j z 0 t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 1) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.pushOff j z 0) t (1 : ℝ))
    (hPb : ∀ u, P 1 u ∉ b '' Set.Icc 0 1)
    (hb'i : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b' p ∉ (L.component i).carrier)
    (hb'j : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b' p ∉ (T.parallel j).carrier) :
    P.sphereLinkingNumber 0 1 = nᵢ + nⱼ + 2 * L.sphereLinkingNumber i j := by
  rw [← hnᵢ, ← hnⱼ]
  exact h.sphereLinkingNumber_pushOff T hij hw hz h' hd₁ hd₂ hd₁' hd₂' hPb hb'i hb'j

/-- **The framing of a band sum that runs against the second component.**  Let the components
of a link `L` of the 3-sphere be reoriented by `ε` so that exactly one of `L_i` and `L_j` is
reversed (`ε i ≠ ε j`), and let `T` be a tube of the reoriented link in which `L_i` and `L_j` have
the linking numbers `n_i` and `n_j` with their parallels; these numbers do not depend on the
orientations.  Let `K` be a band sum of `L_i` and the push-off `T.parallel j`, and `K'` a band sum
of push-offs of the two components along a second band, as in
`Kirby.IsBandSum.sphereLinkingNumber_pushOff`, both running along the reoriented components in
their directions: with respect to the orientations of `L` itself they run along one of the two
components against its direction.  Then the linking number of `K` and `K'` is
`n_i + n_j - 2 lk(L_i, L_j)`, the linking number being that of `L` with its own orientations. -/
theorem IsBandSum.sphereLinkingNumber_pushOff_sub (ε : Fin n → Bool)
    (T : Knot.Tube (L.reorient ε)) {i j : Fin n} (hε : ε i ≠ ε j) {nᵢ nⱼ : ℤ}
    (hnᵢ : (T.corePair i).sphereLinkingNumber 0 1 = nᵢ)
    (hnⱼ : (T.corePair j).sphereLinkingNumber 0 1 = nⱼ) {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 1)
    {P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : IsBandSum b ((L.reorient ε).component i) (T.parallel j) (P.component 0))
    (h' : IsBandSum b' (T.pushOff i w) (T.pushOff j z) (P.component 1))
    (hd₁ : ∀ s t, P 0 s = (L.reorient ε) i t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 0) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((L.reorient ε) i) t (1 : ℝ))
    (hd₂ : ∀ s t, P 0 s = T.parallel j 0 t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 0) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.parallel j 0) t (1 : ℝ))
    (hd₁' : ∀ s t, P 1 s = T.pushOff i w 0 t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 1) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.pushOff i w 0) t (1 : ℝ))
    (hd₂' : ∀ s t, P 1 s = T.pushOff j z 0 t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 1) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.pushOff j z 0) t (1 : ℝ))
    (hPb : ∀ u, P 1 u ∉ b '' Set.Icc 0 1)
    (hb'i : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b' p ∉ ((L.reorient ε).component i).carrier)
    (hb'j : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b' p ∉ (T.parallel j).carrier) :
    P.sphereLinkingNumber 0 1 = nᵢ + nⱼ - 2 * L.sphereLinkingNumber i j := by
  have hij : i ≠ j := fun hij => hε (hij ▸ rfl)
  rw [h.sphereLinkingNumber_pushOff_eq_framing T hij hnᵢ hnⱼ hw hz h' hd₁ hd₂ hd₁' hd₂' hPb hb'i
    hb'j, L.sphereLinkingNumber_reorient_of_ne hε]
  ring

/-- **The framing of a slid circle of the Hopf link.**  In the complex Hopf link let the second
circle `L₁` carry the framing `0` and the first circle `L₀` the framing `k`: with respect to the
tube `hopfTube k` the two circles have the linking numbers `0` and `k` with their parallels, and
`lk(L₁, L₀) = 1`.  The component `0` of the link `hopfSlidePair k` is the band sum of `L₁` and the
parallel of `L₀` along the band `hopfBand k`; its component `1` is a band sum of the push-offs of
`L₁` to the point `i` and of `L₀` to the point `-1` of the discs of the tube, along the band
`pushBand k`.  Their linking number is `0 + k + 2 · 1`: the framing that the handle slide gives to
the slid circle. -/
theorem sphereLinkingNumber_hopfSlidePair (k : ℤ) :
    IsBandSum (hopfBand k) (complexHopf.component 1) ((hopfTube k).parallel 0)
        ((hopfSlidePair k).component 0) ∧
      IsBandSum (pushBand k) ((hopfTube k).pushOff 1 Complex.I) ((hopfTube k).pushOff 0 (-1))
        ((hopfSlidePair k).component 1) ∧
      ((hopfTube k).corePair 1).sphereLinkingNumber 0 1 = 0 ∧
      ((hopfTube k).corePair 0).sphereLinkingNumber 0 1 = k ∧
      complexHopf.sphereLinkingNumber 1 0 = 1 ∧
      (hopfSlidePair k).sphereLinkingNumber 0 1 = 0 + k + 2 * 1 := by
  have h : IsBandSum (hopfBand k) (complexHopf.component 1) ((hopfTube k).parallel 0)
      ((hopfSlidePair k).component 0) := by
    rw [hopfSlidePair_component_zero]
    exact isBandSum_hopfSlide k
  have h' : IsBandSum (pushBand k) ((hopfTube k).pushOff 1 Complex.I)
      ((hopfTube k).pushOff 0 (-1)) ((hopfSlidePair k).component 1) := by
    rw [hopfSlidePair_component_one]
    exact isBandSum_pushSlideKnot k
  have h₁ : ((hopfTube k).corePair 1).sphereLinkingNumber 0 1 = 0 :=
    sphereLinkingNumber_corePair_hopfTube k 1
  have h₀ : ((hopfTube k).corePair 0).sphereLinkingNumber 0 1 = k :=
    sphereLinkingNumber_corePair_hopfTube k 0
  refine ⟨h, h', h₁, h₀, sphereLinkingNumber_complexHopf', ?_⟩
  have key := h.sphereLinkingNumber_pushOff_eq_framing (hopfTube k) (i := 1) (j := 0)
    (by decide) h₁ h₀ Complex.I_ne_zero (by norm_num) h' (hopfSlide_codirected_left k)
    (hopfSlide_codirected_right k) (pushSlideKnot_codirected_left k)
    (pushSlideKnot_codirected_right k) (pushSlideKnot_notMem_hopfBand k)
    (fun p hp => by
      rw [carrier_knot]
      exact pushBand_notMem_range_one k (mem_unitSquare.1 hp).1.1)
    (fun p hp => by
      rw [carrier_knot]
      exact pushBand_notMem_range_parallel k (mem_unitSquare.1 hp).1.1)
  rw [key, sphereLinkingNumber_complexHopf']

end PushOff

end Kirby
