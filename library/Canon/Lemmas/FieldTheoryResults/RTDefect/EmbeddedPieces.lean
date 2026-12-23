/-
Pieces cut out of a bordism along bicollars of their outgoing ends.
-/
import Canon.Bordism.Ends
import Canon.Bordism.SumDiffeomorph
import Canon.Lemmas.Bordism.Boundary
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.LocalDiffeomorphSum

/-!
# Embedded pieces of a bordism

An embedded region of a bordism `V` is a bordism mapped into `V` by a smooth injection which off
the outgoing end is an orientation-preserving local diffeomorphism, with a bicollar of the image
of that end.  Disjoint regions form one region, and a region which contains the incoming collar
of `V` splits it: `V` is glued from the region and a complement whose collar is the upper half of
the bicollar.

## Main definitions

* `FieldTheoryResults.RTDefect.IsEmbeddedRegion V E j β δ`: embedded regions with bicollars.

## Main results

* `FieldTheoryResults.RTDefect.exists_isEmbeddedRegion_of_germ`: a region from the germ of a bicollar.
* `FieldTheoryResults.RTDefect.IsEmbeddedRegion.exists_sum`: two disjoint regions form one.
* `FieldTheoryResults.RTDefect.IsEmbeddedRegion.exists_complement`: the complement, and the gluing.
-/

open Set Function Filter Topology Manifold BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- An open set around the zero section of a line bundle over a compact space contains a strip. -/
theorem exists_strip_subset {L : Type*} [TopologicalSpace L] [CompactSpace L] {O : Set (ℝ × L)}
    (hO : IsOpen O) (h0 : ∀ y, ((0 : ℝ), y) ∈ O) :
    ∃ δ > (0 : ℝ), ∀ p : ℝ × L, |p.1| < δ → p ∈ O := by
  obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_univ (X := L)) hO (by rintro ⟨s, y⟩ ⟨(rfl : s = 0), -⟩; exact h0 y)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hu 0 (hu0 rfl)
  exact ⟨δ, hδ, fun p hp => huv ⟨hb (mem_ball_zero_iff.2 (by rwa [Real.norm_eq_abs])),
    hv (mem_univ _)⟩⟩

variable {m : ℕ} {M N M' L L' : ClosedOrientedManifold m}

/-- The bordism `E` lies in `V` by `j`, with the bicollar `β` of the image of its outgoing end: the
image is the side `s ≤ 0` there and misses the outgoing end of `V`. -/
structure IsEmbeddedRegion (V : BordismB M N) (E : BordismB M' L) (j : E.carrier → V.carrier)
    (β : ℝ × L.carrier → V.carrier) (δ : ℝ) : Prop where
  delta_pos : 0 < δ
  contMDiff : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j
  injective : Injective j
  isLocalDiffeomorphAt : ∀ w, w ∉ E.outCollar '' {p | p.1.1 0 = 0} →
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j w ∧
      E.orientation.PreservesAt V.orientation j w
  outCollar_eq : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
    j (E.outCollar p) = β (-(p.1.1 0), p.2)
  isLocalDiffeomorphAt_bicollar : ∀ p : ℝ × L.carrier, |p.1| < δ →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p
  preservesAt_bicollar : ∀ p : ℝ × L.carrier, |p.1| < δ →
    (lineOrientation.prod L.orientation).PreservesAt V.orientation β p
  injOn_bicollar : InjOn β {p | |p.1| < δ}
  mem_range_iff : ∀ p : ℝ × L.carrier, |p.1| < δ → (β p ∈ range j ↔ p.1 ≤ 0)
  outEnd_notMem : ∀ y, V.outEnd y ∉ range j

/-- An injection with a bicollar of the image of the outgoing end is an embedded region. -/
theorem exists_isEmbeddedRegion_of_germ {V : BordismB M N} {E : BordismB M' L}
    {j : E.carrier → V.carrier} {β : ℝ × L.carrier → V.carrier}
    (hj : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j) (hinj : Injective j)
    (hloc : ∀ w, w ∉ E.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j w ∧
        E.orientation.PreservesAt V.orientation j w)
    (hβ : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β (0, y))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
      j (E.outCollar p) = β (-(p.1.1 0), p.2))
    (hV : ∀ y, V.outEnd y ∉ range j) :
    ∃ δ : ℝ, IsEmbeddedRegion V E j β δ := by
  obtain ⟨ε, hε, he⟩ := hout
  have hcoord : ∀ u : EuclideanHalfSpace 1, halfLineCoord u = u.1 0 := fun _ => rfl
  have hev : ∀ y, ∀ᶠ q in 𝓝 ((0 : ℝ), y),
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β q := fun y => by
    obtain ⟨Φ, hx, hΦ⟩ := hβ y
    filter_upwards [Φ.open_source.mem_nhds hx] with q hq
    exact ⟨Φ, hq, hΦ⟩
  have hzero : (halfLineMk 0).1 0 = (0 : ℝ) := halfLineCoord_mk_of_nonneg le_rfl
  have h00 : ∀ y, j (E.outEnd y) = β (0, y) := fun y =>
    (he (halfLineMk 0, y) (by rw [hzero]; exact hε)).trans (by rw [hzero, neg_zero])
  -- the orientation of the bicollar at its middle
  have hor : ∀ y, (lineOrientation.prod L.orientation).PreservesAt V.orientation β (0, y) := by
    intro y
    refine (Orientation.preservesAt_or_neg _ _
      ((hβ y).mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_right fun hneg => ?_
    obtain ⟨O, hO, hOopen, h0O⟩ := eventually_nhds_iff.1 ((hneg.eventually
      ((hβ y).contMDiffAt.of_le (by simp))).and (hev y))
    obtain ⟨d, hd, hd'⟩ := Metric.isOpen_iff.1
      (hOopen.preimage (Continuous.prodMk_left y (X := ℝ))) 0 h0O
    set σ : ℝ := min d ε / 2
    have hσ : 0 < σ := half_pos (lt_min hd hε)
    have hσd : σ < d := (half_lt_self (lt_min hd hε)).trans_le (min_le_left _ _)
    have hσε : σ < ε := (half_lt_self (lt_min hd hε)).trans_le (min_le_right _ _)
    set p : EuclideanHalfSpace 1 × L.carrier := (halfLineMk σ, y)
    have hp : halfLineCoord p.1 = σ := halfLineCoord_mk_of_nonneg hσ.le
    have hmem : ((-halfLineCoord p.1, p.2) : ℝ × L.carrier) ∈ O :=
      hd' (mem_ball_zero_iff.2 (by rw [norm_neg, Real.norm_eq_abs, hp, abs_of_pos hσ]; exact hσd))
    obtain ⟨hno, hld⟩ := hO _ hmem
    have h1 : (halfLine.prod L.orientation).PreservesAt (- -V.orientation)
        (fun q : EuclideanHalfSpace 1 × L.carrier => β (-(q.1.1 0), q.2)) p :=
      hno.halfCollar_neg (hld.mdifferentiableAt (by simp))
    rw [Orientation.neg_neg] at h1
    have hw : E.outCollar p ∉ E.outCollar '' {p | p.1.1 0 = 0} := by
      rintro ⟨q, hq, e⟩
      obtain rfl := E.injective_outCollar e
      exact hσ.ne' (hp.symm.trans hq)
    obtain ⟨hjl, hjp⟩ := hloc _ hw
    have h2 : (halfLine.prod L.orientation).PreservesAt (-V.orientation)
        (j ∘ E.outCollar) p :=
      Orientation.PreservesAt.comp hjp.neg (E.reverses_outCollar p)
        (hjl.mdifferentiableAt (by simp))
        ((E.isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp))
    refine h1.not_neg (h2.congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_halfLineCoord.comp
      continuous_fst).continuousAt.preimage_mem_nhds
      (isOpen_Iio.mem_nhds (show p.1.1 0 < ε by rw [← hcoord, hp]; exact hσε))] with q hq
    exact he q hq
  -- a strip on which the bicollar is as wished
  obtain ⟨U, hU, hUinj⟩ := InjOn.exists_mem_nhdsSet (f := β)
    (s := (fun y : L.carrier => ((0 : ℝ), y)) '' univ)
    (by
      rintro _ ⟨y, -, rfl⟩ _ ⟨y', -, rfl⟩ e
      have h1 : E.outEnd y = E.outEnd y' := hinj ((h00 y).trans (e.trans (h00 y').symm))
      exact congrArg (fun z => ((0 : ℝ), z.2)) (E.injective_outCollar h1))
    (isCompact_univ.image (Continuous.prodMk_right (0 : ℝ)))
    (by rintro _ ⟨y, -, rfl⟩; exact (hβ y).contMDiffAt.continuousAt)
    (by rintro _ ⟨y, -, rfl⟩; exact IsLocalDiffeomorphAt.exists_injOn (hβ y))
  have hgood : ∀ y, ∀ᶠ q in 𝓝 ((0 : ℝ), y), q ∈ U ∧
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β q ∧
      (lineOrientation.prod L.orientation).PreservesAt V.orientation β q := fun y =>
    Filter.Eventually.and (mem_nhdsSet_iff_forall.1 hU _ ⟨y, mem_univ y, rfl⟩)
      ((hev y).and
        ((hor y).eventually ((hβ y).contMDiffAt.of_le (by simp))))
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := exists_strip_subset isOpen_interior
    fun y => mem_interior_iff_mem_nhds.2 (hgood y)
  set δ₂ : ℝ := min δ₁ ε
  have hδ₂ : 0 < δ₂ := lt_min hδ₁ hε
  have hgd : ∀ {q : ℝ × L.carrier}, |q.1| < δ₂ → q ∈ U ∧ _ ∧ _ :=
    fun {q} hq => interior_subset (s := {q | q ∈ U ∧
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β q ∧
      (lineOrientation.prod L.orientation).PreservesAt V.orientation β q})
      (hδ₁' q (hq.trans_le (min_le_left _ _)))
  set K : Set E.carrier := (E.outCollar '' {p | p.1.1 0 < δ₂})ᶜ
  have hK : IsCompact K := (E.isLocalDiffeomorph_outCollar.isLocalHomeomorph.isOpenMap _
    (isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const)).isClosed_compl.isCompact
  have hcont : ContinuousOn β {q | |q.1| < δ₂} := fun q hq =>
    (hgd hq).2.1.contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨δ, hδ, hδ'⟩ := exists_strip_subset (hcont.isOpen_inter_preimage
    (isOpen_lt continuous_fst.abs continuous_const)
    (hK.image hj.continuous).isClosed.isOpen_compl) fun y => ⟨by simpa using hδ₂, by
      rintro ⟨w, hw, e⟩
      exact hw ⟨(halfLineMk 0, y), by show (halfLineMk 0).1 0 < δ₂; rw [hzero]; exact hδ₂,
        (hinj (e.trans (h00 y).symm)).symm⟩⟩
  refine ⟨δ, hδ, hj, hinj, hloc, ⟨ε, hε, he⟩, fun q hq => (hgd (hδ' q hq).1).2.1,
    fun q hq => (hgd (hδ' q hq).1).2.2,
    fun q hq q' hq' => hUinj (hgd (hδ' q hq).1).1 (hgd (hδ' q' hq').1).1, ?_, hV⟩
  intro q hq
  have hq₂ : |q.1| < δ₂ := (hδ' q hq).1
  constructor
  · rintro ⟨w, hw⟩
    by_cases hwK : w ∈ K
    · exact absurd ⟨w, hwK, hw⟩ (hδ' q hq).2
    · obtain ⟨r, hr, rfl⟩ := not_not.1 hwK
      rw [he r (LT.lt.trans_le hr (min_le_right _ _))] at hw
      have hr' : |(-(r.1.1 0))| < δ₂ := by
        rw [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ r.1.1 0 from halfLineCoord_nonneg r.1)]
        exact hr
      have := congrArg Prod.fst (hUinj (hgd (q := (-(r.1.1 0), r.2)) hr').1 (hgd hq₂).1 hw)
      have h0 : (0 : ℝ) ≤ r.1.1 0 := halfLineCoord_nonneg r.1
      simp only at this
      linarith
  · intro hq0
    have hu : (halfLineMk (-q.1)).1 0 = -q.1 := halfLineCoord_mk_of_nonneg (neg_nonneg.2 hq0)
    refine ⟨E.outCollar (halfLineMk (-q.1), q.2), (he _ ?_).trans (by rw [hu, neg_neg])⟩
    show (halfLineMk (-q.1)).1 0 < ε
    rw [hu]
    exact ((neg_le_abs q.1).trans_lt hq₂).trans_le (min_le_right _ _)

namespace IsEmbeddedRegion

variable {V : BordismB M N} {E : BordismB M' L} {j : E.carrier → V.carrier}
  {β : ℝ × L.carrier → V.carrier} {δ : ℝ} (h : IsEmbeddedRegion V E j β δ)
include h

/-- The bicollar may be shortened. -/
theorem mono {δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ δ) : IsEmbeddedRegion V E j β δ' where
  delta_pos := hδ'
  contMDiff := h.contMDiff
  injective := h.injective
  isLocalDiffeomorphAt := h.isLocalDiffeomorphAt
  outCollar_eq := h.outCollar_eq
  isLocalDiffeomorphAt_bicollar := fun p hp =>
    h.isLocalDiffeomorphAt_bicollar p (hp.trans_le hle)
  preservesAt_bicollar := fun p hp => h.preservesAt_bicollar p (hp.trans_le hle)
  injOn_bicollar := h.injOn_bicollar.mono fun _ hp => LT.lt.trans_le hp hle
  mem_range_iff := fun p hp => h.mem_range_iff p (hp.trans_le hle)
  outEnd_notMem := h.outEnd_notMem

/-- The outgoing end goes to the middle of the bicollar. -/
theorem apply_outEnd (y : L.carrier) : j (E.outEnd y) = β (0, y) := by
  obtain ⟨ε, hε, he⟩ := h.outCollar_eq
  have hz : (halfLineMk 0).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
  exact (he (halfLineMk 0, y) (by rw [hz]; exact hε)).trans (by rw [hz, neg_zero])

/-- The bicollar is continuous on its strip. -/
theorem continuousAt_bicollar {p : ℝ × L.carrier} (hp : |p.1| < δ) : ContinuousAt β p :=
  (h.isLocalDiffeomorphAt_bicollar p hp).contMDiffAt.continuousAt

/-- Preimages of open sets in the strip are open. -/
theorem isOpen_preimage_bicollar {O : Set V.carrier} (hO : IsOpen O) :
    IsOpen ({p : ℝ × L.carrier | |p.1| < δ} ∩ β ⁻¹' O) :=
  ContinuousOn.isOpen_inter_preimage
    (fun _ hp => (h.continuousAt_bicollar hp).continuousWithinAt)
    (isOpen_lt (continuous_fst.abs) continuous_const) hO

/-- The image of the region is compact. -/
theorem isCompact_range : IsCompact (range j) := _root_.isCompact_range h.contMDiff.continuous

/-- The bicollar of a region can be kept away from a closed set missing the region. -/
theorem exists_avoiding {K : Set V.carrier} (hK : IsClosed K) (hd : Disjoint (range j) K) :
    ∃ δ' > (0 : ℝ), δ' ≤ δ ∧ ∀ p : ℝ × L.carrier, |p.1| < δ' → β p ∉ K := by
  obtain ⟨d, hd0, hd'⟩ := exists_strip_subset (h.isOpen_preimage_bicollar hK.isOpen_compl)
    fun y => ⟨by simpa using h.delta_pos,
      disjoint_left.1 hd ⟨E.outEnd y, h.apply_outEnd y⟩⟩
  exact ⟨min d δ, lt_min hd0 h.delta_pos, min_le_right _ _,
    fun p hp => (hd' p (hp.trans_le (min_le_left _ _))).2⟩

/-- Two disjoint regions form one, with the union of the bicollars. -/
theorem exists_sum {M'' : ClosedOrientedManifold m} {E' : BordismB M'' L'}
    {j' : E'.carrier → V.carrier} {β' : ℝ × L'.carrier → V.carrier} {δ' : ℝ}
    (h' : IsEmbeddedRegion V E' j' β' δ') (hd : Disjoint (range j) (range j')) :
    ∃ d > (0 : ℝ), d ≤ δ ∧ d ≤ δ' ∧ IsEmbeddedRegion V (E.sum E') (Sum.elim j j')
      (fun p : ℝ × (L.sum L').carrier =>
        Sum.elim (fun y => β (p.1, y)) (fun y => β' (p.1, y)) p.2) d := by
  obtain ⟨d₁, hd₁, hle₁, hav₁⟩ := h'.exists_avoiding h.isCompact_range.isClosed hd.symm
  set K : Set V.carrier := β' '' (Icc (-(d₁ / 2)) (d₁ / 2) ×ˢ univ)
  have hKsub : ∀ p ∈ Icc (-(d₁ / 2)) (d₁ / 2) ×ˢ (univ : Set L'.carrier), |p.1| < d₁ :=
    fun p hp => (abs_le.2 hp.1).trans_lt (half_lt_self hd₁)
  have hKc : IsClosed K := ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    fun p hp => (h'.continuousAt_bicollar
      ((hKsub p hp).trans_le hle₁)).continuousWithinAt).isClosed
  obtain ⟨d₂, hd₂, hle₂, hav₂⟩ := h.exists_avoiding (hKc.union h'.isCompact_range.isClosed)
    (disjoint_left.2 fun x hx => by
      rintro (⟨p, hp, rfl⟩ | hx')
      · exact hav₁ p (hKsub p hp) hx
      · exact disjoint_left.1 hd hx hx')
  set d : ℝ := min d₂ (d₁ / 2)
  have hd0 : 0 < d := lt_min hd₂ (half_pos hd₁)
  have hl : ∀ {p : ℝ × L.carrier}, |p.1| < d → |p.1| < δ := fun hp =>
    hp.trans_le ((min_le_left _ _).trans hle₂)
  have hr : ∀ {p : ℝ × L'.carrier}, |p.1| < d → |p.1| < δ' := fun hp =>
    hp.trans_le ((min_le_right _ _).trans ((half_le_self hd₁.le).trans hle₁))
  have hmix : ∀ (s s' : ℝ) y y', |s| < d → |s'| < d → β (s, y) ≠ β' (s', y') :=
    fun s s' y y' hs hs' e => hav₂ (s, y) (hs.trans_le (min_le_left _ _))
      (Or.inl ⟨(s', y'), ⟨abs_le.1 (hs'.le.trans (min_le_right _ _)), mem_univ _⟩, e.symm⟩)
  refine ⟨d, hd0, (min_le_left _ _).trans hle₂,
    (min_le_right _ _).trans ((half_le_self hd₁.le).trans hle₁), hd0,
    h.contMDiff.sumElim h'.contMDiff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.injective.sumElim h'.injective fun a b e =>
      disjoint_left.1 hd ⟨a, rfl⟩ ⟨b, e.symm⟩
  · rintro (w | w) hw
    · obtain ⟨h1, h2⟩ := h.isLocalDiffeomorphAt w fun ⟨⟨u, y⟩, hu, e⟩ =>
        hw ⟨(u, Sum.inl y), hu, congrArg Sum.inl e⟩
      exact ⟨isLocalDiffeomorphAt_comp_inl_iff.1 h1,
        (Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1 h2⟩
    · obtain ⟨h1, h2⟩ := h'.isLocalDiffeomorphAt w fun ⟨⟨u, y⟩, hu, e⟩ =>
        hw ⟨(u, Sum.inr y), hu, congrArg Sum.inr e⟩
      exact ⟨isLocalDiffeomorphAt_comp_inr_iff.1 h1,
        (Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1 h2⟩
  · obtain ⟨ε, hε, he⟩ := h.outCollar_eq
    obtain ⟨ε', hε', he'⟩ := h'.outCollar_eq
    refine ⟨min ε ε', lt_min hε hε', ?_⟩
    rintro ⟨u, y | y⟩ hu
    · exact he (u, y) (hu.trans_le (min_le_left _ _))
    · exact he' (u, y) (hu.trans_le (min_le_right _ _))
  · rintro ⟨s, y | y⟩ hs
    · have hq : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
          (Prod.map id (Sum.elim id fun _ => y) :
            ℝ × (L.carrier ⊕ L'.carrier) → ℝ × L.carrier) (s, Sum.inl y) :=
        IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s)
          (isLocalDiffeomorphAt_sumElim_id_const y y)
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hq.comp _ _ (h.isLocalDiffeomorphAt_bicollar (s, y) (hl (p := (s, y)) hs))) ?_
      filter_upwards [(isOpen_range_inl.preimage continuous_snd).mem_nhds
        (show ((s, Sum.inl y) : ℝ × (L.carrier ⊕ L'.carrier)) ∈ _ from mem_range_self y)]
        with q hq
      obtain ⟨q₁, q₂⟩ := q
      obtain ⟨z, rfl⟩ := hq
      rfl
    · have hq : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
          (Prod.map id (Sum.elim (fun _ => y) id) :
            ℝ × (L.carrier ⊕ L'.carrier) → ℝ × L'.carrier) (s, Sum.inr y) :=
        IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s)
          (isLocalDiffeomorphAt_sumElim_const_id y y)
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hq.comp _ _ (h'.isLocalDiffeomorphAt_bicollar (s, y) (hr (p := (s, y)) hs))) ?_
      filter_upwards [(isOpen_range_inr.preimage continuous_snd).mem_nhds
        (show ((s, Sum.inr y) : ℝ × (L.carrier ⊕ L'.carrier)) ∈ _ from mem_range_self y)]
        with q hq
      obtain ⟨q₁, q₂⟩ := q
      obtain ⟨z, rfl⟩ := hq
      rfl
  · rintro ⟨s, y | y⟩ hs
    · have hq : (lineOrientation.prod (L.orientation.sum L'.orientation)).PreservesAt
          (lineOrientation.prod L.orientation)
          (Prod.map id (Sum.elim id fun _ => y) :
            ℝ × (L.carrier ⊕ L'.carrier) → ℝ × L.carrier) (s, Sum.inl y) :=
        Orientation.PreservesAt.prodMap (Orientation.preservesAt_id _ s)
          ((Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1 (Orientation.preservesAt_id _ y))
          mdifferentiableAt_id
          ((isLocalDiffeomorphAt_sumElim_id_const (n := ∞) y y).mdifferentiableAt (by simp))
      refine (Orientation.PreservesAt.comp (g := β)
        (f := (Prod.map id (Sum.elim id fun _ => y) :
            ℝ × (L.carrier ⊕ L'.carrier) → ℝ × L.carrier)) (x := (s, Sum.inl y))
        (h.preservesAt_bicollar (s, y) (hl (p := (s, y)) hs)) hq
        ((h.isLocalDiffeomorphAt_bicollar (s, y) (hl (p := (s, y)) hs)).mdifferentiableAt
          (by simp)) (mdifferentiableAt_id.prodMap
          ((isLocalDiffeomorphAt_sumElim_id_const (n := ∞) y y).mdifferentiableAt (by simp))))
        |>.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_range_inl.preimage continuous_snd).mem_nhds
        (show ((s, Sum.inl y) : ℝ × (L.carrier ⊕ L'.carrier)) ∈ _ from mem_range_self y)]
        with q hq
      obtain ⟨q₁, q₂⟩ := q
      obtain ⟨z, rfl⟩ := hq
      rfl
    · have hq : (lineOrientation.prod (L.orientation.sum L'.orientation)).PreservesAt
          (lineOrientation.prod L'.orientation)
          (Prod.map id (Sum.elim (fun _ => y) id) :
            ℝ × (L.carrier ⊕ L'.carrier) → ℝ × L'.carrier) (s, Sum.inr y) :=
        Orientation.PreservesAt.prodMap (Orientation.preservesAt_id _ s)
          ((Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1 (Orientation.preservesAt_id _ y))
          mdifferentiableAt_id
          ((isLocalDiffeomorphAt_sumElim_const_id (n := ∞) y y).mdifferentiableAt (by simp))
      refine (Orientation.PreservesAt.comp (g := β')
        (f := (Prod.map id (Sum.elim (fun _ => y) id) :
            ℝ × (L.carrier ⊕ L'.carrier) → ℝ × L'.carrier)) (x := (s, Sum.inr y))
        (h'.preservesAt_bicollar (s, y) (hr (p := (s, y)) hs)) hq
        ((h'.isLocalDiffeomorphAt_bicollar (s, y) (hr (p := (s, y)) hs)).mdifferentiableAt
          (by simp)) (mdifferentiableAt_id.prodMap
          ((isLocalDiffeomorphAt_sumElim_const_id (n := ∞) y y).mdifferentiableAt (by simp))))
        |>.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_range_inr.preimage continuous_snd).mem_nhds
        (show ((s, Sum.inr y) : ℝ × (L.carrier ⊕ L'.carrier)) ∈ _ from mem_range_self y)]
        with q hq
      obtain ⟨q₁, q₂⟩ := q
      obtain ⟨z, rfl⟩ := hq
      rfl
  · rintro ⟨s, y | y⟩ hs ⟨s', y' | y'⟩ hs' e
    · cases h.injOn_bicollar (hl (p := (s, y)) hs) (hl (p := (s', y')) hs') e
      rfl
    · exact absurd e (hmix s s' y y' hs hs')
    · exact absurd e.symm (hmix s' s y' y hs' hs)
    · cases h'.injOn_bicollar (hr (p := (s, y)) hs) (hr (p := (s', y')) hs') e
      rfl
  · rintro ⟨s, y | y⟩ hs
    · refine (?_ : _ ↔ β (s, y) ∈ range j).trans (h.mem_range_iff (s, y) (hl (p := (s, y)) hs))
      show β (s, y) ∈ range (Sum.elim j j') ↔ _
      rw [show range (Sum.elim j j') = range j ∪ range j' from Sum.elim_range j j']
      exact or_iff_left fun h2 => hav₂ (s, y) (LT.lt.trans_le hs (min_le_left _ _)) (Or.inr h2)
    · refine (?_ : _ ↔ β' (s, y) ∈ range j').trans
        (h'.mem_range_iff (s, y) (hr (p := (s, y)) hs))
      show β' (s, y) ∈ range (Sum.elim j j') ↔ _
      rw [show range (Sum.elim j j') = range j ∪ range j' from Sum.elim_range j j']
      exact or_iff_right fun h2 => hav₁ (s, y)
        ((LT.lt.trans_le hs (min_le_right _ _)).trans (half_lt_self hd₁)) h2
  · intro y
    rintro ⟨w | w, e⟩
    · exact h.outEnd_notMem y ⟨w, e⟩
    · exact h'.outEnd_notMem y ⟨w, e⟩

/-- A point of the region is off the middle of the bicollar unless it is on the outgoing end. -/
theorem apply_mem_middle_iff (w : E.carrier) :
    j w ∈ β '' {p | p.1 = 0} ↔ w ∈ E.outCollar '' {p | p.1.1 0 = 0} := by
  rw [mem_image_halfLine_zero_iff]
  constructor
  · rintro ⟨⟨s, y⟩, (rfl : s = 0), e⟩
    exact ⟨y, h.injective (e.symm.trans (h.apply_outEnd y).symm)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(0, y), rfl, (h.apply_outEnd y).symm⟩

end IsEmbeddedRegion

/-- A region which contains the incoming collar of the bordism splits it: the complement is a
bordism whose incoming collar is the upper half of the bicollar. -/
theorem IsEmbeddedRegion.exists_complement {V : BordismB M N} {E : BordismB M L}
    {j : E.carrier → V.carrier} {β : ℝ × L.carrier → V.carrier} {δ : ℝ}
    (h : IsEmbeddedRegion V E j β δ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      j (E.inCollar p) = V.inCollar p) :
    ∃ (C : BordismB L N) (j₂ : C.carrier → V.carrier),
      BordismB.IsGluing E C V j j₂ ∧ ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ ∧
      range j₂ = (range j)ᶜ ∪ β '' {p | p.1 = 0} ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
        j₂ (C.inCollar p) = β (p.1.1 0, p.2) := by
  obtain ⟨εi, hεi, hin⟩ := hin
  set Z : Set V.carrier := β '' {p | p.1 = 0}
  have hz : ∀ {p : ℝ × L.carrier}, p.1 = 0 → |p.1| < δ := fun hp => by
    rw [hp, abs_zero]
    exact h.delta_pos
  have hZsub : Z ⊆ range j := by
    rintro _ ⟨p, hp, rfl⟩
    exact (h.mem_range_iff p (hz hp)).2 (le_of_eq hp)
  set P : Set V.carrier := (range j)ᶜ ∪ Z
  have hPc : Pᶜ = j '' (E.outCollar '' {p | p.1.1 0 = 0})ᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨w, rfl⟩ := not_not.1 fun hn => hx (Or.inl hn)
      exact ⟨w, fun hw => hx (Or.inr ((h.apply_mem_middle_iff w).2 hw)), rfl⟩
    · rintro ⟨w, hw, rfl⟩ (hn | hn)
      · exact hn ⟨w, rfl⟩
      · exact hw ((h.apply_mem_middle_iff w).1 hn)
  have hclosed : IsClosed (E.outCollar '' {p | p.1.1 0 = 0}) := by
    rw [show E.outCollar '' {p | p.1.1 0 = 0} = range E.outEnd from Set.ext fun w =>
      (mem_image_halfLine_zero_iff _ w).trans (exists_congr fun y => eq_comm)]
    exact (_root_.isCompact_range E.outEnd.continuous).isClosed
  have hP : IsClosed P := by
    rw [← isOpen_compl_iff, hPc, isOpen_iff_mem_nhds]
    rintro _ ⟨w, hw, rfl⟩
    exact image_mem_nhds_of_isLocalDiffeomorphAt (h.isLocalDiffeomorphAt w hw).1
      (hclosed.isOpen_compl.mem_nhds hw)
  have hβP : ∀ p : ℝ × L.carrier, |p.1| < δ → (β p ∈ P ↔ 0 ≤ p.1) := fun p hp => by
    refine ⟨?_, fun hp0 => ?_⟩
    · rintro (hn | ⟨q, hq, e⟩)
      · exact le_of_lt (not_le.1 fun hle => hn ((h.mem_range_iff p hp).2 hle))
      · rw [← h.injOn_bicollar (hz hq) hp e]
        exact le_of_eq (Eq.symm hq)
    · rcases hp0.eq_or_lt with h0 | h0
      · exact Or.inr ⟨p, h0.symm, rfl⟩
      · exact Or.inl fun hr => not_le.2 h0 ((h.mem_range_iff p hp).1 hr)
  have hfr : frontier P ⊆ β '' {p | p.1 = 0} := fun x hx => by
    rw [hP.frontier_eq] at hx
    exact hx.1.resolve_left fun hn => hx.2 (interior_maximal subset_union_left
      h.isCompact_range.isClosed.isOpen_compl hn)
  obtain ⟨g, hg, hgP, hgβ, hgcov⟩ :=
    exists_continuous_height L β P h.delta_pos hP h.isLocalDiffeomorphAt_bicollar h.injOn_bicollar
      hβP hfr
  have hδ2 : 0 < δ / 2 := half_pos h.delta_pos
  have hg0 : ∀ x, g x = 0 ↔ x ∈ Z := fun x => by
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := hgcov x (by rw [hx, abs_zero]; exact hδ2)
      exact ⟨p, (hgβ p hp).symm.trans hx, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hgβ p (by rw [show p.1 = 0 from hp, abs_zero]; exact hδ2)).trans hp
  have hgneg : ∀ x, g x < 0 ↔ x ∉ P := fun x => by
    rw [← hgP]
    exact not_le.symm
  have hgE : ∀ y, g (V.inEnd y) < 0 := fun y => by
    have hy : j (E.inCollar (halfLineMk 0, y)) = V.inEnd y := hin _ (by
      rw [show (halfLineMk 0).1 0 = 0 from halfLineCoord_mk_of_nonneg le_rfl]
      exact hεi)
    rw [← hy, hgneg, ← mem_compl_iff, hPc]
    refine mem_image_of_mem j fun hmem => ?_
    obtain ⟨z, hz⟩ := (mem_image_halfLine_zero_iff _ _).1 hmem
    exact E.inCollar_ne_outCollar _ _ hz
  have hgN : ∀ y, 0 < g (V.outEnd y) := fun y => by
    have h1 : (0 : ℝ) ≤ g (V.outEnd y) := by
      show V.outEnd y ∈ {x | 0 ≤ g x}
      rw [hgP]
      exact Or.inl (h.outEnd_notMem y)
    exact h1.lt_of_ne fun e => h.outEnd_notMem y (hZsub ((hg0 _).1 e.symm))
  obtain ⟨d₁, hd₁, hd₁'⟩ : ∃ d > (0 : ℝ), ∀ y, g (V.inEnd y) < -d := by
    obtain hM | hM := isEmpty_or_nonempty M.carrier
    · exact ⟨1, one_pos, fun y => hM.elim y⟩
    · obtain ⟨y₀, hy₀⟩ := Continuous.exists_forall_ge' (hg.comp V.inEnd.continuous) hM.some
        (by simp)
      exact ⟨-g (V.inEnd y₀) / 2, by linarith [hgE y₀], fun y => by
        have : g (V.inEnd y) ≤ g (V.inEnd y₀) := hy₀ y
        linarith [hgE y₀]⟩
  obtain ⟨d₂, hd₂, hd₂'⟩ : ∃ d > (0 : ℝ), ∀ y, d < g (V.outEnd y) := by
    obtain hN | hN := isEmpty_or_nonempty N.carrier
    · exact ⟨1, one_pos, fun y => hN.elim y⟩
    · obtain ⟨y₀, hy₀⟩ := Continuous.exists_forall_le' (hg.comp V.outEnd.continuous) hN.some
        (by simp)
      exact ⟨g (V.outEnd y₀) / 2, half_pos (hgN y₀), fun y =>
        (half_lt_self (hgN y₀)).trans_le (hy₀ y)⟩
  set d : ℝ := min (δ / 2) (min d₁ d₂)
  have hd : 0 < d := lt_min hδ2 (lt_min hd₁ hd₂)
  have hdδ : ∀ {s : ℝ}, |s| < d → |s| < δ / 2 := fun hs => hs.trans_le (min_le_left _ _)
  have hdδ' : ∀ {s : ℝ}, |s| < d → |s| < δ := fun hs =>
    (hdδ hs).trans (half_lt_self h.delta_pos)
  obtain ⟨ε₁, hε₁, hin'⟩ := exists_forall_halfLineCoord_lt_mem
    ((isOpen_Iio (a := -d)).preimage (hg.comp V.isLocalDiffeomorph_inCollar.contMDiff.continuous))
    fun y => show g (V.inEnd y) < -d by
      linarith [hd₁' y, (min_le_right (δ / 2) (min d₁ d₂)).trans (min_le_left d₁ d₂)]
  obtain ⟨ε₂, hε₂, hout'⟩ := exists_forall_halfLineCoord_lt_mem
    ((isOpen_Ioi (a := d)).preimage (hg.comp V.isLocalDiffeomorph_outCollar.contMDiff.continuous))
    fun y => show d < g (V.outEnd y) by
      linarith [hd₂' y, (min_le_right (δ / 2) (min d₁ d₂)).trans (min_le_right d₁ d₂)]
  have habs : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < d → |p.1.1 0| < d :=
    fun p hp => by
      rw [abs_of_nonneg (show (0 : ℝ) ≤ p.1.1 0 from halfLineCoord_nonneg p.1)]
      exact hp
  obtain ⟨C, j₂, hj₂, -, hr₂, -, hc₂, -, hglue⟩ := exists_isGluing_of_bicollar V β g hd hg
    (fun p hp => h.isLocalDiffeomorphAt_bicollar p (hdδ' hp))
    (h.injOn_bicollar.mono fun p hp => hdδ' hp)
    (fun p hp => (h.preservesAt_bicollar (p.1.1 0, p.2)
      (hdδ' (habs p hp))).halfCollar
      ((h.isLocalDiffeomorphAt_bicollar (p.1.1 0, p.2)
        (hdδ' (habs p hp))).mdifferentiableAt (by simp)))
    (fun p hp => hgβ p (hdδ hp))
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hgcov x (hdδ hx)
      exact ⟨p, by rwa [mem_ofPred_eq, ← hgβ p hp], rfl⟩)
    ⟨ε₁, hε₁, fun p hp => le_of_lt (hin' p hp)⟩ ⟨ε₂, hε₂, fun p hp => le_of_lt (hout' p hp)⟩
  refine ⟨C, j₂, hglue E j h.contMDiff.continuous h.injective ?_ h.isLocalDiffeomorphAt
    h.outCollar_eq ⟨εi, hεi, hin⟩, hj₂, by rw [hr₂, hgP], hc₂⟩
  ext x
  constructor
  · intro hx
    by_cases hP' : x ∈ P
    · exact le_of_eq ((hg0 x).2 (hP'.resolve_left fun hn => hn hx))
    · exact le_of_lt ((hgneg x).2 hP')
  · intro hx
    rcases (show g x ≤ 0 from hx).eq_or_lt with h0 | h0
    · exact hZsub ((hg0 x).1 h0)
    · exact not_not.1 fun hn => (hgneg x).1 h0 (Or.inl hn)

end FieldTheoryResults.RTDefect

end
