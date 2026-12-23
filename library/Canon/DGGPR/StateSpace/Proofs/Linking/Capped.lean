/-
Figures with a finger over the outgoing end, and the operation of capping the legs.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Factor
import Canon.DGGPR.StateSpace.Proofs.Linking.WindowSqueeze

/-!
# Capping the legs in a figure

A decorated cobordism to the surface under a finger, straight near its end, and its gluing with
the cap are compared through their figures alone: below height `1` the two ribbons over the
marked points under the legs are replaced by the arch.  The operation commutes with
diffeomorphisms which respect the collar over the plane of the site and with the operation at a
site with a disjoint plane.

## Main definitions

* `FieldTheoryResults.DGGPR.MatchesBelow`: what a figure is below a height of the collar.
* `FieldTheoryResults.DGGPR.straightRibbons`, `FieldTheoryResults.DGGPR.cleanRibbons`: the two patterns.
* `FieldTheoryResults.DGGPR.capped`: capping the legs.

## Main results

* `FieldTheoryResults.DGGPR.map_capped`, `FieldTheoryResults.DGGPR.capped_comm`.
* `FieldTheoryResults.DGGPR.matchesBelow_capped`: capped straight legs are a finger.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold DGGPR DGGPR.Finger

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] {R S : DecoratedSurface C}
  {W : BordismB R.surface S.surface}

/-- The part of the outgoing collar below a height. -/
abbrev collarBelow {F G : ClosedOrientedManifold 2} (W : BordismB F G) (L : ℝ) : Set W.carrier :=
  W.outCollar '' {q | halfLineCoord q.1 < L}

/-- Below the height `L` of the outgoing collar a figure consists of `P`, without coupons. -/
def MatchesBelow (W : BordismB R.surface S.surface) (Φ : BordismFigure C W.carrier) (L : ℝ)
    (P : Set (Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) :
    Prop :=
  {z ∈ Φ.1 | z.1 ∈ collarBelow W L} = P ∧ ∀ w ∈ Φ.2, Disjoint (range w.1) (collarBelow W L)

/-- The straight ribbons below height `L` over marked points. -/
def straightRibbons (W : BordismB R.surface S.surface) (P : Set (MarkedPoint C S.surface))
    (L : ℝ) :
    Set (Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  ribbonsOver (collarLine W.outCollar true) P {v | -outward true * v ∈ Ioo 0 L}

/-- The straight ribbons and the arch of a site below height `L`. -/
def cleanRibbons (σ : Site S) (W : BordismB R.surface S.surface) (L : ℝ) :
    Set (Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  straightRibbons W S.marks L ∪ archBand (σ.outWindow W) σ.spot.colour {b | arch b 2 < L}

omit [Category.{v} C] in
/-- A point of straight ribbons. -/
theorem fst_of_mem_straightRibbons {P : Set (MarkedPoint C S.surface)} {L : ℝ}
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ straightRibbons W P L) :
    ∃ m ∈ P, ∃ t ∈ Ioo (0 : ℝ) L, z.1 = W.outCollar (halfLineMk t, m.pt) := by
  obtain ⟨m, hm, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 hz
  refine ⟨m, hm, -outward true * v, hv, ?_⟩
  rw [fst_of_mem_coreFigure hzv]
  rfl

omit [Category.{v} C] in
/-- Straight ribbons below a smaller height. -/
theorem sep_straightRibbons {P : Set (MarkedPoint C S.surface)} {L L' : ℝ} (h : L' ≤ L) :
    {z ∈ straightRibbons W P L | z.1 ∈ collarBelow W L'} = straightRibbons W P L' := by
  rw [straightRibbons, sep_ribbonsOver (J := {v : ℝ | -outward true * v < L'}) fun p _ v hv => ?_]
  · refine congrArg (ribbonsOver _ P) (Set.ext fun v => ?_)
    exact ⟨fun hv => ⟨hv.1.1, hv.2⟩, fun hv => ⟨⟨hv.1, hv.2.trans_le h⟩, hv.2⟩⟩
  · rw [collarLine, collarBelow, W.injective_outCollar.mem_set_image, mem_ofPred_eq,
      halfLineCoord_mk_of_nonneg (show 0 ≤ -outward true * v from hv.1.le)]
    rfl

omit [Category.{v} C] in
/-- The arch in a window is at the height of the arch. -/
theorem outWindow_arch_mem_iff (σ : Site S) {b L : ℝ} :
    σ.outWindow W (arch b) ∈ collarBelow W L ↔ arch b 2 < L :=
  σ.outWindow_mem_iff (le_trans (by norm_num) (two_thirds_le_arch_height b))

omit [Category.{v} C] in
/-- The arch below a smaller height. -/
theorem sep_archBand (σ : Site S) (G : C) {L L' : ℝ} (h : L' ≤ L) :
    {z ∈ archBand (σ.outWindow W) G {b | arch b 2 < L} | z.1 ∈ collarBelow W L'} =
      archBand (σ.outWindow W) G {b | arch b 2 < L'} := by
  ext z
  constructor
  · rintro ⟨⟨b, -, r⟩, hz⟩
    refine ⟨b, ?_, r⟩
    obtain ⟨α, -, β, -, γ, rfl⟩ := r
    exact (outWindow_arch_mem_iff σ).1 hz
  · rintro ⟨b, hb, r⟩
    refine ⟨⟨b, lt_of_lt_of_le hb h, r⟩, ?_⟩
    obtain ⟨α, -, β, -, γ, rfl⟩ := r
    exact (outWindow_arch_mem_iff σ).2 hb

namespace MatchesBelow

variable {Φ Φ' : BordismFigure C W.carrier} {L : ℝ}
  {P : Set (Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)}

/-- A pattern below a height cuts down to a smaller height. -/
theorem restrict (hΦ : MatchesBelow W Φ L P) {L' : ℝ} (h : L' ≤ L) :
    MatchesBelow W Φ L' {z ∈ P | z.1 ∈ collarBelow W L'} := by
  have hsub : collarBelow W L' ⊆ collarBelow W L := image_mono fun q hq => lt_of_lt_of_le hq h
  refine ⟨?_, fun w hw => (hΦ.2 w hw).mono_right hsub⟩
  rw [← hΦ.1]
  ext z
  exact ⟨fun hz => ⟨⟨hz.1, hsub hz.2⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩

/-- Straight figures are straight below smaller heights. -/
theorem straight_mono {M : Set (MarkedPoint C S.surface)}
    (hΦ : MatchesBelow W Φ L (straightRibbons W M L)) {L' : ℝ} (h : L' ≤ L) :
    MatchesBelow W Φ L' (straightRibbons W M L') := by
  rw [← sep_straightRibbons (W := W) (P := M) h]
  exact hΦ.restrict h

/-- Figures with a finger have it below smaller heights. -/
theorem clean_mono {σ : Site S} (hΦ : MatchesBelow W Φ L (cleanRibbons σ W L)) {L' : ℝ}
    (h : L' ≤ L) : MatchesBelow W Φ L' (cleanRibbons σ W L') := by
  have e : {z ∈ cleanRibbons σ W L | z.1 ∈ collarBelow W L'} = cleanRibbons σ W L' := by
    rw [cleanRibbons, cleanRibbons, ← sep_straightRibbons (W := W) (P := S.marks) h,
      ← sep_archBand σ σ.spot.colour h]
    exact Set.ext fun z => or_and_right
  rw [← e]
  exact hΦ.restrict h

end MatchesBelow

variable [MonoidalCategory C] [RightRigidCategory C]

/-- A graph straight below a height has the straight figure there. -/
theorem matchesBelow_of_isStraightBelow {G : CobordismGraph (S := R) (S' := S) W} {L : ℝ}
    (h : G.IsStraightBelow W.outCollar true S.marks L) :
    MatchesBelow W G.figure L (straightRibbons W S.marks L) :=
  h.2

/-- The points of a graph in a collar whose figure there is known. -/
theorem mem_support_of_matchesBelow {G : CobordismGraph (S := R) (S' := S) W} {L : ℝ}
    {P : Set (Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)}
    (h : MatchesBelow W G.figure L P) {q : EuclideanHalfSpace 1 × S.surface.carrier}
    (hq : halfLineCoord q.1 < L) :
    W.outCollar q ∈ G.support ↔
      W.outCollar q ∈ Sigma.fst '' P ∨ halfLineCoord q.1 = 0 ∧ q.2 ∈ MarkedPoint.pt '' S.marks := by
  have hqU : W.outCollar q ∈ collarBelow W L := mem_image_of_mem _ hq
  constructor
  · intro hx
    unfold CobordismGraph.support at hx
    rw [G.iUnion_chart_image_support_eq] at hx
    rcases hx with ((⟨z, hz, he⟩ | hc) | ⟨y, -, he⟩) | ⟨y, hy, he⟩
    · exact Or.inl ⟨z, h.1.subset ⟨hz, (show z.1 ∈ _ from he ▸ hqU)⟩, he⟩
    · obtain ⟨w, hw, hw'⟩ := mem_iUnion₂.1 hc
      exact absurd hqU (Set.disjoint_left.1 (h.2 w hw) hw')
    · exact absurd he (W.inCollar_ne_outCollar _ _)
    · obtain rfl := W.injective_outCollar he
      exact Or.inr ⟨halfLineCoord_mk_of_nonneg le_rfl, hy⟩
  · rintro (⟨z, hz, he⟩ | ⟨h0, hy⟩)
    · exact he ▸ (G.fst_mem_of_mem_figure (h.1.ge hz).1).1
    · refine Or.inr ⟨q.2, hy, congrArg W.outCollar (Prod.ext ?_ rfl)⟩
      rw [← halfLineMk_coord q.1, h0]

/-- A graph with a straight figure below a height is straight there. -/
theorem isStraightBelow_of_matchesBelow {G : CobordismGraph (S := R) (S' := S) W} {L : ℝ}
    (h : MatchesBelow W G.figure L (straightRibbons W S.marks L)) :
    G.IsStraightBelow W.outCollar true S.marks L := by
  refine ⟨fun q hq => ?_, h⟩
  rw [mem_support_of_matchesBelow h hq]
  constructor
  · rintro (⟨z, hz, he⟩ | ⟨-, hy⟩)
    · obtain ⟨m, hm, t, -, ht⟩ := fst_of_mem_straightRibbons hz
      exact ⟨m, hm, congrArg Prod.snd (W.injective_outCollar (ht.symm.trans he))⟩
    · exact hy
  · rintro ⟨m, hm, he⟩
    rcases (halfLineCoord_nonneg q.1).eq_or_lt with h0 | h0
    · exact Or.inr ⟨h0.symm, m, hm, he⟩
    · obtain ⟨z, hz⟩ := coreFigure_nonempty (collarLine W.outCollar true) m (-halfLineCoord q.1)
      refine Or.inl ⟨z, mem_ribbonsOver_iff.2 ⟨m, hm, _, by simpa [outward] using ⟨h0, hq⟩, hz⟩, ?_⟩
      rw [fst_of_mem_coreFigure hz, collarLine]
      simp [outward, he]

section Capped

omit [MonoidalCategory C] [RightRigidCategory C]

variable (σ : Site S) (W)

/-- The two lines under the legs below height `1`. -/
def legsBelow : Set W.carrier :=
  W.outCollar '' {q | halfLineCoord q.1 < 1 ∧ ∃ top, q.2 = (σ.mark top).pt}

/-- **Capping the legs**: below height `1` the ribbons under the legs are replaced by the arch. -/
def capped (Φ : BordismFigure C W.carrier) : BordismFigure C W.carrier :=
  ({z ∈ Φ.1 | z.1 ∉ legsBelow W σ} ∪ archBand (σ.outWindow W) σ.spot.colour {b | arch b 2 < 1},
    Φ.2)

variable {W}

/-- Sites with one plane and one colour cap alike, whatever the marked points. -/
theorem capped_congr {m : Set (MarkedPoint C S.surface)} {hm : m.Finite}
    {hi : InjOn MarkedPoint.pt m}
    (τ : Site (⟨S.toExtendedSurface, m, hm, hi⟩ : DecoratedSurface C))
    (hplane : ∀ a, τ.plane a = σ.plane a) (hcol : τ.spot.colour = σ.spot.colour)
    (Φ : BordismFigure C W.carrier) :
    capped (S := ⟨S.toExtendedSurface, m, hm, hi⟩) W τ Φ = capped W σ Φ := by
  have hwin : τ.outWindow W = σ.outWindow W := funext fun p =>
    congrArg (fun y => W.outCollar (halfLineMk (p 2), y)) (hplane (planePart p))
  have hlegs : legsBelow (S := ⟨S.toExtendedSurface, m, hm, hi⟩) W τ = legsBelow W σ := by
    refine congrArg (W.outCollar '' ·) (Set.ext fun q => and_congr_right fun _ =>
      exists_congr fun top => ?_)
    show q.2 = τ.plane _ ↔ q.2 = σ.plane _
    rw [hplane]
  unfold capped
  rw [hwin, hlegs, hcol]

omit [Category.{v} C] in
/-- The plane does not reach the marked points, so their lines miss the lines under the legs. -/
theorem notMem_legsBelow_of_mem_marks {m : MarkedPoint C S.surface} (hm : m ∈ S.marks)
    (a : EuclideanHalfSpace 1) : W.outCollar (a, m.pt) ∉ legsBelow W σ := by
  rintro ⟨q, ⟨-, top, hq⟩, e⟩
  obtain rfl := W.injective_outCollar e
  exact σ.plane_ne hm _ hq.symm

omit [Category.{v} C] in
/-- A point of the lines under the legs below height `1` is in the collar there. -/
theorem legsBelow_subset {L : ℝ} (hL : 1 ≤ L) : legsBelow W σ ⊆ collarBelow W L :=
  image_mono fun _ hq => lt_of_lt_of_le hq.1 hL

/-- **Capping commutes with maps which respect the collar over the plane of the site.** -/
theorem map_capped {W' : BordismB R.surface S.surface}
    (G : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier) {U : Set S.surface.carrier}
    (hplane : range σ.plane ⊆ U)
    (hG : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < 2 → q.2 ∈ U →
      G (W.outCollar q) = W'.outCollar q)
    (Φ : BordismFigure C W.carrier) :
    (capped W σ Φ).map G = capped W' σ (Φ.map G) := by
  have hlegs : ∀ x, G x ∈ legsBelow W' σ ↔ x ∈ legsBelow W σ := fun x => by
    constructor
    · rintro ⟨q, ⟨hq1, top, hq2⟩, e⟩
      refine ⟨q, ⟨hq1, top, hq2⟩, G.injective ?_⟩
      show G (W.outCollar q) = G x
      rw [hG q (hq1.trans (by norm_num)) (hq2 ▸ hplane ⟨_, rfl⟩), e]
    · rintro ⟨q, ⟨hq1, top, hq2⟩, rfl⟩
      exact ⟨q, ⟨hq1, top, hq2⟩, (hG q (hq1.trans (by norm_num)) (hq2 ▸ hplane ⟨_, rfl⟩)).symm⟩
  refine Prod.ext ?_ rfl
  show (fun z => _) '' ({z ∈ Φ.1 | z.1 ∉ legsBelow W σ} ∪ _) = _
  rw [image_union, image_archBand (Ψ' := σ.outWindow W') σ.spot.colour
    (fun b _ => ((σ.isLocalDiffeomorphAt_outWindow W (lt_of_lt_of_le (by norm_num)
      (two_thirds_le_arch_height b))).1).mdifferentiableAt (by simp))
    (fun b _ => G.mdifferentiable (by simp) _) fun b hb => ?_]
  · refine congrArg (· ∪ _) (Set.ext fun z => ?_)
    constructor
    · rintro ⟨z₀, ⟨hz₀, hn⟩, rfl⟩
      exact ⟨⟨z₀, hz₀, rfl⟩, fun hm => hn ((hlegs _).1 hm)⟩
    · rintro ⟨⟨z₀, hz₀, rfl⟩, hn⟩
      exact ⟨z₀, ⟨hz₀, fun hm => hn ((hlegs _).2 hm)⟩, rfl⟩
  · filter_upwards [(isOpen_Iio.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds
      (show arch b 2 < 1 from hb)] with p hp
    exact hG _ (by
      rw [halfLineCoord_mk]
      exact max_lt (lt_trans (show p 2 < 1 from hp) (by norm_num)) (by norm_num)) (hplane ⟨_, rfl⟩)

/-- **Cappings at sites with disjoint planes commute.** -/
theorem capped_comm (τ : Site S) (hd : ∀ a a', σ.plane a ≠ τ.plane a')
    (Φ : BordismFigure C W.carrier) :
    capped W σ (capped W τ Φ) = capped W τ (capped W σ Φ) := by
  have hne : ∀ (ρ ρ' : Site S), (∀ a a', ρ.plane a ≠ ρ'.plane a') →
      ∀ z ∈ archBand (ρ'.outWindow W) ρ'.spot.colour {b | arch b 2 < 1},
        z.1 ∉ legsBelow W ρ := fun ρ ρ' h z hz => by
    obtain ⟨b, -, hzb, -⟩ := fst_of_mem_archBand hz
    rintro ⟨q, ⟨-, top, hq⟩, e⟩
    obtain rfl := W.injective_outCollar (e.trans hzb)
    exact h _ _ hq.symm
  have h1 := hne σ τ hd
  have h2 := hne τ σ fun a a' e => hd a' a e.symm
  refine Prod.ext ?_ rfl
  ext z
  simp only [capped, mem_union, mem_ofPred_eq]
  constructor
  · rintro (⟨⟨hz, hτ⟩ | hz, hσ⟩ | hz)
    exacts [Or.inl ⟨Or.inl ⟨hz, hσ⟩, hτ⟩, Or.inr hz, Or.inl ⟨Or.inr hz, h2 z hz⟩]
  · rintro (⟨⟨hz, hσ⟩ | hz, hτ⟩ | hz)
    exacts [Or.inl ⟨Or.inl ⟨hz, hτ⟩, hσ⟩, Or.inr hz, Or.inl ⟨Or.inr hz, h1 z hz⟩]

omit [Category.{v} C] in
/-- From height `24 / 25` up to `longTop` the arch runs along the legs. -/
theorem exists_legRange {b : ℝ} (h₁ : 24 / 25 ≤ arch b 2) (h₂ : arch b 2 < longTop) :
    ∃ top, b ∈ legRange top := by
  rw [arch_apply_two] at h₁ h₂
  have h : (1 + b ^ 2) / 2 < 9 / 10 := strictMono_rise.lt_iff_lt.1 h₂
  have h' : 18 / 25 ≤ (1 + b ^ 2) / 2 := strictMono_rise.le_iff_le.1 (by
    rw [rise_of_mem ⟨by norm_num, by norm_num⟩]
    linarith)
  rcases le_or_gt 0 b with hb | hb
  · exact ⟨true, by simp only [legRange, outward, if_true, one_mul]
                    exact ⟨by nlinarith, by nlinarith⟩⟩
  · exact ⟨false, by simp only [legRange, outward, Bool.false_eq_true, if_false, neg_one_mul]
                     exact ⟨by nlinarith, by nlinarith⟩⟩

omit [Category.{v} C] in
/-- From height `24 / 25` on the arch is the straight ribbons under the legs. -/
theorem archBand_feet {J : Set ℝ} (hJ : J ⊆ Ico (24 / 25) longTop) :
    archBand (σ.outWindow W) σ.spot.colour {b | arch b 2 ∈ J} =
      ribbonsOver (collarLine W.outCollar true) (range σ.mark)
        {v | -outward true * v ∈ J} := by
  ext z
  rw [mem_ribbonsOver_iff]
  constructor
  · rintro ⟨b, hb, hz⟩
    obtain ⟨top, htop⟩ := exists_legRange (hJ hb).1 (hJ hb).2
    refine ⟨_, mem_range_self top, -arch b 2, ?_, (σ.archBand_leg W htop).subset ⟨b, rfl, hz⟩⟩
    simpa [outward] using (show arch b 2 ∈ J from hb)
  · rintro ⟨_, ⟨top, rfl⟩, v, hv, hz⟩
    have hv' : -v ∈ J := by simpa [outward] using hv
    obtain ⟨t, ht, e⟩ : ∃ t ∈ Icc (18 / 25 : ℝ) (9 / 10), rise t = -v :=
      intermediate_value_Icc (by norm_num) rise.continuous.continuousOn
        ⟨by rw [rise_of_mem ⟨by norm_num, by norm_num⟩]; linarith [(hJ hv').1], (hJ hv').2.le⟩
    have ht' : t < 9 / 10 := strictMono_rise.lt_iff_lt.1 (e.trans_lt (hJ hv').2)
    have h2 : outward top * outward top = 1 := outward_mul_outward top
    set b := outward top * √(2 * t - 1)
    have hb2 : b ^ 2 = 2 * t - 1 := by
      rw [mul_pow, sq (outward top), h2, one_mul, Real.sq_sqrt (by linarith [ht.1])]
    have htop : b ∈ legRange top := by
      show outward top * (outward top * √(2 * t - 1)) ∈ Ioo (13 / 20 : ℝ) (9 / 10)
      rw [← mul_assoc, h2, one_mul]
      have h0 := Real.sqrt_nonneg (2 * t - 1)
      have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * t - 1 by linarith [ht.1])
      exact ⟨by nlinarith [ht.1], by nlinarith⟩
    have hh : arch b 2 = -v := by
      rw [arch_apply_two, hb2, show (1 + (2 * t - 1)) / 2 = t by ring, e]
    obtain ⟨b', hb', r⟩ := (σ.archBand_leg W htop).ge
      (show z ∈ coreFigure (collarLine W.outCollar true) (σ.mark top) (-arch b 2) by
        rwa [hh, neg_neg])
    rw [mem_singleton_iff] at hb'
    subst b'
    exact ⟨b, show arch b 2 ∈ J from hh ▸ hv', r⟩

/-- **Capped straight legs are a finger.** -/
theorem matchesBelow_capped {Φ : BordismFigure C W.carrier} {L : ℝ} (hL1 : 1 ≤ L)
    (hL : L ≤ longTop) (hΦ : MatchesBelow W Φ L (straightRibbons W σ.surface.marks L)) :
    MatchesBelow W (capped W σ Φ) L (cleanRibbons σ W L) := by
  refine ⟨?_, hΦ.2⟩
  have hsplit : archBand (σ.outWindow W) σ.spot.colour {b | arch b 2 < L} =
      archBand (σ.outWindow W) σ.spot.colour {b | arch b 2 < 1} ∪
        archBand (σ.outWindow W) σ.spot.colour {b | 1 ≤ arch b 2 ∧ arch b 2 < L} := by
    ext z
    constructor
    · rintro ⟨b, hb, r⟩
      rcases lt_or_ge (arch b 2) 1 with h | h
      exacts [Or.inl ⟨b, h, r⟩, Or.inr ⟨b, ⟨h, hb⟩, r⟩]
    · rintro (⟨b, hb, r⟩ | ⟨b, hb, r⟩)
      exacts [⟨b, lt_of_lt_of_le hb hL1, r⟩, ⟨b, hb.2, r⟩]
  rw [cleanRibbons, hsplit, show {b : ℝ | 1 ≤ arch b 2 ∧ arch b 2 < L} =
      {b | arch b 2 ∈ Ico 1 L} from rfl,
    archBand_feet σ (Ico_subset_Ico (by norm_num) hL)]
  ext z
  constructor
  · rintro ⟨⟨hz, hzl⟩ | hz, hzU⟩
    · obtain ⟨m, hm, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 (hΦ.1.subset ⟨hz, hzU⟩)
      rcases σ.mem_marks_surface.1 hm with ⟨top, rfl⟩ | hm
      · refine Or.inr (Or.inr (mem_ribbonsOver_iff.2
          ⟨_, mem_range_self top, v, ⟨not_lt.1 fun h => hzl ?_, hv.2⟩, hzv⟩))
        refine ⟨(halfLineMk (-outward true * v), (σ.mark top).pt), ⟨?_, top, rfl⟩,
          (fst_of_mem_coreFigure hzv).symm⟩
        rwa [halfLineCoord_mk_of_nonneg hv.1.le]
      · exact Or.inl (mem_ribbonsOver_iff.2 ⟨m, hm, v, hv, hzv⟩)
    · exact Or.inr (Or.inl hz)
  · rintro (hz | hz | hz)
    · obtain ⟨m, hm, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 hz
      obtain ⟨hzΦ, hzU⟩ := hΦ.1.ge
        (mem_ribbonsOver_iff.2 ⟨m, σ.mem_marks_surface.2 (Or.inr hm), v, hv, hzv⟩)
      exact ⟨Or.inl ⟨hzΦ, fst_of_mem_coreFigure hzv ▸ notMem_legsBelow_of_mem_marks σ hm _⟩, hzU⟩
    · obtain ⟨b, hb, hzb, -⟩ := fst_of_mem_archBand hz
      exact ⟨Or.inr hz, hzb ▸ (outWindow_arch_mem_iff σ).2 (lt_of_lt_of_le hb hL1)⟩
    · obtain ⟨_, ⟨top, rfl⟩, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 hz
      have hv1 : 1 ≤ -outward true * v := hv.1
      obtain ⟨hzΦ, hzU⟩ := hΦ.1.ge (mem_ribbonsOver_iff.2
        ⟨σ.mark top, σ.mem_marks_surface.2 (Or.inl ⟨top, rfl⟩), v,
          ⟨lt_of_lt_of_le one_pos hv1, hv.2⟩, hzv⟩)
      refine ⟨Or.inl ⟨hzΦ, ?_⟩, hzU⟩
      rintro ⟨q, ⟨hq, -⟩, e⟩
      rw [fst_of_mem_coreFigure hzv, collarLine] at e
      obtain rfl := W.injective_outCollar e
      rw [halfLineCoord_mk_of_nonneg (zero_le_one.trans hv1)] at hq
      exact hq.not_ge hv1

end Capped

end FieldTheoryResults.DGGPR

end
