/-
The sides on which storeys on the turned sockets of first stages lie near one another's sockets.
-/
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Sockets
import Canon.Lemmas.DiscEmbedding.Grope.StoreyCollar

/-!
# Sides of the sockets of first stages

Two turned sockets of first stages come close only at the crossing of the two circles of one
couple, and there their normal coordinates are opposite.  A storey standing on its socket alone is
its collar on the positive side there, so near every other socket it lies on the nonpositive side,
as do the base and the stages.

## Main results

* `DiscEmbedding.exists_socket_sides`: the sides, for any framed circles with opposite crossings.
* `DiscEmbedding.PairedDiscs.exists_turnedSocket_sides`: the same for the turned sockets.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]

/-- The points of a thin tube near a point of its circle form a neighbourhood. -/
private theorem IsTube.image_thin_mem_nhds {C : ℂ × ℂ → M} (hC : IsTube J circlePeriods C) {r : ℝ}
    (hr : 0 < r) (s : ℝ) : C '' {p | |p.1.im| < r ∧ ‖p.2‖ < r} ∈ 𝓝 (C ((s : ℂ), 0)) := by
  obtain ⟨e, he, -, heq⟩ := exists_openPartialHomeomorph isOpen_univ hC.contMDiff.contMDiffOn
    (mem_univ ((s : ℂ), (0 : ℂ))) (hC.bijective_mfderiv _) (hC.mem_interior _)
  have hO : IsOpen {p : ℂ × ℂ | |p.1.im| < r ∧ ‖p.2‖ < r} :=
    (isOpen_lt ((continuous_abs.comp continuous_im).comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  rw [← heq he]
  refine mem_of_superset ((e.isOpen_image_of_subset_source (e.open_source.inter hO)
    inter_subset_left).mem_nhds ⟨_, ⟨he, by simpa using hr, by simpa using hr⟩, rfl⟩) ?_
  rintro _ ⟨p, ⟨hp, hpO⟩, rfl⟩
  exact ⟨p, hpO, (heq hp).symm⟩

/-- **Sides near sockets.**  Framed circles with opposite normal coordinates where two come close,
on which `B` is the zero section, carry sets meeting `B` only in their circles and leaving them on
the positive side.  Near each of the circles `B` and the sets of the others lie on the nonpositive
side. -/
theorem exists_socket_sides {κ : Type*} [Finite κ] {C : κ → ℂ × ℂ → M}
    (hC : ∀ c, IsTube J circlePeriods (C c)) {B : Set M} {S : κ → Set M}
    (hS : ∀ c, IsClosed (S c))
    (hSB : ∀ c, S c ∩ B ⊆ range fun s : ℝ => C c ((s : ℂ), 0))
    (hcollar : ∀ c, ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → C c (z, w) ∈ S c → 0 ≤ w.re)
    (hflat : ∃ r > (0 : ℝ), ∀ c, ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → (C c (z, w) ∈ B ↔ w = 0))
    (hcross : ∃ r > (0 : ℝ), ∀ c d, c ≠ d → ∀ z w z' w' : ℂ, |z.im| < r → ‖w‖ < r → |z'.im| < r →
      ‖w'‖ < r → C c (z, w) = C d (z', w') → w'.re = -w.re) :
    ∃ r > (0 : ℝ), ∀ c z w, |z.im| < r → ‖w‖ < r →
      (C c (z, w) ∈ B → w.re ≤ 0) ∧ ∀ d, d ≠ c → (C c (z, w) ∈ S d → w.re ≤ 0) ∧
        ∀ z' w', |z'.im| < r → ‖w'‖ < r → C c (z, w) = C d (z', w') → 0 < w.re → w'.re ≤ 0 := by
  obtain ⟨r₁, hr₁, hflat⟩ := hflat
  obtain ⟨r₂, hr₂, hcross⟩ := hcross
  choose r₃ hr₃ hcollar using hcollar
  have hside : ∀ c d, d ≠ c → ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r →
      C c (z, w) ∈ S d → w.re ≤ 0 := fun c d hcd => by
    refine (hC c).exists_forall_of_eventually (Q := fun y _ w => y ∈ S d → w.re ≤ 0) fun s => ?_
    have hcont : ContinuousAt (C c) ((s : ℂ), 0) := (hC c).contMDiff.continuous.continuousAt
    by_cases hm : C c ((s : ℂ), 0) ∈ S d
    · obtain ⟨t, ht⟩ := hSB d
        ⟨hm, (hflat c s 0 (by simpa using hr₁) (by simpa using hr₁)).2 rfl⟩
      have h0 := (hC d).image_thin_mem_nhds (lt_min hr₂ (hr₃ d)) t
      rw [show C d ((t : ℂ), 0) = C c ((s : ℂ), 0) from ht] at h0
      have h1 := hcont.preimage_mem_nhds h0
      have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((s : ℂ), 0), |p.1.im| < r₂ ∧ ‖p.2‖ < r₂ :=
        (((by fun_prop : Continuous fun p : ℂ × ℂ => |p.1.im|).tendsto' _ 0 (by simp)).eventually
          (gt_mem_nhds hr₂)).and
        (((by fun_prop : Continuous fun p : ℂ × ℂ => ‖p.2‖).tendsto' _ 0 (by simp)).eventually
          (gt_mem_nhds hr₂))
      filter_upwards [h1, h2] with p hp hp' hpS
      obtain ⟨⟨z', w'⟩, ⟨hz', hw'⟩, he⟩ := hp
      have h3 := hcollar d z' w' (hz'.trans_le (min_le_right _ _))
        (hw'.trans_le (min_le_right _ _)) (by rw [he]; exact hpS)
      rw [hcross c d (Ne.symm hcd) p.1 p.2 z' w' hp'.1 hp'.2 (hz'.trans_le (min_le_left _ _))
        (hw'.trans_le (min_le_left _ _)) he.symm] at h3
      linarith
    · filter_upwards [hcont.preimage_mem_nhds ((hS d).isOpen_compl.mem_nhds hm)] with p hp h
      exact absurd h hp
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ r₁ ∧ r ≤ r₂ ∧ ∀ c d, d ≠ c → ∀ z w : ℂ, |z.im| < r →
      ‖w‖ < r → C c (z, w) ∈ S d → w.re ≤ 0 := by
    refine ((eventually_lt_nhds hr₁).filter_mono nhdsWithin_le_nhds |>.mono fun r hr => hr.le).and
      (((eventually_lt_nhds hr₂).filter_mono nhdsWithin_le_nhds |>.mono fun r hr => hr.le).and
        (eventually_all.2 fun c => eventually_all.2 fun d => ?_))
    by_cases hcd : d = c
    · exact Eventually.of_forall fun r h => absurd hcd h
    obtain ⟨r₀, hr₀, h₀⟩ := hside c d hcd
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hr₀)] with r hr _ z w hz hw
    exact h₀ z w (hz.trans hr) (hw.trans hr)
  obtain ⟨r, ⟨h1, h2, h3⟩, hr⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨r, hr, fun c z w hz hw => ⟨fun hB => ?_, fun d hd => ⟨h3 c d hd z w hz hw,
    fun z' w' hz' hw' he h0 => ?_⟩⟩⟩
  · rw [(hflat c z w (hz.trans_le h1) (hw.trans_le h1)).1 hB]
    simp
  · rw [hcross c d (Ne.symm hd) z w z' w' (hz.trans_le h2) (hw.trans_le h2) (hz'.trans_le h2)
      (hw'.trans_le h2) he]
    linarith

namespace PairedDiscs

variable {ι : Type*} (P : PairedDiscs J M ι) {ε δ : ℝ}

omit [IsManifold J ∞ M] in
/-- The turned sockets of different couples have disjoint circles. -/
private theorem turnedSocket_line_eq (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ)
    (hδr : δ ≤ P.radius) {k k' : {k // k ∈ P.couples}} {s s' : Bool} {j j' : ℤ} {a b : ℝ}
    (he : P.turnedSocket ε δ j s k ((a : ℂ), 0) = P.turnedSocket ε δ j' s' k' ((b : ℂ), 0)) :
    k = k' := by
  cases s <;> cases s' <;> simp [turnedSocket, socket_true, socket_false] at he
  · exact Subtype.ext (P.eq_of_longitude_longitude hε hεr k.2 k'.2 he)
  · exact Subtype.ext (P.eq_of_meridian_longitude hε hεr k'.2 k.2 hδ hδr he.symm).1.symm
  · exact Subtype.ext (P.eq_of_meridian_longitude hε hεr k.2 k'.2 hδ hδr he).1
  · exact Subtype.ext (P.eq_of_meridian_meridian hε (by linarith) k.2 k'.2 hδ hδr he)

omit [IsManifold J ∞ M] in
/-- **The crossing.**  The two turned sockets of a couple come close only at their crossing, with
opposite normal coordinates. -/
private theorem exists_crossing_fibres (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ)
    (hδr : δ ≤ P.radius)
    (hsock : ∀ k s, IsTube J circlePeriods (P.socket ε δ s k) ∧
      ∀ p, P.socket ε δ s k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0)
    (k : {k // k ∈ P.couples}) (j j' : ℤ) [T2Space M] :
    ∃ r > (0 : ℝ), ∀ z w z' w' : ℂ, |z.im| < r → ‖w‖ < r → |z'.im| < r → ‖w'‖ < r →
      P.turnedSocket ε δ j false k (z, w) = P.turnedSocket ε δ j' true k (z', w') → w' = -w := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  obtain ⟨hF, hFline, hFst⟩ := P.turnedSocket_spec (hsock k false) j
  obtain ⟨hT, hTline, hTst⟩ := P.turnedSocket_spec (hsock k true) j'
  have hr1 : P.radius < 1 := by
    linarith [(P.norm_couples k.1 k.2).1, norm_nonneg k.1.1.2, P.halfLength_pos]
  obtain ⟨δ₁, hδ₁, hQ⟩ := hF.exists_forall_of_eventually
    (Q := fun y _ w => ∀ z' w' : ℂ, |z'.im| ≤ 1 → ‖w'‖ ≤ 1 →
      P.turnedSocket ε δ j' true k (z', w') = y → w' = -w) fun x => by
    by_cases hnear : ∃ n : ℤ, |x - n| < δ / 8
    · obtain ⟨n, hn⟩ := hnear
      have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((x : ℂ), 0), |p.1.re - n| < δ / 8 :=
        ((by fun_prop : Continuous fun p : ℂ × ℂ => |p.1.re - n|).tendsto' _ |x - n|
          (by simp)).eventually (gt_mem_nhds hn)
      have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((x : ℂ), 0), |p.1.im| < 1 / 8 :=
        ((by fun_prop : Continuous fun p : ℂ × ℂ => |p.1.im|).tendsto' _ 0
          (by simp)).eventually (gt_mem_nhds (by norm_num))
      filter_upwards [h1, h2] with p hp hp' z' w' _ _ he
      have hphase : bandPhase j p.1.re = 1 := by
        rw [show p.1.re = (p.1.re - n) + n by ring, bandPhase_add_int]
        exact bandPhase_eq_one_of_abs_le j (by linarith)
      obtain ⟨a, ha, -, hare⟩ := P.exists_longitude_eq_meridian hε h16 k.2 hδ hδr
        (z := conj p.1 + ((-n : ℤ) : ℂ)) (w := -p.2) (by
          simpa [← sub_eq_add_neg] using lt_min hp (hp.trans_le (by linarith)))
      have haphase : bandPhase j' a.re = 1 := by
        rw [show a.re = 1 / 2 + (a.re - 1 / 2) by ring]
        exact bandPhase_middle j' (hare.trans (by simpa using hp'.le))
      have hy : P.turnedSocket ε δ j false k p = P.turnedSocket ε δ j' true k (a, -p.2) := by
        rw [turnedSocket, turnedSocket, socket_false, socket_true, hphase, haphase, one_mul,
          one_mul, ← ha]
        have hper := ((hsock k false).1.smul_fibre (u := -1) (by simp)).conj_fst.apply_add
          (mem_circlePeriods.2 ⟨-n, rfl⟩) (conj p.1) (-p.2)
        simpa [socket_false] using hper.symm
      exact ((hT.eq_iff _ _).1 (he.trans hy)).1
    · push Not at hnear
      have hK : IsCompact (P.turnedSocket ε δ j' true k ''
          (((fun t : ℝ × ℝ => (t.1 : ℂ) + t.2 * I) '' (Icc 0 1 ×ˢ Icc (-1) 1)) ×ˢ
            closedBall 0 1)) :=
        (((isCompact_Icc.prod isCompact_Icc).image (by fun_prop)).prod
          (isCompact_closedBall _ _)).image hT.contMDiff.continuous
      have hxK : P.turnedSocket ε δ j false k ((x : ℂ), 0) ∉ P.turnedSocket ε δ j' true k ''
          (((fun t : ℝ × ℝ => (t.1 : ℂ) + t.2 * I) '' (Icc 0 1 ×ˢ Icc (-1) 1)) ×ˢ
            closedBall 0 1) := by
        rintro ⟨⟨z', w'⟩, -, he⟩
        have hw' : w' = 0 := (hTst (z', w')).1 (he ▸ (hFst ((x : ℂ), 0)).2 rfl)
        subst hw'
        rw [hTline, hFline, socket_true, socket_false] at he
        simp at he
        obtain ⟨-, -, n, hn⟩ := P.eq_of_meridian_longitude hε hεr k.2 k.2 hδ hδr he
        have h1 : |OpenPartialHomeomorph.univBall (0 : ℝ) δ z'.im| < δ := by
          simpa using univBall_mem_ball (0 : ℝ) hδ z'.im
        have h2 := hnear n
        rw [← hn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
        linarith
      filter_upwards [hF.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds hxK)] with p hp z' w' hz' hw' he
      refine absurd ⟨((Int.fract z'.re : ℝ) + z'.im * I, w'), ⟨⟨(Int.fract z'.re, z'.im),
        ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hz'⟩, rfl⟩,
        mem_closedBall_zero_iff.2 hw'⟩, ?_⟩ hp
      have hfr : ((Int.fract z'.re : ℝ) : ℂ) + (z'.im : ℂ) * I + (⌊z'.re⌋ : ℂ) = z' :=
        Complex.ext (by simp) (by simp)
      have := hT.apply_add (mem_circlePeriods.2 ⟨⌊z'.re⌋, rfl⟩)
        (((Int.fract z'.re : ℝ) : ℂ) + (z'.im : ℂ) * I) w'
      rw [hfr] at this
      exact this.symm.trans he
  refine ⟨min δ₁ 1, lt_min hδ₁ one_pos, fun z w z' w' hz hw hz' hw' he => ?_⟩
  exact hQ z w (hz.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _)) z' w'
    (hz'.trans_le (min_le_right _ _)).le (hw'.trans_le (min_le_right _ _)).le he.symm

/-- **Sides of the sockets of first stages.**  For sets on the turned sockets meeting the base and
the stages only in their circles and leaving them on the positive side, near each socket the base,
the stages and the other sets lie on the nonpositive side, and where two sockets come close only
one has positive normal coordinate. -/
theorem exists_turnedSocket_sides [T2Space M] (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) {X : Set M}
    (hXc : IsClosed X) (hPX : P.AttachedTo X)
    (htube : ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X) (hδ : 0 < δ) (hδr : δ ≤ P.radius)
    (hsock : ∀ k s, IsTube J circlePeriods (P.socket ε δ s k) ∧
      ∀ p, P.socket ε δ s k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0)
    {κ : Type*} [Finite κ] {f : κ → {k // k ∈ P.couples} × Bool} (hf : Injective f) (j : κ → ℤ)
    {S : κ → Set M} (hS : ∀ c, IsClosed (S c))
    (hSX : ∀ c, S c ∩ (X ∪ ⋃ i, P.stage ε i) ⊆
      range fun s : ℝ => P.turnedSocket ε δ (j c) (f c).2 (f c).1 ((s : ℂ), 0))
    (hcollar : ∀ c, ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r →
      P.turnedSocket ε δ (j c) (f c).2 (f c).1 (z, w) ∈ S c → 0 ≤ w.re) :
    ∃ r > (0 : ℝ), ∀ c z w, |z.im| < r → ‖w‖ < r →
      (P.turnedSocket ε δ (j c) (f c).2 (f c).1 (z, w) ∈ X ∪ ⋃ i, P.stage ε i → w.re ≤ 0) ∧
      ∀ d, d ≠ c →
        (P.turnedSocket ε δ (j c) (f c).2 (f c).1 (z, w) ∈ S d → w.re ≤ 0) ∧
        ∀ z' w', |z'.im| < r → ‖w'‖ < r →
          P.turnedSocket ε δ (j c) (f c).2 (f c).1 (z, w) =
            P.turnedSocket ε δ (j d) (f d).2 (f d).1 (z', w') → 0 < w.re → w'.re ≤ 0 := by
  have hC := fun c => P.turnedSocket_spec (hsock (f c).1 (f c).2) (j c)
  refine exists_socket_sides (fun c => (hC c).1) hS hSX hcollar
    (exists_flat_union (fun c => (hC c).1) hXc (fun c => (hC c).2.2) fun c s => ?_) ?_
  · rw [(hC c).2.1]
    cases (f c).2
    · simpa [socket_false] using
        P.longitude_line_notMem hPX htube hε hεr (f c).1.2 (δ := δ) s
    · simpa [socket_true] using P.meridian_line_notMem htube (f c).1.2 hδ hδr (s : ℂ)
  have hpair : ∀ c d, c ≠ d → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z w z' w' : ℂ, |z.im| < r → ‖w‖ < r →
      |z'.im| < r → ‖w'‖ < r → P.turnedSocket ε δ (j c) (f c).2 (f c).1 (z, w) =
        P.turnedSocket ε δ (j d) (f d).2 (f d).1 (z', w') → w'.re = -w.re := fun c d hcd => by
    by_cases hk : (f c).1 = (f d).1
    · have hs : (f c).2 ≠ (f d).2 := fun hh => hcd (hf (Prod.ext hk hh))
      rcases hc : (f c).2 with _ | _ <;> rcases hd : (f d).2 with _ | _ <;>
        first | exact absurd (hc.trans hd.symm) hs | skip
      · obtain ⟨r₀, hr₀, h₀⟩ := P.exists_crossing_fibres hε hεr hδ hδr hsock (f c).1 (j c) (j d)
        filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hr₀)] with r hr z w z' w' hz hw hz'
          hw' he
        rw [← hk] at he
        simp [h₀ z w z' w' (hz.trans hr) (hw.trans hr) (hz'.trans hr) (hw'.trans hr) he]
      · obtain ⟨r₀, hr₀, h₀⟩ := P.exists_crossing_fibres hε hεr hδ hδr hsock (f c).1 (j d) (j c)
        filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hr₀)] with r hr z w z' w' hz hw hz'
          hw' he
        rw [← hk] at he
        simp [h₀ z' w' z w (hz'.trans hr) (hw'.trans hr) (hz.trans hr) (hw.trans hr) he.symm]
    · have hline : ∀ e, IsCompact
          (range fun s : ℝ => P.turnedSocket ε δ (j e) (f e).2 (f e).1 ((s : ℂ), 0)) := fun e => by
        refine Periodic.compact_of_continuous (c := (1 : ℝ)) (fun s => ?_) one_ne_zero
          ((hC e).1.contMDiff.continuous.comp (by fun_prop))
        simpa using (hC e).1.apply_add (mem_circlePeriods.2 ⟨1, rfl⟩) (s : ℂ) 0
      obtain ⟨U, V, hU, hV, hcU, hdV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
        (hline c) (hline d) (disjoint_left.2 fun y ⟨a, ha⟩ ⟨b, hb⟩ =>
          hk (P.turnedSocket_line_eq hε hεr hδ hδr (ha.trans hb.symm)))
      filter_upwards [(hC c).1.eventually_mem hU fun s => hcU (mem_range_self s),
        (hC d).1.eventually_mem hV fun s => hdV (mem_range_self s)] with r h1 h2 z w z' w' hz hw
        hz' hw' he
      exact absurd (he ▸ h1 z w hz hw) (disjoint_right.1 hUV (h2 z' w' hz' hw'))
  obtain ⟨r, hr, hr0⟩ := ((eventually_all.2 fun c => eventually_all.2 fun d =>
    (show ∀ᶠ r in 𝓝[>] (0 : ℝ), c ≠ d → ∀ z w z' w' : ℂ, |z.im| < r → ‖w‖ < r →
      |z'.im| < r → ‖w'‖ < r → P.turnedSocket ε δ (j c) (f c).2 (f c).1 (z, w) =
        P.turnedSocket ε δ (j d) (f d).2 (f d).1 (z', w') → w'.re = -w.re from
      (em (c = d)).elim (fun h => Eventually.of_forall fun r h' => absurd h h')
        fun h => (hpair c d h).mono fun r hr _ => hr)).and self_mem_nhdsWithin).exists
  exact ⟨r, hr0, hr⟩

end PairedDiscs

end DiscEmbedding
