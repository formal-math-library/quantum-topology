/-
The point sets of the ribbons of a picture with legs and their sides of the rim.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Crossings

/-!
# The ribbons of a picture as point sets

The ribbons of the pieces of a picture at the parameter zero are those at the lower row, which
depend on the lower matching alone, those at the upper row, which depend on the upper one alone,
and those of the legs, which depend on the colours alone.  When they are thin, the first lie in
the handlebody away from its rim, the second outside it, and the last are sectors in the window of
the crossing and lie on either side beyond it.

## Main definitions

* `Canon.BHMVPlanar.pieceRibbon`: the ribbon of a piece.
* `Canon.BHMVPlanar.lowerRibbons`, `Canon.BHMVPlanar.upperRibbons`,
  `Canon.BHMVPlanar.legRibbons`: the three parts.

## Main results

* `Canon.BHMVPlanar.iUnion_pieceRibbon`
* `Canon.BHMVPlanar.eventually_lowerRibbons`, `Canon.BHMVPlanar.eventually_upperRibbons`,
  `Canon.BHMVPlanar.eventually_legRibbons`
-/

noncomputable section

open Set Function Real Filter Topology Bundle
open Canon.PlanarMatching (petalSize bundleSize)
open Canon.Skein.LineKink (Space)
open GilmerMasbaum (sectorPoint sectorSet)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g n : ℕ} {a b : Fin g → ℕ} {c : Fin n → ℕ}
  (D : PlanarMatching 0 (petalSize a + bundleSize c))
  (E : PlanarMatching 0 (petalSize b + bundleSize c))

/-- The ribbon of half width `ε` of a piece at the parameter zero. -/
def pieceRibbon (p : Place a b c) (ε : ℝ) : Set Space :=
  image2 (fun u t => ribbonPoint ε (framedPiece D E p (0, u)) t) (Icc 0 1) (Icc (-1) 1)

/-- The ribbons of the pieces at the lower row other than legs. -/
def lowerRibbons (D : PlanarMatching 0 (petalSize a + bundleSize c)) (ε : ℝ) : Set Space :=
  ⋃ i, ⋃ (_ : tilt (.inl i : Place a a c) = 0), pieceRibbon D D (.inl i) ε

/-- The ribbons of the pieces at the upper row other than legs. -/
def upperRibbons (E : PlanarMatching 0 (petalSize b + bundleSize c)) (ε : ℝ) : Set Space :=
  ⋃ i, ⋃ (_ : tilt (.inr i : Place b b c) = 0), pieceRibbon E E (.inr i) ε

/-- The ribbons of the legs between the rows. -/
def legRibbons (g : ℕ) (c : Fin n → ℕ) (ε : ℝ) : Set Space :=
  {v | ∃ q, ∃ t ∈ Icc (-1 : ℝ) 1, ∃ y ∈ Icc 0 (netHeight g), legRibbonPoint g c q ε t y = v}

/-- The part of the ribbons of a picture that is cut to its inner tangle. -/
def lowerPart (D : PlanarMatching 0 (petalSize a + bundleSize c)) (ε : ℝ) : Set Space :=
  lowerRibbons D ε ∪ legRibbons g c ε

/-! ### The three parts -/

/-- A piece at the lower row other than a leg does not depend on the upper row. -/
theorem track_inl (i : Fin (petalSize a + bundleSize c))
    (h : tilt (.inl i : Place a b c) = 0) :
    track D E (.inl i) = track D D (.inl i) ∧ tilt (.inl i : Place a a c) = 0 := by
  by_cases ho : Even (i : ℕ)
  · refine ⟨?_, if_pos ho⟩
    rw [track, track, if_pos (show IsOutward (Sum.inl i : Place a b c) from ho),
      if_pos (show IsOutward (Sum.inl i : Place a a c) from ho)]
    rfl
  · induction i using Fin.addCases with
    | left r =>
      refine ⟨?_, by simp [tilt]⟩
      rw [track, track, if_neg (show ¬ IsOutward (Sum.inl _ : Place a b c) from ho),
        if_neg (show ¬ IsOutward (Sum.inl _ : Place a a c) from ho)]
      simp [innerTrack]
    | right q =>
      rw [tilt, if_neg (show ¬ IsOutward (Sum.inl _ : Place a b c) from ho)] at h
      simp at h

/-- A piece at the upper row other than a leg does not depend on the lower row. -/
theorem track_inr (i : Fin (petalSize b + bundleSize c))
    (h : tilt (.inr i : Place a b c) = 0) :
    track D E (.inr i) = track E E (.inr i) ∧ tilt (.inr i : Place b b c) = 0 := by
  by_cases ho : Even (i : ℕ)
  · induction i using Fin.addCases with
    | left r =>
      refine ⟨?_, by simp [tilt]⟩
      rw [track, track, if_neg (show ¬ IsOutward (Sum.inr _ : Place a b c) from not_not.2 ho),
        if_neg (show ¬ IsOutward (Sum.inr _ : Place b b c) from not_not.2 ho)]
      simp [innerTrack]
    | right q =>
      rw [tilt, if_neg (show ¬ IsOutward (Sum.inr _ : Place a b c) from not_not.2 ho)] at h
      simp at h
  · refine ⟨?_, if_pos ho⟩
    rw [track, track, if_pos (show IsOutward (Sum.inr i : Place a b c) from ho),
      if_pos (show IsOutward (Sum.inr i : Place b b c) from ho)]
    rfl

/-- The ribbon of a piece at the lower row other than a leg. -/
theorem pieceRibbon_inl (i : Fin (petalSize a + bundleSize c))
    (h : tilt (.inl i : Place a b c) = 0) (ε : ℝ) :
    pieceRibbon D E (.inl i) ε = pieceRibbon D D (.inl i) ε := by
  obtain ⟨e, h'⟩ := track_inl D E i h
  simp only [pieceRibbon, ribbonPoint_framedPiece, sideVector, tiltAt, h, h', e]

/-- The ribbon of a piece at the upper row other than a leg. -/
theorem pieceRibbon_inr (i : Fin (petalSize b + bundleSize c))
    (h : tilt (.inr i : Place a b c) = 0) (ε : ℝ) :
    pieceRibbon D E (.inr i) ε = pieceRibbon E E (.inr i) ε := by
  obtain ⟨e, h'⟩ := track_inr D E i h
  simp only [pieceRibbon, ribbonPoint_framedPiece, sideVector, tiltAt, h, h', e]

/-- The ribbon of a leg runs over the heights between the rows. -/
theorem pieceRibbon_legStart (q : Fin (bundleSize c)) (ε : ℝ) :
    pieceRibbon D E (legStart a b c q) ε =
      image2 (fun y t => legRibbonPoint g c q ε t y) (Icc 0 (netHeight g)) (Icc (-1) 1) := by
  obtain ⟨e0, e1⟩ := legRise_zero_one g (petalSize a) (petalSize b)
  have hm := strictMono_legRise g (petalSize a) (petalSize b)
  have e : (fun u => (track D E (legStart a b c q) u).2) '' Icc 0 1 = Icc 0 (netHeight g) := by
    simp only [track_legStart]
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have ht : legTime c q u ∈ Icc (0 : ℝ) 1 := by
        unfold legTime
        split_ifs
        exacts [⟨by linarith [hu.2], by linarith [hu.1]⟩, hu]
      exact ⟨e0 ▸ hm.monotone ht.1, e1 ▸ hm.monotone ht.2⟩
    · intro hy
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one
        (contDiff_legRise g (petalSize a) (petalSize b)).continuous.continuousOn
        (show y ∈ Icc _ _ by rwa [e0, e1])
      refine ⟨legTime c q t, ?_, congrArg (legRise g _ _) ?_⟩
      · unfold legTime
        split_ifs
        exacts [⟨by linarith [ht.2], by linarith [ht.1]⟩, ht]
      · unfold legTime
        split_ifs <;> ring
  rw [← e, image2_image_left, pieceRibbon]
  simp only [ribbonPoint_legStart]

/-- **The ribbons of a picture** are the three parts. -/
theorem iUnion_pieceRibbon (ε : ℝ) :
    ⋃ p, pieceRibbon D E p ε = lowerRibbons D ε ∪ upperRibbons E ε ∪ legRibbons g c ε := by
  have hleg : ∀ (a' b' : Fin g → ℕ) q, tilt (legStart a' b' c q) ≠ 0 := fun a' b' q => by
    rw [tilt_legStart, legSign]
    split_ifs <;> norm_num
  refine subset_antisymm (iUnion_subset fun p => ?_) (union_subset (union_subset ?_ ?_) ?_)
  · rcases tilt_cases p with h | ⟨q, rfl⟩
    · rcases p with i | i
      · rw [pieceRibbon_inl D E i h]
        exact (subset_iUnion₂ (s := fun i (_ : tilt (.inl i : Place a a c) = 0) =>
          pieceRibbon D D (.inl i) ε) i (track_inl D E i h).2).trans
            (subset_union_left.trans subset_union_left)
      · rw [pieceRibbon_inr D E i h]
        exact (subset_iUnion₂ (s := fun i (_ : tilt (.inr i : Place b b c) = 0) =>
          pieceRibbon E E (.inr i) ε) i (track_inr D E i h).2).trans
            (subset_union_right.trans subset_union_left)
    · rw [pieceRibbon_legStart]
      rintro _ ⟨y, hy, t, ht, rfl⟩
      exact .inr ⟨q, t, ht, y, hy, rfl⟩
  · refine iUnion₂_subset fun i hi => ?_
    have h : tilt (.inl i : Place a b c) = 0 := by
      rcases tilt_cases (Sum.inl i : Place a b c) with h | ⟨q, hq⟩
      · exact h
      · refine absurd hi ?_
        obtain ⟨hq', rfl⟩ : ¬ Even (q : ℕ) ∧ Fin.natAdd _ q = i := by
          unfold legStart at hq
          split_ifs at hq with he
          exact ⟨he, Sum.inl_injective hq⟩
        have := hleg a a q
        rwa [legStart, if_neg hq'] at this
    rw [← pieceRibbon_inl D E i h]
    exact subset_iUnion (fun p => pieceRibbon D E p ε) _
  · refine iUnion₂_subset fun i hi => ?_
    have h : tilt (.inr i : Place a b c) = 0 := by
      rcases tilt_cases (Sum.inr i : Place a b c) with h | ⟨q, hq⟩
      · exact h
      · refine absurd hi ?_
        obtain ⟨hq', rfl⟩ : Even (q : ℕ) ∧ Fin.natAdd _ q = i := by
          unfold legStart at hq
          split_ifs at hq with he
          exact ⟨he, Sum.inr_injective hq⟩
        have := hleg b b q
        rwa [legStart, if_pos hq'] at this
    rw [← pieceRibbon_inr D E i h]
    exact subset_iUnion (fun p => pieceRibbon D E p ε) _
  · rintro _ ⟨q, t, ht, y, hy, rfl⟩
    refine mem_iUnion.2 ⟨legStart a b c q, ?_⟩
    rw [pieceRibbon_legStart]
    exact mem_image2_of_mem hy ht

/-- The points of the sectors are points of the ribbons of the legs. -/
theorem sectorSet_subset_legRibbons (g : ℕ) (c : Fin n → ℕ) (ε : ℝ) :
    sectorSet g c ε ⊆ legRibbons g c ε := by
  rintro _ ⟨i, k, t, ht, y, hy, rfl⟩
  obtain ⟨y0, y1⟩ := crossHeight_mem g
  obtain ⟨w0, w1⟩ := crossWindow_mem g
  obtain ⟨u0, u1⟩ := abs_le.1 hy
  refine ⟨legPlace c i k, -(legSign c (legPlace c i k) * t), ?_, y,
    ⟨by linarith, by rw [netHeight]; linarith⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := ht
    rw [legSign]
    split_ifs <;> constructor <;> linarith
  · rw [legRibbonPoint_of_abs_le _ _ _ hy, legSlope_legPlace, sectorPoint]
    have : legSign c (legPlace c i k) ^ 2 = 1 := by rw [legSign]; split_ifs <;> norm_num
    congr 2
    linear_combination (-(ε * t * y)) * this

/-! ### The sides -/

theorem isOpen_isInner (g : ℕ) (w : ℝ) : IsOpen {q : ℝ × ℝ | IsInner g w q} := by
  simp only [IsInner, ofPred_and, ofPred_forall]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop))

/-- An inner point at one half height lies in the handlebody. -/
theorem mem_handlebody_of_isInner {v : Space} (hv : v 2 = 1 / 2) {w : ℝ} (hw : 0 ≤ w)
    (h : IsInner g w (v 0, v 1)) : v ∈ standardHandlebodyUnion [g] := by
  have e : v = (!₂[v 0, v 1, v 2] : Space) := by
    ext i
    fin_cases i <;> rfl
  rw [e, mem_handlebody_iff, hv]
  exact ⟨by linarith [h.1], h.2, by norm_num, by norm_num⟩

/-- An outer point does not lie in the handlebody. -/
theorem notMem_handlebody_of_isOuter {v : Space} {w : ℝ} (hw : 0 ≤ w)
    (h : IsOuter g w (v 0, v 1)) : v ∉ standardHandlebodyUnion [g] := fun hm => by
  have e : v = (!₂[v 0, v 1, v 2] : Space) := by
    ext i
    fin_cases i <;> rfl
  rw [e, mem_handlebody_iff] at hm
  rw [IsOuter] at h
  linarith [hm.1]

/-- Thin ribbons of a piece stay in an open set round its track. -/
theorem eventually_ribbonPoint_mem {O : Set (ℝ × ℝ)} (hO : IsOpen O) (p : Place a b c)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, track D E p u ∈ O) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ pieceRibbon D E p ε, v 2 = 1 / 2 ∧ (v 0, v 1) ∈ O := by
  have hc : Continuous fun z : ℝ × ℝ × ℝ =>
      ((track D E p z.2.1).1 + z.1 * z.2.2 * (sideVector D E p z.2.1).1,
        (track D E p z.2.1).2 + z.1 * z.2.2 * (sideVector D E p z.2.1).2) := by
    have h1 := (contDiff_track D E p).continuous.comp
      (continuous_fst.comp continuous_snd : Continuous fun z : ℝ × ℝ × ℝ => z.2.1)
    have h2 := (contDiff_sideVector D E p).continuous.comp
      (continuous_fst.comp continuous_snd : Continuous fun z : ℝ × ℝ × ℝ => z.2.1)
    have hk : Continuous fun z : ℝ × ℝ × ℝ => z.1 * z.2.2 := by fun_prop
    exact (h1.fst.add (hk.mul h2.fst)).prodMk (h1.snd.add (hk.mul h2.snd))
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ((track D E p x.1).1 + ε * x.2 * (sideVector D E p x.1).1,
        (track D E p x.1).2 + ε * x.2 * (sideVector D E p x.1).2) ∈ O :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun x hx =>
      (hO.preimage hc).mem_nhds (x := (0, x)) (by simpa using h x.1 hx.1)
  filter_upwards [hev] with ε hε
  rintro _ ⟨u, hu, t, ht, rfl⟩
  simpa [ribbonPoint_framedPiece] using hε (u, t) ⟨hu, ht⟩

/-- **Thin lower ribbons** lie in the handlebody away from the rim. -/
theorem eventually_lowerRibbons :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ lowerRibbons D ε, v ∈ standardHandlebodyUnion [g] ∧
      v 0 ^ 2 + v 1 ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 - crossWindow g / 2 := by
  obtain ⟨w0, -⟩ := crossWindow_mem g
  have h : ∀ i, ∀ᶠ ε in 𝓝 (0 : ℝ), tilt (.inl i : Place a a c) = 0 →
      ∀ v ∈ pieceRibbon D D (.inl i) ε,
        v 2 = 1 / 2 ∧ IsInner g (crossWindow g / 2) (v 0, v 1) := fun i => by
    by_cases hi : tilt (.inl i : Place a a c) = 0
    · refine (eventually_ribbonPoint_mem D D (isOpen_isInner g _) _ fun u hu => ?_).mono
        fun ε hε _ => hε
      obtain ⟨h1, h2⟩ := isInner_track_inl D D i hi hu
      exact ⟨by linarith, h2⟩
    · exact .of_forall fun ε h => absurd h hi
  filter_upwards [eventually_all.2 h] with ε hε v hv
  obtain ⟨i, hi, hv⟩ := mem_iUnion₂.1 hv
  obtain ⟨h1, h2⟩ := hε i hi v hv
  exact ⟨mem_handlebody_of_isInner h1 (half_pos w0).le h2, h2.1.le⟩

/-- **Thin upper ribbons** lie outside the handlebody. -/
theorem eventually_upperRibbons :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ upperRibbons E ε, v ∉ standardHandlebodyUnion [g] := by
  obtain ⟨w0, -⟩ := crossWindow_mem g
  have h : ∀ i, ∀ᶠ ε in 𝓝 (0 : ℝ), tilt (.inr i : Place b b c) = 0 →
      ∀ v ∈ pieceRibbon E E (.inr i) ε,
        v 2 = 1 / 2 ∧ IsOuter g (crossWindow g / 2) (v 0, v 1) := fun i => by
    by_cases hi : tilt (.inr i : Place b b c) = 0
    · refine (eventually_ribbonPoint_mem E E
        (isOpen_lt continuous_const (by fun_prop) :
          IsOpen {q : ℝ × ℝ | IsOuter g (crossWindow g / 2) q}) _ fun u hu => ?_).mono
        fun ε hε _ => hε
      have := isOuter_track_inr E E i hi hu
      simp only [mem_ofPred_eq, IsOuter] at this ⊢
      linarith
    · exact .of_forall fun ε h => absurd h hi
  filter_upwards [eventually_all.2 h] with ε hε v hv
  obtain ⟨i, hi, hv⟩ := mem_iUnion₂.1 hv
  exact notMem_handlebody_of_isOuter (half_pos w0).le (hε i hi v hv).2

/-- **Thin leg ribbons** lie in the handlebody away from the rim, outside it, or in the sectors. -/
theorem eventually_legRibbons (g : ℕ) (c : Fin n → ℕ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ legRibbons g c ε,
      v ∈ sectorSet g c ε ∨
      (v ∈ standardHandlebodyUnion [g] ∧
        v 0 ^ 2 + v 1 ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 - crossWindow g / 2) ∨
      (v ∉ standardHandlebodyUnion [g] ∧
        (3 * (g : ℝ) + 2) ^ 2 < v 0 ^ 2 + v 1 ^ 2) := by
  obtain ⟨w0, w1⟩ := crossWindow_mem g
  have h : ∀ q : Fin (bundleSize c), ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 (netHeight g),
        IsInner g (crossWindow g / 2)
            (legRibbonPoint g c q ε x.1 x.2 0, legRibbonPoint g c q ε x.1 x.2 1) ∨
          IsOuter g (crossWindow g / 2)
            (legRibbonPoint g c q ε x.1 x.2 0, legRibbonPoint g c q ε x.1 x.2 1) ∨
          |x.2 - crossHeight g| < crossWindow g := fun q => by
    have hc : Continuous fun z : ℝ × ℝ × ℝ =>
        ((legSlope g c q * legLevel g z.2.2 + legSign c q * z.1 * z.2.1 * sideWidth g z.2.2,
          z.2.2) : ℝ × ℝ) := by
      have := (contDiff_legLevel g).continuous
      have := (smoothTransition.contDiff (n := 0)).continuous
      unfold sideWidth middleWindow
      fun_prop
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun x hx => ?_
    have hO : IsOpen ({q : ℝ × ℝ | IsInner g (crossWindow g / 2) q} ∪
        ({q | IsOuter g (crossWindow g / 2) q} ∪ {q | |q.2 - crossHeight g| < crossWindow g})) :=
      (isOpen_isInner g _).union ((isOpen_lt continuous_const (by fun_prop)).union
        (isOpen_lt (by fun_prop) continuous_const))
    obtain ⟨h1, h2⟩ := legSlope_mem (g := g) c q
    have hlt : (legSlope g c q * legLevel g x.2, x.2) ∈
        ({q : ℝ × ℝ | IsInner g (crossWindow g / 2) q} ∪
          ({q | IsOuter g (crossWindow g / 2) q} ∪
            {q | |q.2 - crossHeight g| < crossWindow g})) := by
      by_cases hw : |x.2 - crossHeight g| < crossWindow g
      · exact .inr (.inr hw)
      rcases le_abs.1 (not_lt.1 hw) with h | h
      · refine .inr (.inl ?_)
        have := lt_sq_leg (g := g) h1.le (show crossHeight g + crossWindow g ≤ x.2 by linarith)
        simp only [mem_ofPred_eq, IsOuter]
        linarith
      · refine .inl ⟨?_, fun k => one_lt_sq_sub_petalCentre (leg_mem ⟨h1.le, h2.le⟩ _).1 k _⟩
        have := sq_leg_lt (g := g) ⟨h1.le, h2.le⟩ (show -(4 / 5) ≤ x.2 by linarith [hx.2.1])
          (show x.2 ≤ crossHeight g - crossWindow g by linarith)
        linarith
    filter_upwards [(hO.preimage hc).mem_nhds (x := ((0 : ℝ), x)) (by simpa using hlt)] with z hz
    simpa [legRibbonPoint] using hz
  filter_upwards [eventually_all.2 h] with ε hε
  rintro _ ⟨q, t, ht, y, hy, rfl⟩
  have hz : legRibbonPoint g c q ε t y 2 = 1 / 2 := rfl
  rcases hε q (t, y) ⟨ht, hy⟩ with h | h | h
  · exact .inr (.inl ⟨mem_handlebody_of_isInner hz (half_pos w0).le h, h.1.le⟩)
  · refine .inr (.inr ⟨notMem_handlebody_of_isOuter (half_pos w0).le h, ?_⟩)
    simp only [IsOuter] at h
    linarith
  · refine .inl ⟨(legStrand c q).1, (legStrand c q).2.rev, -(legSign c q * t), ?_, y, h.le, ?_⟩
    · obtain ⟨h1, h2⟩ := ht
      rw [legSign]
      split_ifs <;> constructor <;> linarith
    · rw [legRibbonPoint_of_abs_le q ε t h.le, legSlope, sectorPoint]
      congr 2
      ring

/-- A point of a thin sector on the inner side of the rim lies in the handlebody. -/
theorem mem_handlebody_of_mem_sectorSet {ε : ℝ} (hε : IsThin g c ε) {v : Space}
    (hv : v ∈ sectorSet g c ε) (h : v 0 ^ 2 + v 1 ^ 2 < (3 * (g : ℝ) + 2) ^ 2) :
    v ∈ standardHandlebodyUnion [g] := by
  obtain ⟨i, k, t, ht, y, hy, rfl⟩ := hv
  have hx := (leg_mem (g := g) (GilmerMasbaum.strandSlope_sub_mem hε i k ht) y).1
  rw [legLevel_of_abs_le hy] at hx
  exact mem_handlebody_of_isInner rfl le_rfl
    ⟨by simpa using h, fun j => one_lt_sq_sub_petalCentre hx j _⟩

end Canon.BHMVPlanar

end
