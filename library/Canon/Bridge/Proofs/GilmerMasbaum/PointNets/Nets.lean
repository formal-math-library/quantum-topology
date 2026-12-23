/-
The plane set of a picture with legs.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Tracks
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.TensorTangle
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalNet

/-!
# The plane set of a picture with legs

The tracks of the pieces fill the caps below and above the two rows, the strands of the petals
and the graphs of the legs.  Cut at the levels next to the rows, this set is a tangle without
ends: the caps, the strands of the petals beside the graphs, and the caps.

## Main definitions

* `Canon.BHMVPlanar.pictureBottom`: the caps below a row with legs.
* `Canon.BHMVPlanar.legsSet`: the legs between the outer cuts.
* `Canon.BHMVPlanar.pictureSet`: the set.

## Main results

* `Canon.BHMVPlanar.iUnion_track`
* `Canon.BHMVPlanar.isPlanarTangle_pictureSet`
-/

noncomputable section

open Set Function Real
open Canon.PlanarMatching (petalSize petalNest rowMap bundleSize loopCount)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.Encircling (capCurve capSet)
open Canon.Skein (graphPiece)
open scoped ContDiff

namespace Canon.BHMVPlanar

variable {g n : ℕ}

/-- The caps of a matching of a row with legs below its cut, in deep levels. -/
def pictureBottom (a : Fin g → ℕ) (c : Fin n → ℕ)
    (D : PlanarMatching 0 (petalSize a + bundleSize c)) : Set (ℝ × ℝ) :=
  capsBelow (deepLevel (petalSize a)) (legRowOf a c) D

/-- The legs between the outer cuts of the two rows. -/
def legsSet (g : ℕ) (c : Fin n → ℕ) : Set (ℝ × ℝ) :=
  ⋃ q, graphPiece (fun y => legSlope g c q * legLevel g y) (-(4 / 5)) (netHeight g + 4 / 5)

variable {a b : Fin g → ℕ} {c : Fin n → ℕ} (D : PlanarMatching 0 (petalSize a + bundleSize c))
  (E : PlanarMatching 0 (petalSize b + bundleSize c))

/-- The plane set of a picture with legs. -/
def pictureSet : Set (ℝ × ℝ) :=
  pictureBottom a c D ∪ mirror (netHeight g) '' pictureBottom b c E ∪
    (((⋃ j, ⋃ i, petalStrand a j i) ∪ mirror (netHeight g) '' ⋃ j, ⋃ i, petalStrand b j i) ∪
      legsSet g c)

/-- Each cap is run once from a place of given parity. -/
theorem capSet_eq_iUnion_parity {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x) {ν : ℝ} (hν : ν ≠ 0)
    (d : PlanarMatching 0 N) (P : Prop) :
    capSet x ν 0 (rowMap d) =
      ⋃ (i : Fin N) (_ : Even (i : ℕ) ↔ P), capCurve x ν i (rowMap d i) '' Icc 0 1 := by
  simp only [capSet, sub_zero]
  refine subset_antisymm (iUnion_subset fun i => ?_) (iUnion₂_subset fun i _ => subset_iUnion
    (fun i => capCurve x ν i (rowMap d i) '' Icc 0 1) i)
  by_cases h : Even (i : ℕ) ↔ P
  · exact subset_iUnion₂ (s := fun (i : Fin N) (_ : Even (i : ℕ) ↔ P) =>
      capCurve x ν i (rowMap d i) '' Icc 0 1) i h
  · have e := (Skein.Encircling.image_capCurve_rowMap hx hν d 0 i).1
    rw [sub_zero] at e
    rw [← e]
    exact subset_iUnion₂ (s := fun (i : Fin N) (_ : Even (i : ℕ) ↔ P) =>
      capCurve x ν i (rowMap d i) '' Icc 0 1) (rowMap d i)
        (by rw [Skein.Encircling.even_rowMap_iff]; tauto)

/-- The short segments below the legs of a row. -/
def legStubs (g : ℕ) (c : Fin n → ℕ) : Set (ℝ × ℝ) :=
  {p | (∃ q, p.1 = legSlope g c q * crossHeight g) ∧ p.2 ∈ Icc (-(4 / 5)) 0}

/-- The caps of a row with legs and its petals are the bottom, the strands and the stubs. -/
theorem image_caps_union_petals (a : Fin g → ℕ) (c : Fin n → ℕ)
    (D : PlanarMatching 0 (petalSize a + bundleSize c)) :
    (fun p : ℝ × ℝ => (p.1, deepLevel (petalSize a) p.2)) ''
        capSet (legRowOf a c) (-1) 0 (rowMap D) ∪
      profileMap (petalSize a) '' capSet (petalRow a) 1 0 (rowMap (petalNest a)) =
    pictureBottom a c D ∪ (⋃ j, ⋃ i, petalStrand a j i) ∪ legStubs g c := by
  set m := petalSize a
  obtain ⟨hψ, -, hψ0, hψ1, hψ1', -⟩ := petalProfile_spec m
  have hm := strictMono_petalProfile m
  have hh : ∀ {t : ℝ}, -8 ≤ t → deepLevel m t = petalProfile m t := deepLevel_of_le m
  have hseg : ∀ (u v : ℝ), u ≤ v → ∀ {k : ℕ} (x : Fin k → ℝ),
      profileMap m '' {p | (∃ i, p.1 = x i) ∧ p.2 ∈ Icc u v} =
        {p | (∃ i, p.1 = x i) ∧ p.2 ∈ Icc (petalProfile m u) (petalProfile m v)} := by
    intro u v huv k x
    ext q
    constructor
    · rintro ⟨p, ⟨hi, h1, h2⟩, rfl⟩
      exact ⟨hi, hm.monotone h1, hm.monotone h2⟩
    · rintro ⟨hi, hq⟩
      obtain ⟨y, hy, e⟩ := intermediate_value_Icc huv hψ.continuous.continuousOn hq
      exact ⟨(q.1, y), ⟨hi, hy⟩, Prod.ext rfl e⟩
  have hlow : (fun p : ℝ × ℝ => (p.1, deepLevel m p.2)) ''
      {p | (∃ r, p.1 = legRowOf a c r) ∧ -1 * p.2 ∈ Icc (0 : ℝ) 1} =
      {p | (∃ r, p.1 = petalRow a r) ∧ p.2 ∈ Icc (-(4 / 5) : ℝ) 0} ∪ legStubs g c := by
    have e : ∀ p ∈ {p : ℝ × ℝ | (∃ r, p.1 = legRowOf a c r) ∧ -1 * p.2 ∈ Icc (0 : ℝ) 1},
        ((p.1, deepLevel m p.2) : ℝ × ℝ) = profileMap m p := fun p hp =>
      Prod.ext rfl (hh (by linarith [hp.2.2]))
    have e' : {p : ℝ × ℝ | (∃ r, p.1 = legRowOf a c r) ∧ -1 * p.2 ∈ Icc (0 : ℝ) 1} =
        {p | (∃ r, p.1 = legRowOf a c r) ∧ p.2 ∈ Icc (-1 : ℝ) 0} := by
      ext p
      simp only [mem_ofPred_eq, mem_Icc]
      exact and_congr_right fun _ => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    rw [image_congr e, e', hseg _ _ (by norm_num), hψ1', hψ0]
    ext p
    simp only [mem_ofPred_eq, mem_union, legStubs, ← or_and_right]
    refine and_congr_left' ⟨?_, ?_⟩
    · rintro ⟨r, hr⟩
      induction r using Fin.addCases with
      | left r => exact .inl ⟨r, by simpa [legRowOf] using hr⟩
      | right q => exact .inr ⟨q, by simpa [legRowOf] using hr⟩
    · rintro (⟨r, hr⟩ | ⟨q, hq⟩)
      exacts [⟨Fin.castAdd _ r, by simpa [legRowOf] using hr⟩,
        ⟨Fin.natAdd _ q, by simpa [legRowOf] using hq⟩]
  have hhigh : profileMap m '' {p | (∃ r, p.1 = petalRow a r) ∧ 1 * p.2 ∈ Icc (0 : ℝ) 1} =
      {p | (∃ r, p.1 = petalRow a r) ∧ p.2 ∈ Icc (0 : ℝ) (4 / 5)} := by
    simp only [one_mul]
    rw [hseg _ _ zero_le_one, hψ0, hψ1]
  rw [Skein.Encircling.capSet_zero (by norm_num), Skein.Encircling.capSet_zero (one_mul 1),
    image_union, image_union, hlow, hhigh, ← iUnion_petalStrand]
  have hsplit : {p : ℝ × ℝ | (∃ r, p.1 = petalRow a r) ∧ p.2 ∈ Icc (-(4 / 5) : ℝ) (4 / 5)} =
      {p | (∃ r, p.1 = petalRow a r) ∧ p.2 ∈ Icc (-(4 / 5) : ℝ) 0} ∪
        {p | (∃ r, p.1 = petalRow a r) ∧ p.2 ∈ Icc (0 : ℝ) (4 / 5)} := by
    ext p
    simp only [mem_ofPred_eq, mem_union, ← and_or_left]
    exact and_congr_right fun _ =>
      (Set.ext_iff.1 (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)) p.2).symm
  rw [hsplit, pictureBottom, capsBelow]
  ac_rfl

/-- The legs as tracks. -/
theorem image_legTrack (q : Fin (bundleSize c)) :
    legTrack a b c q '' Icc 0 1 =
      graphPiece (fun y => legSlope g c q * legLevel g y) 0 (netHeight g) := by
  obtain ⟨h0, h1⟩ := legRise_zero_one g (petalSize a) (petalSize b)
  have e : legRise g (petalSize a) (petalSize b) '' Icc 0 1 = Icc 0 (netHeight g) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      have := strictMono_legRise g (petalSize a) (petalSize b)
      exact ⟨h0 ▸ this.monotone ht.1, h1 ▸ this.monotone ht.2⟩
    · have := intermediate_value_Icc (zero_le_one (α := ℝ))
        (contDiff_legRise g (petalSize a) (petalSize b)).continuous.continuousOn
      rwa [h0, h1] at this
  rw [graphPiece, ← e, image_image]
  rfl

/-- The tracks fill the picture. -/
theorem iUnion_track : ⋃ p, track D E p '' Icc 0 1 = pictureSet D E := by
  have ha := PlanarMatching.even_petalSize a
  have hb := PlanarMatching.even_petalSize b
  set Y := netHeight g
  set F : Set (ℝ × ℝ) := ⋃ q, graphPiece (fun y => legSlope g c q * legLevel g y) 0 Y with hF
  have hrev : (fun t : ℝ => 1 - t) '' Icc 0 1 = Icc 0 1 := by
    rw [image_const_sub_Icc]
    norm_num
  have hleft : ⋃ i, track D E (.inl i : Place a b c) '' Icc 0 1 =
      (fun p : ℝ × ℝ => (p.1, deepLevel (petalSize a) p.2)) ''
          capSet (legRowOf a c) (-1) 0 (rowMap D) ∪
        profileMap (petalSize a) '' capSet (petalRow a) 1 0 (rowMap (petalNest a)) ∪
      ⋃ (q : Fin (bundleSize c)) (_ : ¬ Even (q : ℕ)),
        graphPiece (fun y => legSlope g c q * legLevel g y) 0 Y := by
    rw [capSet_eq_iUnion_parity (strictMono_legRowOf a c) (by norm_num) D True,
      capSet_eq_iUnion_parity (strictMono_petalRow a) one_ne_zero (petalNest a) False]
    simp only [image_iUnion, image_image, iff_true, iff_false]
    refine subset_antisymm (iUnion_subset fun i => ?_) (union_subset (union_subset
      (iUnion₂_subset fun i hi => ?_) (iUnion₂_subset fun r hr => ?_))
      (iUnion₂_subset fun q hq => ?_))
    · by_cases hi : Even (i : ℕ)
      · refine subset_union_of_subset_left (subset_union_of_subset_left
          (subset_trans ?_ (subset_iUnion₂ i hi)) _) _
        rw [track, if_pos (show IsOutward (Sum.inl i : Place a b c) from hi)]
        rfl
      · rw [track, if_neg (show ¬ IsOutward (Sum.inl i : Place a b c) from hi)]
        induction i using Fin.addCases with
        | left r =>
          refine subset_union_of_subset_left (subset_union_of_subset_right
            (subset_trans ?_ (subset_iUnion₂ r (by simpa using hi))) _) _
          simp only [innerTrack, Sum.elim_inl, Fin.append_left]
          rfl
        | right q =>
          refine subset_union_of_subset_right (subset_trans ?_ (subset_iUnion₂ q
            (by simpa [Nat.even_add, ha] using hi))) _
          simp only [innerTrack, Sum.elim_inl, Fin.append_right, image_legTrack]
          rfl
    · refine subset_trans ?_ (subset_iUnion _ i)
      rw [track, if_pos (show IsOutward (Sum.inl i : Place a b c) from hi)]
      rfl
    · refine subset_trans ?_ (subset_iUnion _ (Fin.castAdd (bundleSize c) r))
      rw [track, if_neg (show ¬ IsOutward (Sum.inl (Fin.castAdd _ r) : Place a b c) by
        simpa [IsOutward] using hr)]
      simp only [innerTrack, Sum.elim_inl, Fin.append_left]
      rfl
    · refine subset_trans ?_ (subset_iUnion _ (Fin.natAdd (petalSize a) q))
      rw [track, if_neg (show ¬ IsOutward (Sum.inl (Fin.natAdd _ q) : Place a b c) by
        simpa [IsOutward, Nat.even_add, ha] using hq)]
      simp only [innerTrack, Sum.elim_inl, Fin.append_right, image_legTrack]
      rfl
  have hright : ⋃ i, track D E (.inr i : Place a b c) '' Icc 0 1 =
      mirror Y '' ((fun p : ℝ × ℝ => (p.1, deepLevel (petalSize b) p.2)) ''
          capSet (legRowOf b c) (-1) 0 (rowMap E) ∪
        profileMap (petalSize b) '' capSet (petalRow b) 1 0 (rowMap (petalNest b))) ∪
      ⋃ (q : Fin (bundleSize c)) (_ : Even (q : ℕ)),
        graphPiece (fun y => legSlope g c q * legLevel g y) 0 Y := by
    rw [capSet_eq_iUnion_parity (strictMono_legRowOf b c) (by norm_num) E False,
      capSet_eq_iUnion_parity (strictMono_petalRow b) one_ne_zero (petalNest b) True, image_union]
    simp only [image_iUnion, image_image, iff_true, iff_false]
    have hdown : ∀ q, (fun t => legTrack a b c q (1 - t)) '' Icc (0 : ℝ) 1 =
        graphPiece (fun y => legSlope g c q * legLevel g y) 0 Y := fun q => by
      rw [← image_legTrack (a := a) (b := b) q]
      conv_rhs => rw [← hrev, image_image]
    refine subset_antisymm (iUnion_subset fun i => ?_) (union_subset (union_subset
      (iUnion₂_subset fun i hi => ?_) (iUnion₂_subset fun r hr => ?_))
      (iUnion₂_subset fun q hq => ?_))
    · by_cases hi : Even (i : ℕ)
      · rw [track, if_neg (show ¬ IsOutward (Sum.inr i : Place a b c) from not_not.2 hi)]
        induction i using Fin.addCases with
        | left r =>
          refine subset_union_of_subset_left (subset_union_of_subset_right
            (subset_trans ?_ (subset_iUnion₂ r (by simpa using hi))) _) _
          simp only [innerTrack, Sum.elim_inr, Fin.append_left]
          rfl
        | right q =>
          refine subset_union_of_subset_right (subset_trans ?_ (subset_iUnion₂ q
            (by simpa [Nat.even_add, hb] using hi))) _
          simp only [innerTrack, Sum.elim_inr, Fin.append_right, hdown]
          rfl
      · refine subset_union_of_subset_left (subset_union_of_subset_left
          (subset_trans ?_ (subset_iUnion₂ i hi)) _) _
        rw [track, if_pos (show IsOutward (Sum.inr i : Place a b c) from hi)]
        rfl
    · refine subset_trans ?_ (subset_iUnion _ i)
      rw [track, if_pos (show IsOutward (Sum.inr i : Place a b c) from hi)]
      rfl
    · refine subset_trans ?_ (subset_iUnion _ (Fin.castAdd (bundleSize c) r))
      rw [track, if_neg (show ¬ IsOutward (Sum.inr (Fin.castAdd _ r) : Place a b c) by
        simpa [IsOutward] using hr)]
      simp only [innerTrack, Sum.elim_inr, Fin.append_left]
      rfl
    · refine subset_trans ?_ (subset_iUnion _ (Fin.natAdd (petalSize b) q))
      rw [track, if_neg (show ¬ IsOutward (Sum.inr (Fin.natAdd _ q) : Place a b c) by
        simpa [IsOutward, Nat.even_add, hb] using hq)]
      simp only [innerTrack, Sum.elim_inr, Fin.append_right, hdown]
      rfl
  have hFsplit : (⋃ (q : Fin (bundleSize c)) (_ : ¬ Even (q : ℕ)),
        graphPiece (fun y => legSlope g c q * legLevel g y) 0 Y) ∪
      (⋃ (q : Fin (bundleSize c)) (_ : Even (q : ℕ)),
        graphPiece (fun y => legSlope g c q * legLevel g y) 0 Y) = F := by
    rw [← iUnion_union_distrib]
    refine iUnion_congr fun q => ?_
    by_cases h : Even (q : ℕ) <;> simp [h]
  have hlegs : legStubs g c ∪ mirror Y '' legStubs g c ∪ F = legsSet g c := by
    have hY := four_le_netHeight g
    ext p
    simp only [mem_union, hF, legsSet, mem_iUnion, legStubs, mem_ofPred_eq, mem_image,
      Skein.mem_graphPiece, mem_Icc]
    constructor
    · rintro ((⟨⟨q, hq⟩, h1, h2⟩ | ⟨r, ⟨⟨q, hq⟩, h1, h2⟩, rfl⟩) | ⟨q, ⟨h1, h2⟩, h3⟩)
      · exact ⟨q, ⟨h1, by linarith⟩, by rw [hq, legLevel_of_le (.inl (by linarith))]⟩
      · refine ⟨q, ⟨?_, ?_⟩, ?_⟩ <;> simp only [mirror]
        · linarith
        · linarith
        · rw [hq, legLevel_of_le (.inr (by linarith))]
      · exact ⟨q, ⟨by linarith, by linarith⟩, h3⟩
    · rintro ⟨q, ⟨h1, h2⟩, h3⟩
      rcases le_total p.2 0 with h | h
      · exact .inl (.inl ⟨⟨q, by rw [h3, legLevel_of_le (.inl (by linarith))]⟩, h1, h⟩)
      rcases le_total p.2 Y with h' | h'
      · exact .inr ⟨q, ⟨h, h'⟩, h3⟩
      · refine .inl (.inr ⟨mirror Y p, ⟨⟨q, ?_⟩, ?_, ?_⟩, mirror_mirror Y p⟩) <;>
          simp only [mirror]
        · rw [h3, legLevel_of_le (.inr (by linarith))]
        · linarith
        · linarith
  rw [iUnion_sum, hleft, hright, image_caps_union_petals, image_caps_union_petals, pictureSet,
    ← hlegs, ← hFsplit]
  simp only [image_union]
  ac_rfl

/-! ### Tangles -/

/-- The lowest level of a bottom is below the cut. -/
theorem deepLevel_neg_lt (m N : ℕ) : deepLevel m (-(5 * N + 4)) < -(4 / 5) := by
  rw [← (petalProfile_spec m).2.2.2.2.1, ← deepLevel_of_le m (show (-8 : ℝ) ≤ -1 by norm_num)]
  exact strictMono_deepLevel m (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])

/-- The bottom is a tangle from no points to the row with legs. -/
theorem isPlanarTangle_pictureBottom :
    IsPlanarTangle Fin.elim0 (legRowOf a c)
      (deepLevel (petalSize a) (-(5 * (petalSize a + bundleSize c : ℕ) + 4))) (-(4 / 5))
      (pictureBottom a c D) D 0 := by
  have h := isPlanarTangle_capsBelow (contDiff_deepLevel (petalSize a)).continuous
    (strictMono_deepLevel _) (strictMono_legRowOf a c) D
  rwa [deepLevel_of_le _ (show (-8 : ℝ) ≤ -1 by norm_num),
    (petalProfile_spec (petalSize a)).2.2.2.2.1] at h

/-- The image of a tangle upside down about a horizontal line. -/
theorem IsPlanarTangle.mirror {m k : ℕ} {x : Fin m → ℝ} {y : Fin k → ℝ} {lo hi : ℝ}
    {T : Set (ℝ × ℝ)} {M : PlanarMatching m k} {l : ℕ} (h : IsPlanarTangle x y lo hi T M l)
    (Y : ℝ) :
    IsPlanarTangle y x (Y - hi) (Y - lo) (BHMVPlanar.mirror Y '' T) M.reflect l := by
  have e : BHMVPlanar.mirror Y '' T = (fun p : ℝ × ℝ => (p.1, p.2 + (Y - lo - hi))) ''
      ((fun p : ℝ × ℝ => (p.1, lo + hi - p.2)) '' T) := by
    rw [image_image]
    exact image_congr fun p _ => Prod.ext rfl (by simp only [BHMVPlanar.mirror]; ring)
  rw [e]
  refine h.flip.image (by fun_prop) (fun p q e => ?_) (fun i => Prod.ext rfl (by ring))
    (fun i => Prod.ext rfl (by ring)) fun p hp => ?_
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 (add_left_injective _ e2)
  · exact ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, fun e => by linarith, fun e => by linarith⟩

/-- The legs are a tangle of straight strands. -/
theorem isPlanarTangle_legsSet (g : ℕ) (c : Fin n → ℕ) :
    IsPlanarTangle (fun q => legSlope g c q * crossHeight g)
      (fun q => legSlope g c q * crossHeight g) (-(4 / 5)) (netHeight g + 4 / 5) (legsSet g c)
      (PlanarMatching.id (bundleSize c)) 0 := by
  have h := Skein.isPlanarTangle_graphs (n := bundleSize c)
    (f := fun q y => legSlope g c q * legLevel g y)
    (show -(4 / 5 : ℝ) < netHeight g + 4 / 5 by linarith [four_le_netHeight g])
    (fun q => (contDiff_const.mul (contDiff_legLevel g)).continuous.continuousOn)
    fun y _ q q' e => (strictMono_legSlope c).injective
      (mul_right_cancel₀ (legLevel_pos g y).ne' e)
  rwa [legLevel_of_le (g := g) (y := -(4 / 5)) (.inl (by norm_num)),
    legLevel_of_le (g := g) (y := netHeight g + 4 / 5) (.inr (by linarith))] at h

/-- With any tangle between the cuts to the left of the legs, the picture is a tangle without
ends. -/
theorem isPlanarTangle_pictureSet {Q : Set (ℝ × ℝ)}
    {M : PlanarMatching (petalSize a) (petalSize b)} {l : ℕ}
    (hQ : IsPlanarTangle (petalRow a) (petalRow b) (-(4 / 5)) (netHeight g + 4 / 5) Q M l)
    (hd : Disjoint Q (legsSet g c)) :
    IsPlanarTangle Fin.elim0 Fin.elim0
      (deepLevel (petalSize a) (-(5 * (petalSize a + bundleSize c : ℕ) + 4)))
      (netHeight g - deepLevel (petalSize b) (-(5 * (petalSize b + bundleSize c : ℕ) + 4)))
      (pictureBottom a c D ∪ mirror (netHeight g) '' pictureBottom b c E ∪ (Q ∪ legsSet g c))
      ((D.comp (M.tensor (PlanarMatching.id (bundleSize c)))).comp E.reflect)
      (l + loopCount D (M.tensor (PlanarMatching.id (bundleSize c))) +
        loopCount (D.comp (M.tensor (PlanarMatching.id (bundleSize c)))) E.reflect) := by
  have hY := four_le_netHeight g
  have hmid : IsPlanarTangle (legRowOf a c) (legRowOf b c) (-(4 / 5)) (netHeight g + 4 / 5)
      (Q ∪ legsSet g c) (M.tensor (PlanarMatching.id (bundleSize c))) (l + 0) :=
    hQ.tensor (isPlanarTangle_legsSet g c) hd
  have htop := IsPlanarTangle.mirror (isPlanarTangle_pictureBottom E) (netHeight g)
  rw [sub_neg_eq_add] at htop
  have hlo := deepLevel_neg_lt (petalSize a) (petalSize a + bundleSize c)
  have hlo' := deepLevel_neg_lt (petalSize b) (petalSize b + bundleSize c)
  have h := ((isPlanarTangle_pictureBottom D).stack hlo (by linarith)
    (strictMono_legRowOf a c).injective hmid).stack (by linarith) (by linarith)
      (strictMono_legRowOf b c).injective htop
  rw [union_right_comm] at h
  simpa using h

end Canon.BHMVPlanar

end
