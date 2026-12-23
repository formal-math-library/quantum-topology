/-
What the exchanged pattern saves.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.Corner
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Cost
import Canon.Bridge.Proofs.SmithConjecture.Exchange.WalkLength

/-!
# The saving of a splice

The pieces selected by the two colours of a splice are as long as the colours.  A straight chord
between the ends of a path is no longer than the path, and shorter by at least the cost of the
corner where the path turns.  The arms of such a corner reach to another crossing or to an end, so
they are at least the distance of the arcs times those to the ends, and the corner costs at least
the distance times the saving at the crossing.

## Main definitions

* `SmithConjecture.Exchange.endPoint`: where an end lies.

## Main results

* `SmithConjecture.Exchange.IsColour.sum_pieces`: the length of the selected pieces.
* `SmithConjecture.Exchange.Splice.exists_saving`: the chords between the ends of the paths save.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

/-- Where an end lies. -/
def endPoint {V : Type*} [LinearOrder V] {K : TetraComplex V} (P : K.Pattern)
    (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ) (e : End V) : V → ℝ :=
  dartPoint P t Q s (endDart e)

/-- The gaps of a step function on a line that begins at zero, summed by parts. -/
theorem sum_gaps {α : Type*} [DecidableEq α] (key : α → ℝ) (top : ℝ) (J : α → ZMod 2)
    (S : Finset α) (hkey : Set.InjOn key S) (hT : ∀ c ∈ S, key c < top) (g : ZMod 2) :
    (g.val : ℝ) * (insert top (S.image key)).min' (insert_nonempty _ _) +
        ∑ c ∈ S, ((g + (∑ d ∈ S with key d < key c, J d) + J c).val : ℝ) *
          ((insert top (({d ∈ S | key c < key d}).image key)).min' (insert_nonempty _ _) - key c) =
      ∑ c ∈ S, key c * (((g + ∑ d ∈ S with key d < key c, J d).val : ℝ) -
          ((g + (∑ d ∈ S with key d < key c, J d) + J c).val : ℝ)) +
        ((g + ∑ c ∈ S, J c).val : ℝ) * top := by
  induction S using Finset.induction_on_min_value key generalizing g with
  | empty => simp
  | insert m S hm hle ih =>
    have hlt : ∀ d ∈ S, key m < key d := fun d hd => (hle d hd).lt_of_ne fun e => hm
      (hkey (by simp) (by simp [hd]) e ▸ hd)
    have hfirst : (insert top ((insert m S).image key)).min' (insert_nonempty _ _) = key m := by
      refine le_antisymm (min'_le _ _ (by simp)) (le_min' _ _ _ ?_)
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image, le_refl, true_and]
      exact ⟨(hT m (by simp)).le, fun d hd => (hlt d hd).le⟩
    have low : {d ∈ insert m S | key d < key m} = ∅ := filter_eq_empty_iff.2 fun d hd => by
      rcases Finset.mem_insert.1 hd with rfl | hd
      exacts [lt_irrefl _, (hlt d hd).not_gt]
    have high : {d ∈ insert m S | key m < key d} = S := by
      rw [filter_insert, if_neg (lt_irrefl _), filter_true_of_mem hlt]
    have below : ∀ c ∈ S, ∑ d ∈ insert m S with key d < key c, J d =
        J m + ∑ d ∈ S with key d < key c, J d := fun c hc => by
      rw [filter_insert, if_pos (hlt c hc), sum_insert (by simp [hm])]
    have above : ∀ c ∈ S, {d ∈ insert m S | key c < key d} = {d ∈ S | key c < key d} :=
      fun c hc => by rw [filter_insert, if_neg (hlt c hc).not_gt]
    have hih := ih (hkey.mono (Finset.coe_subset.2 (subset_insert _ _)))
      (fun c hc => hT c (mem_insert_of_mem hc)) (g + J m)
    simp only [sum_insert hm, low, high, sum_empty, add_zero, hfirst]
    rw [sum_congr rfl fun c hc => show
        ((g + (∑ d ∈ insert m S with key d < key c, J d) + J c).val : ℝ) *
            ((insert top (({d ∈ insert m S | key c < key d}).image key)).min' (insert_nonempty _ _) -
              key c) =
          ((g + J m + (∑ d ∈ S with key d < key c, J d) + J c).val : ℝ) *
            ((insert top (({d ∈ S | key c < key d}).image key)).min' (insert_nonempty _ _) -
              key c) by simp only [below c hc, above c hc, add_assoc],
      sum_congr rfl fun c hc => show
        key c * (((g + ∑ d ∈ insert m S with key d < key c, J d).val : ℝ) -
            ((g + (∑ d ∈ insert m S with key d < key c, J d) + J c).val : ℝ)) =
          key c * (((g + J m + ∑ d ∈ S with key d < key c, J d).val : ℝ) -
            ((g + J m + (∑ d ∈ S with key d < key c, J d) + J c).val : ℝ)) by
        simp only [below c hc, add_assoc]]
    rw [← add_assoc g (J m) (∑ c ∈ S, J c)]
    linarith

/-- A value where a colour is one, as a product. -/
theorem ite_eq_val_mul (z : ZMod 2) (r : ℝ) : (if z = 1 then r else 0) = (z.val : ℝ) * r := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with rfl | rfl
  · simp
  · rw [if_pos rfl, ZMod.val_one, Nat.cast_one, one_mul]

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {t s : Finset V × ℤ → ℝ} {γ : Finset (ArcPair V)} {a b : Finset V × ℤ → ZMod 2} {F : Finset V}
  {y : Finset V × ℤ} {n : Node V} {c : ArcPair V} {d : ℝ}

/-- Equality of pairs of arcs is decidable; found here before the classical instance. -/
local instance decEqArcPairSaving : DecidableEq (ArcPair V) := inferInstance

/-- Two points of an arc are as far apart as their parameters, times its length. -/
theorem chordLength_onArc (P : K.Pattern) (t : Finset V × ℤ → ℝ) (F : Finset V)
    (y : Finset V × ℤ) (u v : ℝ) :
    chordLength F (onArc P t F y u) (onArc P t F y v) =
      |v - u| * chordAt t F y (P.partner F y) :=
  chordLength_of_eq_mul fun w _ => by simp only [onArc]; ring

/-- Nodes have heights in the unit interval. -/
theorem nodeKey_mem_Icc (h : Setting P t Q s) (hn : n ∈ arcNodes P t Q s γ a F y) :
    nodeKey P t Q s y n ∈ Set.Icc (0 : ℝ) 1 := by
  rcases n with x | c
  · simp only [nodeKey, Sum.elim_inl]
    split_ifs <;> simp
  · simp only [arcNodes, inr_mem_disjSum, mem_filter, mem_onChord] at hn
    exact Set.Ioo_subset_Icc_self (h.meet_spec hn.1.1).1

/-- The selected pieces of one arc are as long as the gaps where the colour is one. -/
theorem IsColour.sum_pieces_arc (h : Setting P t Q s) (ha : IsColour P t Q s a (jumpOf γ))
    (hy : (F, y) ∈ P.arcs) :
    ∑ n ∈ arcNodes P t Q s γ a F y,
        chordLength F (nodePoint P t Q s n) (nodePoint P t Q s (pieceEnd P t Q s γ a F n)) =
      2 * (chordAt t F y (P.partner F y) *
        ((if a y = 1 then firstGap P t Q s F y else 0) +
          ∑ c ∈ onChord P t Q s F y,
            if before P t Q s a (jumpOf γ) c + jumpOf γ c = 1
              then nextGap P t Q s c - meetParam P t Q s c else 0)) := by
  have hi := isIncidence_of_mem_arcs hy
  set N := arcNodes P t Q s γ a F y with hN
  set key := nodeKey P t Q s y with hkeydef
  have hkey : Set.InjOn key N := nodeKey_injOn h hy
  have hev := ha.even_arcNodes hy
  rw [sum_congr rfl (g := fun n => |key (pairUp N key n) - key n| * chordAt t F y (P.partner F y))
    fun n hn => by
      rw [pieceEnd, nodeRep_eq hy hn, nodePoint_eq hy hn,
        nodePoint_eq hy (pairUp_spec hkey hev hn).1, chordLength_onArc],
    ← sum_mul, sum_abs_pairUp hkey hev, mul_assoc,
    mul_comm (chordAt t F y (P.partner F y))]
  congr 2
  set S := onChord P t Q s F y
  have hgaps := sum_gaps (meetParam P t Q s) 1 (jumpOf γ) S
    (fun c hc c' hc' e => by
      obtain ⟨hc, hF, hy⟩ := mem_onChord.1 hc
      obtain ⟨hc', hF', hy'⟩ := mem_onChord.1 hc'
      exact h.meetParam_inj hc hc' (hF.trans hF'.symm) (hy.trans hy'.symm) e)
    (fun c hc => (h.meet_spec (mem_onChord.1 hc).1).1.2) (a y)
  rw [← ha F y hy] at hgaps
  have hbef : ∀ c ∈ S, before P t Q s a (jumpOf γ) c =
      a y + ∑ e ∈ S with meetParam P t Q s e < meetParam P t Q s c, jumpOf γ e := fun c hc => by
    obtain ⟨-, hF, hy⟩ := mem_onChord.1 hc
    rw [before, hF, hy]
  have hright : (if a y = 1 then firstGap P t Q s F y else 0) +
      ∑ c ∈ S, (if before P t Q s a (jumpOf γ) c + jumpOf γ c = 1
        then nextGap P t Q s c - meetParam P t Q s c else 0) =
      ∑ c ∈ S, meetParam P t Q s c * (((before P t Q s a (jumpOf γ) c).val : ℝ) -
        ((before P t Q s a (jumpOf γ) c + jumpOf γ c).val : ℝ)) +
        ((a (P.partner F y)).val : ℝ) := by
    rw [mul_one] at hgaps
    rw [ite_eq_val_mul, sum_congr rfl fun c hc => show
        meetParam P t Q s c * (((before P t Q s a (jumpOf γ) c).val : ℝ) -
          ((before P t Q s a (jumpOf γ) c + jumpOf γ c).val : ℝ)) = _ by rw [hbef c hc],
      ← hgaps]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun c hc => ?_)
    obtain ⟨-, hF, hy⟩ := mem_onChord.1 hc
    rw [ite_eq_val_mul, hbef c hc]
    simp only [nextGap, hF, hy]
    rfl
  set R := rankBelow N key with hR
  rw [hright, hN, arcNodes, sum_disjSum, sum_filter, sum_pair hi.partner_ne.symm, sum_filter,
    add_comm (∑ c ∈ S, _) ((a (P.partner F y)).val : ℝ)]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun c hc => ?_)
  · -- the lower end is at height zero, the upper one at one and of odd rank
    simp only [hkeydef, nodeKey, Sum.elim_inl, if_true, if_neg hi.partner_ne, neg_zero, ite_self,
      zero_add]
    split_ifs with h1 hev1
    · exfalso
      have hmem : Sum.inl (P.partner F y) ∈ N :=
        inl_mem_disjSum.2 (mem_filter.2 ⟨by simp, h1⟩)
      have htop : key (Sum.inl (P.partner F y)) = 1 := by
        simp [hkeydef, nodeKey, hi.partner_ne]
      have e : rankBelow N key (key (Sum.inl (P.partner F y))) + 1 = N.card := by
        rw [rankBelow, ← card_erase_add_one hmem]
        congr 2
        ext v
        simp only [mem_filter, mem_erase]
        exact ⟨fun hv => ⟨fun e => hv.2.ne (congrArg _ e), hv.1⟩, fun hv => ⟨hv.2,
          ((nodeKey_mem_Icc h hv.2).2.trans_eq htop.symm).lt_of_ne
            fun e => hv.1 (hkey hv.2 hmem e)⟩⟩
      rw [← hN, ← e, htop, ← hR, Nat.even_add_one] at hev
      exact hev hev1
    · rw [h1, ZMod.val_one, Nat.cast_one]
    · simp [((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _).resolve_right h1]
  · by_cases hcγ : c ∈ γ
    · rw [if_pos hcγ, jumpOf, if_pos hcγ,
        ← show (R (meetParam P t Q s c) : ZMod 2) = before P t Q s a (jumpOf γ) c from
          rank_cast h hy hc,
        show key (Sum.inr c) = meetParam P t Q s c from rfl]
      rcases Nat.even_or_odd (R (meetParam P t Q s c)) with he | ho
      · rw [if_pos he, ZMod.natCast_eq_zero_iff_even.2 he, zero_add, ZMod.val_zero, ZMod.val_one,
          Nat.cast_zero, Nat.cast_one]
        ring
      · rw [if_neg (Nat.not_even_iff_odd.2 ho), ZMod.natCast_eq_one_iff_odd.2 ho,
          CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one]
        ring
    · simp [hcγ, jumpOf]

/-- **The selected pieces are as long as the colour**, each piece counted from both nodes. -/
theorem IsColour.sum_pieces (h : Setting P t Q s) (ha : IsColour P t Q s a (jumpOf γ))
    (hγ : γ ⊆ crossings P t Q s) :
    ∑ F ∈ K.triangles, ∑ n ∈ nodesIn P γ a F,
        chordLength F (nodePoint P t Q s n) (nodePoint P t Q s (pieceEnd P t Q s γ a F n)) =
      2 * colourLength P t Q s a (jumpOf γ) := by
  rw [colourLength, mul_sum, ← sum_congr rfl fun q hq => ha.sum_pieces_arc h hq,
    sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨(p.1, nodeRep P p.1 p.2), p.2⟩) (fun p => ⟨p.1.1, p.2⟩)
    (fun p hp => ?_) (fun p hp => ?_) (fun p _ => rfl) (fun p hp => ?_) fun p _ => rfl
  · obtain ⟨hF, hn⟩ := mem_sigma.1 hp
    exact mem_sigma.2 ((mem_nodesIn_iff hγ).1 ⟨hn, hF⟩)
  · obtain ⟨hy, hn⟩ := mem_sigma.1 hp
    have hr := nodeRep_eq hy hn
    exact mem_sigma.2
      (And.symm ((mem_nodesIn_iff hγ).2 (by rw [hr]; exact ⟨hy, hn⟩)))
  · obtain ⟨hy, hn⟩ := mem_sigma.1 hp
    obtain ⟨⟨F, y⟩, n⟩ := p
    simp [nodeRep_eq hy hn]

/-- The piece at a crossing reaches at least the share `d` of the way to an end of its arc. -/
theorem exists_share (h : Setting P t Q s) (ha : IsColour P t Q s a (jumpOf γ))
    (hsep : IsSeparated Q s d) (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hc : c ∈ crossings P t Q s)
    (hcγ : c ∈ γ) :
    ∃ X α, (X = location c.2.1.1 (t c.2.1) ∨
        X = location (P.partner c.1 c.2.1).1 (t (P.partner c.1 c.2.1))) ∧ d ≤ α ∧
      ∀ v ∈ c.1, nodePoint P t Q s (pieceEnd P t Q s γ a c.1 (Sum.inr c)) v =
        meetPoint P t Q s c v + α * (X v - meetPoint P t Q s c v) := by
  obtain ⟨F, y, z⟩ := c
  obtain ⟨ix, iz, ay, az, -⟩ := mem_crossings.1 hc
  dsimp only at *
  set N := arcNodes P t Q s γ a F y with hN
  set key := nodeKey P t Q s y with hkeydef
  have hkey : Set.InjOn key N := nodeKey_injOn h ay
  have hev := ha.even_arcNodes ay
  have hn : Sum.inr (F, y, z) ∈ N :=
    inr_mem_disjSum.2 (mem_filter.2 ⟨mem_onChord_self hc, hcγ⟩)
  obtain ⟨hm, -⟩ := pairUp_spec hkey hev hn
  have hmne := (pairUp_pairUp hkey hev hn).2
  set m := pairUp N key (Sum.inr (F, y, z))
  rw [show pieceEnd P t Q s γ a F (Sum.inr (F, y, z)) = m from rfl, nodePoint_eq ay hm,
    meetPoint]
  set k := key m with hk
  set β := meetParam P t Q s (F, y, z) with hβdef
  obtain ⟨hβ₀, hβ₁⟩ : β ∈ Set.Ioo (0 : ℝ) 1 := (h.meet_spec hc).1
  have hkI : k ∈ Set.Icc (0 : ℝ) 1 := nodeKey_mem_Icc h hm
  have hne : k ≠ β := fun e => hmne (hkey hm hn e)
  have far : (k = 0 ∨ k = 1) ∨ d ≤ |k - β| := by
    rcases hm' : m with x | c'
    · refine Or.inl ?_
      simp only [hk, hm', hkeydef, nodeKey, Sum.elim_inl]
      split_ifs <;> simp
    refine Or.inr ?_
    rw [hm'] at hm hmne
    obtain ⟨⟨hc', hcF, hcy⟩, -⟩ : (c' ∈ crossings P t Q s ∧ c'.1 = F ∧ c'.2.1 = y) ∧ c' ∈ γ := by
      simpa [hN, arcNodes, mem_onChord] using hm
    obtain ⟨F', y', z'⟩ := c'
    obtain rfl : F' = F := hcF
    obtain rfl : y' = y := hcy
    obtain ⟨-, iz', -, az', -⟩ := mem_crossings.1 hc'
    obtain ⟨-, hb, e⟩ := h.meet_spec hc
    obtain ⟨-, hb', e'⟩ := h.meet_spec hc'
    have hsep' := hsep F' z z' iz iz' (fun e => hmne (by rw [e]))
      (fun e => (Pattern.mem_arcs_partner_iff iz).1 (e ▸ az') az) _
      (Set.Ioo_subset_Icc_self hb) _ (Set.Ioo_subset_Icc_self hb')
    rw [chordLength_congr (p := onArc Q s F' z _) (q := onArc Q s F' z' _)
      (fun v hv => (e v hv).symm) (fun v hv => (e' v hv).symm)] at hsep'
    simp only [meetPoint, chordLength_onArc] at hsep'
    rw [show k = meetParam P t Q s (F', y', z') by rw [hk, hm']; rfl, hβdef]
    refine hsep'.trans (mul_le_of_le_one_right (abs_nonneg _) ?_)
    exact chordLength_le_one
      (fun v _ => location_nonneg ⟨h.left_placing.pos _ ix.2.1, h.left_placing.lt_one _ ix.2.1⟩ v)
      (fun v _ => location_nonneg ⟨h.left_placing.pos _ ix.partner.2.1,
        h.left_placing.lt_one _ ix.partner.2.1⟩ v)
      (by simpa [onArc] using sum_onArc (u := t) ix 0)
      (by simpa [onArc] using sum_onArc (u := t) ix 1)
  rcases hne.lt_or_gt with hl | hl
  · refine ⟨_, (β - k) / β, Or.inl rfl, ?_, fun v _ => ?_⟩
    · rw [le_div_iff₀ hβ₀]
      rcases far with (e | e) | e
      · rw [e, sub_zero]
        nlinarith
      · linarith
      · rw [abs_of_neg (sub_neg.2 hl)] at e
        nlinarith
    · simp only [onArc]
      field_simp
      ring
  · refine ⟨_, (k - β) / (1 - β), Or.inr rfl, ?_, fun v _ => ?_⟩
    · rw [le_div_iff₀ (sub_pos.2 hβ₁)]
      rcases far with (e | e) | e
      · linarith
      · rw [e]
        nlinarith
      · rw [abs_of_pos (sub_pos.2 hl)] at e
        nlinarith
    · simp only [onArc]
      have := (sub_pos.2 hβ₁).ne'
      field_simp
      ring

/-- The crossings are crossings of the placed patterns at their points. -/
theorem Setting.crosses (h : Setting P t Q s) (hc : c ∈ crossings P t Q s) :
    Crosses P t Q s c.1 c.2.1 c.2.2 (meetPoint P t Q s c) := by
  obtain ⟨ix, iz, -⟩ := mem_crossings.1 hc
  obtain ⟨ha, hb, e⟩ := h.meet_spec hc
  exact ⟨ix, iz, ⟨_, ha.1, ha.2, fun v _ => rfl⟩, _, hb.1, hb.2, fun v hv => e v hv⟩

/-- **The corner at a turn** costs at least `d` times the saving at its crossing. -/
theorem Splice.le_cornerCost (h : Splice P t Q s γ a b) (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hP : IsSeparated P t d) (hQ : IsSeparated Q s d) (hc : c ∈ γ) :
    d * arcSaving P t Q s c.1 c.2.1 c.2.2 (meetPoint P t Q s c) ≤
      cornerCost c.1 (nodePoint P t Q s (pieceEnd P t Q s γ a c.1 (Sum.inr c)))
        (meetPoint P t Q s c)
        (nodePoint Q s P t (pieceEnd Q s P t (γ.image flipPair) b c.1 (Sum.inr (flipPair c)))) := by
  have hcc := h.locus.isMateClosed.subset hc
  obtain ⟨X, α, hX, hα, eX⟩ := exists_share h.setting h.left hQ hd hd₁ hcc hc
  obtain ⟨Z, β, hZ, hβ, eZ⟩ := exists_share h.setting.symm h.right hP hd hd₁
    (h.setting.flipPair_mem_crossings.2 hcc) (mem_image_of_mem flipPair hc)
  have e := (h.setting.meet_spec hcc).2.2
  have hle : arcSaving P t Q s c.1 c.2.1 c.2.2 (meetPoint P t Q s c) ≤
      cornerCost c.1 X (meetPoint P t Q s c) Z := by
    unfold arcSaving saving
    rcases hX with rfl | rfl <;> rcases hZ with rfl | rfl
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine (mul_le_mul_of_nonneg_left hle hd).trans
    (mul_cornerCost_le hd hα hβ eX fun v hv => (eZ v hv).trans ?_)
  rw [e v hv]

/-- **The saving of a splice**: the straight chords between the ends of the paths are shorter than
the colours by the distance of the arcs times the saving at a crossing. -/
theorem Splice.exists_saving (h : Splice P t Q s γ a b) (d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hP : IsSeparated P t d) (hQ : IsSeparated Q s d) :
    ∃ F x z q, Crosses P t Q s F x z q ∧
      (∑ F ∈ K.triangles.attach, ∑ e ∈ endsOf P a Q b with endEdge e ⊆ F.1,
          chordLength F.1 (endPoint P t Q s e) (endPoint P t Q s (h.farEnd F.2 e))) / 2 +
        d * arcSaving P t Q s F x z q ≤
      colourLength P t Q s a (jumpOf γ) + colourLength Q s P t b (jumpOf (γ.image flipPair)) := by
  classical
  obtain ⟨c, hc⟩ := h.locus.nonempty
  have hcc := h.locus.isMateClosed.subset hc
  refine ⟨_, _, _, _, h.setting.crosses hcc, ?_⟩
  set σ := d * arcSaving P t Q s c.1 c.2.1 c.2.2 (meetPoint P t Q s c) with hσ
  let L : Finset V → Dart V → ℝ := fun F δ => chordLength F (dartPoint P t Q s δ)
    (dartPoint P t Q s (Sum.map (pieceEnd P t Q s γ a F)
      (pieceEnd Q s P t (γ.image flipPair) b F) δ))
  have per : ∀ F : {F // F ∈ K.triangles},
      (∑ e ∈ endsOf P a Q b with endEdge e ⊆ F.1,
          chordLength F.1 (endPoint P t Q s e) (endPoint P t Q s (h.farEnd F.2 e))) +
        (if F.1 = c.1 then 2 * σ else 0) ≤ ∑ δ ∈ dartsIn P a Q b γ F.1, L F.1 δ := by
    rintro ⟨F, hF⟩
    obtain ⟨hα, hne⟩ := h.piece_spec hF
    let p : {δ // δ ∈ dartsIn P a Q b γ F} → EuclideanSpace ℝ F := fun δ =>
      (√2)⁻¹ • faceVec F (dartPoint P t Q s δ.1)
    have hp : ∀ δ, p (turnIn δ) = p δ := fun δ => by
      refine congrArg ((√2)⁻¹ • ·) ?_
      ext ⟨v, hv⟩
      exact h.dartPoint_turn δ.2 hv
    have hdist : ∀ u w, dist (p u) (p w) =
        chordLength F (dartPoint P t Q s u.1) (dartPoint P t Q s w.1) :=
      fun u w => dist_faceVec _ _ _
    have hleft : ∑ e ∈ endsOf P a Q b with endEdge e ⊆ F,
        chordLength F (endPoint P t Q s e) (endPoint P t Q s (h.farEnd hF e)) =
        ∑ X with turnIn X = X, dist (p X) (p (otherEnd (h.piece hF) turnIn X)) := by
      refine sum_bij (fun e he => endIn (mem_filter.1 he).1 (mem_filter.1 he).2)
        (fun e he => mem_filter.2 ⟨mem_univ _, Subtype.ext (turn_eq_self.2 ⟨e, rfl⟩)⟩)
        (fun e _ e' _ he => (Sum.inl_injective.sumMap Sum.inl_injective) (congrArg Subtype.val he))
        (fun X hX => ?_) fun e he => ?_
      · obtain ⟨e, he⟩ := turn_eq_self.1 (congrArg Subtype.val (mem_filter.1 hX).2)
        have hm := endDart_mem.1 (he ▸ X.2)
        exact ⟨e, mem_filter.2 hm, Subtype.ext he⟩
      · rw [hdist]
        simp only [endPoint, h.endDart_farEnd hF (mem_filter.1 he).1 (mem_filter.1 he).2]
        rfl
    have hright : ∑ δ, dist (p δ) (p (h.piece hF δ)) = ∑ δ ∈ dartsIn P a Q b γ F, L F δ := by
      rw [← sum_coe_sort (dartsIn P a Q b γ F)]
      exact sum_congr rfl fun δ _ => hdist _ _
    rw [hleft, ← hright]
    split_ifs with hFc
    · subst hFc
      let δ : {δ // δ ∈ dartsIn P a Q b γ c.1} := ⟨.inl (.inr c),
        inl_mem_disjSum.2 (inr_mem_disjSum.2 (mem_filter.2 ⟨hc, rfl⟩))⟩
      have hδ : turnIn δ ≠ δ := fun e => Sum.inr_ne_inl (congrArg Subtype.val e)
      refine le_trans ?_ (sum_otherEnd_add_le hα hne turnIn_turnIn hp hδ)
      refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ two_pos.le) _
      refine (h.le_cornerCost hd.le hd₁ hP hQ hc).trans_eq ?_
      rw [cornerAt, hdist, hdist, hdist, cornerCost,
        chordLength_comm c.1 (nodePoint P t Q s _) (meetPoint P t Q s c)]
      rfl
    · rw [add_zero]
      exact sum_otherEnd_le hα hne turnIn_turnIn hp
  have total : ∑ F ∈ K.triangles, ∑ δ ∈ dartsIn P a Q b γ F, L F δ =
      2 * (colourLength P t Q s a (jumpOf γ) +
        colourLength Q s P t b (jumpOf (γ.image flipPair))) := by
    rw [mul_add, ← h.left.sum_pieces h.setting h.locus.isMateClosed.subset,
      ← h.right.sum_pieces h.setting.symm
        (h.setting.isMateClosed_flip h.locus.isMateClosed).subset, ← sum_add_distrib]
    exact sum_congr rfl fun F _ => sum_disjSum _ _ _
  have key := (sum_le_sum fun F (_ : F ∈ K.triangles.attach) => per F).trans_eq
    ((sum_attach K.triangles fun F => ∑ δ ∈ dartsIn P a Q b γ F, L F δ).trans total)
  rw [sum_add_distrib, sum_attach K.triangles fun F => if F = c.1 then 2 * σ else 0,
    sum_ite_eq', if_pos (mem_crossings.1 hcc).1.1] at key
  linarith

end SmithConjecture.Exchange

end
