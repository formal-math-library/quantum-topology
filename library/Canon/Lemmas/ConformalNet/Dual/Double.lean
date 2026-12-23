/-
Doubles of embeddings of bicoloured intervals.
-/
import Canon.ConformalNet.Duality
import Canon.Lemmas.ConformalNet.PaddedInterval

/-!
# Doubles of embeddings

An embedding of bicoloured intervals is the identity of the coordinate near the colour change, so
its restriction to one part, together with the mirror image of that restriction, is again such an
embedding, of the doubles of that part.

## Main definitions

* `ConformalNet.BiInterval.Emb.whiteDouble`, `ConformalNet.BiInterval.Emb.blackDouble`: the
  doubles.
* `ConformalNet.BiInterval.whiteInPlace`, `whiteMirror`, `blackInPlace`, `blackMirror`: the two
  copies of an interval of one colour inside a double.
-/

open scoped ContDiff Topology

noncomputable section

namespace ConformalNet.BiInterval

variable {I J K : BiInterval}

/-- A smooth function with the properties of an extension is so near a point. -/
private theorem eventually_eq_self {F : ℝ → ℝ} (f : Emb I J)
    (hF : ∀ x : I.toInterval.carrier, F x = f.toFun x) : ∀ᶠ x in 𝓝 (0 : ℝ), F x = x := by
  obtain ⟨ε, hε, hf⟩ := f.eq_self_near
  filter_upwards [Icc_mem_nhds I.lo_neg I.hi_pos, Metric.ball_mem_nhds (0 : ℝ) hε] with x hx hb
  exact (hF ⟨x, hx⟩).trans (hf ⟨x, hx⟩ (by simpa [Metric.mem_ball, Real.dist_eq] using hb))

namespace Emb

private theorem mem_white {I : BiInterval} {x : ℝ} (hx : x ∈ I.mirrorWhite.toInterval.carrier) :
    -|x| ∈ I.toInterval.carrier ∧ -|x| ≤ 0 :=
  ⟨⟨le_neg.2 (abs_le.2 ⟨(neg_neg I.lo).symm ▸ hx.1, hx.2⟩),
    le_trans (neg_nonpos.2 (abs_nonneg x)) I.hi_pos.le⟩, neg_nonpos.2 (abs_nonneg x)⟩

private theorem mem_black {I : BiInterval} {x : ℝ} (hx : x ∈ I.mirrorBlack.toInterval.carrier) :
    |x| ∈ I.toInterval.carrier ∧ 0 ≤ |x| :=
  ⟨⟨I.lo_neg.le.trans (abs_nonneg x), abs_le.2 ⟨hx.1, hx.2⟩⟩, abs_nonneg x⟩

/-- The double of the white part of an embedding. -/
def whiteDouble (f : Emb I J) : Emb I.mirrorWhite J.mirrorWhite where
  toFun x :=
    ⟨if (x : ℝ) ≤ 0 then (f.toFun ⟨-|(x : ℝ)|, (mem_white x.2).1⟩ : ℝ)
      else -(f.toFun ⟨-|(x : ℝ)|, (mem_white x.2).1⟩ : ℝ), by
      have h := (f.toFun ⟨-|(x : ℝ)|, (mem_white x.2).1⟩).2
      have h' := f.apply_nonpos (x := ⟨-|(x : ℝ)|, (mem_white x.2).1⟩) (mem_white x.2).2
      split_ifs
      · exact ⟨h.1, h'.trans (neg_nonneg.2 J.lo_neg.le)⟩
      · exact ⟨J.lo_neg.le.trans (neg_nonneg.2 h'), neg_le_neg h.1⟩⟩
  exists_extension := by
    obtain ⟨F, hF, hf⟩ := f.toEmb.exists_extension
    have h0 := eventually_eq_self f fun x => (hf x).1
    let G : ℝ → ℝ := fun x => if x ≤ 0 then F x else -F (-x)
    have hG0 : ∀ᶠ x in 𝓝 (0 : ℝ), G x = x := by
      filter_upwards [h0, (continuous_neg.tendsto' 0 0 neg_zero).eventually h0] with x hx hx'
      simp only [G]
      split_ifs
      · exact hx
      · rw [hx', neg_neg]
    have hneg : ∀ t : ℝ, t < 0 → G =ᶠ[𝓝 t] F := fun t ht => by
      filter_upwards [eventually_lt_nhds ht] with x hx
      simp [G, hx.le]
    have hpos : ∀ t : ℝ, 0 < t → G =ᶠ[𝓝 t] fun x => -F (-x) := fun t ht => by
      filter_upwards [eventually_gt_nhds ht] with x hx
      simp [G, not_le.2 hx]
    have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun t => by
      rcases lt_trichotomy t 0 with ht | ht | ht
      · exact hF.contDiffAt.congr_of_eventuallyEq (hneg t ht)
      · subst ht
        exact contDiff_id.contDiffAt.congr_of_eventuallyEq hG0
      · exact ((hF.comp contDiff_neg).neg).contDiffAt.congr_of_eventuallyEq (hpos t ht)
    refine ⟨G, hG, fun x => ⟨?_, ?_⟩⟩
    · show (if (x : ℝ) ≤ 0 then F x else -F (-x)) = _
      split_ifs with hx
      · rw [← (hf ⟨-|(x : ℝ)|, (mem_white x.2).1⟩).1]
        simp [abs_of_nonpos hx]
      · show -F (-(x : ℝ)) = -(f.toFun ⟨-|(x : ℝ)|, (mem_white x.2).1⟩ : ℝ)
        rw [← (hf ⟨-|(x : ℝ)|, (mem_white x.2).1⟩).1]
        simp [abs_of_pos (not_le.1 hx)]
    · rcases lt_trichotomy (x : ℝ) 0 with ht | ht | ht
      · rw [Filter.EventuallyEq.deriv_eq (hneg _ ht)]
        have := (hf ⟨-|(x : ℝ)|, (mem_white x.2).1⟩).2
        simpa [abs_of_neg ht] using this
      · rw [ht, Filter.EventuallyEq.deriv_eq (f := fun y => y) hG0, deriv_id'']
        exact one_ne_zero
      · rw [Filter.EventuallyEq.deriv_eq (hpos _ ht), deriv.fun_neg, deriv_comp_neg, neg_neg]
        have := (hf ⟨-|(x : ℝ)|, (mem_white x.2).1⟩).2
        simpa [abs_of_pos ht] using this
  colours := by
    obtain ⟨ε, hε, hf⟩ := f.eq_self_near
    refine ⟨ε, hε, fun x hx => ?_⟩
    have h := hf ⟨-|(x : ℝ)|, (mem_white x.2).1⟩ (by simpa using hx)
    show (if (x : ℝ) ≤ 0 then _ else _) = (x : ℝ)
    rw [h]
    split_ifs with h'
    · simp [abs_of_nonpos h']
    · simp [abs_of_pos (not_le.1 h')]

/-- The double is the embedding and its mirror image. -/
theorem isWhiteDouble_whiteDouble (f : Emb I J) : IsWhiteDouble f f.whiteDouble := by
  refine fun x x' hx => ⟨fun h => ?_, fun h => ?_⟩
  · have he : (⟨-|(x' : ℝ)|, (mem_white x'.2).1⟩ : I.toInterval.carrier) = x :=
      Subtype.ext (show -|(x' : ℝ)| = (x : ℝ) by rw [h, abs_of_nonpos hx, neg_neg])
    show (if (x' : ℝ) ≤ 0 then _ else _) = _
    rw [if_pos (h ▸ hx), he]
  · have he : (⟨-|(x' : ℝ)|, (mem_white x'.2).1⟩ : I.toInterval.carrier) = x :=
      Subtype.ext (show -|(x' : ℝ)| = (x : ℝ) by rw [h, abs_neg, abs_of_nonpos hx, neg_neg])
    show (if (x' : ℝ) ≤ 0 then _ else _) = _
    rw [he]
    split_ifs with h'
    · rw [show x = ⟨0, zero_mem_carrier I⟩ from Subtype.ext (le_antisymm hx (by linarith)),
        f.apply_zero, neg_zero]
    · rfl

/-- An embedding has one white double. -/
theorem eq_whiteDouble {f : Emb I J} {G : Emb I.mirrorWhite J.mirrorWhite}
    (hG : IsWhiteDouble f G) : G = f.whiteDouble := by
  refine Emb.ext (funext fun x' => Subtype.ext ?_)
  obtain ⟨hm, hn⟩ := mem_white x'.2
  rcases le_or_gt (x' : ℝ) 0 with hx | hx
  · have e : (x' : ℝ) = -|(x' : ℝ)| := by rw [abs_of_nonpos hx, neg_neg]
    exact ((hG ⟨_, hm⟩ x' hn).1 e).trans ((isWhiteDouble_whiteDouble f ⟨_, hm⟩ x' hn).1 e).symm
  · have e : (x' : ℝ) = - -|(x' : ℝ)| := by rw [neg_neg, abs_of_pos hx]
    exact ((hG ⟨_, hm⟩ x' hn).2 e).trans ((isWhiteDouble_whiteDouble f ⟨_, hm⟩ x' hn).2 e).symm

/-- The double of the identity. -/
theorem whiteDouble_id : (Emb.id I).whiteDouble = Emb.id I.mirrorWhite :=
  (eq_whiteDouble fun _ _ _ => ⟨fun h => h, fun h => h⟩).symm

/-- The double of a composite. -/
theorem whiteDouble_comp (g : Emb J K) (f : Emb I J) :
    (g.comp f).whiteDouble = g.whiteDouble.comp f.whiteDouble :=
  (eq_whiteDouble fun x x' hx =>
    ⟨fun h => (isWhiteDouble_whiteDouble g (f.toFun x) _ (f.apply_nonpos hx)).1
        ((isWhiteDouble_whiteDouble f x x' hx).1 h),
      fun h => (isWhiteDouble_whiteDouble g (f.toFun x) _ (f.apply_nonpos hx)).2
        ((isWhiteDouble_whiteDouble f x x' hx).2 h)⟩).symm

/-- The double of the black part of an embedding. -/
def blackDouble (f : Emb I J) : Emb I.mirrorBlack J.mirrorBlack where
  toFun x :=
    ⟨if 0 ≤ (x : ℝ) then (f.toFun ⟨|(x : ℝ)|, (mem_black x.2).1⟩ : ℝ)
      else -(f.toFun ⟨|(x : ℝ)|, (mem_black x.2).1⟩ : ℝ), by
      have h := (f.toFun ⟨|(x : ℝ)|, (mem_black x.2).1⟩).2
      have h' := f.apply_nonneg (x := ⟨|(x : ℝ)|, (mem_black x.2).1⟩) (mem_black x.2).2
      split_ifs
      · exact ⟨(neg_nonpos.2 J.hi_pos.le).trans h', h.2⟩
      · exact ⟨neg_le_neg h.2, (neg_nonpos.2 h').trans J.hi_pos.le⟩⟩
  exists_extension := by
    obtain ⟨F, hF, hf⟩ := f.toEmb.exists_extension
    have h0 := eventually_eq_self f fun x => (hf x).1
    let G : ℝ → ℝ := fun x => if 0 ≤ x then F x else -F (-x)
    have hG0 : ∀ᶠ x in 𝓝 (0 : ℝ), G x = x := by
      filter_upwards [h0, (continuous_neg.tendsto' 0 0 neg_zero).eventually h0] with x hx hx'
      simp only [G]
      split_ifs
      · exact hx
      · rw [hx', neg_neg]
    have hpos : ∀ t : ℝ, 0 < t → G =ᶠ[𝓝 t] F := fun t ht => by
      filter_upwards [eventually_gt_nhds ht] with x hx
      simp [G, hx.le]
    have hneg : ∀ t : ℝ, t < 0 → G =ᶠ[𝓝 t] fun x => -F (-x) := fun t ht => by
      filter_upwards [eventually_lt_nhds ht] with x hx
      simp [G, not_le.2 hx]
    have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun t => by
      rcases lt_trichotomy t 0 with ht | ht | ht
      · exact ((hF.comp contDiff_neg).neg).contDiffAt.congr_of_eventuallyEq (hneg t ht)
      · subst ht
        exact contDiff_id.contDiffAt.congr_of_eventuallyEq hG0
      · exact hF.contDiffAt.congr_of_eventuallyEq (hpos t ht)
    refine ⟨G, hG, fun x => ⟨?_, ?_⟩⟩
    · show (if 0 ≤ (x : ℝ) then F x else -F (-x)) = _
      split_ifs with hx
      · rw [← (hf ⟨|(x : ℝ)|, (mem_black x.2).1⟩).1]
        simp [abs_of_nonneg hx]
      · show -F (-(x : ℝ)) = -(f.toFun ⟨|(x : ℝ)|, (mem_black x.2).1⟩ : ℝ)
        rw [← (hf ⟨|(x : ℝ)|, (mem_black x.2).1⟩).1]
        simp [abs_of_neg (not_le.1 hx)]
    · rcases lt_trichotomy (x : ℝ) 0 with ht | ht | ht
      · rw [Filter.EventuallyEq.deriv_eq (hneg _ ht), deriv.fun_neg, deriv_comp_neg, neg_neg]
        have := (hf ⟨|(x : ℝ)|, (mem_black x.2).1⟩).2
        simpa [abs_of_neg ht] using this
      · rw [ht, Filter.EventuallyEq.deriv_eq (f := fun y => y) hG0, deriv_id'']
        exact one_ne_zero
      · rw [Filter.EventuallyEq.deriv_eq (hpos _ ht)]
        have := (hf ⟨|(x : ℝ)|, (mem_black x.2).1⟩).2
        simpa [abs_of_pos ht] using this
  colours := by
    obtain ⟨ε, hε, hf⟩ := f.eq_self_near
    refine ⟨ε, hε, fun x hx => ?_⟩
    have h := hf ⟨|(x : ℝ)|, (mem_black x.2).1⟩ (by simpa using hx)
    show (if 0 ≤ (x : ℝ) then _ else _) = (x : ℝ)
    rw [h]
    split_ifs with h'
    · exact abs_of_nonneg h'
    · simp [abs_of_neg (not_le.1 h')]

/-- The double is the embedding and its mirror image. -/
theorem isBlackDouble_blackDouble (f : Emb I J) : IsBlackDouble f f.blackDouble := by
  refine fun x x' hx => ⟨fun h => ?_, fun h => ?_⟩
  · have he : (⟨|(x' : ℝ)|, (mem_black x'.2).1⟩ : I.toInterval.carrier) = x :=
      Subtype.ext (show |(x' : ℝ)| = (x : ℝ) by rw [h, abs_of_nonneg hx])
    show (if 0 ≤ (x' : ℝ) then _ else _) = _
    rw [if_pos (h ▸ hx), he]
  · have he : (⟨|(x' : ℝ)|, (mem_black x'.2).1⟩ : I.toInterval.carrier) = x :=
      Subtype.ext (show |(x' : ℝ)| = (x : ℝ) by rw [h, abs_neg, abs_of_nonneg hx])
    show (if 0 ≤ (x' : ℝ) then _ else _) = _
    rw [he]
    split_ifs with h'
    · rw [show x = ⟨0, zero_mem_carrier I⟩ from Subtype.ext (le_antisymm (by linarith) hx),
        f.apply_zero, neg_zero]
    · rfl

/-- An embedding has one black double. -/
theorem eq_blackDouble {f : Emb I J} {G : Emb I.mirrorBlack J.mirrorBlack}
    (hG : IsBlackDouble f G) : G = f.blackDouble := by
  refine Emb.ext (funext fun x' => Subtype.ext ?_)
  obtain ⟨hm, hn⟩ := mem_black x'.2
  rcases le_or_gt 0 (x' : ℝ) with hx | hx
  · have e : (x' : ℝ) = |(x' : ℝ)| := (abs_of_nonneg hx).symm
    exact ((hG ⟨_, hm⟩ x' hn).1 e).trans ((isBlackDouble_blackDouble f ⟨_, hm⟩ x' hn).1 e).symm
  · have e : (x' : ℝ) = -|(x' : ℝ)| := by rw [abs_of_neg hx, neg_neg]
    exact ((hG ⟨_, hm⟩ x' hn).2 e).trans ((isBlackDouble_blackDouble f ⟨_, hm⟩ x' hn).2 e).symm

/-- The double of the identity. -/
theorem blackDouble_id : (Emb.id I).blackDouble = Emb.id I.mirrorBlack :=
  (eq_blackDouble fun _ _ _ => ⟨fun h => h, fun h => h⟩).symm

/-- The double of a composite. -/
theorem blackDouble_comp (g : Emb J K) (f : Emb I J) :
    (g.comp f).blackDouble = g.blackDouble.comp f.blackDouble :=
  (eq_blackDouble fun x x' hx =>
    ⟨fun h => (isBlackDouble_blackDouble g (f.toFun x) _ (f.apply_nonneg hx)).1
        ((isBlackDouble_blackDouble f x x' hx).1 h),
      fun h => (isBlackDouble_blackDouble g (f.toFun x) _ (f.apply_nonneg hx)).2
        ((isBlackDouble_blackDouble f x x' hx).2 h)⟩).symm

end Emb

variable {L : Interval}

/-- A white interval in its place inside the white double. -/
def whiteInPlace (g : WhiteEmb L I) : WhiteEmb L I.mirrorWhite :=
  ⟨⟨fun u => ⟨g.toFun u, (g.toFun u).2.1, (g.neg u).le.trans (neg_nonneg.2 I.lo_neg.le)⟩,
    g.toEmb.exists_extension⟩, g.neg⟩

/-- The mirror image of a white interval inside the white double. -/
def whiteMirror (g : WhiteEmb L I) : BlackEmb L.reverse I.mirrorWhite :=
  ⟨⟨fun u => ⟨-(g.toFun ⟨-u, Interval.neg_mem_of_reverse u.2⟩ : ℝ), by
      have h := (g.toFun ⟨-u, Interval.neg_mem_of_reverse u.2⟩).2
      exact ⟨I.lo_neg.le.trans (neg_nonneg.2 (g.neg _).le), neg_le_neg h.1⟩⟩,
    g.toEmb.reverse.exists_extension⟩, fun _ => neg_pos.2 (g.neg _)⟩

/-- A black interval in its place inside the black double. -/
def blackInPlace (g : BlackEmb L I) : BlackEmb L I.mirrorBlack :=
  ⟨⟨fun u => ⟨g.toFun u, (neg_nonpos.2 I.hi_pos.le).trans (g.pos u).le, (g.toFun u).2.2⟩,
    g.toEmb.exists_extension⟩, g.pos⟩

/-- The mirror image of a black interval inside the black double. -/
def blackMirror (g : BlackEmb L I) : WhiteEmb L.reverse I.mirrorBlack :=
  ⟨⟨fun u => ⟨-(g.toFun ⟨-u, Interval.neg_mem_of_reverse u.2⟩ : ℝ), by
      have h := (g.toFun ⟨-u, Interval.neg_mem_of_reverse u.2⟩).2
      exact ⟨neg_le_neg h.2, (neg_nonpos.2 (g.pos _).le).trans I.hi_pos.le⟩⟩,
    g.toEmb.reverse.exists_extension⟩, fun _ => neg_lt_zero.2 (g.pos _)⟩

/-- The left end of the oriented white double. -/
theorem mirrorWhite_oriented_lo (I : BiInterval) : I.mirrorWhite.oriented.lo = I.lo := by
  cases h : I.positive <;> simp [mirrorWhite, oriented, h]

/-- The right end of the oriented white double. -/
theorem mirrorWhite_oriented_hi (I : BiInterval) : I.mirrorWhite.oriented.hi = -I.lo := by
  cases h : I.positive <;> simp [mirrorWhite, oriented, h]

/-- The left end of the oriented black double. -/
theorem mirrorBlack_oriented_lo (I : BiInterval) : I.mirrorBlack.oriented.lo = -I.hi := by
  cases h : I.positive <;> simp [mirrorBlack, oriented, h]

/-- The right end of the oriented black double. -/
theorem mirrorBlack_oriented_hi (I : BiInterval) : I.mirrorBlack.oriented.hi = I.hi := by
  cases h : I.positive <;> simp [mirrorBlack, oriented, h]

end ConformalNet.BiInterval
