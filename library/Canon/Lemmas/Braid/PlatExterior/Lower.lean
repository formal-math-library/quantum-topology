/-
The lower half of the interior of a plat exterior.
-/
import Canon.Lemmas.Braid.PlatExterior.Manifold
import Canon.Lemmas.Braid.BookRegionsContractible
import Canon.Lemmas.SingularHomology.ContractibleSheets
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# The lower half of the interior of a plat exterior

The interior points of the exterior of the empty word below the level `1 / 2` form the union of
two open sets, the points on either side of the real plane together with the points off narrow
bands about the cores.  Both sides are contractible and their intersection falls into contractible
pieces, one more than there are cores.  So the lower half is path-connected, it has no homology
above degree one, and its first homology embeds into the functions on the cores.

## Main definitions

* `Braid.PlatExterior.openStraight`, `Braid.PlatExterior.lower`: the interior and its lower half.

## Main results

* `Braid.PlatExterior.mem_openStraight_iff`: the interior consists of the interior points.
* `Braid.PlatExterior.isPathConnected_lower`, `Braid.PlatExterior.subsingleton_lower`,
  `Braid.PlatExterior.exists_injective_lower`: the homology of the lower half.
-/

noncomputable section

open Set Filter Topology CategoryTheory AlgebraicTopology SingularHomology

namespace Braid

namespace PlatExterior

open Straighten

/-- The whole numbers as coefficients. -/
abbrev intCoeff : ModuleCat.{0} ℤ :=
  ModuleCat.of ℤ (ULift.{0} ℤ)

variable {m r : ℕ}

/-- The points at which all functions of the exterior of the empty word are positive. -/
def openStraight (m r : ℕ) : Set (ℂ × ℝ) :=
  {q | ∀ j, 0 < straightFun m r j q}

/-- The interior points below the level `1 / 2`. -/
def lower (m r : ℕ) : Set (ℂ × ℝ) :=
  openStraight m r ∩ {q | q.2 < 1 / 2}

/-- The points off the bands of width `1 / 4` about the cores, read in their planes. -/
def offBand (m r : ℕ) : Set (ℂ × ℝ) :=
  {q | (∀ k : Fin m, 1 / 8 < |q.1.re - k.val|) ∧ ∀ i : Fin r, 1 / 8 < |loopRadius m i q - 1 / 2|}

/-- One side of the lower half: `s` is `1` or `-1`. -/
def lowerSide (m r : ℕ) (s : ℝ) : Set (ℂ × ℝ) :=
  lower m r ∩ ({q | 0 < s * q.1.im} ∪ offBand m r)

/-- The pieces of the intersection of the two sides. -/
def lowerPiece (m r : ℕ) : Option (Fin m ⊕ Fin r) → Set (ℂ × ℝ)
  | some (.inl k) =>
      lower m r ∩ offBand m r ∩ {q | q.1.re < k.val ∧ ∀ j : Fin m, j < k → (j.val : ℝ) < q.1.re}
  | some (.inr i) => lower m r ∩ offBand m r ∩ {q | loopRadius m i q < 1 / 2}
  | none => lower m r ∩ offBand m r ∩
      {q | (∀ k : Fin m, (k.val : ℝ) < q.1.re) ∧ ∀ i : Fin r, 1 / 2 < loopRadius m i q}

/-- The open box of the lower half. -/
def lowerBox (m r : ℕ) : Set (ℂ × ℝ) :=
  {q | (q.1.re ∈ Ioo (-1 : ℝ) (((m + 2 * r : ℕ) : ℝ) - 1 / 8) ∧ q.1.im ∈ Ioo (-3 : ℝ) 3) ∧
    q.2 ∈ Ioo (-2 : ℝ) (1 / 2)}

/-- The box is convex. -/
theorem convex_lowerBox : Convex ℝ (lowerBox m r) :=
  ((((convex_Ioo _ _).linear_preimage (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℝ))).inter
    ((convex_Ioo _ _).linear_preimage (Complex.imLm.comp (LinearMap.fst ℝ ℂ ℝ)))).inter
    ((convex_Ioo _ _).linear_preimage (LinearMap.snd ℝ ℂ ℝ)))

/-- The lower half in coordinates. -/
theorem mem_lower_iff {q : ℂ × ℝ} :
    q ∈ lower m r ↔ q ∈ lowerBox m r ∧
      (∀ k : Fin m, 1 / 64 < (q.1.re - k.val) ^ 2 + q.1.im ^ 2) ∧
      ∀ i : Fin r, 1 / 64 < (loopRadius m i q - 1 / 2) ^ 2 + q.1.im ^ 2 := by
  have key : ∀ x : ℝ, 0 < ‖q.1 - (x : ℂ)‖ - 1 / 8 ↔
      1 / 64 < (q.1.re - x) ^ 2 + q.1.im ^ 2 := by
    intro x
    rw [sub_pos, ← sq_lt_sq₀ (by norm_num) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring_nf
  simp only [lower, openStraight, lowerBox, mem_inter_iff, mem_ofPred_eq, mem_Ioo, Sum.forall,
    straightFun, Fin.forall_fin_succ, Fin.forall_fin_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, and_true, sub_pos, loopFun]
  have key' : ∀ k : Fin m, 1 / 8 < ‖q.1 - (k.val : ℂ)‖ ↔
      1 / 64 < (q.1.re - k.val) ^ 2 + q.1.im ^ 2 := fun k => by
    rw [← key k.val, sub_pos, Complex.ofReal_natCast]
  simp only [key']
  constructor
  · rintro ⟨⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8⟩, h9⟩
    exact ⟨⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, h9⟩, h7, h8⟩
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩, h7, h8⟩
    exact ⟨⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      h7, h8⟩, h6⟩

/-- Off the bands a point of the box lies in the lower half. -/
theorem mem_lower_of_offBand {q : ℂ × ℝ} (h : q ∈ lowerBox m r) (h' : q ∈ offBand m r) :
    q ∈ lower m r := by
  have key : ∀ {a b : ℝ}, 1 / 8 < |a| → 1 / 64 < a ^ 2 + b ^ 2 := fun {a b} ha => by
    nlinarith [sq_nonneg b, sq_abs a]
  exact mem_lower_iff.2 ⟨h, fun k => key (h'.1 k), fun i => key (h'.2 i)⟩

/-- The places of a pair lie to the right of the free ends. -/
theorem add_half_le_pairCentre (m i : ℕ) : (m : ℝ) + 1 / 2 ≤ pairCentre m i := by
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [pairCentre]
  linarith

/-- The middles of two pairs have distance at least two. -/
theorem two_le_abs_pairCentre_sub {i j : ℕ} (h : i ≠ j) :
    2 ≤ |pairCentre m i - pairCentre m j| := by
  simp only [pairCentre, le_abs]
  rcases lt_or_gt_of_ne h with g | g
  · right; linarith [(by exact_mod_cast g : (i : ℝ) + 1 ≤ j)]
  · left; linarith [(by exact_mod_cast g : (j : ℝ) + 1 ≤ i)]

/-- The radius of a pair is at least the distance of the real part from its middle. -/
theorem abs_re_le_loopRadius (i : ℕ) (q : ℂ × ℝ) :
    |q.1.re - pairCentre m i| ≤ loopRadius m i q :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- The set of positive values is open. -/
theorem isOpen_openStraight : IsOpen (openStraight m r) := by
  have : openStraight m r = ⋂ j, {q | 0 < straightFun m r j q} := by
    ext q
    simp [openStraight]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_straightFun j)

/-- The interior of the exterior of the empty word. -/
theorem mem_openStraight_iff {q : ℂ × ℝ} : q ∈ openStraight m r ↔ straight m r ∈ 𝓝 q := by
  refine ⟨fun h => mem_of_superset (isOpen_openStraight.mem_nhds h)
    fun p hp => mem_straight_iff.2 fun j => (hp j).le, fun h => ?_⟩
  have hq := mem_of_mem_nhds h
  intro j
  refine lt_of_le_of_ne (mem_straight_iff.1 hq j) fun hj => ?_
  obtain ⟨v, U, -, hU, hqU, hmono⟩ := exists_vector_straightFun hq hj.symm
  have hc : Tendsto (fun t : ℝ => q - t • v) (𝓝 0) (𝓝 q) := by
    have h2 : Continuous fun t : ℝ => q - t • v := by fun_prop
    simpa using h2.tendsto 0
  obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ :=
    ((((hc.eventually h).and (hc.eventually (hU.mem_nhds hqU))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h1 := hmono j hj.symm _ ht2 t ht0 (by rw [sub_add_cancel]; exact hqU)
  rw [sub_add_cancel, ← hj] at h1
  exact absurd (mem_straight_iff.1 ht1 j) (not_le.2 h1)

/-- The lower half is open. -/
theorem isOpen_lower : IsOpen (lower m r) :=
  isOpen_openStraight.inter (isOpen_lt continuous_snd continuous_const)

/-- The complement of the bands is open. -/
theorem isOpen_offBand : IsOpen (offBand m r) := by
  have : offBand m r = (⋂ k : Fin m, {q : ℂ × ℝ | 1 / 8 < |q.1.re - k.val|}) ∩
      ⋂ i : Fin r, {q : ℂ × ℝ | 1 / 8 < |loopRadius m i q - 1 / 2|} := by
    ext q
    simp [offBand]
  rw [this]
  refine (isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_)
  unfold loopRadius
  fun_prop

/-- The two sides are open. -/
theorem isOpen_lowerSide (s : ℝ) : IsOpen (lowerSide m r s) :=
  isOpen_lower.inter ((isOpen_lt continuous_const (by fun_prop)).union isOpen_offBand)

/-- The two sides cover the lower half and meet off the bands. -/
theorem isCoverSquare_lower :
    IsCoverSquare (lower m r ∩ offBand m r) (lowerSide m r 1) (lowerSide m r (-1)) (lower m r) := by
  refine ⟨isOpen_lowerSide _, isOpen_lowerSide _, ?_, ?_⟩
  · ext q
    simp only [lowerSide, mem_inter_iff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h, h1 | h1⟩, -, h2 | h2⟩
      · linarith
      all_goals exact ⟨h, by assumption⟩
    · exact fun ⟨h, h1⟩ => ⟨⟨h, Or.inr h1⟩, h, Or.inr h1⟩
  · ext q
    simp only [lowerSide, mem_inter_iff, mem_union, mem_ofPred_eq, one_mul, neg_one_mul]
    refine ⟨fun h => h.elim And.left And.left, fun h => ?_⟩
    rcases lt_trichotomy q.1.im 0 with hy | hy | hy
    · exact Or.inr ⟨h, Or.inl (by linarith)⟩
    · refine Or.inl ⟨h, Or.inr ?_⟩
      obtain ⟨-, h1, h2⟩ := mem_lower_iff.1 h
      have key : ∀ a : ℝ, 1 / 64 < a ^ 2 + q.1.im ^ 2 → 1 / 8 < |a| := fun a ha => by
        rw [hy, zero_pow two_ne_zero, add_zero] at ha
        rw [← sq_lt_sq₀ (by norm_num) (abs_nonneg _), sq_abs]
        linarith
      exact ⟨fun k => key _ (h1 k), fun i => key _ (h2 i)⟩
    · exact Or.inl ⟨h, Or.inl hy⟩

/-- Each side of the lower half is contractible. -/
theorem contractibleSpace_lowerSide {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ContractibleSpace ↥(lowerSide m r s) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hbox : ∀ q : ℂ × ℝ, q ∈ lowerBox m r → q.1.im = 2 * s → q ∈ lowerSide m r s := by
    intro q hq hy
    refine ⟨mem_lower_iff.2 ⟨hq, fun k => ?_, fun i => ?_⟩, Or.inl ?_⟩
    · rw [hy]; nlinarith
    · rw [hy]; nlinarith
    · simp only [mem_ofPred_eq, hy]
      nlinarith
  have hpush : ∀ q : ℂ × ℝ, q ∈ lowerBox m r →
      ((⟨q.1.re, 2 * s⟩ : ℂ), q.2) ∈ lowerBox m r := fun q hq =>
    ⟨⟨hq.1.1, by rcases hs with rfl | rfl <;> norm_num⟩, hq.2⟩
  refine Convex.contractibleSpace_of_segment_subset
    (L := lowerBox m r ∩ {q | q.1.im = 2 * s}) (φ := fun q => ((⟨q.1.re, 2 * s⟩ : ℂ), q.2))
    (convex_lowerBox.inter ((convex_singleton (2 * s)).linear_preimage
      (Complex.imLm.comp (LinearMap.fst ℝ ℂ ℝ))))
    (fun q hq => hbox q hq.1 hq.2) ?_ ?_ ?_ ?_
  · refine ⟨((⟨-1 / 2, 2 * s⟩ : ℂ), 0), hbox _ ⟨⟨⟨by norm_num, ?_⟩, ?_⟩, by norm_num⟩ rfl⟩
    · simp only
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((m + 2 * r : ℕ) : ℝ))]
    · rcases hs with rfl | rfl <;> norm_num
  · exact (Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous fun q : ℂ × ℝ => (q.1.re, 2 * s) by fun_prop)).prodMk continuous_snd
  · exact fun q hq => ⟨hpush q (mem_lower_iff.1 hq.1).1, rfl⟩
  rintro q ⟨hq, hside⟩ p hp
  obtain ⟨hqb, hq1, hq2⟩ := mem_lower_iff.1 hq
  have hpb := convex_lowerBox.segment_subset hqb (hpush q hqb) hp
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  set p : ℂ × ℝ := a • q + b • ((⟨q.1.re, 2 * s⟩ : ℂ), q.2) with hp
  have hre : p.1.re = q.1.re := by simp [hp, ← add_mul, hab]
  have hz : p.2 = q.2 := by simp [hp, ← add_mul, hab]
  have him : p.1.im = a * q.1.im + b * (2 * s) := by simp [hp]
  have hρ : ∀ i, loopRadius m i p = loopRadius m i q := fun i => by
    simp [loopRadius, hre, hz]
  rcases hside with hy | hoff
  · simp only [mem_ofPred_eq] at hy
    have hsy : 0 < s * p.1.im := by
      rw [him]
      rcases ha.eq_or_lt with rfl | ha'
      · nlinarith
      · nlinarith [mul_pos ha' hy, mul_nonneg hb (mul_self_nonneg s)]
    have hsq : min (q.1.im ^ 2) 4 ≤ p.1.im ^ 2 := by
      have h1 : min (s * q.1.im) 2 ≤ s * p.1.im := by
        rw [him]
        rcases le_total (s * q.1.im) 2 with h | h
        · rw [min_eq_left h]; nlinarith
        · rw [min_eq_right h]; nlinarith
      have h2 : (s * p.1.im) ^ 2 = p.1.im ^ 2 := by rw [mul_pow, sq s, hs2, one_mul]
      have h3 : (s * q.1.im) ^ 2 = q.1.im ^ 2 := by rw [mul_pow, sq s, hs2, one_mul]
      rcases le_total (s * q.1.im) 2 with h | h
      · rw [min_eq_left h] at h1
        exact (min_le_left _ _).trans (by rw [← h2, ← h3]; gcongr)
      · rw [min_eq_right h] at h1
        exact (min_le_right _ _).trans (by rw [← h2]; nlinarith)
    refine ⟨mem_lower_iff.2 ⟨hpb, fun k => ?_, fun i => ?_⟩, Or.inl hsy⟩
    · rw [hre]
      rcases min_le_iff.1 hsq with h | h
      · linarith [hq1 k]
      · nlinarith [sq_nonneg (q.1.re - k.val)]
    · rw [hρ]
      rcases min_le_iff.1 hsq with h | h
      · linarith [hq2 i]
      · nlinarith [sq_nonneg (loopRadius m i q - 1 / 2)]
  · have hoff' : p ∈ offBand m r :=
      ⟨fun k => hre ▸ hoff.1 k, fun i => (hρ i).symm ▸ hoff.2 i⟩
    exact ⟨mem_lower_of_offBand hpb hoff', Or.inr hoff'⟩

/-- The set of the piece of a free end in coordinates. -/
theorem lowerPiece_inl (k : Fin m) :
    lowerPiece m r (some (.inl k)) = lowerBox m r ∩
      ({q | q.1.re < (k.val : ℝ) - 1 / 8} ∩
        ⋂ j : Fin m, ⋂ (_ : j < k), {q | (j.val : ℝ) + 1 / 8 < q.1.re}) := by
  ext q
  simp only [lowerPiece, mem_inter_iff, mem_ofPred_eq, mem_iInter]
  constructor
  · rintro ⟨⟨hq, hoff⟩, h1, h2⟩
    refine ⟨(mem_lower_iff.1 hq).1, ?_, fun j hj => ?_⟩
    · have := hoff.1 k
      rw [abs_of_neg (sub_neg.2 h1)] at this
      linarith
    · have := hoff.1 j
      rw [abs_of_pos (sub_pos.2 (h2 j hj))] at this
      linarith
  · rintro ⟨hq, h1, h2⟩
    have hoff : q ∈ offBand m r := by
      refine ⟨fun j => ?_, fun i => ?_⟩
      · rcases lt_or_ge j k with h | h
        · exact lt_abs.2 (Or.inl (by linarith [h2 j h]))
        · have : (k.val : ℝ) ≤ j.val := by exact_mod_cast h
          exact lt_abs.2 (Or.inr (by linarith))
      · have h3 := abs_re_le_loopRadius (m := m) i.val q
        have h4 := neg_le_abs (q.1.re - pairCentre m i)
        have h5 : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
        exact lt_abs.2 (Or.inl (by linarith [add_half_le_pairCentre m i]))
    exact ⟨⟨mem_lower_of_offBand hq hoff, hoff⟩, by linarith, fun j hj => by linarith [h2 j hj]⟩

/-- The set of the piece of a pair in coordinates. -/
theorem lowerPiece_inr (i : Fin r) :
    lowerPiece m r (some (.inr i)) = lowerBox m r ∩ {q | loopRadius m i q < 3 / 8} := by
  ext q
  simp only [lowerPiece, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hq, hoff⟩, h1⟩
    refine ⟨(mem_lower_iff.1 hq).1, ?_⟩
    have := hoff.2 i
    rw [abs_of_neg (sub_neg.2 h1)] at this
    linarith
  · rintro ⟨hq, h1⟩
    have h2 := abs_le.1 ((abs_re_le_loopRadius (m := m) i.val q).trans h1.le)
    have hoff : q ∈ offBand m r := by
      refine ⟨fun k => ?_, fun j => ?_⟩
      · have h5 : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
        exact lt_abs.2 (Or.inl (by linarith [add_half_le_pairCentre m i]))
      · rcases eq_or_ne j i with rfl | hne
        · exact lt_abs.2 (Or.inr (by linarith))
        · have h3 := abs_re_le_loopRadius (m := m) j.val q
          have h4 := two_le_abs_pairCentre_sub (m := m) (fun e => hne (Fin.ext e))
          have h5 := le_abs_self (q.1.re - pairCentre m j)
          have h6 := neg_le_abs (q.1.re - pairCentre m j)
          rcases le_abs.1 h4 with h | h <;> exact lt_abs.2 (Or.inl (by linarith))
    exact ⟨⟨mem_lower_of_offBand hq hoff, hoff⟩, by linarith⟩

/-- The set of the outer piece in coordinates. -/
theorem lowerPiece_none :
    lowerPiece m r none = lowerBox m r ∩ ((⋂ k : Fin m, {q | (k.val : ℝ) + 1 / 8 < q.1.re}) ∩
      ⋂ i : Fin r, {q | 5 / 8 < loopRadius m i q}) := by
  ext q
  simp only [lowerPiece, mem_inter_iff, mem_ofPred_eq, mem_iInter]
  constructor
  · rintro ⟨⟨hq, hoff⟩, h1, h2⟩
    refine ⟨(mem_lower_iff.1 hq).1, fun k => ?_, fun i => ?_⟩
    · have := hoff.1 k
      rw [abs_of_pos (sub_pos.2 (h1 k))] at this
      linarith
    · have := hoff.2 i
      rw [abs_of_pos (sub_pos.2 (h2 i))] at this
      linarith
  · rintro ⟨hq, h1, h2⟩
    have hoff : q ∈ offBand m r := ⟨fun k => lt_abs.2 (Or.inl (by linarith [h1 k])),
      fun i => lt_abs.2 (Or.inl (by linarith [h2 i]))⟩
    exact ⟨⟨mem_lower_of_offBand hq hoff, hoff⟩, fun k => by linarith [h1 k],
      fun i => by linarith [h2 i]⟩

/-- The inside of the curve of a pair is convex. -/
theorem convex_loopRadius_lt (i : ℕ) {c : ℝ} (hc : 0 < c) :
    Convex ℝ {q : ℂ × ℝ | loopRadius m i q < c} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, loopRadius, Real.sqrt_lt' hc] at hp hq ⊢
  set u := p.1.re - pairCentre m i
  set v := q.1.re - pairCentre m i
  set g := max 0 (|p.2| - 1)
  set h := max 0 (|q.2| - 1)
  have h1 : (a • p + b • q).1.re - pairCentre m i = a * u + b * v := by
    simp [u, v]
    linear_combination pairCentre m i * hab
  have h2 : max 0 (|(a • p + b • q).2| - 1) ≤ a * g + b * h := by
    refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _))
      (mul_nonneg hb (le_max_left _ _))) ?_
    have h3 : |(a • p + b • q).2| ≤ a * |p.2| + b * |q.2| := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h4 : |p.2| - 1 ≤ g := le_max_right _ _
    have h5 : |q.2| - 1 ≤ h := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h4 ha, mul_le_mul_of_nonneg_left h5 hb]
  have key : ∀ x y : ℝ, (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := fun x y => by
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  rw [h1]
  have h6 : max 0 (|(a • p + b • q).2| - 1) ^ 2 ≤ (a * g + b * h) ^ 2 := by
    gcongr
  rcases ha.eq_or_lt with rfl | ha'
  · nlinarith [key u v, key g h]
  · nlinarith [key u v, key g h, mul_lt_mul_of_pos_left hp ha',
      mul_le_mul_of_nonneg_left hq.le hb]

/-- The pieces are contractible. -/
theorem contractibleSpace_lowerPiece (t : Option (Fin m ⊕ Fin r)) :
    ContractibleSpace ↥(lowerPiece m r t) := by
  rcases t with _ | k | i
  · rw [lowerPiece_none]
    set S := lowerBox m r ∩ ((⋂ k : Fin m, {q : ℂ × ℝ | (k.val : ℝ) + 1 / 8 < q.1.re}) ∩
      ⋂ i : Fin r, {q : ℂ × ℝ | 5 / 8 < loopRadius m i q}) with hS
    have hR : Convex ℝ (⋂ k : Fin m, {q : ℂ × ℝ | (k.val : ℝ) + 1 / 8 < q.1.re}) :=
      convex_iInter fun k =>
        (convex_Ioi _).linear_preimage (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℝ))
    have hρ : ∀ (i : ℕ) (q : ℂ × ℝ), 7 / 4 ≤ |q.2| → 5 / 8 < loopRadius m i q := fun i q hq => by
      refine lt_of_lt_of_le (show (5 : ℝ) / 8 < 3 / 4 by norm_num) ?_
      refine le_trans ?_ (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
      rw [abs_of_nonneg (le_max_left _ _)]
      exact le_max_of_le_right (by linarith)
    have hpush : ∀ q : ℂ × ℝ, q ∈ lowerBox m r → (q.1, (-7 / 4 : ℝ)) ∈ lowerBox m r :=
      fun q hq => ⟨hq.1, by norm_num⟩
    refine Convex.contractibleSpace_of_segment_subset
      (L := lowerBox m r ∩ ((⋂ k : Fin m, {q : ℂ × ℝ | (k.val : ℝ) + 1 / 8 < q.1.re}) ∩
        {q | q.2 = -7 / 4})) (φ := fun q => (q.1, -7 / 4))
      (convex_lowerBox.inter (hR.inter
        ((convex_singleton _).linear_preimage (LinearMap.snd ℝ ℂ ℝ)))) ?_ ?_ (by fun_prop) ?_ ?_
    · rintro q ⟨h1, h2, h3⟩
      exact ⟨h1, h2, mem_iInter.2 fun i => hρ i q (by rw [h3]; norm_num)⟩
    · refine ⟨((⟨(m : ℝ) - 1 / 2, 0⟩ : ℂ), -7 / 4), ⟨⟨⟨?_, ?_⟩, by norm_num⟩, by norm_num⟩,
        mem_iInter.2 fun k => ?_, mem_iInter.2 fun i => hρ i _ (by norm_num)⟩
      · simp only
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      · have : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
        simp only [mem_ofPred_eq]
        linarith
    · exact fun q hq => ⟨hpush q hq.1, mem_iInter.2 fun k => mem_iInter.1 hq.2.1 k, rfl⟩
    rintro q ⟨hqb, hq1, hq2⟩ p hp
    have hpb := convex_lowerBox.segment_subset hqb (hpush q hqb) hp
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
    set p : ℂ × ℝ := a • q + b • (q.1, (-7 / 4 : ℝ)) with hp
    have hre : p.1.re = q.1.re := by simp [hp, ← add_mul, hab]
    have hz : p.2 = a * q.2 + b * (-7 / 4) := by simp [hp]
    refine ⟨hpb, mem_iInter.2 fun k => ?_, mem_iInter.2 fun i => ?_⟩
    · simp only [mem_ofPred_eq, hre]
      exact mem_iInter.1 hq1 k
    have h5 := mem_iInter.1 hq2 i
    simp only [mem_ofPred_eq] at h5 ⊢
    have hz2 := hqb.2.2
    rcases le_total q.2 (-7 / 4) with h | h
    · refine hρ i p ?_
      rw [hz, abs_of_nonpos (by nlinarith)]
      nlinarith
    · refine lt_of_lt_of_le h5 (Real.sqrt_le_sqrt ?_)
      rw [hre]
      refine add_le_add le_rfl (pow_le_pow_left₀ (le_max_left _ _) ?_ 2)
      refine max_le (le_max_left _ _) ?_
      rcases le_total (-1 : ℝ) q.2 with h' | h'
      · have : |q.2| ≤ 1 := abs_le.2 ⟨h', by linarith⟩
        exact le_max_of_le_left (by linarith)
      · refine le_max_of_le_right ?_
        rw [abs_of_nonpos (show q.2 ≤ 0 by linarith), hz, abs_of_nonpos (by nlinarith)]
        nlinarith
  · rw [lowerPiece_inl]
    refine (convex_lowerBox.inter (((convex_Iio _).linear_preimage
      (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℝ))).inter (convex_iInter₂ fun j _ =>
        (convex_Ioi _).linear_preimage
          (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℝ))))).contractibleSpace
      ⟨((⟨(k.val : ℝ) - 1 / 2, 0⟩ : ℂ), 0), ⟨⟨⟨?_, ?_⟩, by norm_num⟩, by norm_num⟩,
        by simp only [mem_preimage, mem_Iio]; simp; norm_num, mem_iInter₂.2 fun j hj => ?_⟩
    · simp only
      linarith [(Nat.cast_nonneg k.val : (0 : ℝ) ≤ k.val)]
    · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith [(by exact_mod_cast k.isLt : (k.val : ℝ) + 1 ≤ m), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    · have : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hj
      simp
      linarith
  · rw [lowerPiece_inr]
    refine (convex_lowerBox.inter (convex_loopRadius_lt i (by norm_num))).contractibleSpace
      ⟨((⟨pairCentre m i, 0⟩ : ℂ), 0), ⟨⟨⟨?_, ?_⟩, by norm_num⟩, by norm_num⟩, ?_⟩
    · simp only
      linarith [add_half_le_pairCentre m i, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · simp only [pairCentre, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith [(by exact_mod_cast i.isLt : (i.val : ℝ) + 1 ≤ r)]
    · simp [loopRadius]

/-- The pieces are disjoint. -/
theorem eq_of_mem_lowerPiece {t u : Option (Fin m ⊕ Fin r)} {q : ℂ × ℝ}
    (ht : q ∈ lowerPiece m r t) (hu : q ∈ lowerPiece m r u) : t = u := by
  have far : ∀ (k : Fin m) (i : Fin r), q.1.re < k.val → 1 / 2 < loopRadius m i q := fun k i h => by
    have h5 : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
    have h3 := abs_re_le_loopRadius (m := m) i.val q
    linarith [neg_le_abs (q.1.re - pairCentre m i), add_half_le_pairCentre m i]
  rcases t with _ | k | i <;> rcases u with _ | k' | i'
  · rfl
  · exact absurd (ht.2.1 k') (not_lt.2 hu.2.1.le)
  · exact absurd (ht.2.2 i') (not_lt.2 hu.2.le)
  · exact absurd (hu.2.1 k) (not_lt.2 ht.2.1.le)
  · rcases lt_trichotomy k k' with h | h | h
    · exact absurd (hu.2.2 k h) (not_lt.2 ht.2.1.le)
    · rw [h]
    · exact absurd (ht.2.2 k' h) (not_lt.2 hu.2.1.le)
  · exact absurd (far k i' ht.2.1) (not_lt.2 hu.2.le)
  · exact absurd (hu.2.2 i) (not_lt.2 ht.2.le)
  · exact absurd (far k' i hu.2.1) (not_lt.2 ht.2.le)
  · by_contra hne
    have h2 := two_le_abs_pairCentre_sub (m := m) (i := i.val) (j := i'.val)
      fun e => hne (by rw [Fin.ext e])
    have h3 := abs_lt.1 ((abs_re_le_loopRadius (m := m) i.val q).trans_lt ht.2)
    have h4 := abs_lt.1 ((abs_re_le_loopRadius (m := m) i'.val q).trans_lt hu.2)
    rcases le_abs.1 h2 with h | h <;> linarith

/-- The pieces cover the intersection of the sides. -/
theorem exists_mem_lowerPiece {q : ℂ × ℝ} (hq : q ∈ lower m r ∩ offBand m r) :
    ∃ t, q ∈ lowerPiece m r t := by
  by_cases h : ∃ i : Fin r, loopRadius m i q < 1 / 2
  · obtain ⟨i, hi⟩ := h
    exact ⟨some (.inr i), hq, hi⟩
  by_cases h' : ∃ k : Fin m, q.1.re < k.val
  · obtain ⟨k, hk, hmin⟩ := (toFinite {k : Fin m | q.1.re < k.val}).exists_minimal h'
    refine ⟨some (.inl k), hq, hk, fun j hj => ?_⟩
    rcases lt_trichotomy (j.val : ℝ) q.1.re with g | g | g
    · exact g
    · exact absurd (hq.2.1 j) (by rw [g, sub_self, abs_zero]; norm_num)
    · exact absurd (hmin g hj.le) (not_le.2 hj)
  · simp only [not_exists, not_lt] at h h'
    refine ⟨none, hq, fun k => (h' k).lt_of_ne fun e => ?_, fun i => (h i).lt_of_ne fun e => ?_⟩
    · exact absurd (hq.2.1 k) (by rw [e, sub_self, abs_zero]; norm_num)
    · exact absurd (hq.2.2 i) (by rw [← e, sub_self, abs_zero]; norm_num)

/-- The pieces are open. -/
theorem isOpen_lowerPiece (t : Option (Fin m ⊕ Fin r)) : IsOpen (lowerPiece m r t) := by
  have hb : IsOpen (lower m r ∩ offBand m r) := isOpen_lower.inter isOpen_offBand
  have hρ : ∀ i, Continuous (loopRadius m i) := fun i => by unfold loopRadius; fun_prop
  rcases t with _ | k | i
  · refine hb.inter ?_
    simp only [ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hρ _))
  · refine hb.inter ?_
    simp only [ofPred_and, ofPred_forall]
    exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop))
  · exact hb.inter (isOpen_lt (hρ _) continuous_const)

/-- A label of the intersection of the two sides with contractible fibres. -/
theorem exists_label [TopologicalSpace (Option (Fin m ⊕ Fin r))]
    [DiscreteTopology (Option (Fin m ⊕ Fin r))] :
    ∃ ℓ : ↥(lower m r ∩ offBand m r) → Option (Fin m ⊕ Fin r), Continuous ℓ ∧
      ∀ t, ContractibleSpace (ℓ ⁻¹' {t}) := by
  choose ℓ hℓ using fun q : ↥(lower m r ∩ offBand m r) => exists_mem_lowerPiece q.2
  have hfib : ∀ t, ℓ ⁻¹' {t} = Subtype.val ⁻¹' lowerPiece m r t := fun t => by
    ext q
    exact ⟨fun h => h ▸ hℓ q, fun h => eq_of_mem_lowerPiece (hℓ q) h⟩
  refine ⟨ℓ, continuous_discrete_rng.2 fun t => ?_, fun t => ?_⟩
  · rw [hfib]
    exact (isOpen_lowerPiece t).preimage continuous_subtype_val
  · rw [hfib]
    have := contractibleSpace_lowerPiece (m := m) (r := r) t
    exact (IsEmbedding.subtypeVal.homeomorphOfSubsetRange (s := lowerPiece m r t) (by
      rw [Subtype.range_coe]
      exact fun q hq => by rcases t with _ | k | i <;> exact hq.1)).contractibleSpace

/-- The lower half is path-connected. -/
theorem isPathConnected_lower : IsPathConnected (lower m r) := by
  have h : ∀ s : ℝ, s = 1 ∨ s = -1 → IsPathConnected (lowerSide m r s) := fun s hs => by
    have := contractibleSpace_lowerSide (m := m) (r := r) hs
    exact isPathConnected_iff_pathConnectedSpace.2 inferInstance
  rw [← isCoverSquare_lower.union_eq]
  refine (h 1 (Or.inl rfl)).union (h (-1) (Or.inr rfl)) ?_
  rw [isCoverSquare_lower.inter_eq]
  have := contractibleSpace_lowerPiece (m := m) (r := r) none
  obtain ⟨⟨q, hq⟩⟩ := (inferInstance : Nonempty ↥(lowerPiece m r none))
  exact ⟨q, hq.1⟩

/-- The lower half has no homology above degree one. -/
theorem subsingleton_lower (n : ℕ) :
    Subsingleton (subspaceHomology intCoeff (lower m r) (n + 2)) := by
  let : TopologicalSpace (Option (Fin m ⊕ Fin r)) := ⊥
  have : DiscreteTopology (Option (Fin m ⊕ Fin r)) := ⟨rfl⟩
  obtain ⟨ℓ, hℓ, hfib⟩ := exists_label (m := m) (r := r)
  have := contractibleSpace_lowerSide (m := m) (r := r) (s := 1) (Or.inl rfl)
  have := contractibleSpace_lowerSide (m := m) (r := r) (s := -1) (Or.inr rfl)
  have := subsingleton_singularHomology_of_contractibleSpace (intCoeff) (n := n + 2) (by omega)
    ↥(lowerSide m r 1)
  have := subsingleton_singularHomology_of_contractibleSpace (intCoeff) (n := n + 2) (by omega)
    ↥(lowerSide m r (-1))
  have := subsingleton_singularHomology_of_contractibleSpace_fibres (intCoeff) hℓ hfib
    (k := n + 1) (by omega)
  exact isCoverSquare_lower.subsingleton_succ intCoeff (n + 1)

/-- The first homology of the lower half embeds into the functions on the cores. -/
theorem exists_injective_lower :
    ∃ f : subspaceHomology intCoeff (lower m r) 1 →ₗ[ℤ] (Fin m ⊕ Fin r → ℤ),
      Function.Injective f := by
  let : TopologicalSpace (Option (Fin m ⊕ Fin r)) := ⊥
  have : DiscreteTopology (Option (Fin m ⊕ Fin r)) := ⟨rfl⟩
  obtain ⟨ℓ, hℓ, hfib⟩ := exists_label (m := m) (r := r)
  have := contractibleSpace_lowerSide (m := m) (r := r) (s := 1) (Or.inl rfl)
  have := contractibleSpace_lowerSide (m := m) (r := r) (s := -1) (Or.inr rfl)
  have := subsingleton_singularHomology_of_contractibleSpace (intCoeff) (n := 1) one_ne_zero
    ↥(lowerSide m r 1)
  have := subsingleton_singularHomology_of_contractibleSpace (intCoeff) (n := 1) one_ne_zero
    ↥(lowerSide m r (-1))
  let hsq := isCoverSquare_lower (m := m) (r := r)
  have hfib' : ∀ t, PathConnectedSpace (ℓ ⁻¹' {t}) := fun t => have := hfib t; inferInstance
  have hone : ∀ u : Unit,
      PathConnectedSpace ((fun _ : ↥(lowerSide m r 1) => ()) ⁻¹' {u}) := fun u => by
    have : (fun _ : ↥(lowerSide m r 1) => ()) ⁻¹' {u} = univ := by ext; simp
    rw [this]
    exact (Homeomorph.Set.univ _).symm.surjective.pathConnectedSpace
      (Homeomorph.Set.univ _).symm.continuous
  let val : ULift.{0} ℤ →ₗ[ℤ] ℤ := ULift.moduleEquiv.toLinearMap
  let e := sheetEquiv (intCoeff) ℓ hℓ hfib'
  let g : subspaceHomology intCoeff (lower m r) 1 →ₗ[ℤ]
      (Option (Fin m ⊕ Fin r) →₀ ULift.{0} ℤ) :=
    e.toLinearMap ∘ₗ hsq.bd intCoeff 0
  let f : subspaceHomology intCoeff (lower m r) 1 →ₗ[ℤ] (Fin m ⊕ Fin r → ℤ) :=
    LinearMap.pi fun j => val ∘ₗ Finsupp.lapply (some j) ∘ₗ g
  refine ⟨f, (injective_iff_map_eq_zero f).2 fun x hx => ?_⟩
  have hg : g x = Finsupp.single none (g x none) := by
    ext t
    rcases t with _ | j
    · simp
    · have h := congrFun hx j
      have h' : (g x (some j) : ULift.{0} ℤ).down = 0 := h
      simp only [Finsupp.single_apply, reduceCtorEq, if_false]
      exact congrArg ULift.down (ULift.ext (g x (some j)) 0 h')
  have h0 := hsq.incl_left_bd intCoeff 0 x
  have h1 := sheetEquiv_map (intCoeff) ℓ hℓ hfib' (fun _ : ↥(lowerSide m r 1) => ())
    continuous_const hone ⟨Set.inclusion hsq.subset_left, continuous_inclusion _⟩
    (fun _ => ()) (fun _ => rfl) (hsq.bd intCoeff 0 x)
  have h2 : sheetEquiv (intCoeff) (fun _ : ↥(lowerSide m r 1) => ()) continuous_const hone
      (subspaceHomologyIncl intCoeff hsq.subset_left 0 (hsq.bd intCoeff 0 x)) = 0 := by
    rw [h0, map_zero]
  have h3 : Finsupp.mapDomain (fun _ : Option (Fin m ⊕ Fin r) => ()) (g x) = 0 := by
    exact h1.symm.trans h2
  rw [hg, Finsupp.mapDomain_single, Finsupp.single_eq_zero] at h3
  rw [h3, Finsupp.single_zero] at hg
  have h4 : hsq.bd intCoeff 0 x = 0 := e.map_eq_zero_iff.1 hg
  exact (injective_iff_map_eq_zero _).1 (hsq.bd_injective intCoeff 0) x h4

end PlatExterior

end Braid
