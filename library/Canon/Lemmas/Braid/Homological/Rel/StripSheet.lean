import Canon.Braid.Homological.Cover

/-!
# The sheets of the Lawrence–Krammer cover over pairs in a vertical strip

Let `P` be a finite set of marked points of the unit disc and let `a < b` be real numbers such
that no marked point has its real part strictly between `a` and `b`.  Over the set of the
unordered pairs of points whose real parts are distinct and lie strictly between `a` and `b`, the
two functions that define the covering space `Braid.LKCover P` have continuous logarithms, given
by explicit branches.  So the part of the covering space above this set is the disjoint union of
open sheets, indexed by `ℤ × ℤ` and permuted by the covering transformations.

## Main definitions

* `Braid.PairConfig.reMin`, `Braid.PairConfig.reMax`: the smaller and the larger real part of the
  two points of a pair.
* `Braid.PairConfig.stripPairs P a b`: the pairs with distinct real parts strictly between `a`
  and `b`.
* `Braid.PairConfig.stripLog P a`: a logarithm of the product over the marked points, continuous
  on `stripPairs P a b`.
* `Braid.LKCover.stripSheet P a b g`: the sheet with index `g` of the covering space over
  `stripPairs P a b`.

## Main statements

* `Braid.LKCover.isOpen_stripSheet`, `Braid.LKCover.disjoint_stripSheet`,
  `Braid.LKCover.exists_mem_stripSheet`: the sheets are open, pairwise disjoint, and cover the
  part of the covering space above `stripPairs P a b`.
* `Braid.LKCover.deck_mem_stripSheet`: a covering transformation translates the index.
* `Braid.LKCover.isClosed_inter_stripSheet`: the part in one sheet of a closed set above
  `stripPairs P a b` is closed.
* `Braid.LKCover.exists_forall_mem_stripSheet`: a continuous map from a connected space to the
  part of the covering space above `stripPairs P a b` has its image in one sheet.
-/

open Set

namespace Braid

variable (P : Finset (Metric.ball (0 : ℂ) 1))

namespace PairConfig

/-- The smaller of the real parts of the two points of a pair. -/
noncomputable def reMin : PairConfig P → ℝ :=
  Quotient.lift (fun w : orderedConfig P => min (w.1.1 : ℂ).re (w.1.2 : ℂ).re)
    (by
      rintro a b (hab | hab)
      · simp only [hab]
      · simp only [hab, Prod.fst_swap, Prod.snd_swap, min_comm])

/-- The larger of the real parts of the two points of a pair. -/
noncomputable def reMax : PairConfig P → ℝ :=
  Quotient.lift (fun w : orderedConfig P => max (w.1.1 : ℂ).re (w.1.2 : ℂ).re)
    (by
      rintro a b (hab | hab)
      · simp only [hab]
      · simp only [hab, Prod.fst_swap, Prod.snd_swap, max_comm])

/-- The smaller real part is a continuous function on the configuration space. -/
theorem continuous_reMin : Continuous (reMin P) := by
  unfold reMin
  refine Continuous.quotient_lift ?_ _
  fun_prop

/-- The larger real part is a continuous function on the configuration space. -/
theorem continuous_reMax : Continuous (reMax P) := by
  unfold reMax
  refine Continuous.quotient_lift ?_ _
  fun_prop

/-- The pairs of points whose real parts are distinct and lie strictly between `a` and `b`. -/
def stripPairs (a b : ℝ) : Set (PairConfig P) :=
  {c | a < reMin P c ∧ reMax P c < b ∧ reMin P c < reMax P c}

/-- The set of the pairs with distinct real parts strictly between `a` and `b` is open. -/
theorem isOpen_stripPairs (a b : ℝ) : IsOpen (stripPairs P a b) :=
  (isOpen_lt continuous_const (continuous_reMin P)).inter
    ((isOpen_lt (continuous_reMax P) continuous_const).inter
      (isOpen_lt (continuous_reMin P) (continuous_reMax P)))

/-- The sum over the marked points `p` of the principal logarithms of `± (z - p)`, with the sign
`+` for the marked points of real part at most `a` and the sign `-` for the others. -/
noncomputable def pointLog (a : ℝ) (z : ℂ) : ℂ :=
  ∑ p ∈ P, Complex.log ((if (p : ℂ).re ≤ a then 1 else -1) * (z - (p : ℂ)))

/-- The exponential of `pointLog P a z` is, up to the sign `(-1) ^ k` with `k` the number of
marked points of real part larger than `a`, the product of the differences of `z` with the marked
points, when `z` is not marked. -/
theorem exp_pointLog (a : ℝ) {z : ℂ} (hz : z ∉ punctures P) :
    Complex.exp (pointLog P a z) =
      ∏ p ∈ P, ((if (p : ℂ).re ≤ a then 1 else -1) * (z - (p : ℂ))) := by
  unfold pointLog
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun p hp => Complex.exp_log (mul_ne_zero ?_ ?_)
  · split_ifs <;> norm_num
  · exact sub_ne_zero.2 fun h => hz ⟨p, hp, h.symm⟩

/-- The function `pointLog P a` is continuous at the points of real part strictly between `a` and
`b`, when no marked point has its real part strictly between `a` and `b`. -/
theorem continuousAt_pointLog {a b : ℝ} (hP : ∀ p ∈ P, (p : ℂ).re ≤ a ∨ b ≤ (p : ℂ).re) {z : ℂ}
    (hza : a < z.re) (hzb : z.re < b) : ContinuousAt (pointLog P a) z := by
  unfold pointLog
  refine tendsto_finsetSum _ fun p hp => ?_
  refine ContinuousAt.clog (by fun_prop) ?_
  rw [Complex.mem_slitPlane_iff]
  left
  rcases hP p hp with h | h
  · rw [if_pos h, one_mul, Complex.sub_re]
    linarith
  · rw [if_neg (by linarith), neg_one_mul, Complex.neg_re, Complex.sub_re]
    linarith

/-- A logarithm of the product over the marked points: the sum of `pointLog P a` over the two
points of the pair. -/
noncomputable def stripLog (a : ℝ) : PairConfig P → ℂ :=
  Quotient.lift (fun w : orderedConfig P => pointLog P a w.1.1 + pointLog P a w.1.2)
    (by
      rintro c d (hcd | hcd)
      · simp only [hcd]
      · simp only [hcd, Prod.fst_swap, Prod.snd_swap, add_comm])

/-- The exponential of `stripLog P a` is the product over the marked points. -/
theorem exp_stripLog (a : ℝ) (c : PairConfig P) :
    Complex.exp (stripLog P a c) = punctureProd P c := by
  induction c using Quotient.inductionOn with
  | _ w =>
    show Complex.exp (pointLog P a w.1.1 + pointLog P a w.1.2) =
      ∏ p ∈ P, (((w.1.1 : ℂ) - (p : ℂ)) * ((w.1.2 : ℂ) - (p : ℂ)))
    rw [Complex.exp_add, exp_pointLog P a w.2.1, exp_pointLog P a w.2.2.1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    split_ifs <;> ring

/-- The logarithm `stripLog P a` is continuous on the set of the pairs with real parts strictly
between `a` and `b`, when no marked point has its real part strictly between `a` and `b`. -/
theorem continuousOn_stripLog {a b : ℝ} (hP : ∀ p ∈ P, (p : ℂ).re ≤ a ∨ b ≤ (p : ℂ).re) :
    ContinuousOn (stripLog P a) (stripPairs P a b) := by
  have hq : Topology.IsQuotientMap
      (Quotient.mk (swapSetoid P) : orderedConfig P → PairConfig P) :=
    isQuotientMap_quotient_mk'
  refine (hq.continuousOn_isOpen_iff (isOpen_stripPairs P a b)).2 ?_
  intro w hw
  have hw' : a < min (w.1.1 : ℂ).re (w.1.2 : ℂ).re ∧ max (w.1.1 : ℂ).re (w.1.2 : ℂ).re < b :=
    ⟨hw.1, hw.2.1⟩
  rw [lt_min_iff, max_lt_iff] at hw'
  refine ContinuousAt.continuousWithinAt ?_
  show ContinuousAt (fun w : orderedConfig P => pointLog P a w.1.1 + pointLog P a w.1.2) w
  refine ContinuousAt.add ?_ ?_
  · exact (continuousAt_pointLog P hP hw'.1.1 hw'.2.1).comp
      (f := fun w : orderedConfig P => (w.1.1 : ℂ)) (by fun_prop)
  · exact (continuousAt_pointLog P hP hw'.1.2 hw'.2.2).comp
      (f := fun w : orderedConfig P => (w.1.2 : ℂ)) (by fun_prop)

/-- The squared difference of a pair with distinct real parts is not a negative real number. -/
theorem sepSq_mem_slitPlane {c : PairConfig P} (hc : reMin P c < reMax P c) :
    sepSq P c ∈ Complex.slitPlane := by
  induction c using Quotient.inductionOn with
  | _ w =>
    have hne : (w.1.1 : ℂ).re ≠ (w.1.2 : ℂ).re := by
      intro h
      have hc' : min (w.1.1 : ℂ).re (w.1.2 : ℂ).re < max (w.1.1 : ℂ).re (w.1.2 : ℂ).re := hc
      rw [h, min_self, max_self] at hc'
      exact lt_irrefl _ hc'
    show ((w.1.1 : ℂ) - (w.1.2 : ℂ)) ^ 2 ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff]
    have hre : (((w.1.1 : ℂ) - (w.1.2 : ℂ)) ^ 2).re =
        ((w.1.1 : ℂ).re - (w.1.2 : ℂ).re) ^ 2 - ((w.1.1 : ℂ).im - (w.1.2 : ℂ).im) ^ 2 := by
      simp only [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im]
    have him : (((w.1.1 : ℂ) - (w.1.2 : ℂ)) ^ 2).im =
        2 * (((w.1.1 : ℂ).re - (w.1.2 : ℂ).re) * ((w.1.1 : ℂ).im - (w.1.2 : ℂ).im)) := by
      simp only [sq, Complex.mul_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [hre, him]
    by_cases hi : (w.1.1 : ℂ).im = (w.1.2 : ℂ).im
    · left
      rw [hi, sub_self]
      have := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
      linarith [this]
    · right
      exact mul_ne_zero two_ne_zero (mul_ne_zero (sub_ne_zero.2 hne) (sub_ne_zero.2 hi))

/-- The principal logarithm of the squared difference is continuous on the set of the pairs with
distinct real parts strictly between `a` and `b`. -/
theorem continuousOn_log_sepSq (a b : ℝ) :
    ContinuousOn (fun c => Complex.log (sepSq P c)) (stripPairs P a b) :=
  (continuous_sepSq P).continuousOn.clog fun _ hc => sepSq_mem_slitPlane P hc.2.2

end PairConfig

namespace LKCover

/-- The sheet with index `g = (g₁, g₂)` of the covering space over the set of the pairs with
distinct real parts strictly between `a` and `b`: the points `(c, u, v)` above such a pair `c`
with `u = stripLog P a c + 2 π i g₁` and `v = log (sepSq P c) + 2 π i g₂`. -/
def stripSheet (a b : ℝ) (g : ℤ × ℤ) : Set (LKCover P) :=
  {z | proj P z ∈ PairConfig.stripPairs P a b ∧
    z.1.2.1 = PairConfig.stripLog P a (proj P z) + (g.1 : ℂ) * ((2 : ℂ) * Real.pi * Complex.I) ∧
    z.1.2.2 = Complex.log (PairConfig.sepSq P (proj P z)) +
      (g.2 : ℂ) * ((2 : ℂ) * Real.pi * Complex.I)}

variable {P}

/-- Every point of the covering space above a pair with distinct real parts strictly between `a`
and `b` lies in a sheet. -/
theorem exists_mem_stripSheet {a b : ℝ} {z : LKCover P}
    (hz : proj P z ∈ PairConfig.stripPairs P a b) : ∃ g, z ∈ stripSheet P a b g := by
  have h1 : Complex.exp z.1.2.1 = Complex.exp (PairConfig.stripLog P a (proj P z)) := by
    rw [z.2.1, PairConfig.exp_stripLog]
    rfl
  have h2 : Complex.exp z.1.2.2 =
      Complex.exp (Complex.log (PairConfig.sepSq P (proj P z))) := by
    rw [z.2.2, Complex.exp_log (PairConfig.sepSq_ne_zero P _)]
    rfl
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  exact ⟨(m, k), hz, hm, hk⟩

/-- Sheets with different indices are disjoint. -/
theorem disjoint_stripSheet {a b : ℝ} {g g' : ℤ × ℤ} (h : g ≠ g') :
    Disjoint (stripSheet P a b g) (stripSheet P a b g') := by
  rw [Set.disjoint_left]
  rintro z ⟨-, h1, h2⟩ ⟨-, h1', h2'⟩
  refine h (Prod.ext ?_ ?_)
  · have e := mul_right_cancel₀ Complex.two_pi_I_ne_zero (add_left_cancel (h1.symm.trans h1'))
    exact_mod_cast e
  · have e := mul_right_cancel₀ Complex.two_pi_I_ne_zero (add_left_cancel (h2.symm.trans h2'))
    exact_mod_cast e

/-- A covering transformation maps the sheet with index `g` to the sheet with index `g + h`. -/
theorem deck_mem_stripSheet {a b : ℝ} {g : ℤ × ℤ} (h : Multiplicative (ℤ × ℤ)) {z : LKCover P}
    (hz : z ∈ stripSheet P a b g) :
    deck P h z ∈ stripSheet P a b (g + Multiplicative.toAdd h) := by
  refine ⟨hz.1, ?_, ?_⟩
  · show z.1.2.1 + ((Multiplicative.toAdd h).1 : ℂ) * ((2 : ℂ) * Real.pi * Complex.I) =
      PairConfig.stripLog P a (proj P z) +
        (((g + Multiplicative.toAdd h).1 : ℤ) : ℂ) * ((2 : ℂ) * Real.pi * Complex.I)
    rw [hz.2.1, Prod.fst_add]
    push_cast
    ring
  · show z.1.2.2 + ((Multiplicative.toAdd h).2 : ℂ) * ((2 : ℂ) * Real.pi * Complex.I) =
      Complex.log (PairConfig.sepSq P (proj P z)) +
        (((g + Multiplicative.toAdd h).2 : ℤ) : ℂ) * ((2 : ℂ) * Real.pi * Complex.I)
    rw [hz.2.2, Prod.snd_add]
    push_cast
    ring

/-- The sheets are open, when no marked point has its real part strictly between `a` and
`b`. -/
theorem isOpen_stripSheet {a b : ℝ} (hP : ∀ p ∈ P, (p : ℂ).re ≤ a ∨ b ≤ (p : ℂ).re)
    (g : ℤ × ℤ) : IsOpen (stripSheet P a b g) := by
  have hS : IsOpen (proj P ⁻¹' PairConfig.stripPairs P a b) :=
    (PairConfig.isOpen_stripPairs P a b).preimage (continuous_proj P)
  have hu : ContinuousOn (fun z : LKCover P => z.1.2.1 - PairConfig.stripLog P a (proj P z))
      (proj P ⁻¹' PairConfig.stripPairs P a b) :=
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.sub
      ((PairConfig.continuousOn_stripLog P hP).comp (continuous_proj P).continuousOn
        fun _ hz => hz)
  have hv : ContinuousOn
      (fun z : LKCover P => z.1.2.2 - Complex.log (PairConfig.sepSq P (proj P z)))
      (proj P ⁻¹' PairConfig.stripPairs P a b) :=
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.sub
      ((PairConfig.continuousOn_log_sepSq P a b).comp (continuous_proj P).continuousOn
        fun _ hz => hz)
  have key : stripSheet P a b g =
      (proj P ⁻¹' PairConfig.stripPairs P a b ∩
          (fun z : LKCover P => z.1.2.1 - PairConfig.stripLog P a (proj P z)) ⁻¹'
            Metric.ball ((g.1 : ℂ) * ((2 : ℂ) * Real.pi * Complex.I)) Real.pi) ∩
        (proj P ⁻¹' PairConfig.stripPairs P a b ∩
          (fun z : LKCover P => z.1.2.2 - Complex.log (PairConfig.sepSq P (proj P z))) ⁻¹'
            Metric.ball ((g.2 : ℂ) * ((2 : ℂ) * Real.pi * Complex.I)) Real.pi) := by
    ext z
    constructor
    · rintro ⟨hz, h1, h2⟩
      refine ⟨⟨hz, ?_⟩, ⟨hz, ?_⟩⟩
      · rw [mem_preimage, h1, add_sub_cancel_left]
        exact Metric.mem_ball_self Real.pi_pos
      · rw [mem_preimage, h2, add_sub_cancel_left]
        exact Metric.mem_ball_self Real.pi_pos
    · rintro ⟨⟨hz, h1⟩, ⟨-, h2⟩⟩
      obtain ⟨g', -, h1', h2'⟩ := exists_mem_stripSheet hz
      rw [mem_preimage, h1', add_sub_cancel_left, Metric.mem_ball, dist_eq_norm] at h1
      rw [mem_preimage, h2', add_sub_cancel_left, Metric.mem_ball, dist_eq_norm] at h2
      have e1 : g'.1 - g.1 = 0 := by
        refine eq_zero_of_norm_lt (g'.1 - g.1) 0 0 (by simpa using Real.pi_pos) ?_
        have e : (0 : ℂ) + ((g'.1 - g.1 : ℤ) : ℂ) * ((2 : ℂ) * Real.pi * Complex.I) - 0 =
            (g'.1 : ℂ) * ((2 : ℂ) * Real.pi * Complex.I) -
              (g.1 : ℂ) * ((2 : ℂ) * Real.pi * Complex.I) := by
          push_cast
          ring
        rw [e]
        exact h1
      have e2 : g'.2 - g.2 = 0 := by
        refine eq_zero_of_norm_lt (g'.2 - g.2) 0 0 (by simpa using Real.pi_pos) ?_
        have e : (0 : ℂ) + ((g'.2 - g.2 : ℤ) : ℂ) * ((2 : ℂ) * Real.pi * Complex.I) - 0 =
            (g'.2 : ℂ) * ((2 : ℂ) * Real.pi * Complex.I) -
              (g.2 : ℂ) * ((2 : ℂ) * Real.pi * Complex.I) := by
          push_cast
          ring
        rw [e]
        exact h2
      refine ⟨hz, ?_, ?_⟩
      · rw [h1', sub_eq_zero.1 e1]
      · rw [h2', sub_eq_zero.1 e2]
  rw [key]
  exact (hu.isOpen_inter_preimage hS Metric.isOpen_ball).inter
    (hv.isOpen_inter_preimage hS Metric.isOpen_ball)

/-- The part in a sheet of a closed set that lies above the pairs with distinct real parts
strictly between `a` and `b` is closed. -/
theorem isClosed_inter_stripSheet {a b : ℝ} (hP : ∀ p ∈ P, (p : ℂ).re ≤ a ∨ b ≤ (p : ℂ).re)
    (g : ℤ × ℤ) {K : Set (LKCover P)} (hK : IsClosed K)
    (hKS : K ⊆ proj P ⁻¹' PairConfig.stripPairs P a b) : IsClosed (K ∩ stripSheet P a b g) := by
  have key : K ∩ stripSheet P a b g =
      K ∩ (⋃ g' ∈ {g' : ℤ × ℤ | g' ≠ g}, stripSheet P a b g')ᶜ := by
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists,
      not_and]
    constructor
    · rintro ⟨hzK, hz⟩
      exact ⟨hzK, fun g' hne hz' => Set.disjoint_left.1 (disjoint_stripSheet hne) hz' hz⟩
    · rintro ⟨hzK, hz⟩
      obtain ⟨g', hg'⟩ := exists_mem_stripSheet (hKS hzK)
      by_cases hne : g' = g
      · exact ⟨hzK, hne ▸ hg'⟩
      · exact absurd hg' (hz g' hne)
  rw [key]
  exact hK.inter (isOpen_biUnion fun g' _ => isOpen_stripSheet hP g').isClosed_compl

/-- A continuous map from a connected space to the part of the covering space above the pairs
with distinct real parts strictly between `a` and `b` has its image in one sheet. -/
theorem exists_forall_mem_stripSheet {a b : ℝ} (hP : ∀ p ∈ P, (p : ℂ).re ≤ a ∨ b ≤ (p : ℂ).re)
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] [Nonempty T] (s : C(T, LKCover P))
    (hs : ∀ t, proj P (s t) ∈ PairConfig.stripPairs P a b) :
    ∃ g, ∀ t, s t ∈ stripSheet P a b g := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨g, hg⟩ := exists_mem_stripSheet (hs t₀)
  refine ⟨g, fun t => ?_⟩
  have hopen : IsOpen (s ⁻¹' stripSheet P a b g) := (isOpen_stripSheet hP g).preimage s.continuous
  have hcompl : (s ⁻¹' stripSheet P a b g)ᶜ = ⋃ g' ∈ {g' : ℤ × ℤ | g' ≠ g},
      s ⁻¹' stripSheet P a b g' := by
    ext t
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro ht
      obtain ⟨g', hg'⟩ := exists_mem_stripSheet (hs t)
      exact ⟨g', fun h => ht (h ▸ hg'), hg'⟩
    · rintro ⟨g', hne, hg'⟩ ht
      exact Set.disjoint_left.1 (disjoint_stripSheet hne) hg' ht
  have hclosed : IsClosed (s ⁻¹' stripSheet P a b g) := by
    rw [← isOpen_compl_iff, hcompl]
    exact isOpen_biUnion fun g' _ => (isOpen_stripSheet hP g').preimage s.continuous
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨t₀, hg⟩
  exact (Set.eq_univ_iff_forall.1 huniv) t

end LKCover

end Braid
