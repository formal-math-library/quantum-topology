import Canon.Lemmas.Braid.StrandMoves
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Words of the same braid have isotopic geometric braids

Two families of `n` moving points of the plane are isotopic when one can be deformed into the
other through families of distinct points, the points at the top and at the bottom being fixed.
The strands of two words that represent the same braid are isotopic in this sense, and their
geometric braids are joined by a continuous family of braids: the isotopy class of the geometric
braid of a word depends only on the braid.

The three elementary moves of braid words are isotopies by the order patterns of
`Canon.Lemmas.Braid.StrandMoves`; an isotopy between the strands of two words extends to the
words with a common end, and an equivalence relation on words that contains the three moves
inside words contains all pairs of words of the same braid.

## Main definitions

* `Braid.MotionIsotopic f g`: the families `f` and `g` of moving points are isotopic.
* `Braid.stackAt a c s`: the strands of the word `a` followed by those of `c` from the depth
  `s` on.

## Main results

* `Braid.MotionIsotopic.strand_append`: writing a word after two words with isotopic strands.
* `Braid.BraidGroup.wordRel_of_mk_eq`: the criterion for an equivalence relation on words.
* `Braid.motionIsotopic_strand_of_mk_eq`: the strands of two words that represent the same braid
  are isotopic.
* `Braid.exists_isotopy_geometricBraid_of_mk_eq`: the geometric braids of two words that
  represent the same braid are joined by a continuous family of braids.
* `Braid.eq_strand_of_mem_geometricBraid`: a continuous curve that descends inside a geometric
  braid from a point of the top is a strand.
-/

namespace Braid

variable {n : ℕ}

/-! ### Isotopies of families of moving points -/

/-- Two families `f`, `g` of `n` moving points of the plane (`f k t` is the place of the point
`k` at depth `t`) are isotopic: there is a continuous deformation `H v`, `0 ≤ v ≤ 1`, from
`H 0 = f` to `H 1 = g` such that, for every `v`, the point `k` is at `k` at every depth `t ≤ 0`
and at the end point of `f` at every depth `t ≥ T`, and the `n` points are distinct at every
depth. -/
def MotionIsotopic (f g : Fin n → ℝ → ℂ) : Prop :=
  ∃ (T : ℝ) (H : ℝ → Fin n → ℝ → ℂ), 0 ≤ T ∧
    (∀ k, Continuous fun p : ℝ × ℝ => H p.1 k p.2) ∧
    (∀ k t, H 0 k t = f k t) ∧ (∀ k t, H 1 k t = g k t) ∧
    (∀ v, 0 ≤ v → v ≤ 1 → ∀ k t, t ≤ 0 → H v k t = (k.val : ℂ)) ∧
    (∀ v, 0 ≤ v → v ≤ 1 → ∀ k t, T ≤ t → H v k t = f k T) ∧
    (∀ v, 0 ≤ v → v ≤ 1 → ∀ t, Function.Injective fun k => H v k t)

/-- A family of moving points that are distinct at every depth, start at the points `0, …, n - 1`
and are at rest from some depth on is isotopic to itself. -/
theorem MotionIsotopic.refl {f : Fin n → ℝ → ℂ} (hf : ∀ k, Continuous (f k))
    (h0 : ∀ k t, t ≤ 0 → f k t = (k.val : ℂ)) {T : ℝ} (hT : 0 ≤ T)
    (h1 : ∀ k t, T ≤ t → f k t = f k T) (hinj : ∀ t, Function.Injective fun k => f k t) :
    MotionIsotopic f f :=
  ⟨T, fun _ => f, hT, fun k => (hf k).comp continuous_snd, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ k t ht => h0 k t ht, fun _ _ _ k t ht => h1 k t ht, fun _ _ _ t => hinj t⟩

/-- Isotopy of families of moving points is symmetric. -/
theorem MotionIsotopic.symm {f g : Fin n → ℝ → ℂ} (h : MotionIsotopic f g) :
    MotionIsotopic g f := by
  obtain ⟨T, H, hT, hc, h0, h1, htop, hbot, hinj⟩ := h
  refine ⟨T, fun v => H (1 - v), hT, fun k => ?_, fun k t => ?_, fun k t => ?_,
    fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 t => ?_⟩
  · exact (hc k).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  · simp only [sub_zero]
    exact h1 k t
  · simp only [sub_self]
    exact h0 k t
  · exact htop (1 - v) (by linarith) (by linarith) k t ht
  · show H (1 - v) k t = g k T
    rw [hbot (1 - v) (by linarith) (by linarith) k t ht, ← h1 k T,
      hbot 1 zero_le_one le_rfl k T le_rfl]
  · exact hinj (1 - v) (by linarith) (by linarith) t

/-- Isotopy of families of moving points is transitive. -/
theorem MotionIsotopic.trans {f g h : Fin n → ℝ → ℂ} (hfg : MotionIsotopic f g)
    (hgh : MotionIsotopic g h) : MotionIsotopic f h := by
  obtain ⟨T₁, H₁, hT₁, hc₁, h0₁, h1₁, htop₁, hbot₁, hinj₁⟩ := hfg
  obtain ⟨T₂, H₂, hT₂, hc₂, h0₂, h1₂, htop₂, hbot₂, hinj₂⟩ := hgh
  have hfT : ∀ k t, T₁ ≤ t → f k t = f k T₁ := fun k t ht => by
    rw [← h0₁ k t, hbot₁ 0 le_rfl zero_le_one k t ht]
  have hgT₁ : ∀ k t, T₁ ≤ t → g k t = f k T₁ := fun k t ht => by
    rw [← h1₁ k t, hbot₁ 1 zero_le_one le_rfl k t ht]
  have hgT₂ : ∀ k t, T₂ ≤ t → g k t = g k T₂ := fun k t ht => by
    rw [← h0₂ k t, hbot₂ 0 le_rfl zero_le_one k t ht]
  have hend : ∀ k, g k T₂ = f k (max T₁ T₂) := fun k => by
    rw [hfT k _ (le_max_left _ _), ← hgT₁ k _ (le_max_left T₁ T₂), hgT₂ k _ (le_max_right _ _)]
  refine ⟨max T₁ T₂, fun v k t => if v ≤ 1 / 2 then H₁ (2 * v) k t else H₂ (2 * v - 1) k t,
    hT₁.trans (le_max_left _ _), fun k => ?_, fun k t => ?_, fun k t => ?_,
    fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 t => ?_⟩
  · refine Continuous.if_le ?_ ?_ continuous_fst continuous_const ?_
    · exact (hc₁ k).comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
    · exact (hc₂ k).comp
        (((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd)
    · rintro ⟨v, t⟩ hv
      simp only at hv
      subst hv
      norm_num
      rw [h1₁, h0₂]
  · simp only
    rw [if_pos (by norm_num), mul_zero]
    exact h0₁ k t
  · simp only
    rw [if_neg (by norm_num)]
    have e : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [e]
    exact h1₂ k t
  · simp only
    split_ifs with hv
    · exact htop₁ (2 * v) (by linarith) (by linarith) k t ht
    · exact htop₂ (2 * v - 1) (by linarith [not_le.1 hv]) (by linarith) k t ht
  · simp only
    split_ifs with hv
    · rw [hbot₁ (2 * v) (by linarith) (by linarith) k t ((le_max_left _ _).trans ht),
        hfT k _ (le_max_left _ _)]
    · rw [hbot₂ (2 * v - 1) (by linarith [not_le.1 hv]) (by linarith) k t
        ((le_max_right _ _).trans ht), hend k]
  · simp only
    split_ifs with hv
    · exact hinj₁ (2 * v) (by linarith) (by linarith) t
    · exact hinj₂ (2 * v - 1) (by linarith [not_le.1 hv]) (by linarith) t

/-- Two families of moving points that have the same order pattern at every depth, start at the
points `0, …, n - 1` and rest at the same end points from the depth `T` on are isotopic, along
the straight segments that join them. -/
theorem MotionIsotopic.of_sameOrderPattern {f g : Fin n → ℝ → ℂ} (hf : ∀ k, Continuous (f k))
    (hg : ∀ k, Continuous (g k))
    (h : ∀ t, SameOrderPattern (fun k => f k t) (fun k => g k t))
    (hf0 : ∀ k t, t ≤ 0 → f k t = (k.val : ℂ)) (hg0 : ∀ k t, t ≤ 0 → g k t = (k.val : ℂ))
    {T : ℝ} (hT : 0 ≤ T) (hf1 : ∀ k t, T ≤ t → f k t = f k T)
    (hg1 : ∀ k t, T ≤ t → g k t = f k T) : MotionIsotopic f g := by
  refine ⟨T, fun v k t => (1 - v) * f k t + v * g k t, hT, fun k => ?_, fun k t => ?_,
    fun k t => ?_, fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 t => ?_⟩
  · have h1 : Continuous fun p : ℝ × ℝ => f k p.2 := (hf k).comp continuous_snd
    have h2 : Continuous fun p : ℝ × ℝ => g k p.2 := (hg k).comp continuous_snd
    have h3 : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) :=
      Complex.continuous_ofReal.comp continuous_fst
    exact ((continuous_const.sub h3).mul h1).add (h3.mul h2)
  · simp
  · simp
  · simp only
    rw [hf0 k t ht, hg0 k t ht]
    ring
  · simp only
    rw [hf1 k t ht, hg1 k t ht]
    ring
  · exact (h t).segment_injective hv0 hv1

/-! ### The strands of a word -/

/-- The strands of a word are isotopic to themselves. -/
theorem motionIsotopic_strand_refl (w : List (Fin (n - 1) × Bool)) :
    MotionIsotopic (strand w) (strand w) :=
  MotionIsotopic.refl (fun k => (contDiff_strand w k).continuous)
    (fun k _ ht => strand_of_nonpos w k ht) (Nat.cast_nonneg w.length)
    (fun k t ht => by rw [strand_of_length_le w k ht, strand_length]) (strand_injective w)

/-- Two words whose strands are isotopic have the same permutation of the end points. -/
theorem strandPerm_eq_of_motionIsotopic {a b : List (Fin (n - 1) × Bool)}
    (h : MotionIsotopic (strand a) (strand b)) : strandPerm a = strandPerm b := by
  obtain ⟨T, H, hT, hc, h0, h1, htop, hbot, hinj⟩ := h
  ext k
  have hTS : T ≤ max T (max (a.length : ℝ) b.length) := le_max_left _ _
  have haS : (a.length : ℝ) ≤ max T (max (a.length : ℝ) b.length) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hbS : (b.length : ℝ) ≤ max T (max (a.length : ℝ) b.length) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have e : strand a k (max T (max (a.length : ℝ) b.length)) =
      strand b k (max T (max (a.length : ℝ) b.length)) := by
    rw [← h0, ← h1, hbot 0 le_rfl zero_le_one k _ hTS, hbot 1 zero_le_one le_rfl k _ hTS]
  rw [strand_of_length_le a k haS, strand_of_length_le b k hbS] at e
  exact_mod_cast e

/-! ### Writing a word after isotopic words -/

/-- The strands of the word `a`, followed from the depth `s` on by the strands of the word `c`
that start where those of `a` end: for `s = a.length` these are the strands of `a ++ c`, and for
larger `s` the strands rest between the depths `a.length` and `s`. -/
noncomputable def stackAt (a c : List (Fin (n - 1) × Bool)) (s : ℝ) (k : Fin n) (t : ℝ) : ℂ :=
  strand a k t + (strand c (strandPerm a k) (t - s) - ((strandPerm a k).val : ℂ))

/-- Down to the depth `s` the stacked strands are the strands of the upper word. -/
theorem stackAt_of_le (a c : List (Fin (n - 1) × Bool)) (k : Fin n) {s t : ℝ} (ht : t ≤ s) :
    stackAt a c s k t = strand a k t := by
  rw [stackAt, strand_of_nonpos c _ (sub_nonpos.2 ht), sub_self, add_zero]

/-- From the depth `s` on the stacked strands are the strands of the lower word. -/
theorem stackAt_of_ge (a c : List (Fin (n - 1) × Bool)) (k : Fin n) {s t : ℝ}
    (hs : (a.length : ℝ) ≤ s) (ht : s ≤ t) :
    stackAt a c s k t = strand c (strandPerm a k) (t - s) := by
  rw [stackAt, strand_of_length_le a k (hs.trans ht), add_sub_cancel]

/-- The stacked strands are at distinct points at every depth. -/
theorem stackAt_injective (a c : List (Fin (n - 1) × Bool)) {s : ℝ} (hs : (a.length : ℝ) ≤ s)
    (t : ℝ) : Function.Injective fun k => stackAt a c s k t := by
  rcases le_total t s with ht | ht
  · have e : (fun k => stackAt a c s k t) = fun k => strand a k t :=
      funext fun k => stackAt_of_le a c k ht
    rw [e]
    exact strand_injective a t
  · have e : (fun k => stackAt a c s k t) = fun k => strand c (strandPerm a k) (t - s) :=
      funext fun k => stackAt_of_ge a c k hs ht
    rw [e]
    exact (strand_injective c (t - s)).comp (strandPerm a).injective

/-- Stacked at the depth `a.length`, the strands of `a` and `c` are the strands of `a ++ c`. -/
theorem stackAt_length (a c : List (Fin (n - 1) × Bool)) :
    stackAt a c a.length = strand (a ++ c) := by
  funext k t
  rcases le_total t a.length with ht | ht
  · rw [stackAt_of_le a c k ht, strand_append_of_le a c k ht]
  · rw [stackAt_of_ge a c k le_rfl ht, strand_append_of_ge a c k ht]

/-- Moving the lower word of a stack up or down is an isotopy. -/
theorem motionIsotopic_stackAt (a c : List (Fin (n - 1) × Bool)) {s s' : ℝ}
    (hs : (a.length : ℝ) ≤ s) (hs' : (a.length : ℝ) ≤ s') :
    MotionIsotopic (stackAt a c s) (stackAt a c s') := by
  have ha : (0 : ℝ) ≤ a.length := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c.length := Nat.cast_nonneg _
  have hσ : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      (a.length : ℝ) ≤ (1 - v) * s + v * s' ∧ (1 - v) * s + v * s' ≤ max s s' := by
    intro v hv0 hv1
    have h1 : s ≤ max s s' := le_max_left _ _
    have h2 : s' ≤ max s s' := le_max_right _ _
    constructor <;> nlinarith
  have hend : ∀ σ : ℝ, (a.length : ℝ) ≤ σ → σ ≤ max s s' → ∀ k t, max s s' + c.length ≤ t →
      stackAt a c σ k t = ((strandPerm c (strandPerm a k)).val : ℂ) := by
    intro σ h1 h2 k t ht
    rw [stackAt_of_ge a c k h1 (by linarith), strand_of_length_le c _ (by linarith)]
  refine ⟨max s s' + c.length, fun v => stackAt a c ((1 - v) * s + v * s'), ?_, fun k => ?_,
    fun k t => ?_, fun k t => ?_, fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 k t ht => ?_,
    fun v hv0 hv1 t => ?_⟩
  · have := le_max_left s s'
    linarith
  · have h1 : Continuous fun p : ℝ × ℝ => strand a k p.2 :=
      (contDiff_strand a k).continuous.comp continuous_snd
    have h2 : Continuous fun p : ℝ × ℝ =>
        strand c (strandPerm a k) (p.2 - ((1 - p.1) * s + p.1 * s')) :=
      (contDiff_strand c _).continuous.comp
        (continuous_snd.sub (((continuous_const.sub continuous_fst).mul continuous_const).add
          (continuous_fst.mul continuous_const)))
    exact h1.add (h2.sub continuous_const)
  · simp
  · simp
  · show stackAt a c ((1 - v) * s + v * s') k t = (k.val : ℂ)
    rw [stackAt_of_le a c k (ht.trans (ha.trans (hσ v hv0 hv1).1)), strand_of_nonpos a k ht]
  · show stackAt a c ((1 - v) * s + v * s') k t = stackAt a c s k (max s s' + c.length)
    rw [hend _ (hσ v hv0 hv1).1 (hσ v hv0 hv1).2 k t ht, hend s hs (le_max_left _ _) k _ le_rfl]
  · exact stackAt_injective a c (hσ v hv0 hv1).1 t

/-- An isotopy between the strands of two words extends to the stacks with a third word under
them, when the third word is put deep enough. -/
theorem MotionIsotopic.exists_stackAt {a b : List (Fin (n - 1) × Bool)}
    (h : MotionIsotopic (strand a) (strand b)) (c : List (Fin (n - 1) × Bool)) :
    ∃ S : ℝ, (a.length : ℝ) ≤ S ∧ (b.length : ℝ) ≤ S ∧
      MotionIsotopic (stackAt a c S) (stackAt b c S) := by
  have hperm := strandPerm_eq_of_motionIsotopic h
  obtain ⟨T, H, hT, hc, h0, h1, htop, hbot, hinj⟩ := h
  have hTS : T ≤ max T (max (a.length : ℝ) b.length) := le_max_left _ _
  have haS : (a.length : ℝ) ≤ max T (max (a.length : ℝ) b.length) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hbS : (b.length : ℝ) ≤ max T (max (a.length : ℝ) b.length) :=
    (le_max_right _ _).trans (le_max_right _ _)
  generalize max T (max (a.length : ℝ) b.length) = S at hTS haS hbS
  have hc0 : (0 : ℝ) ≤ c.length := Nat.cast_nonneg _
  have hrest : ∀ v, 0 ≤ v → v ≤ 1 → ∀ k t, S ≤ t →
      H v k t = ((strandPerm a k).val : ℂ) := by
    intro v hv0 hv1 k t ht
    rw [hbot v hv0 hv1 k t (hTS.trans ht), ← hbot 0 le_rfl zero_le_one k S hTS, h0,
      strand_of_length_le a k haS]
  refine ⟨S, haS, hbS, S + c.length, fun v k t =>
    H v k t + (strand c (strandPerm a k) (t - S) - ((strandPerm a k).val : ℂ)), ?_, fun k => ?_,
    fun k t => ?_, fun k t => ?_, fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 k t ht => ?_,
    fun v hv0 hv1 t => ?_⟩
  · linarith
  · have h2 : Continuous fun p : ℝ × ℝ => strand c (strandPerm a k) (p.2 - S) :=
      (contDiff_strand c _).continuous.comp (continuous_snd.sub continuous_const)
    exact (hc k).add (h2.sub continuous_const)
  · show H 0 k t + _ = stackAt a c S k t
    rw [h0, stackAt]
  · show H 1 k t + _ = stackAt b c S k t
    rw [h1, stackAt, hperm]
  · show H v k t + _ = (k.val : ℂ)
    rw [htop v hv0 hv1 k t ht, strand_of_nonpos c _ (by linarith), sub_self, add_zero]
  · show H v k t + _ = stackAt a c S k (S + c.length)
    rw [hrest v hv0 hv1 k t (by linarith), add_sub_cancel,
      stackAt_of_ge a c k haS (by linarith), strand_of_length_le c _ (by linarith),
      strand_of_length_le c _ (by linarith)]
  · rcases le_total t S with ht | ht
    · have e : (fun k => H v k t +
          (strand c (strandPerm a k) (t - S) - ((strandPerm a k).val : ℂ))) = fun k => H v k t :=
        funext fun k => by rw [strand_of_nonpos c _ (sub_nonpos.2 ht), sub_self, add_zero]
      rw [e]
      exact hinj v hv0 hv1 t
    · have e : (fun k => H v k t +
          (strand c (strandPerm a k) (t - S) - ((strandPerm a k).val : ℂ))) =
          fun k => strand c (strandPerm a k) (t - S) :=
        funext fun k => by rw [hrest v hv0 hv1 k t ht, add_sub_cancel]
      rw [e]
      exact (strand_injective c (t - S)).comp (strandPerm a).injective

/-- Two words with isotopic strands still have isotopic strands when the same word is written
after both. -/
theorem MotionIsotopic.strand_append {a b : List (Fin (n - 1) × Bool)}
    (h : MotionIsotopic (strand a) (strand b)) (c : List (Fin (n - 1) × Bool)) :
    MotionIsotopic (strand (a ++ c)) (strand (b ++ c)) := by
  obtain ⟨S, haS, hbS, hS⟩ := h.exists_stackAt c
  rw [← stackAt_length a c, ← stackAt_length b c]
  exact ((motionIsotopic_stackAt a c le_rfl haS).trans hS).trans
    (motionIsotopic_stackAt b c hbS le_rfl)

/-! ### The elementary moves -/

/-- Two words of at most `m` letters that are layered with respect to the same ranking and have
the same permutation have isotopic strands when they are written after the same word. -/
theorem motionIsotopic_strand_of_strictLayered (u : List (Fin (n - 1) × Bool))
    {x y : List (Fin (n - 1) × Bool)} {ρ : Fin n → ℤ} (hx : StrictLayered x ρ)
    (hy : StrictLayered y ρ) (hperm : strandPerm x = strandPerm y) {m : ℕ} (hxm : x.length ≤ m)
    (hym : y.length ≤ m) (hm2 : 2 ≤ m) :
    MotionIsotopic (strand (u ++ x)) (strand (u ++ y)) := by
  have hu : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ u.length + m := by linarith
  have hpat := sameOrderPattern_tail u hx hy hperm hxm hym hm2
  have hcont : ∀ (z : List (Fin (n - 1) × Bool)) (k : Fin n), Continuous (strand (u ++ z) k) :=
    fun z k => (contDiff_strand _ k).continuous
  have hcont' : ∀ (z : List (Fin (n - 1) × Bool)) (k : Fin n),
      Continuous (tailLayeredStrand u z ρ m k) :=
    fun z k => (contDiff_tailLayeredStrand u z ρ m k).continuous
  have htop : ∀ (z : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ), t ≤ 0 →
      strand (u ++ z) k t = (k.val : ℂ) := fun z k t ht => strand_of_nonpos _ k ht
  have htop' : ∀ (z : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ), t ≤ 0 →
      tailLayeredStrand u z ρ m k t = (k.val : ℂ) := fun z k t ht => by
    rw [tailLayeredStrand_of_le u z ρ m k (ht.trans hu), strand_of_nonpos u k ht]
  have hend : ∀ z : List (Fin (n - 1) × Bool), z.length ≤ m → ∀ (k : Fin n) (t : ℝ),
      (u.length : ℝ) + m ≤ t →
      strand (u ++ z) k t = ((strandPerm z (strandPerm u k)).val : ℂ) := by
    intro z hz k t ht
    have hz' : (z.length : ℝ) ≤ m := Nat.cast_le.2 hz
    rw [strand_append_of_ge u z k (by linarith), strand_of_length_le z _ (by linarith)]
  have hend' : ∀ z : List (Fin (n - 1) × Bool), z.length ≤ m → ∀ (k : Fin n) (t : ℝ),
      (u.length : ℝ) + m ≤ t →
      tailLayeredStrand u z ρ m k t = ((strandPerm z (strandPerm u k)).val : ℂ) := by
    intro z hz k t ht
    have hz' : (z.length : ℝ) ≤ m := Nat.cast_le.2 hz
    rw [tailLayeredStrand_of_ge u z ρ m k (by linarith),
      layeredStrand_of_layerBump_eq_zero z ρ m _ (layerBump_of_le m (by linarith)),
      strand_of_length_le z _ (by linarith)]
  have s1 : MotionIsotopic (strand (u ++ x)) (tailLayeredStrand u x ρ m) :=
    MotionIsotopic.of_sameOrderPattern (hcont x) (hcont' x) (fun t => (hpat t).1) (htop x)
      (htop' x) hT (fun k t ht => by rw [hend x hxm k t ht, hend x hxm k _ le_rfl])
      (fun k t ht => by rw [hend' x hxm k t ht, hend x hxm k _ le_rfl])
  have s2 : MotionIsotopic (tailLayeredStrand u x ρ m) (tailLayeredStrand u y ρ m) :=
    MotionIsotopic.of_sameOrderPattern (hcont' x) (hcont' y) (fun t => (hpat t).2.1) (htop' x)
      (htop' y) hT (fun k t ht => by rw [hend' x hxm k t ht, hend' x hxm k _ le_rfl])
      (fun k t ht => by rw [hend' y hym k t ht, hend' x hxm k _ le_rfl, hperm])
  have s3 : MotionIsotopic (tailLayeredStrand u y ρ m) (strand (u ++ y)) :=
    MotionIsotopic.of_sameOrderPattern (hcont' y) (hcont y) (fun t => (hpat t).2.2) (htop' y)
      (htop y) hT (fun k t ht => by rw [hend' y hym k t ht, hend' y hym k _ le_rfl])
      (fun k t ht => by rw [hend y hym k t ht, hend' y hym k _ le_rfl])
  exact (s1.trans s2).trans s3

/-- **Cancellation.** Removing a letter followed by its inverse from a word does not change the
isotopy class of its strands. -/
theorem motionIsotopic_strand_cancel (u v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1))
    (b : Bool) : MotionIsotopic (strand (u ++ [(i, b), (i, !b)] ++ v)) (strand (u ++ v)) := by
  have h := (motionIsotopic_strand_of_strictLayered u (strictLayered_cancel i b)
    (strictLayered_nil (cancelRank i b)) (strandPerm_cancel i b) (m := 2) le_rfl
    (Nat.zero_le 2) le_rfl).strand_append v
  rwa [List.append_nil] at h

/-- **Far commutation.** Exchanging two adjacent far generators of a word does not change the
isotopy class of its strands. -/
theorem motionIsotopic_strand_far (u v : List (Fin (n - 1) × Bool)) {i j : Fin (n - 1)}
    (h : i.val + 2 ≤ j.val) :
    MotionIsotopic (strand (u ++ [(i, true), (j, true)] ++ v))
      (strand (u ++ [(j, true), (i, true)] ++ v)) :=
  (motionIsotopic_strand_of_strictLayered u (strictLayered_far h) (strictLayered_far' h)
    (strandPerm_far h) (m := 2) le_rfl le_rfl le_rfl).strand_append v

/-- **The braid relation.** Replacing `σ i σ j σ i`, `j = i + 1`, by `σ j σ i σ j` inside a word
does not change the isotopy class of its strands. -/
theorem motionIsotopic_strand_braid (u v : List (Fin (n - 1) × Bool)) {i j : Fin (n - 1)}
    (h : i.val + 1 = j.val) :
    MotionIsotopic (strand (u ++ [(i, true), (j, true), (i, true)] ++ v))
      (strand (u ++ [(j, true), (i, true), (j, true)] ++ v)) :=
  (motionIsotopic_strand_of_strictLayered u (strictLayered_braid h) (strictLayered_braid' h)
    (strandPerm_braid h) (m := 3) le_rfl le_rfl (by norm_num)).strand_append v

/-! ### From the elementary moves to the braid group -/

/-- **Relations between braid words.** An equivalence relation on words in the Artin generators
and their inverses relates any two words that represent the same braid, as soon as it relates a
word to the words obtained from it by removing a letter followed by its inverse, by exchanging
two adjacent far generators, and by replacing `σ i σ j σ i`, `j = i + 1`, by `σ j σ i σ j`. -/
theorem BraidGroup.wordRel_of_mk_eq
    (r : List (Fin (n - 1) × Bool) → List (Fin (n - 1) × Bool) → Prop) (hr : Equivalence r)
    (red : ∀ u v i b, r (u ++ [(i, b), (i, !b)] ++ v) (u ++ v))
    (comm : ∀ u v (i j : Fin (n - 1)), i.val + 2 ≤ j.val →
      r (u ++ [(i, true), (j, true)] ++ v) (u ++ [(j, true), (i, true)] ++ v))
    (braid : ∀ u v (i j : Fin (n - 1)), i.val + 1 = j.val →
      r (u ++ [(i, true), (j, true), (i, true)] ++ v)
        (u ++ [(j, true), (i, true), (j, true)] ++ v))
    {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) : r w w' := by
  let s : Setoid (List (Fin (n - 1) × Bool)) := ⟨r, hr⟩
  have hstep : ∀ L₁ L₂ : List (Fin (n - 1) × Bool), FreeGroup.Red.Step L₁ L₂ →
      (Quotient.mk s L₁ : Quotient s) = Quotient.mk s L₂ := by
    intro L₁ L₂ hL
    cases hL with
    | @not u v x b =>
      apply Quotient.sound
      have h1 := red u v x b
      rw [List.append_assoc] at h1
      exact h1
  let cl : FreeGroup (Fin (n - 1)) → Quotient s := Quot.lift (Quotient.mk s) hstep
  have hcl : ∀ a x b : List (Fin (n - 1) × Bool),
      cl (FreeGroup.mk a * FreeGroup.mk x * FreeGroup.mk b) = Quotient.mk s (a ++ x ++ b) :=
    fun a x b => rfl
  let K : Subgroup (FreeGroup (Fin (n - 1))) :=
    { carrier := {x | ∀ a b, cl (a * x * b) = cl (a * b)}
      one_mem' := fun a b => by rw [mul_one]
      mul_mem' := fun {x y} hx hy a b => by
        have h1 : a * (x * y) * b = a * x * (y * b) := by group
        rw [h1, hx a (y * b), ← mul_assoc]
        exact hy a b
      inv_mem' := fun {x} hx a b => by
        have h1 := hx (a * x⁻¹) b
        rw [inv_mul_cancel_right] at h1
        exact h1.symm }
  have hK : K.Normal := by
    refine ⟨fun x hx g a b => ?_⟩
    have h1 : a * (g * x * g⁻¹) * b = a * g * x * (g⁻¹ * b) := by group
    have h2 : a * g * (g⁻¹ * b) = a * b := by group
    rw [h1, ← h2]
    exact hx (a * g) (g⁻¹ * b)
  have hquot : ∀ x y : FreeGroup (Fin (n - 1)), (∀ a b, cl (a * x * b) = cl (a * y * b)) →
      x * y⁻¹ ∈ K := by
    intro x y hxy a b
    have h1 : a * (x * y⁻¹) * b = a * x * (y⁻¹ * b) := by group
    have h2 : a * y * (y⁻¹ * b) = a * b := by group
    rw [h1, ← h2]
    exact hxy a (y⁻¹ * b)
  have hrel : artinRelators n ⊆ (K : Set (FreeGroup (Fin (n - 1)))) := by
    rintro g (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · apply hquot
      intro a b
      induction a using Quot.inductionOn with
      | _ a =>
        induction b using Quot.inductionOn with
        | _ b =>
          have h1 : FreeGroup.of i * FreeGroup.of j =
              FreeGroup.mk [(i, true), (j, true)] := rfl
          have h2 : FreeGroup.of j * FreeGroup.of i =
              FreeGroup.mk [(j, true), (i, true)] := rfl
          simp only [FreeGroup.quot_mk_eq_mk]
          rw [h1, h2, hcl, hcl]
          exact Quotient.sound (comm a b i j hij)
    · apply hquot
      intro a b
      induction a using Quot.inductionOn with
      | _ a =>
        induction b using Quot.inductionOn with
        | _ b =>
          have h1 : FreeGroup.of i * FreeGroup.of j * FreeGroup.of i =
              FreeGroup.mk [(i, true), (j, true), (i, true)] := rfl
          have h2 : FreeGroup.of j * FreeGroup.of i * FreeGroup.of j =
              FreeGroup.mk [(j, true), (i, true), (j, true)] := rfl
          simp only [FreeGroup.quot_mk_eq_mk]
          rw [h1, h2, hcl, hcl]
          exact Quotient.sound (braid a b i j hij)
  have hle : Subgroup.normalClosure (artinRelators n) ≤ K :=
    Subgroup.normalClosure_le_normal hrel
  have hmem : (FreeGroup.mk w)⁻¹ * FreeGroup.mk w' ∈
      Subgroup.normalClosure (artinRelators n) := by
    rw [← PresentedGroup.mk_eq_one_iff]
    have h' : PresentedGroup.mk (artinRelators n) (FreeGroup.mk w) =
        PresentedGroup.mk (artinRelators n) (FreeGroup.mk w') := h
    rw [map_mul, map_inv, h', inv_mul_cancel]
  have hk : cl (FreeGroup.mk w * ((FreeGroup.mk w)⁻¹ * FreeGroup.mk w') * 1) =
      cl (FreeGroup.mk w * 1) := hle hmem (FreeGroup.mk w) 1
  rw [mul_inv_cancel_left, mul_one, mul_one] at hk
  exact hr.symm (Quotient.exact hk)

/-- **Words of the same braid have isotopic strands.** If two words in the Artin generators and
their inverses represent the same element of the braid group, the strands of the one can be
deformed into the strands of the other, through families of `n` distinct points at every depth,
with the points at the top and at the bottom fixed. -/
theorem motionIsotopic_strand_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    MotionIsotopic (strand w) (strand w') :=
  BraidGroup.wordRel_of_mk_eq (fun x y => MotionIsotopic (strand x) (strand y))
    ⟨motionIsotopic_strand_refl, fun h => h.symm, fun h h' => h.trans h'⟩
    motionIsotopic_strand_cancel (fun u v _ _ hij => motionIsotopic_strand_far u v hij)
    (fun u v _ _ hij => motionIsotopic_strand_braid u v hij) h

/-! ### Geometric braids of height one -/

/-- Running through the strands of a word at another speed is an isotopy: the strands of `a`
are isotopic to the same strands run through within one unit of depth. -/
theorem motionIsotopic_strand_rescale (a : List (Fin (n - 1) × Bool)) :
    MotionIsotopic (strand a) (fun k s => strand a k (a.length * s)) := by
  have ha : (0 : ℝ) ≤ a.length := Nat.cast_nonneg _
  have hl : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → 0 ≤ (1 - v) + v * a.length := by
    intro v hv0 hv1
    have := mul_nonneg hv0 ha
    linarith
  refine ⟨max (a.length : ℝ) 1, fun v k t => strand a k (((1 - v) + v * a.length) * t), ?_,
    fun k => ?_, fun k t => ?_, fun k t => ?_, fun v hv0 hv1 k t ht => ?_,
    fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 t => ?_⟩
  · exact ha.trans (le_max_left _ _)
  · exact (contDiff_strand a k).continuous.comp
      (((continuous_const.sub continuous_fst).add (continuous_fst.mul continuous_const)).mul
        continuous_snd)
  · simp
  · simp
  · exact strand_of_nonpos a k (mul_nonpos_of_nonneg_of_nonpos (hl v hv0 hv1) ht)
  · show strand a k (((1 - v) + v * a.length) * t) = strand a k (max (a.length : ℝ) 1)
    have h1 : (a.length : ℝ) ≤ t := (le_max_left _ _).trans ht
    have h2 : (1 : ℝ) ≤ t := (le_max_right _ _).trans ht
    have h3 : (a.length : ℝ) ≤ ((1 - v) + v * a.length) * t := by
      rcases Nat.eq_zero_or_pos a.length with h0 | h0
      · have h4 : (a.length : ℝ) = 0 := by rw [h0, Nat.cast_zero]
        have h5 := mul_nonneg (hl v hv0 hv1) (zero_le_one.trans h2)
        rwa [h4] at h5 ⊢
      · have h4 : (1 : ℝ) ≤ a.length := by exact_mod_cast h0
        have h5 : 0 ≤ v * ((a.length : ℝ) - 1) * t :=
          mul_nonneg (mul_nonneg hv0 (sub_nonneg.2 h4)) (zero_le_one.trans h2)
        nlinarith
    rw [strand_of_length_le a k h3, strand_of_length_le a k (le_max_left _ _)]
  · exact strand_injective a _

/-- An isotopy between two families of moving points that are at rest from the depth `1` on can
be run within the depths from `0` to `1`: there is a deformation through families of distinct
points that are at the points `0, …, n - 1` at the depth `0` and at the end points at the
depth `1`. -/
theorem MotionIsotopic.exists_unit {f g : Fin n → ℝ → ℂ} (h : MotionIsotopic f g)
    (hf : ∀ k t, 1 ≤ t → f k t = f k 1) (hg : ∀ k t, 1 ≤ t → g k t = g k 1) :
    ∃ Γ : ℝ → Fin n → ℝ → ℂ, (∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2) ∧
      (∀ k s, Γ 0 k s = f k s) ∧ (∀ k s, Γ 1 k s = g k s) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = f k 1) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ s, Function.Injective fun k => Γ v k s) := by
  obtain ⟨T, H, hT, hc, h0, h1, htop, hbot, hinj⟩ := h
  have hTS : T ≤ max T 1 := le_max_left _ _
  have hS1 : (1 : ℝ) ≤ max T 1 := le_max_right _ _
  generalize max T 1 = S at hTS hS1
  have hend : ∀ k, f k T = f k 1 := fun k => by
    rw [← hbot 0 le_rfl zero_le_one k S hTS, h0, hf k S hS1]
  have hgend : ∀ k, g k 1 = f k 1 := fun k => by
    rw [← hg k S hS1, ← h1, hbot 1 zero_le_one le_rfl k S hTS, hend]
  have hc01 : ∀ v : ℝ, 0 ≤ max 0 (min 1 (3 * v - 1)) ∧ max 0 (min 1 (3 * v - 1)) ≤ 1 :=
    fun v => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hτ1 : ∀ v : ℝ, 1 ≤ 1 + (S - 1) * max 0 (min 1 (min (3 * v) (3 - 3 * v))) := fun v => by
    have : 0 ≤ (S - 1) * max 0 (min 1 (min (3 * v) (3 - 3 * v))) :=
      mul_nonneg (sub_nonneg.2 hS1) (le_max_left _ _)
    linarith
  have hcτ : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → max 0 (min 1 (3 * v - 1)) = 0 ∨
      max 0 (min 1 (3 * v - 1)) = 1 ∨
      1 + (S - 1) * max 0 (min 1 (min (3 * v) (3 - 3 * v))) = S := by
    intro v hv0 hv1
    rcases le_or_gt v (1 / 3) with hv | hv
    · left
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    · rcases le_or_gt v (2 / 3) with hv' | hv'
      · right
        right
        rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
        ring
      · right
        left
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  refine ⟨fun v k s => H (max 0 (min 1 (3 * v - 1))) k
      ((1 + (S - 1) * max 0 (min 1 (min (3 * v) (3 - 3 * v)))) * s),
    fun k => ?_, fun k s => ?_, fun k s => ?_, fun v hv0 hv1 k => ⟨?_, ?_⟩,
    fun v hv0 hv1 s => ?_⟩
  · have hcc : Continuous fun v : ℝ => max 0 (min 1 (3 * v - 1)) :=
      continuous_const.max
        (continuous_const.min ((continuous_const.mul continuous_id).sub continuous_const))
    have hτc : Continuous fun v : ℝ => 1 + (S - 1) * max 0 (min 1 (min (3 * v) (3 - 3 * v))) :=
      continuous_const.add (continuous_const.mul (continuous_const.max (continuous_const.min
        ((continuous_const.mul continuous_id).min
          (continuous_const.sub (continuous_const.mul continuous_id))))))
    exact (hc k).comp
      ((hcc.comp continuous_fst).prodMk ((hτc.comp continuous_fst).mul continuous_snd))
  · have e1 : max (0 : ℝ) (min 1 (3 * 0 - 1)) = 0 := by norm_num
    have e2 : 1 + (S - 1) * max 0 (min 1 (min (3 * 0) (3 - 3 * 0))) = 1 := by norm_num
    show H (max 0 (min 1 (3 * 0 - 1))) k
      ((1 + (S - 1) * max 0 (min 1 (min (3 * 0) (3 - 3 * 0)))) * s) = f k s
    rw [e1, e2, one_mul, h0]
  · have e1 : max (0 : ℝ) (min 1 (3 * 1 - 1)) = 1 := by norm_num
    have e2 : 1 + (S - 1) * max 0 (min 1 (min (3 * 1) (3 - 3 * 1))) = 1 := by norm_num
    show H (max 0 (min 1 (3 * 1 - 1))) k
      ((1 + (S - 1) * max 0 (min 1 (min (3 * 1) (3 - 3 * 1)))) * s) = g k s
    rw [e1, e2, one_mul, h1]
  · show H (max 0 (min 1 (3 * v - 1))) k
      ((1 + (S - 1) * max 0 (min 1 (min (3 * v) (3 - 3 * v)))) * 0) = (k.val : ℂ)
    rw [mul_zero]
    exact htop _ (hc01 v).1 (hc01 v).2 k 0 le_rfl
  · show H (max 0 (min 1 (3 * v - 1))) k
      ((1 + (S - 1) * max 0 (min 1 (min (3 * v) (3 - 3 * v)))) * 1) = f k 1
    rw [mul_one]
    rcases hcτ v hv0 hv1 with e | e | e
    · rw [e, h0, hf k _ (hτ1 v)]
    · rw [e, h1, hg k _ (hτ1 v), hgend]
    · rw [e, hbot _ (hc01 v).1 (hc01 v).2 k S hTS, hend]
  · exact hinj _ (hc01 v).1 (hc01 v).2 _

/-- Two words with isotopic strands have isotopic geometric braids: the geometric braids are
joined by a continuous family of braids. For `0 ≤ v ≤ 1` the `n` curves `s ↦ (Γ v k s, 1 - s)`,
`0 ≤ s ≤ 1`, are at distinct points at every height, start at the points `0, …, n - 1` of the
top and end at fixed points of the bottom; for `v = 0` they make up the geometric braid of the
first word and for `v = 1` that of the second. -/
theorem MotionIsotopic.exists_isotopy_geometricBraid {w w' : List (Fin (n - 1) × Bool)}
    (h : MotionIsotopic (strand w) (strand w')) :
    ∃ Γ : ℝ → Fin n → ℝ → ℂ, (∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ s, Function.Injective fun k => Γ v k s) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1) ∧
      geometricBraid w = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]} ∧
      geometricBraid w' = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]} := by
  have hrest : ∀ (a : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ), 1 ≤ t →
      strand a k (a.length * t) = strand a k (a.length * 1) := by
    intro a k t ht
    have ha : (0 : ℝ) ≤ a.length := Nat.cast_nonneg _
    rw [strand_of_length_le a k (by nlinarith), strand_of_length_le a k (by linarith)]
  have hiso : MotionIsotopic (fun k s => strand w k (w.length * s))
      (fun k s => strand w' k (w'.length * s)) :=
    ((motionIsotopic_strand_rescale w).symm.trans h).trans (motionIsotopic_strand_rescale w')
  obtain ⟨Γ, hc, h0, h1, hends, hinj⟩ := hiso.exists_unit (hrest w) (hrest w')
  refine ⟨Γ, hc, hinj, fun v hv0 hv1 k => ⟨(hends v hv0 hv1 k).1, ?_⟩, ?_, ?_⟩
  · rw [(hends v hv0 hv1 k).2, h0]
  · ext p
    simp only [mem_geometricBraid, Set.mem_ofPred_eq, h0]
  · ext p
    simp only [mem_geometricBraid, Set.mem_ofPred_eq, h1]

/-- **Words of the same braid have isotopic geometric braids.** If two words in the Artin
generators and their inverses represent the same element of the braid group, their geometric
braids are joined by a continuous family of braids, as in
`Braid.MotionIsotopic.exists_isotopy_geometricBraid`. -/
theorem exists_isotopy_geometricBraid_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    ∃ Γ : ℝ → Fin n → ℝ → ℂ, (∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ s, Function.Injective fun k => Γ v k s) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1) ∧
      geometricBraid w = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]} ∧
      geometricBraid w' = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]} :=
  (motionIsotopic_strand_of_mk_eq h).exists_isotopy_geometricBraid

/-! ### The curves of a geometric braid -/

/-- A continuous curve that descends inside the geometric braid of a word from the point `k` of
the top, at the height `1 - s` for the parameter `s`, is the strand `k`, run through within one
unit of depth. -/
theorem eq_strand_of_mem_geometricBraid {w : List (Fin (n - 1) × Bool)} {γ : ℝ → ℂ}
    (hγ : Continuous γ) {k : Fin n} (h0 : γ 0 = (k.val : ℂ))
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → !₂[(γ s).re, (γ s).im, 1 - s] ∈ geometricBraid w)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : γ s = strand w k (w.length * s) := by
  have hmem : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ j : Fin n, γ t = strand w j (w.length * t) := by
    intro t ht0 ht1
    obtain ⟨-, -, j, hj⟩ := mk_mem_geometricBraid_iff.1 (h t ht0 ht1)
    refine ⟨j, ?_⟩
    rw [show (1 : ℝ) - (1 - t) = t by ring] at hj
    rw [hj, Complex.re_add_im]
  have hcl : ∀ j : Fin n, IsClosed {t : ℝ | γ t = strand w j (w.length * t)} := fun j =>
    isClosed_eq hγ ((contDiff_strand w j).continuous.comp (continuous_const.mul continuous_id))
  have hcl' : IsClosed (⋃ j ∈ {j : Fin n | j ≠ k},
      {t : ℝ | γ t = strand w j (w.length * t)}) :=
    Set.Finite.isClosed_biUnion (Set.toFinite _) fun j _ => hcl j
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ {t : ℝ | γ t = strand w k (w.length * t)} ∪
      ⋃ j ∈ {j : Fin n | j ≠ k}, {t : ℝ | γ t = strand w j (w.length * t)} := by
    intro t ht
    obtain ⟨j, hj⟩ := hmem t ht.1 ht.2
    by_cases hjk : j = k
    · left
      rw [hjk] at hj
      exact hj
    · right
      exact Set.mem_biUnion hjk hj
  by_contra hne
  have h2 : (Set.Icc (0 : ℝ) 1 ∩ ⋃ j ∈ {j : Fin n | j ≠ k},
      {t : ℝ | γ t = strand w j (w.length * t)}).Nonempty := by
    rcases hcover ⟨hs0, hs1⟩ with h' | h'
    · exact absurd h' hne
    · exact ⟨s, ⟨hs0, hs1⟩, h'⟩
  have h1 : (Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | γ t = strand w k (w.length * t)}).Nonempty := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    show γ 0 = strand w k (w.length * 0)
    rw [h0, mul_zero, strand_zero]
  obtain ⟨t, -, ht1, ht2⟩ :=
    (isPreconnected_closed_iff.1 isPreconnected_Icc) _ _ (hcl k) hcl' hcover h1 h2
  obtain ⟨j, hjk, hj⟩ := Set.mem_iUnion₂.1 ht2
  have ht1' : γ t = strand w k (w.length * t) := ht1
  have hj' : γ t = strand w j (w.length * t) := hj
  exact hjk (strand_injective w (w.length * t) (hj'.symm.trans ht1'))

/-- The curves of a geometric braid are determined by the braid as a set: if `n` continuous
curves `s ↦ (γ k s, 1 - s)`, `0 ≤ s ≤ 1`, that start at the points `0, …, n - 1` of the top make
up the geometric braid of a word, they are its strands, run through within one unit of depth. -/
theorem eq_strand_of_geometricBraid_eq {w : List (Fin (n - 1) × Bool)} {γ : Fin n → ℝ → ℂ}
    (hγ : ∀ k, Continuous (γ k)) (h0 : ∀ k, γ k 0 = (k.val : ℂ))
    (h : geometricBraid w = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(γ k s).re, (γ k s).im, 1 - s]})
    (k : Fin n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : γ k s = strand w k (w.length * s) :=
  eq_strand_of_mem_geometricBraid (hγ k) (h0 k)
    (fun t ht0 ht1 => by
      rw [h]
      exact ⟨k, t, ht0, ht1, rfl⟩) hs0 hs1

/-- Two words whose geometric braids are joined by a continuous family of curves with fixed ends
have the same permutation of the end points. -/
theorem strandPerm_eq_of_isotopy_geometricBraid {w w' : List (Fin (n - 1) × Bool)}
    {Γ : ℝ → Fin n → ℝ → ℂ} (hc : ∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2)
    (hends : ∀ v, 0 ≤ v → v ≤ 1 → ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1)
    (h0 : geometricBraid w = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]})
    (h1 : geometricBraid w' = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]}) : strandPerm w = strandPerm w' := by
  have hcv : ∀ (v : ℝ) (k : Fin n), Continuous (Γ v k) := fun v k =>
    (hc k).comp (continuous_const.prodMk continuous_id)
  ext k
  have e0 := eq_strand_of_geometricBraid_eq (hcv 0)
    (fun j => (hends 0 le_rfl zero_le_one j).1) h0 k zero_le_one le_rfl
  have e1 := eq_strand_of_geometricBraid_eq (hcv 1)
    (fun j => (hends 1 zero_le_one le_rfl j).1) h1 k zero_le_one le_rfl
  rw [(hends 1 zero_le_one le_rfl k).2, e0, mul_one, mul_one, strand_length, strand_length] at e1
  exact_mod_cast e1

/-! ### Two strands: the angle of rotation -/

/-- The angle by which the two strands of a word on two strands have turned about each other
down to the depth `t`: the sum of the turning angles of the letters, `-π` for each generator
that has been passed and `π` for each inverse of the generator. -/
noncomputable def twistAngle : List (Fin (2 - 1) × Bool) → ℝ → ℝ
  | [], _ => 0
  | a :: w, t => turnAngle a.2 t + twistAngle w (t - 1)

/-- Above the top the two strands have not turned. -/
theorem twistAngle_of_nonpos (w : List (Fin (2 - 1) × Bool)) {t : ℝ} (ht : t ≤ 0) :
    twistAngle w t = 0 := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih =>
    show turnAngle a.2 t + twistAngle w (t - 1) = 0
    rw [turnAngle_of_nonpos a.2 ht, ih (by linarith), add_zero]

/-- The angle of rotation of the two strands depends continuously on the depth. -/
theorem continuous_twistAngle (w : List (Fin (2 - 1) × Bool)) : Continuous (twistAngle w) := by
  induction w with
  | nil => exact continuous_const
  | cons a w ih =>
    exact (contDiff_turnAngle a.2).continuous.add (ih.comp (continuous_id.sub continuous_const))

/-- Below the bottom of a word on two strands the strands have turned by `-π` times the number of
generators minus the number of inverses of the generator in the word. -/
theorem twistAngle_of_length_le (w : List (Fin (2 - 1) × Bool)) {t : ℝ}
    (ht : (w.length : ℝ) ≤ t) :
    twistAngle w t =
      -(Real.pi * (((w.countP fun a => a.2 : ℕ) : ℝ) - ((w.countP fun a => !a.2 : ℕ) : ℝ))) := by
  induction w generalizing t with
  | nil => simp [twistAngle]
  | cons a w ih =>
    have hl : (((a :: w).length : ℕ) : ℝ) = w.length + 1 := by simp
    rw [hl] at ht
    have hw : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    show turnAngle a.2 t + twistAngle w (t - 1) = _
    rw [ih (by linarith)]
    rcases a with ⟨i, b⟩
    cases b
    · rw [turnAngle_false_of_one_le (by linarith)]
      simp
      ring
    · rw [turnAngle_true_of_one_le (by linarith)]
      simp
      ring

/-- On two strands the vector from the strand that starts at `0` to the strand that starts at `1`
is the unit vector of argument the angle of rotation. -/
theorem strand_one_sub_strand_zero (w : List (Fin (2 - 1) × Bool)) (t : ℝ) :
    strand w (1 : Fin 2) t - strand w (0 : Fin 2) t =
      Complex.exp (twistAngle w t * Complex.I) := by
  induction w generalizing t with
  | nil =>
    show (((1 : Fin 2).val : ℕ) : ℂ) - (((0 : Fin 2).val : ℕ) : ℂ) =
      Complex.exp (((0 : ℝ) : ℂ) * Complex.I)
    simp
  | cons a w ih =>
    have ha : a.1.val = 0 := by
      have := a.1.isLt
      omega
    have e : twistAngle (a :: w) t = turnAngle a.2 t + twistAngle w (t - 1) := rfl
    rcases le_total t 1 with ht | ht
    · rw [strand_cons_of_le a w _ ht, strand_cons_of_le a w _ ht,
        halfTurn_right a (k := (1 : Fin 2)) (by rw [ha]; rfl),
        halfTurn_left a (k := (0 : Fin 2)) (by rw [ha]; rfl), e,
        twistAngle_of_nonpos w (by linarith), add_zero]
      ring
    · have h1 : BraidGroup.adjSwap 2 a.1 (1 : Fin 2) = 0 :=
        Fin.ext (by rw [adjSwap_val_right a.1 (k := (1 : Fin 2)) (by rw [ha]; rfl), ha]; rfl)
      have h0 : BraidGroup.adjSwap 2 a.1 (0 : Fin 2) = 1 :=
        Fin.ext (by rw [adjSwap_val_left a.1 (k := (0 : Fin 2)) (by rw [ha]; rfl), ha]; rfl)
      have h2 := ih (t - 1)
      rw [strand_cons_of_one_le a w _ ht, strand_cons_of_one_le a w _ ht, h1, h0, e]
      push_cast
      rw [add_mul, Complex.exp_add, exp_turnAngle_of_one_le a.2 ht, ← h2]
      ring

/-- **The angle of rotation is an isotopy invariant.** If the strands of two words on two strands
are joined by a continuous family of pairs of distinct points with fixed ends, the two words
have the same total angle of rotation. -/
theorem twistAngle_eq_of_isotopy {w w' : List (Fin (2 - 1) × Bool)} {Γ : ℝ → Fin 2 → ℝ → ℂ}
    (hc : ∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2)
    (hinj : ∀ v, 0 ≤ v → v ≤ 1 → ∀ s, Function.Injective fun k => Γ v k s)
    (hends : ∀ v, 0 ≤ v → v ≤ 1 → ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1)
    (h0 : ∀ k s, 0 ≤ s → s ≤ 1 → Γ 0 k s = strand w k (w.length * s))
    (h1 : ∀ k s, 0 ≤ s → s ≤ 1 → Γ 1 k s = strand w' k (w'.length * s)) :
    twistAngle w w.length = twistAngle w' w'.length := by
  have cov := Complex.isCoveringMap_exp
  have hne : ∀ q : unitInterval × unitInterval,
      Γ (q.1 : ℝ) 1 (q.2 : ℝ) - Γ (q.1 : ℝ) 0 (q.2 : ℝ) ≠ 0 := fun q h =>
    absurd (hinj q.1 q.1.2.1 q.1.2.2 q.2 (sub_eq_zero.1 h)) (by decide)
  have hcont : Continuous fun q : unitInterval × unitInterval =>
      (⟨Γ (q.1 : ℝ) 1 (q.2 : ℝ) - Γ (q.1 : ℝ) 0 (q.2 : ℝ), hne q⟩ : {z : ℂ // z ≠ 0}) := by
    have hq : Continuous fun q : unitInterval × unitInterval => ((q.1 : ℝ), (q.2 : ℝ)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    exact Continuous.subtype_mk (((hc 1).comp hq).sub ((hc 0).comp hq)) _
  have hΓ0 : ∀ (v : unitInterval) (k : Fin 2), Γ (v : ℝ) k 0 = (k.val : ℂ) := fun v k =>
    (hends v v.2.1 v.2.2 k).1
  have hΓ1 : ∀ (v : unitInterval) (k : Fin 2), Γ (v : ℝ) k 1 = Γ 0 k 1 := fun v k =>
    (hends v v.2.1 v.2.2 k).2
  have hne0 : ∀ s : unitInterval, Γ 0 1 (s : ℝ) - Γ 0 0 (s : ℝ) ≠ 0 := fun s => hne (0, s)
  have hne1 : ∀ s : unitInterval, Γ 1 1 (s : ℝ) - Γ 1 0 (s : ℝ) ≠ 0 := fun s => hne (1, s)
  let γ₀ : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun s => ⟨Γ 0 1 (s : ℝ) - Γ 0 0 (s : ℝ), hne0 s⟩,
      Continuous.subtype_mk (((hc 1).comp (continuous_const.prodMk continuous_subtype_val)).sub
        ((hc 0).comp (continuous_const.prodMk continuous_subtype_val))) hne0⟩
  let γ₁ : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun s => ⟨Γ 1 1 (s : ℝ) - Γ 1 0 (s : ℝ), hne1 s⟩,
      Continuous.subtype_mk (((hc 1).comp (continuous_const.prodMk continuous_subtype_val)).sub
        ((hc 0).comp (continuous_const.prodMk continuous_subtype_val))) hne1⟩
  have H : γ₀.HomotopicRel γ₁ {0, 1} := by
    refine ⟨{ toFun := fun q => ⟨Γ (q.1 : ℝ) 1 (q.2 : ℝ) - Γ (q.1 : ℝ) 0 (q.2 : ℝ), hne q⟩
              continuous_toFun := hcont
              map_zero_left := fun s => Subtype.ext (by simp [γ₀])
              map_one_left := fun s => Subtype.ext (by simp [γ₁])
              prop' := ?_ }⟩
    intro v s hs
    apply Subtype.ext
    show Γ (v : ℝ) 1 (s : ℝ) - Γ (v : ℝ) 0 (s : ℝ) = Γ 0 1 (s : ℝ) - Γ 0 0 (s : ℝ)
    rcases hs with rfl | rfl
    · have e : ((0 : unitInterval) : ℝ) = 0 := rfl
      rw [e, hΓ0 v 1, hΓ0 v 0, (hends 0 le_rfl zero_le_one 1).1, (hends 0 le_rfl zero_le_one 0).1]
    · have e : ((1 : unitInterval) : ℝ) = 1 := rfl
      rw [e, hΓ1 v 1, hΓ1 v 0]
  have hγ₀ : γ₀ 0 = (⟨Complex.exp 0, Complex.exp_ne_zero 0⟩ : {z : ℂ // z ≠ 0}) := by
    apply Subtype.ext
    show Γ 0 1 ((0 : unitInterval) : ℝ) - Γ 0 0 ((0 : unitInterval) : ℝ) = Complex.exp 0
    have e : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [e, (hends 0 le_rfl zero_le_one 1).1, (hends 0 le_rfl zero_le_one 0).1]
    simp
  have hγ₁ : γ₁ 0 = (⟨Complex.exp 0, Complex.exp_ne_zero 0⟩ : {z : ℂ // z ≠ 0}) := by
    apply Subtype.ext
    show Γ 1 1 ((0 : unitInterval) : ℝ) - Γ 1 0 ((0 : unitInterval) : ℝ) = Complex.exp 0
    have e : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [e, (hends 1 zero_le_one le_rfl 1).1, (hends 1 zero_le_one le_rfl 0).1]
    simp
  have lift : ∀ (u : List (Fin (2 - 1) × Bool)) (γ : C(unitInterval, {z : ℂ // z ≠ 0}))
      (hγ : γ 0 = (⟨Complex.exp 0, Complex.exp_ne_zero 0⟩ : {z : ℂ // z ≠ 0})),
      (∀ s : unitInterval, (γ s : ℂ) =
        strand u 1 (u.length * (s : ℝ)) - strand u 0 (u.length * (s : ℝ))) →
      (fun s : unitInterval => ((twistAngle u (u.length * (s : ℝ)) : ℝ) : ℂ) * Complex.I) =
        cov.liftPath γ 0 hγ := by
    intro u γ hγ hu
    refine (cov.eq_liftPath_iff hγ).2 ⟨?_, funext fun s => Subtype.ext ?_, ?_⟩
    · exact (Complex.continuous_ofReal.comp ((continuous_twistAngle u).comp
        (continuous_const.mul continuous_subtype_val))).mul continuous_const
    · show Complex.exp (((twistAngle u (u.length * (s : ℝ)) : ℝ) : ℂ) * Complex.I) = (γ s : ℂ)
      rw [hu s, strand_one_sub_strand_zero]
    · show ((twistAngle u (u.length * ((0 : unitInterval) : ℝ)) : ℝ) : ℂ) * Complex.I = 0
      have e : ((0 : unitInterval) : ℝ) = 0 := rfl
      rw [e, mul_zero, twistAngle_of_nonpos u le_rfl]
      simp
  have e₀ := lift w γ₀ hγ₀ fun s => by
    show Γ 0 1 (s : ℝ) - Γ 0 0 (s : ℝ) = _
    rw [h0 1 s s.2.1 s.2.2, h0 0 s s.2.1 s.2.2]
  have e₁ := lift w' γ₁ hγ₁ fun s => by
    show Γ 1 1 (s : ℝ) - Γ 1 0 (s : ℝ) = _
    rw [h1 1 s s.2.1 s.2.2, h1 0 s s.2.1 s.2.2]
  have key := cov.liftPath_apply_one_eq_of_homotopicRel H 0 hγ₀ hγ₁
  rw [← e₀, ← e₁] at key
  have e : ((1 : unitInterval) : ℝ) = 1 := rfl
  simp only [e, mul_one] at key
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero key

end Braid
