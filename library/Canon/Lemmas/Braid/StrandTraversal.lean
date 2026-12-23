import Canon.Braid.Geometric
import Canon.Knot.Basic
import Canon.Lemmas.Braid.BoxTopology
import Canon.Lemmas.Braid.Geometric

/-!
# How a knot runs along the strands of a geometric braid

Let a knot meet the box of the braids exactly in the geometric braid of a word. This file shows
that the knot can only run along the strands from one end to the other: once it has entered the
box at an end of a strand, it follows this strand up to its other end. A knot that joins the ends
of the strands of a pure braid on an odd number of strands in turn, outside the box, therefore
runs down the first strand, up the second one, down the third one and so on, and returns to its
starting point after exactly one period.

## Main definitions

* `Braid.Traversal.point w k s`: the point of the strand `k` of the geometric braid of `w` at the
  fraction `s` of the depth.
* `Braid.Traversal.Chain`, `Braid.Traversal.IsTraversal`: the parameters at which a knot enters
  and leaves the strands.

## Main results

* `Braid.Traversal.exists_traverse`: a knot that enters the box at an end of a strand runs along
  the strand to its other end.
* `Braid.Traversal.exists_isTraversal`: a knot in short-circuit position runs once along all
  strands.
-/

open scoped Manifold ContDiff
open Set

namespace Braid

namespace Traversal

variable {n : ℕ}

/-- The point of the strand `k` of the geometric braid of `w` at the fraction `s` of the depth. -/
noncomputable def point (w : List (Fin (n - 1) × Bool)) (k : Fin n) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(strand w k (w.length * s)).re, (strand w k (w.length * s)).im, 1 - s]

theorem point_apply_zero (w : List (Fin (n - 1) × Bool)) (k : Fin n) (s : ℝ) :
    point w k s 0 = (strand w k (w.length * s)).re := rfl

theorem point_apply_one (w : List (Fin (n - 1) × Bool)) (k : Fin n) (s : ℝ) :
    point w k s 1 = (strand w k (w.length * s)).im := rfl

theorem point_apply_two (w : List (Fin (n - 1) × Bool)) (k : Fin n) (s : ℝ) :
    point w k s 2 = 1 - s := rfl

theorem continuous_point (w : List (Fin (n - 1) × Bool)) (k : Fin n) : Continuous (point w k) := by
  have hs : Continuous fun s : ℝ => strand w k (w.length * s) :=
    (contDiff_strand w k).continuous.comp (continuous_const.mul continuous_id)
  have h : Continuous fun s : ℝ => ![(strand w k (w.length * s)).re,
      (strand w k (w.length * s)).im, 1 - s] := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_re.comp hs
    · exact Complex.continuous_im.comp hs
    · exact continuous_const.sub continuous_id
  exact (PiLp.continuous_toLp 2 _).comp h

theorem point_mem_geometricBraid (w : List (Fin (n - 1) × Bool)) (k : Fin n) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : point w k s ∈ geometricBraid w :=
  ⟨k, s, h0, h1, rfl⟩

theorem eq_point_of_mem_geometricBraid {w : List (Fin (n - 1) × Bool)}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ geometricBraid w) :
    ∃ k : Fin n, p = point w k (1 - p 2) ∧ 0 ≤ 1 - p 2 ∧ 1 - p 2 ≤ 1 := by
  obtain ⟨k, s, h0, h1, rfl⟩ := hp
  have e : (1 : ℝ) - (!₂[(strand w k (w.length * s)).re, (strand w k (w.length * s)).im, 1 - s] :
      EuclideanSpace ℝ (Fin 3)) 2 = s := by
    show (1 : ℝ) - (1 - s) = s
    ring
  rw [e]
  exact ⟨k, rfl, h0, h1⟩

theorem point_injective (w : List (Fin (n - 1) × Bool)) {k k' : Fin n} {s : ℝ}
    (h : point w k s = point w k' s) : k = k' := by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  exact strand_injective w _ (Complex.ext h0 h1)

/-- The end points of a strand have integer first coordinate and vanishing second coordinate. -/
theorem point_end (w : List (Fin (n - 1) × Bool)) (k : Fin n) {s : ℝ} (hs : s = 0 ∨ s = 1) :
    ∃ m : ℕ, point w k s = !₂[(m : ℝ), 0, 1 - s] := by
  rcases hs with rfl | rfl
  · refine ⟨k.val, ?_⟩
    simp [point, strand_zero]
  · refine ⟨(strandPerm w k).val, ?_⟩
    simp [point, strand_length]

theorem point_zero (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    point w k 0 = !₂[(k.val : ℝ), 0, 1] := by
  simp [point, strand_zero]

theorem point_one (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    point w k 1 = !₂[((strandPerm w k).val : ℝ), 0, 0] := by
  simp [point, strand_length]

/-- The interior of the box of the braids on `n` strands. -/
def openBox (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | -1 / 2 < p 0 ∧ p 0 < n - 1 / 2 ∧ -1 < p 1 ∧ p 1 < 1 ∧ 0 < p 2 ∧ p 2 < 1}

theorem isOpen_openBox (n : ℕ) : IsOpen (openBox n) := by
  have h0 := continuous_coord 0
  have h1 := continuous_coord 1
  have h2 := continuous_coord 2
  have : openBox n = ((({p | (-1 / 2 : ℝ) < p 0} ∩ {p | p 0 < (n : ℝ) - 1 / 2}) ∩
      ({p | (-1 : ℝ) < p 1} ∩ {p | p 1 < (1 : ℝ)})) ∩
      ({p | (0 : ℝ) < p 2} ∩ {p | p 2 < (1 : ℝ)})) := by
    ext p
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
      exact ⟨h1, h2, h3, h4, h5, h6⟩
  rw [this]
  exact (((isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const)).inter
    ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const))).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const))

theorem openBox_subset (n : ℕ) : openBox n ⊆ braidBox n := by
  rintro p ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le⟩

theorem point_mem_openBox (w : List (Fin (n - 1) × Bool)) (k : Fin n) {s : ℝ}
    (h0 : 0 < s) (h1 : s < 1) : point w k s ∈ openBox n := by
  have hre := strand_re_mem w k (w.length * s)
  have him := abs_le.1 (strand_abs_im_le w k (w.length * s))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [point_apply_zero]; linarith [hre.1]
  · rw [point_apply_zero]; linarith [hre.2]
  · rw [point_apply_one]; linarith [him.1]
  · rw [point_apply_one]; linarith [him.2]
  · rw [point_apply_two]; linarith
  · rw [point_apply_two]; linarith

section Traverse

variable {w : List (Fin (n - 1) × Bool)}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

theorem continuous_knot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Continuous (K 0) := (K.contDiff 0).continuous

/-- Two parameters of a knot with the same image that are less than a period apart are equal. -/
theorem eq_of_apply_eq {s t : ℝ} (h : K 0 s = K 0 t) (hst : |s - t| < 2 * Real.pi) : s = t := by
  obtain ⟨-, k, hk⟩ := K.injective h
  have hk0 : k = 0 := by
    by_contra hk0
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hst
    nlinarith [Real.two_pi_pos]
  rw [hk0] at hk
  simp only [Int.cast_zero, zero_mul] at hk
  linarith

/-- Two end points of strands whose first and third coordinates are close are equal. -/
theorem end_eq_of_close {p q : EuclideanSpace ℝ (Fin 3)} {m m' : ℕ} {s s' : ℝ}
    (hs : s = 0 ∨ s = 1) (hs' : s' = 0 ∨ s' = 1)
    (hp : p = !₂[(m : ℝ), 0, 1 - s]) (hq : q = !₂[(m' : ℝ), 0, 1 - s'])
    (h0 : |p 0 - q 0| < 1 / 2) (h2 : |p 2 - q 2| < 1 / 2) : p = q := by
  subst hp hq
  have h0' : |(m : ℝ) - m'| < 1 / 2 := h0
  have h2' : |(1 - s) - (1 - s')| < 1 / 2 := h2
  have hm : m = m' := by
    have h : |((m : ℤ) - (m' : ℤ) : ℝ)| < 1 := by
      push_cast
      linarith
    have h' : |(m : ℤ) - (m' : ℤ)| < 1 := by exact_mod_cast h
    have := abs_lt.1 h'
    omega
  have hss : s = s' := by
    rw [abs_lt] at h2'
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> first | rfl | (exfalso; linarith)
  rw [hm, hss]

/-- **Inverse continuity at an end of a strand.** Points of the strand `j` near its end are the
images of parameters near the parameter of the end. -/
theorem exists_near_param (hbox : K.carrier ∩ braidBox n = geometricBraid w) (j : Fin n) {e : ℝ}
    (he : e = 0 ∨ e = 1) {a : ℝ} (ha : K 0 a = point w j e) {η : ℝ} (hη : 0 < η) :
    ∃ u s, |u - a| < η ∧ 0 < s ∧ s < 1 ∧ K 0 u = point w j s := by
  have hπ := Real.pi_pos
  have hCc : IsCompact (Icc (a - Real.pi) (a + Real.pi) \ Ioo (a - η) (a + η)) :=
    isCompact_Icc.diff isOpen_Ioo
  have himg : IsClosed (K 0 '' (Icc (a - Real.pi) (a + Real.pi) \ Ioo (a - η) (a + η))) :=
    (hCc.image (continuous_knot K)).isClosed
  have hnot : point w j e ∉ K 0 '' (Icc (a - Real.pi) (a + Real.pi) \ Ioo (a - η) (a + η)) := by
    rintro ⟨u, ⟨hu1, hu2⟩, hu⟩
    have hua : u = a := eq_of_apply_eq (hu.trans ha.symm)
      (by rw [abs_lt]; constructor <;> linarith [hu1.1, hu1.2])
    exact hu2 (hua ▸ ⟨by linarith, by linarith⟩)
  have hopen : IsOpen ((point w j) ⁻¹'
      (K 0 '' (Icc (a - Real.pi) (a + Real.pi) \ Ioo (a - η) (a + η)))ᶜ) :=
    himg.isOpen_compl.preimage (continuous_point w j)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen e hnot
  obtain ⟨s, hs0, hs1, hse⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ |s - e| < δ := by
    have hm0 : 0 < min (δ / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
    have hm1 := min_le_left (δ / 2) (1 / 2 : ℝ)
    have hm2 := min_le_right (δ / 2) (1 / 2 : ℝ)
    rcases he with rfl | rfl
    · refine ⟨min (δ / 2) (1 / 2), hm0, by linarith, ?_⟩
      rw [sub_zero, abs_of_pos hm0]
      linarith
    · refine ⟨1 - min (δ / 2) (1 / 2), by linarith, by linarith, ?_⟩
      rw [abs_lt]
      constructor <;> linarith
  have hsV : point w j s ∉ K 0 '' (Icc (a - Real.pi) (a + Real.pi) \ Ioo (a - η) (a + η)) :=
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hse)
  have hmem : point w j s ∈ K.carrier := by
    have h := point_mem_geometricBraid w j hs0.le hs1.le
    rw [← hbox] at h
    exact h.1
  obtain ⟨i, u', hu'⟩ := mem_iUnion.1 hmem
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨u, hu, hfu⟩ := (K.periodic 0).exists_mem_Ico Real.two_pi_pos u' (a - Real.pi)
  refine ⟨u, s, ?_, hs0, hs1, ?_⟩
  · by_contra hge
    apply hsV
    refine ⟨u, ⟨⟨hu.1, by linarith [hu.2]⟩, fun hin => hge (abs_lt.2 ⟨by linarith [hin.1],
      by linarith [hin.2]⟩)⟩, ?_⟩
    rw [← hfu, hu']
  · rw [← hfu]
    exact hu'

/-- **A knot that enters the box at an end of a strand runs along the strand to its other end.**
Let the knot `K` meet the box of the braids exactly in the geometric braid of `w`, let it be at the
end `e` (top for `e = 0`, bottom for `e = 1`) of the strand `j` at the parameter `a`, and outside
the box just before. Then there is a parameter `b`, less than a period later, such that between `a`
and `b` the knot stays on the strand `j`, and at `b` it is at the other end of the strand. -/
theorem exists_traverse (hbox : K.carrier ∩ braidBox n = geometricBraid w) (j : Fin n) {e : ℝ}
    (he : e = 0 ∨ e = 1) {a ε : ℝ} (hε : 0 < ε) (ha : K 0 a = point w j e)
    (hout : ∀ u ∈ Ioo (a - ε) a, K 0 u ∉ braidBox n) :
    ∃ b, a < b ∧ b < a + 2 * Real.pi ∧ (∀ t ∈ Icc a b, K 0 t = point w j (1 - K 0 t 2)) ∧
      K 0 b = point w j (1 - e) := by
  have hπ := Real.pi_pos
  have hf := continuous_knot K
  have hcar : ∀ t, K 0 t ∈ K.carrier := fun t => mem_iUnion.2 ⟨0, t, rfl⟩
  have hbraid : ∀ t, K 0 t ∈ braidBox n → K 0 t ∈ geometricBraid w := fun t ht =>
    hbox ▸ ⟨hcar t, ht⟩
  have he01 : 0 ≤ e ∧ e ≤ 1 := by rcases he with rfl | rfl <;> norm_num
  have haB : K 0 a ∈ braidBox n := by
    have h := point_mem_geometricBraid w j he01.1 he01.2
    rw [← hbox] at h
    rw [ha]
    exact h.2
  -- near `a` the first and the third coordinate move by less than `1 / 2`
  obtain ⟨δ, hδ, hδε, hδπ, hclose0, hclose2⟩ : ∃ δ > 0, δ ≤ ε ∧ δ < 2 * Real.pi ∧
      (∀ u, |u - a| < δ → |K 0 u 0 - K 0 a 0| < 1 / 2) ∧
      (∀ u, |u - a| < δ → |K 0 u 2 - K 0 a 2| < 1 / 2) := by
    have c0 : ContinuousAt (fun u => K 0 u 0) a := ((continuous_coord 0).comp hf).continuousAt
    have c2 : ContinuousAt (fun u => K 0 u 2) a := ((continuous_coord 2).comp hf).continuousAt
    obtain ⟨d0, hd0, h0⟩ := Metric.continuousAt_iff.1 c0 (1 / 2) (by norm_num)
    obtain ⟨d2, hd2, h2⟩ := Metric.continuousAt_iff.1 c2 (1 / 2) (by norm_num)
    refine ⟨min (min d0 d2) (min ε Real.pi), lt_min (lt_min hd0 hd2) (lt_min hε hπ), ?_, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have := (min_le_right (min d0 d2) (min ε Real.pi)).trans (min_le_right _ _)
      linarith
    · intro u hu
      have := h0 (show dist u a < d0 by
        rw [Real.dist_eq]
        exact lt_of_lt_of_le hu ((min_le_left _ _).trans (min_le_left _ _)))
      rwa [Real.dist_eq] at this
    · intro u hu
      have := h2 (show dist u a < d2 by
        rw [Real.dist_eq]
        exact lt_of_lt_of_le hu ((min_le_left _ _).trans (min_le_right _ _)))
      rwa [Real.dist_eq] at this
  -- just after `a` the knot is in the box
  have henter : ∀ t ∈ Ioo a (a + δ), K 0 t ∈ braidBox n := by
    rintro t ⟨hta, htδ⟩
    by_contra hnot
    obtain ⟨u₁, s, hu₁, hs0, hs1, hfu₁⟩ := exists_near_param hbox j he ha (sub_pos.2 hta)
    have hu₁U : K 0 u₁ ∈ openBox n := hfu₁ ▸ point_mem_openBox w j hs0 hs1
    have hu₁a : a < u₁ := by
      by_contra hle
      push Not at hle
      rcases hle.eq_or_lt with heq | hlt
      · rw [heq, ha] at hfu₁
        have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hfu₁
        simp only [point_apply_two] at h2
        rcases he with rfl | rfl <;> linarith
      · exact hout u₁ ⟨by have := (abs_lt.1 hu₁).1; linarith, hlt⟩ (openBox_subset n hu₁U)
    have hu₁t : u₁ < t := by
      have := (abs_lt.1 hu₁).2
      linarith
    -- the first parameter after `u₁` at which the knot is about to leave the box
    have hS'ne : {u | u ∈ Icc u₁ t ∧ K 0 u ∉ braidBox n}.Nonempty := ⟨t, ⟨hu₁t.le, le_rfl⟩, hnot⟩
    have hS'bdd : BddBelow {u | u ∈ Icc u₁ t ∧ K 0 u ∉ braidBox n} := ⟨u₁, fun u hu => hu.1.1⟩
    obtain ⟨tstar, htstar⟩ : ∃ tstar, tstar = sInf {u | u ∈ Icc u₁ t ∧ K 0 u ∉ braidBox n} :=
      ⟨_, rfl⟩
    have htmem : tstar ∈ Icc u₁ t := by
      rw [htstar]
      exact ⟨le_csInf hS'ne fun u hu => hu.1.1, csInf_le hS'bdd ⟨⟨hu₁t.le, le_rfl⟩, hnot⟩⟩
    have h1 : K 0 tstar ∉ openBox n := by
      intro hin
      obtain ⟨d, hd, hdball⟩ := Metric.isOpen_iff.1 ((isOpen_openBox n).preimage hf) tstar hin
      obtain ⟨u, huS, hu⟩ := exists_lt_of_csInf_lt hS'ne
        (show sInf {u | u ∈ Icc u₁ t ∧ K 0 u ∉ braidBox n} < tstar + d by rw [← htstar]; linarith)
      have hge : tstar ≤ u := by
        rw [htstar]
        exact csInf_le hS'bdd huS
      exact huS.2 (openBox_subset n (hdball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith)))
    have h2 : K 0 tstar ∈ braidBox n := by
      by_contra hout'
      obtain ⟨d, hd, hdball⟩ := Metric.isOpen_iff.1
        ((isClosed_braidBox n).isOpen_compl.preimage hf) tstar hout'
      have hne : tstar ≠ u₁ := fun h => hout' (h ▸ openBox_subset n hu₁U)
      have hlt : u₁ < tstar := lt_of_le_of_ne htmem.1 (Ne.symm hne)
      have hpos : 0 < min (d / 2) ((tstar - u₁) / 2) := lt_min (by positivity) (by linarith)
      have hm1 := min_le_left (d / 2) ((tstar - u₁) / 2)
      have hm2 := min_le_right (d / 2) ((tstar - u₁) / 2)
      have huS : tstar - min (d / 2) ((tstar - u₁) / 2) ∈
          {u | u ∈ Icc u₁ t ∧ K 0 u ∉ braidBox n} :=
        ⟨⟨by linarith, by linarith [htmem.2]⟩, hdball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith)⟩
      have := csInf_le hS'bdd huS
      rw [← htstar] at this
      linarith
    obtain ⟨k, hk, hk0, hk1⟩ := eq_point_of_mem_geometricBraid (hbraid tstar h2)
    have hend : 1 - K 0 tstar 2 = 0 ∨ 1 - K 0 tstar 2 = 1 := by
      by_contra hne
      push Not at hne
      exact h1 (hk ▸ point_mem_openBox w k (lt_of_le_of_ne hk0 (Ne.symm hne.1))
        (lt_of_le_of_ne hk1 hne.2))
    have hta' : |tstar - a| < δ := by
      rw [abs_lt]
      constructor <;> linarith [htmem.1, htmem.2]
    obtain ⟨m, hm⟩ := point_end w k hend
    obtain ⟨m', hm'⟩ := point_end w j he
    have heq : K 0 tstar = K 0 a :=
      end_eq_of_close hend he (hk.trans hm) (ha.trans hm') (hclose0 _ hta') (hclose2 _ hta')
    have := eq_of_apply_eq heq (by linarith)
    linarith [htmem.1]
  -- the last parameter up to which the knot stays in the box
  have hSne : {t | a ≤ t ∧ ∀ u ∈ Icc a t, K 0 u ∈ braidBox n}.Nonempty :=
    ⟨a, le_rfl, fun u hu => by rw [show u = a from le_antisymm hu.2 hu.1]; exact haB⟩
  have hε' : 0 < min ε Real.pi := lt_min hε hπ
  have hbound : ∀ t ∈ {t | a ≤ t ∧ ∀ u ∈ Icc a t, K 0 u ∈ braidBox n},
      t ≤ a + 2 * Real.pi - min ε Real.pi / 2 := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have hle1 := min_le_right ε Real.pi
    have hle2 := min_le_left ε Real.pi
    have h1 : K 0 (a + 2 * Real.pi - min ε Real.pi / 2) ∈ braidBox n :=
      ht.2 _ ⟨by linarith, hlt.le⟩
    have h2 : K 0 (a + 2 * Real.pi - min ε Real.pi / 2) = K 0 (a - min ε Real.pi / 2) := by
      rw [← K.periodic 0 (a - min ε Real.pi / 2)]
      congr 1
      ring
    rw [h2] at h1
    exact hout _ ⟨by linarith, by linarith⟩ h1
  have hSbdd : BddAbove {t | a ≤ t ∧ ∀ u ∈ Icc a t, K 0 u ∈ braidBox n} := ⟨_, hbound⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = sSup {t | a ≤ t ∧ ∀ u ∈ Icc a t, K 0 u ∈ braidBox n} := ⟨_, rfl⟩
  have hb_gt : a < b := by
    have hmem : a + δ / 2 ∈ {t | a ≤ t ∧ ∀ u ∈ Icc a t, K 0 u ∈ braidBox n} :=
      ⟨by linarith, fun u hu => by
        rcases hu.1.eq_or_lt with h | h
        · rw [← h]
          exact haB
        · exact henter u ⟨h, by linarith [hu.2]⟩⟩
    have := le_csSup hSbdd hmem
    rw [← hbdef] at this
    linarith
  have hb_lt : b < a + 2 * Real.pi := by
    have := csSup_le hSne hbound
    rw [← hbdef] at this
    linarith
  have hIco : ∀ u ∈ Ico a b, K 0 u ∈ braidBox n := by
    intro u hu
    obtain ⟨t, htS, hut⟩ := exists_lt_of_lt_csSup hSne (hbdef ▸ hu.2)
    exact htS.2 u ⟨hu.1, hut.le⟩
  have hbB : K 0 b ∈ braidBox n := by
    have hcl : b ∈ closure (Ico a b) := by
      rw [closure_Ico (ne_of_lt hb_gt)]
      exact ⟨hb_gt.le, le_rfl⟩
    have hsub : K 0 '' Ico a b ⊆ braidBox n := by
      rintro p ⟨u, hu, rfl⟩
      exact hIco u hu
    exact (isClosed_braidBox n).closure_subset_iff.2 hsub
      (image_closure_subset_closure_image hf ⟨b, hcl, rfl⟩)
  have hIcc : ∀ u ∈ Icc a b, K 0 u ∈ braidBox n := by
    intro u hu
    rcases hu.2.eq_or_lt with h | h
    · rw [h]
      exact hbB
    · exact hIco u ⟨hu.1, h⟩
  -- between `a` and `b` the knot stays on one strand
  have hσc : Continuous fun u => 1 - K 0 u 2 :=
    continuous_const.sub ((continuous_coord 2).comp hf)
  have hAcl : ∀ k : Fin n, IsClosed {u | K 0 u = point w k (1 - K 0 u 2)} := fun k =>
    isClosed_eq hf ((continuous_point w k).comp hσc)
  have hcover : ∀ u ∈ Icc a b, ∃ k : Fin n, K 0 u = point w k (1 - K 0 u 2) := fun u hu => by
    obtain ⟨k, hk, -, -⟩ := eq_point_of_mem_geometricBraid (hbraid u (hIcc u hu))
    exact ⟨k, hk⟩
  have haA : K 0 a = point w j (1 - K 0 a 2) := by
    have h2 : K 0 a 2 = 1 - e := by rw [ha, point_apply_two]
    rw [h2, sub_sub_cancel]
    exact ha
  have hon : ∀ u ∈ Icc a b, K 0 u = point w j (1 - K 0 u 2) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨u₀, hu₀, hu₀A⟩ := hnot
    have hA'cl : IsClosed (⋃ k ∈ ({j}ᶜ : Finset (Fin n)),
        {u | K 0 u = point w k (1 - K 0 u 2)}) :=
      isClosed_biUnion_finset fun k _ => hAcl k
    have hsub : Icc a b ⊆ {u | K 0 u = point w j (1 - K 0 u 2)} ∪
        ⋃ k ∈ ({j}ᶜ : Finset (Fin n)), {u | K 0 u = point w k (1 - K 0 u 2)} := by
      intro u hu
      obtain ⟨k, hk⟩ := hcover u hu
      by_cases hkj : k = j
      · exact Or.inl (hkj ▸ hk)
      · exact Or.inr (mem_iUnion₂.2 ⟨k, by simp [hkj], hk⟩)
    have hu₀A' : u₀ ∈ ⋃ k ∈ ({j}ᶜ : Finset (Fin n)),
        {u | K 0 u = point w k (1 - K 0 u 2)} := by
      rcases hsub hu₀ with h | h
      · exact absurd h hu₀A
      · exact h
    obtain ⟨u, ⟨hu, huA, huA'⟩⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _ (hAcl j)
      hA'cl hsub ⟨a, ⟨le_rfl, hb_gt.le⟩, haA⟩ ⟨u₀, hu₀, hu₀A'⟩
    obtain ⟨k, hk, huk⟩ := mem_iUnion₂.1 huA'
    have hkj : k ≠ j := by simpa using hk
    exact hkj (point_injective w ((show K 0 u = point w k (1 - K 0 u 2) from huk).symm.trans huA))
  refine ⟨b, hb_gt, hb_lt, hon, ?_⟩
  have hbA := hon b ⟨hb_gt.le, le_rfl⟩
  obtain ⟨-, -, hb0, hb1⟩ := eq_point_of_mem_geometricBraid (hbraid b hbB)
  have hσb : 1 - K 0 b 2 = 0 ∨ 1 - K 0 b 2 = 1 := by
    by_contra hne
    push Not at hne
    have hin : K 0 b ∈ openBox n := by
      rw [hbA]
      exact point_mem_openBox w j (lt_of_le_of_ne hb0 (Ne.symm hne.1)) (lt_of_le_of_ne hb1 hne.2)
    obtain ⟨d, hd, hdball⟩ := Metric.isOpen_iff.1 ((isOpen_openBox n).preimage hf) b hin
    have hmem : b + d / 2 ∈ {t | a ≤ t ∧ ∀ u ∈ Icc a t, K 0 u ∈ braidBox n} :=
      ⟨by linarith, fun u hu => by
        rcases le_or_gt u b with h | h
        · exact hIcc u ⟨hu.1, h⟩
        · exact openBox_subset n (hdball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [hu.2]))⟩
    have := le_csSup hSbdd hmem
    rw [← hbdef] at this
    linarith
  have hσbe : 1 - K 0 b 2 ≠ e := by
    intro h
    have heq : K 0 b = K 0 a := by rw [hbA, h, ha]
    have := eq_of_apply_eq heq (by rw [abs_lt]; constructor <;> linarith)
    linarith
  have hfin : 1 - K 0 b 2 = 1 - e := by
    rcases he with rfl | rfl <;> rcases hσb with h | h
    · exact absurd h hσbe
    · rw [h]; norm_num
    · rw [h]; norm_num
    · exact absurd h hσbe
  rw [hbA, hfin]

/-- The knot `K` runs along the strands `0, …, m` of the geometric braid of `w` in turn, down the
strands of even number and up the strands of odd number, between the parameters `a j` and `b j`
on the strand `j`, and outside the box between two consecutive strands. -/
structure Chain (w : List (Fin (n - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (a b : ℕ → ℝ) (m : ℕ) : Prop where
  lt : ∀ j ≤ m, a j < b j
  lt_period : ∀ j ≤ m, b j < a j + 2 * Real.pi
  on : ∀ (j : ℕ) (hj : j < n), j ≤ m → ∀ t ∈ Icc (a j) (b j),
    K 0 t = point w ⟨j, hj⟩ (1 - K 0 t 2)
  start : ∀ j ≤ m, K 0 (a j) 2 = if Even j then 1 else 0
  stop : ∀ j ≤ m, K 0 (b j) 2 = if Even j then 0 else 1
  gap : ∀ j < m, b j < a (j + 1)
  out : ∀ j < m, ∀ t ∈ Ioo (b j) (a (j + 1)), K 0 t ∉ braidBox n

theorem Chain.mono {a b : ℕ → ℝ} {m m' : ℕ} (hc : Chain w K a b m) (h : m' ≤ m) :
    Chain w K a b m' :=
  ⟨fun j hj => hc.lt j (hj.trans h), fun j hj => hc.lt_period j (hj.trans h),
    fun j hj hjm => hc.on j hj (hjm.trans h), fun j hj => hc.start j (hj.trans h),
    fun j hj => hc.stop j (hj.trans h), fun j hj => hc.gap j (lt_of_lt_of_le hj h),
    fun j hj => hc.out j (lt_of_lt_of_le hj h)⟩

theorem Chain.extend {a b : ℕ → ℝ} {m : ℕ} (hc : Chain w K a b m) (hm : m + 1 < n) {a' b' : ℝ}
    (hgap : b m < a') (hout : ∀ t ∈ Ioo (b m) a', K 0 t ∉ braidBox n) (hlt : a' < b')
    (hper : b' < a' + 2 * Real.pi)
    (hon : ∀ t ∈ Icc a' b', K 0 t = point w ⟨m + 1, hm⟩ (1 - K 0 t 2))
    (hstart : K 0 a' 2 = if Even (m + 1) then 1 else 0)
    (hstop : K 0 b' 2 = if Even (m + 1) then 0 else 1) :
    Chain w K (Function.update a (m + 1) a') (Function.update b (m + 1) b') (m + 1) := by
  have hne : ∀ j ≤ m, j ≠ m + 1 := fun j hj => by omega
  constructor
  · intro j hj
    rcases Nat.lt_or_ge j (m + 1) with h | h
    · rw [Function.update_of_ne (hne j (by omega)), Function.update_of_ne (hne j (by omega))]
      exact hc.lt j (by omega)
    · obtain rfl : j = m + 1 := by omega
      rw [Function.update_self, Function.update_self]
      exact hlt
  · intro j hj
    rcases Nat.lt_or_ge j (m + 1) with h | h
    · rw [Function.update_of_ne (hne j (by omega)), Function.update_of_ne (hne j (by omega))]
      exact hc.lt_period j (by omega)
    · obtain rfl : j = m + 1 := by omega
      rw [Function.update_self, Function.update_self]
      exact hper
  · intro j hj hjm t ht
    rcases Nat.lt_or_ge j (m + 1) with h | h
    · rw [Function.update_of_ne (hne j (by omega)), Function.update_of_ne (hne j (by omega))] at ht
      exact hc.on j hj (by omega) t ht
    · obtain rfl : j = m + 1 := by omega
      rw [Function.update_self, Function.update_self] at ht
      exact hon t ht
  · intro j hj
    rcases Nat.lt_or_ge j (m + 1) with h | h
    · rw [Function.update_of_ne (hne j (by omega))]
      exact hc.start j (by omega)
    · obtain rfl : j = m + 1 := by omega
      rw [Function.update_self]
      exact hstart
  · intro j hj
    rcases Nat.lt_or_ge j (m + 1) with h | h
    · rw [Function.update_of_ne (hne j (by omega))]
      exact hc.stop j (by omega)
    · obtain rfl : j = m + 1 := by omega
      rw [Function.update_self]
      exact hstop
  · intro j hj
    rw [Function.update_of_ne (hne j (by omega))]
    rcases Nat.lt_or_ge j m with h | h
    · rw [Function.update_of_ne (by omega)]
      exact hc.gap j h
    · obtain rfl : j = m := by omega
      rw [Function.update_self]
      exact hgap
  · intro j hj t ht
    rw [Function.update_of_ne (hne j (by omega))] at ht
    rcases Nat.lt_or_ge j m with h | h
    · rw [Function.update_of_ne (by omega)] at ht
      exact hc.out j h t ht
    · obtain rfl : j = m := by omega
      rw [Function.update_self] at ht
      exact hout t ht

/-- The next strand of a chain: if the knot leaves the strand `m` at `K 0 s`, runs outside the box
to the end `e` of the strand `m + 1`, then it runs along this strand. -/
theorem Chain.exists_next {a b : ℕ → ℝ} {m : ℕ} (hc : Chain w K a b m) (hm : m + 1 < n)
    (hbox : K.carrier ∩ braidBox n = geometricBraid w) {e : ℝ} (he : e = 0 ∨ e = 1)
    (he' : (if Even (m + 1) then (0 : ℝ) else 1) = e) {s t : ℝ} (hst : s < t)
    (hs : K 0 s = K 0 (b m)) (ht : K 0 t = point w ⟨m + 1, hm⟩ e)
    (hout : ∀ u ∈ Ioo s t, K 0 u ∉ braidBox n) :
    ∃ a' b', Chain w K a' b' (m + 1) ∧ a' 0 = a 0 := by
  obtain ⟨-, z, hz⟩ := K.injective hs
  have hper : ∀ u, K 0 (u + z * (2 * Real.pi)) = K 0 u := fun u => (K.periodic 0).int_mul z u
  have ha₁ : K 0 (t - z * (2 * Real.pi)) = point w ⟨m + 1, hm⟩ e := by
    rw [← hper, sub_add_cancel]
    exact ht
  have hout₁ : ∀ u ∈ Ioo (t - z * (2 * Real.pi) - (t - s)) (t - z * (2 * Real.pi)),
      K 0 u ∉ braidBox n := by
    intro u hu
    rw [← hper]
    exact hout _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨b₁, h1, h2, h3, h4⟩ := exists_traverse hbox ⟨m + 1, hm⟩ he (sub_pos.2 hst) ha₁ hout₁
  refine ⟨_, _, hc.extend hm (a' := t - z * (2 * Real.pi)) (b' := b₁) (by linarith) ?_ h1 h2 h3
    ?_ ?_, ?_⟩
  · intro u hu
    rw [← hper]
    exact hout _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [ha₁, point_apply_two, ← he']
    split_ifs <;> norm_num
  · rw [h4, point_apply_two, ← he']
    split_ifs <;> norm_num
  · rw [Function.update_of_ne (by omega)]

theorem Chain.a_zero_lt {a b : ℕ → ℝ} {m : ℕ} (hc : Chain w K a b m) : a 0 < b m := by
  induction m with
  | zero => exact hc.lt 0 le_rfl
  | succ m ih =>
    have h1 := ih (hc.mono (Nat.le_succ m))
    have h2 := hc.gap m (Nat.lt_succ_self m)
    have h3 := hc.lt (m + 1) le_rfl
    linarith

/-- Every parameter between the beginning of the first strand and the end of the last strand of a
chain lies on a strand or between two consecutive strands. -/
theorem Chain.exists_mem {a b : ℕ → ℝ} {m : ℕ} (hc : Chain w K a b m) {u : ℝ}
    (hu : u ∈ Icc (a 0) (b m)) :
    ∃ j ≤ m, u ∈ Icc (a j) (b j) ∨ (j < m ∧ u ∈ Ioo (b j) (a (j + 1))) := by
  induction m with
  | zero => exact ⟨0, le_rfl, Or.inl hu⟩
  | succ m ih =>
    rcases le_or_gt u (b m) with h | h
    · obtain ⟨j, hj, hj'⟩ := ih (hc.mono (Nat.le_succ m)) ⟨hu.1, h⟩
      refine ⟨j, hj.trans (Nat.le_succ m), ?_⟩
      rcases hj' with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, h2⟩
    · rcases lt_or_ge u (a (m + 1)) with h' | h'
      · exact ⟨m, Nat.le_succ m, Or.inr ⟨Nat.lt_succ_self m, h, h'⟩⟩
      · exact ⟨m + 1, le_rfl, Or.inl ⟨h', hu.2⟩⟩

/-- The knot `K` runs once along all strands of the geometric braid of `w` in turn, and outside
the box between them and after the last one, until it comes back to the first strand after one
period. -/
structure IsTraversal (w : List (Fin (n - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (a b : ℕ → ℝ) : Prop where
  chain : Chain w K a b (n - 1)
  last : b (n - 1) < a 0 + 2 * Real.pi
  out_last : ∀ t ∈ Ioo (b (n - 1)) (a 0 + 2 * Real.pi), K 0 t ∉ braidBox n

/-- **A knot in short-circuit position runs once along all strands.** Let `w` be a word of a
pure braid on `2 * k + 1` strands, and let the knot `K` meet the box exactly in the geometric braid
of `w` and run outside the box from the top of the strand `2 * j + 1` to the top of the strand
`2 * j + 2`, from the bottom of the strand `2 * j` to the bottom of the strand `2 * j + 1`, for
`j < k`, and from the bottom of the strand `2 * k` to the top of the strand `0`. Then `K` runs
down the strand `0`, up the strand `1`, down the strand `2`, and so on, and comes back to the top
of the strand `0` after one period. -/
theorem exists_isTraversal {k : ℕ} {w : List (Fin (2 * k + 1 - 1) × Bool)}
    (hpure : strandPerm w = 1)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hbox : K.carrier ∩ braidBox (2 * k + 1) = geometricBraid w)
    (hT : ∀ j : ℕ, j < k → ∃ s t : ℝ, s < t ∧ K 0 s = !₂[(2 * j + 1 : ℝ), 0, 1] ∧
      K 0 t = !₂[(2 * j + 2 : ℝ), 0, 1] ∧ ∀ u ∈ Ioo s t, K 0 u ∉ braidBox (2 * k + 1))
    (hB : ∀ j : ℕ, j < k → ∃ s t : ℝ, s < t ∧ K 0 s = !₂[(2 * j : ℝ), 0, 0] ∧
      K 0 t = !₂[(2 * j + 1 : ℝ), 0, 0] ∧ ∀ u ∈ Ioo s t, K 0 u ∉ braidBox (2 * k + 1))
    (hback : ∃ s t : ℝ, s < t ∧ K 0 s = !₂[(2 * k : ℝ), 0, 0] ∧ K 0 t = !₂[(0 : ℝ), 0, 1] ∧
      ∀ u ∈ Ioo s t, K 0 u ∉ braidBox (2 * k + 1)) :
    ∃ a b : ℕ → ℝ, IsTraversal w K a b := by
  have hπ := Real.pi_pos
  obtain ⟨s₀, t₀, hst₀, hs₀, ht₀, hout₀⟩ := hback
  have hp1 : ∀ j : Fin (2 * k + 1), point w j 1 = !₂[(j.val : ℝ), 0, 0] := fun j => by
    rw [point_one, hpure]
    rfl
  have key : ∀ m, m ≤ 2 * k → ∃ a b : ℕ → ℝ, a 0 = t₀ ∧ Chain w K a b m := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨b₀, h1, h2, h3, h4⟩ := exists_traverse hbox (⟨0, by omega⟩ : Fin (2 * k + 1))
        (Or.inl rfl) (sub_pos.2 hst₀) (a := t₀) (by rw [ht₀, point_zero]; simp)
        (fun u hu => hout₀ u ⟨by linarith [hu.1], hu.2⟩)
      refine ⟨fun _ => t₀, fun _ => b₀, rfl, ⟨fun j _ => h1, fun j _ => h2, ?_, ?_, ?_,
        fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j)⟩⟩
      · intro j hj hj0 t ht
        obtain rfl : j = 0 := Nat.le_zero.1 hj0
        exact h3 t ht
      · intro j hj0
        obtain rfl : j = 0 := Nat.le_zero.1 hj0
        rw [ht₀]
        simp
      · intro j hj0
        obtain rfl : j = 0 := Nat.le_zero.1 hj0
        rw [h4, point_apply_two]
        simp
    | succ m ih =>
      intro hm
      obtain ⟨a, b, ha0, hc⟩ := ih (by omega)
      have hmn : m < 2 * k + 1 := by omega
      have hbm : K 0 (b m) = point w ⟨m, hmn⟩ (1 - K 0 (b m) 2) :=
        hc.on m hmn le_rfl (b m) ⟨(hc.lt m le_rfl).le, le_rfl⟩
      have hstop := hc.stop m le_rfl
      rcases Nat.even_or_odd m with hev | hodd
      · have hodd' : ¬ Even (m + 1) := by
          rw [Nat.not_even_iff_odd]
          exact hev.add_one
        obtain ⟨i, hi⟩ := hev
        rw [if_pos ⟨i, hi⟩] at hstop
        rw [hstop, sub_zero, hp1] at hbm
        obtain ⟨s, t, hst, hs, ht, hout⟩ := hB i (by omega)
        have e1 : ((m : ℕ) : ℝ) = 2 * i := by
          rw [hi]
          push_cast
          ring
        have e2 : ((m + 1 : ℕ) : ℝ) = 2 * i + 1 := by
          rw [hi]
          push_cast
          ring
        obtain ⟨a', b', hc', ha'⟩ := hc.exists_next (by omega : m + 1 < 2 * k + 1) hbox
          (Or.inr rfl) (by rw [if_neg hodd']) hst (by rw [hs, hbm, e1])
          (by rw [ht, hp1, e2]) hout
        exact ⟨a', b', ha'.trans ha0, hc'⟩
      · have hev' : Even (m + 1) := hodd.add_one
        have hnev : ¬ Even m := Nat.not_even_iff_odd.2 hodd
        obtain ⟨i, hi⟩ := hodd
        rw [if_neg hnev] at hstop
        rw [hstop, sub_self, point_zero] at hbm
        obtain ⟨s, t, hst, hs, ht, hout⟩ := hT i (by omega)
        have e1 : ((m : ℕ) : ℝ) = 2 * i + 1 := by
          rw [hi]
          push_cast
          ring
        have e2 : ((m + 1 : ℕ) : ℝ) = 2 * i + 2 := by
          rw [hi]
          push_cast
          ring
        obtain ⟨a', b', hc', ha'⟩ := hc.exists_next (by omega : m + 1 < 2 * k + 1) hbox
          (Or.inl rfl) (by rw [if_pos hev']) hst (by rw [hs, hbm, e1])
          (by rw [ht, point_zero, e2]) hout
        exact ⟨a', b', ha'.trans ha0, hc'⟩
  obtain ⟨a, b, ha0, hc⟩ := key (2 * k) le_rfl
  -- the knot comes back after one period
  have h2k : 2 * k + 1 - 1 = 2 * k := by omega
  have hmn : 2 * k < 2 * k + 1 := by omega
  have hbm : K 0 (b (2 * k)) = point w ⟨2 * k, hmn⟩ (1 - K 0 (b (2 * k)) 2) :=
    hc.on _ hmn le_rfl _ ⟨(hc.lt _ le_rfl).le, le_rfl⟩
  have hstop := hc.stop (2 * k) le_rfl
  rw [if_pos (even_two_mul k)] at hstop
  rw [hstop, sub_zero, hp1] at hbm
  have hsb : K 0 s₀ = K 0 (b (2 * k)) := by
    rw [hs₀, hbm]
    push_cast
    rfl
  obtain ⟨-, z, hz⟩ := K.injective hsb
  have hper : ∀ u, K 0 (u + z * (2 * Real.pi)) = K 0 u := fun u => (K.periodic 0).int_mul z u
  have hTgt : b (2 * k) < t₀ - z * (2 * Real.pi) := by linarith
  have houtT : ∀ u ∈ Ioo (b (2 * k)) (t₀ - z * (2 * Real.pi)),
      K 0 u ∉ braidBox (2 * k + 1) := fun u hu => by
    rw [← hper]
    exact hout₀ _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have ha0b := hc.a_zero_lt
  have ha0on := hc.on 0 (by omega) (Nat.zero_le _) (a 0) ⟨le_rfl, (hc.lt 0 (Nat.zero_le _)).le⟩
  have hstart := hc.start 0 (Nat.zero_le _)
  rw [if_pos Even.zero] at hstart
  have ha0B : K 0 (a 0) ∈ braidBox (2 * k + 1) := by
    have h := point_mem_geometricBraid w (⟨0, by omega⟩ : Fin (2 * k + 1))
      (s := 1 - K 0 (a 0) 2) (by rw [hstart]; norm_num) (by rw [hstart]; norm_num)
    rw [← ha0on, ← hbox] at h
    exact h.2
  have hKu : K 0 (a 0 + 2 * Real.pi) = K 0 (a 0) := K.periodic 0 (a 0)
  have hz1 : z = -1 := by
    have hzneg : z < 0 := by
      by_contra h
      push Not at h
      have h' : (0 : ℝ) ≤ z := by exact_mod_cast h
      nlinarith
    have hzge : -2 < z := by
      by_contra h
      push Not at h
      have hz2 : (z : ℝ) ≤ -2 := by exact_mod_cast h
      have hu_lt : a 0 + 2 * Real.pi < t₀ - z * (2 * Real.pi) := by
        rw [ha0]
        nlinarith
      rcases le_or_gt (a 0 + 2 * Real.pi) (b (2 * k)) with hle | hgt
      · obtain ⟨j, hj, hj'⟩ := hc.exists_mem (u := a 0 + 2 * Real.pi) ⟨by linarith, hle⟩
        rcases hj' with hin | ⟨hjlt, hin⟩
        · have hjn : j < 2 * k + 1 := by omega
          have hon := hc.on j hjn hj _ hin
          rw [hKu] at hon
          have hj0 := point_injective w (ha0on.symm.trans hon)
          have hj0' : j = 0 := (congrArg Fin.val hj0).symm
          subst hj0'
          have := hc.lt_period 0 (Nat.zero_le _)
          linarith [hin.2]
        · exact hc.out j hjlt _ hin (hKu ▸ ha0B)
      · exact houtT _ ⟨hgt, hu_lt⟩ (hKu ▸ ha0B)
    omega
  subst hz1
  refine ⟨a, b, ⟨hc.mono (le_of_eq h2k), ?_, ?_⟩⟩
  · rw [h2k, ha0]
    push_cast at hTgt
    linarith
  · rw [h2k, ha0]
    intro t ht
    refine houtT t ⟨ht.1, ?_⟩
    push_cast
    linarith [ht.2]

end Traverse

end Traversal

end Braid
