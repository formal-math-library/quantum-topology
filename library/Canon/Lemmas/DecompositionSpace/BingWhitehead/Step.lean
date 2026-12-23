import Canon.Lemmas.DecompositionSpace.BingWhitehead.SolidTorus
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# One stage of Bing and Whitehead doubles

A map `b` of the solid torus into itself is folded over `[u, v]` if its circle coordinate runs
from `u` to `v` and back, up to turns confined to the windows of half-width `c` about `u` and `v`.
Both components of a Bing double are folded over half turns, a Whitehead double over a full turn.

The core of a torus is cut into `2 k` chambers of small image. One squeeze of the torus gives
each Bing component `2 (k - 1)` chambers and each Whitehead component `2 (2 k - 1)` chambers.
-/

open Set Function Metric Topology

namespace BingWhitehead

variable {E : Type*} [NormedAddCommGroup E]

/-- The circle coordinate of a band folded over `[u, v]`, as a function of the band parameter. -/
def tent (u v t : ℝ) : ℝ := u + (v - u) * (1 - |2 * t - 1|)

theorem tent_of_le {u v t : ℝ} (h : t ≤ 1 / 2) : tent u v t = u + (v - u) * (2 * t) := by
  rw [tent, abs_of_nonpos (by linarith)]
  ring

theorem tent_of_ge {u v t : ℝ} (h : 1 / 2 ≤ t) : tent u v t = u + (v - u) * (2 * (1 - t)) := by
  rw [tent, abs_of_nonneg (by linarith)]
  ring

/-- The map `b` has circle coordinate folded over `[u, v]` with turns inside the windows of
half-width `c` about the two ends. -/
def IsFolded (b : SolidTorus E → SolidTorus E) (u v c : ℝ) : Prop :=
  ∃ Θ : closedBall (0 : E) 1 → ℝ → ℝ, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
    (b (x, (t : UnitAddCircle))).2 = (Θ x t : UnitAddCircle) ∧ Θ x t ∈ Icc (u - c) (v + c) ∧
      ∀ q ∈ Icc (u + c) (v - c), (tent u v t ≤ q → Θ x t ≤ q) ∧ (q ≤ tent u v t → q ≤ Θ x t)

theorem IsFolded.mono {b : SolidTorus E → SolidTorus E} {u v c c' : ℝ} (h : IsFolded b u v c)
    (hc : c ≤ c') : IsFolded b u v c' := by
  obtain ⟨Θ, hΘ⟩ := h
  refine ⟨Θ, fun x t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hΘ x t ht
  exact ⟨h1, ⟨by linarith [h2.1], by linarith [h2.2]⟩,
    fun q hq => h3 q ⟨by linarith [hq.1], by linarith [hq.2]⟩⟩

/-- The map `b` has circle coordinate folded over `[0, 1]`, up to turns confined to the windows of
half-width `c` about `0` and `1` and to detours inside the window about `1 / 2`, where the
chambers of the parent have an end. -/
def IsFoldedTwice (b : SolidTorus E → SolidTorus E) (c : ℝ) : Prop :=
  ∃ Θ : closedBall (0 : E) 1 → ℝ → ℝ, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
    (b (x, (t : UnitAddCircle))).2 = (Θ x t : UnitAddCircle) ∧ Θ x t ∈ Icc (-c) (1 + c) ∧
      ∀ q ∈ Icc c (1 - c), q ∉ Ioo (1 / 2 - c) (1 / 2 + c) →
        (tent 0 1 t ≤ q → Θ x t ≤ q) ∧ (q ≤ tent 0 1 t → q ≤ Θ x t)

theorem IsFolded.foldedTwice {b : SolidTorus E → SolidTorus E} {c : ℝ} (h : IsFolded b 0 1 c) :
    IsFoldedTwice b c := by
  obtain ⟨Θ, hΘ⟩ := h
  refine ⟨Θ, fun x t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hΘ x t ht
  exact ⟨h1, by simpa using h2, fun q hq _ => h3 q (by simpa using hq)⟩

theorem IsFoldedTwice.mono {b : SolidTorus E → SolidTorus E} {c c' : ℝ} (h : IsFoldedTwice b c)
    (hc : c ≤ c') : IsFoldedTwice b c' := by
  obtain ⟨Θ, hΘ⟩ := h
  refine ⟨Θ, fun x t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hΘ x t ht
  exact ⟨h1, ⟨by linarith [h2.1], by linarith [h2.2]⟩, fun q hq hq' =>
    h3 q ⟨by linarith [hq.1], by linarith [hq.2]⟩
      fun h => hq' ⟨by linarith [h.1], by linarith [h.2]⟩⟩

/-- The two kinds of stages. -/
inductive StageKind
  /-- A stage of (ramified) Bing doubles. -/
  | bing
  /-- A stage of (ramified) Whitehead doubles. -/
  | whitehead

/-- The shapes allowed for a component inside a torus of the previous stage. -/
def StageKind.Allows : StageKind → (SolidTorus E → SolidTorus E) → Prop
  | .bing, b => ∃ c, 0 < c ∧ c < 1 / 4 ∧ (IsFolded b 0 (1 / 2) c ∨ IsFolded b (1 / 2) 1 c)
  | .whitehead, b => ∃ c, 0 < c ∧ c < 1 / 4 ∧ IsFoldedTwice b c

/-- The effect of a stage on the number of pairs of chambers. -/
def StageKind.next : StageKind → ℕ → ℕ
  | .bing, k => k - 1
  | .whitehead, k => 2 * k - 1

variable {X : Type*} [PseudoMetricSpace X]

/-- The core of the torus `e` is covered by `2 k` consecutive arcs with images of diameter less
than `ε`; for `k = 0` the whole image of `e` has diameter less than `ε`. -/
def HasChambers (e : SolidTorus E → X) (k : ℕ) (ε : ℝ) : Prop :=
  (k = 0 → diam (range e) < ε) ∧
    (0 < k → ∃ x : ℕ → ℝ, (∀ i < 2 * k, x i < x (i + 1)) ∧ x (2 * k) = x 0 + 1 ∧
      ∀ i < 2 * k, diam ((fun t => e (core E t)) '' Icc (x i) (x (i + 1))) < ε)

/-- The points within `η` of the arc of the core above `[a, b]`. -/
def nearArc (η a b : ℝ) : Set (SolidTorus E) :=
  {p | ‖(p.1 : E)‖ ≤ η ∧ ∃ t ∈ Icc (a - η) (b + η), p.2 = (t : UnitAddCircle)}

variable [NormedSpace ℝ E] [ProperSpace E]

omit [NormedSpace ℝ E] in
/-- A small chamber stays small after a slight thickening. -/
theorem exists_nearArc_small {e : SolidTorus E → X} (he : Continuous e) {a b ε : ℝ} (hab : a ≤ b)
    (h : diam ((fun t => e (core E t)) '' Icc a b) < ε) :
    ∃ η₀ > 0, ∀ η ≤ η₀, diam (e '' nearArc η a b) < ε := by
  set D := diam ((fun t => e (core E t)) '' Icc a b) with hD
  have hb : Bornology.IsBounded ((fun t => e (core E t)) '' Icc a b) :=
    (isCompact_Icc.image (he.comp continuous_core)).isBounded
  obtain ⟨δ, hδ, hδe⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous he) ((ε - D) / 4) (by linarith)
  refine ⟨δ / 2, half_pos hδ, fun η hη => ?_⟩
  have key : ∀ p ∈ nearArc (E := E) η a b, ∃ t ∈ Icc a b,
      dist (e p) (e (core E t)) < (ε - D) / 4 := by
    rintro p ⟨hp, s, hs, hps⟩
    refine ⟨max a (min b s), ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, hδe ?_⟩
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Subtype.dist_eq]
      show dist (p.1 : E) 0 < δ
      rw [dist_zero_right]
      linarith
    · rw [hps]
      show dist (s : UnitAddCircle) ((max a (min b s) : ℝ) : UnitAddCircle) < δ
      rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
      refine ((round_le _ 0).trans_eq (by rw [Int.cast_zero, sub_zero])).trans_lt ?_
      rw [abs_lt]
      obtain ⟨hs1, hs2⟩ := hs
      rcases le_total s b with h1 | h1
      · rcases le_total a s with h2 | h2
        · rw [min_eq_right h1, max_eq_right h2]; constructor <;> linarith
        · rw [min_eq_right h1, max_eq_left h2]; constructor <;> linarith
      · rw [min_eq_left h1, max_eq_right hab]; constructor <;> linarith
  have hD0 : 0 ≤ D := diam_nonneg
  refine lt_of_le_of_lt (diam_le_of_forall_dist_le (C := D + (ε - D) / 2) (by linarith) ?_)
    (by linarith)
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  obtain ⟨s, hs, hps⟩ := key p hp
  obtain ⟨t, ht, hqt⟩ := key q hq
  have hst : dist (e (core E s)) (e (core E t)) ≤ D :=
    dist_le_diam_of_mem hb ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  linarith [dist_triangle4 (e p) (e (core E s)) (e (core E t)) (e q),
    dist_comm (e (core E t)) (e q)]

omit [NormedSpace ℝ E] in
/-- A child folded over `[u, v]` of a squeezed torus, the two turns lying near the chamber ends
`x 0` and `x m`: it gets `2 (m - 1)` chambers. -/
theorem hasChambers_comp_of_folded {e : SolidTorus E → X} (he : Continuous e) {ε η u v c r : ℝ}
    {m : ℕ} (hm : 0 < m) (x : ℕ → ℝ) (hx : ∀ i < m, x i + 2 * η < x (i + 1))
    (hη : 0 ≤ η) (hsmall : ∀ i < m, diam (e '' nearArc η (x i) (x (i + 1))) < ε)
    (φ : DegreeOne) (hφu : φ.toFun (u - c) = x 0 - η) (hφu' : φ.toFun (u + c) = x 0 + η)
    (hφv : φ.toFun (v - c) = x m - η) (hφv' : φ.toFun (v + c) = x m + η) (hc : 0 < c)
    {b h : SolidTorus E → SolidTorus E} (Θ : closedBall (0 : E) 1 → ℝ → ℝ)
    (hΘ : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, (b (p, (t : UnitAddCircle))).2 = (Θ p t : UnitAddCircle) ∧
      Θ p t ∈ Icc (u - c) (v + c))
    (hcross : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, 0 < i → i < m → ∀ q ∈ Icc (u + c) (v - c),
      φ.toFun q = x i → (tent u v t ≤ q → φ.toFun (Θ p t) ≤ x i + η) ∧
        (q ≤ tent u v t → x i - η ≤ φ.toFun (Θ p t)))
    (hbr : ∀ p, ‖((b p).1 : E)‖ ≤ r)
    (hh : ∀ (p : closedBall (0 : E) 1) (t : ℝ), ‖(p : E)‖ ≤ r →
      ‖((h (p, t)).1 : E)‖ ≤ η ∧ (h (p, t)).2 = (φ.toFun t : UnitAddCircle)) :
    HasChambers (fun p => e (h (b p))) (m - 1) ε := by
  -- where a point of the child is sent
  have hmem : ∀ (p : closedBall (0 : E) 1) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ lo hi : ℝ,
      φ.toFun (Θ p t) ∈ Icc (lo - η) (hi + η) →
      e (h (b (p, (t : UnitAddCircle)))) ∈ e '' nearArc η lo hi := by
    intro p t ht lo hi hin
    obtain ⟨h1, -⟩ := hΘ p t ht
    have h2 := hh (b (p, (t : UnitAddCircle))).1 (Θ p t) (hbr _)
    rw [← h1] at h2
    exact ⟨_, ⟨h2.1, _, hin, h2.2⟩, rfl⟩
  have hrange : ∀ (p : closedBall (0 : E) 1) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      φ.toFun (Θ p t) ∈ Icc (x 0 - η) (x m + η) := fun p t ht =>
    ⟨hφu ▸ φ.strictMono.monotone (hΘ p t ht).2.1, hφv' ▸ φ.strictMono.monotone (hΘ p t ht).2.2⟩
  have hnb : ∀ lo hi : ℝ, Bornology.IsBounded (e '' nearArc (E := E) η lo hi) := fun lo hi =>
    (isCompact_range he).isBounded.subset (image_subset_range _ _)
  refine ⟨fun hm1 => ?_, fun hm2 => ?_⟩
  · have hm' : m = 1 := by omega
    subst hm'
    refine (diam_mono ?_ (hnb (x 0) (x 1))).trans_lt (hsmall 0 one_pos)
    rintro _ ⟨⟨p, θ⟩, rfl⟩
    induction θ using QuotientAddGroup.induction_on with | H t => ?_
    have heq : ((Int.fract t : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
      have h0 : (((⌊t⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 :=
        (AddCircle.coe_eq_zero_iff 1).2 ⟨⌊t⌋, zsmul_one _⟩
      rw [Int.fract, AddCircle.coe_sub, h0, sub_zero]
    have ht : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    show e (h (b (p, (t : UnitAddCircle)))) ∈ _
    rw [← heq]
    exact hmem p _ ht _ _ (hrange p _ ht)
  · -- chamber boundaries of the parent pulled back to the straight part
    have hxm : ∀ j ≤ m, ∀ i < j, x i + 2 * η < x j := by
      intro j hj
      induction j with
      | zero => intro i hi; omega
      | succ j ih =>
        intro i hi
        have h1 := hx j (by omega)
        rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hij
        · exact h1
        · linarith [ih (by omega) i hij]
    have huv : u + c < v - c := φ.strictMono.lt_iff_lt.1 (by
      rw [hφu', hφv]; linarith [hxm m le_rfl 0 hm])
    have hex : ∀ i, ∃ q ∈ Icc (u + c) (v - c), 0 < i → i < m → φ.toFun q = x i := by
      intro i
      by_cases hi : 0 < i ∧ i < m
      · obtain ⟨q, hq, hqx⟩ := intermediate_value_Icc huv.le φ.continuous.continuousOn
          (show x i ∈ Icc (φ.toFun (u + c)) (φ.toFun (v - c)) by
            rw [hφu', hφv]
            constructor <;> linarith [hxm i hi.2.le 0 hi.1, hxm m le_rfl i hi.2])
        exact ⟨q, hq, fun _ _ => hqx⟩
      · exact ⟨u + c, left_mem_Icc.2 huv.le, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
    choose q hq hqx using hex
    have hqlt : ∀ i j, 0 < i → i < j → j < m → q i < q j := fun i j h1 h2 h3 =>
      φ.strictMono.lt_iff_lt.1 (by
        rw [hqx i h1 (h2.trans h3), hqx j (h1.trans h2) h3]; linarith [hxm j h3.le i h2])
    -- a point whose folded coordinate lies in a chamber is sent into it
    have key : ∀ i < m, ∀ (p : closedBall (0 : E) 1) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        (0 < i → q i ≤ tent u v t) → (i + 1 < m → tent u v t ≤ q (i + 1)) →
        e (h (b (p, (t : UnitAddCircle)))) ∈ e '' nearArc η (x i) (x (i + 1)) := by
      intro i hi p t ht h1 h2
      refine hmem p t ht _ _ ⟨?_, ?_⟩
      · rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact (hrange p t ht).1
        · exact (hcross p t ht i hpos hi _ (hq i) (hqx i hpos hi)).2 (h1 hpos)
      · rcases Nat.lt_or_ge (i + 1) m with hlt | hge
        · exact (hcross p t ht (i + 1) (Nat.succ_pos i) hlt _ (hq (i + 1))
            (hqx (i + 1) (Nat.succ_pos i) hlt)).1 (h2 hlt)
        · rw [show i + 1 = m by omega]
          exact (hrange p t ht).2
    set w := v - u with hw
    have hw0 : 0 < w := by linarith
    let s : ℕ → ℝ := fun i => (q i - u) / (2 * w)
    have hs : ∀ i, 0 < s i ∧ s i < 1 / 2 := fun i => by
      have := hq i
      refine ⟨div_pos (by linarith [this.1]) (by linarith), ?_⟩
      rw [div_lt_iff₀ (by linarith)]
      linarith [this.2]
    have hsq : ∀ i, u + w * (2 * s i) = q i := fun i => by
      simp only [s]
      field_simp
      ring
    have hslt : ∀ i j, 0 < i → i < j → j < m → s i < s j := fun i j h1 h2 h3 =>
      div_lt_div_of_pos_right (by linarith [hqlt i j h1 h2 h3]) (by linarith)
    let y : ℕ → ℝ := fun j => if j + 1 < m then s (j + 1)
      else if j + 2 < 2 * m then 1 - s (2 * m - 2 - j) else 1 + s 1
    have y1 : ∀ j, j + 1 < m → y j = s (j + 1) := fun j h1 => if_pos h1
    have y2 : ∀ j, m ≤ j + 1 → j + 2 < 2 * m → y j = 1 - s (2 * m - 2 - j) := fun j h1 h2 => by
      simp only [y, if_neg (not_lt.2 h1), if_pos h2]
    have y3 : ∀ j, m ≤ j + 1 → 2 * m ≤ j + 2 → y j = 1 + s 1 := fun j h1 h2 => by
      simp only [y, if_neg (not_lt.2 h1), if_neg (not_lt.2 h2)]
    refine ⟨y, fun j hj => ?_, ?_, fun j hj => ?_⟩
    · rcases lt_trichotomy (j + 2) m with h1 | h1 | h1
      · rw [y1 j (by omega), y1 (j + 1) h1]
        exact hslt _ _ (by omega) (by omega) h1
      · rw [y1 j (by omega), y2 (j + 1) (by omega) (by omega)]
        linarith [hs (j + 1), hs (2 * m - 2 - (j + 1))]
      · rw [y2 j (by omega) (by omega)]
        rcases Nat.lt_or_ge (j + 1 + 2) (2 * m) with h2 | h2
        · rw [y2 (j + 1) (by omega) h2]
          linarith [hslt (2 * m - 2 - (j + 1)) (2 * m - 2 - j) (by omega) (by omega) (by omega)]
        · rw [y3 (j + 1) (by omega) h2]
          linarith [hs 1, hs (2 * m - 2 - j)]
    · rw [y3 _ (by omega) (by omega), y1 0 (by omega)]
      ring
    · -- the chamber of the parent which contains the `j`-th chamber of the child
      obtain ⟨i, hi, hsub⟩ : ∃ i < m, ∀ t ∈ Icc (y j) (y (j + 1)),
          e (h (b (core E t))) ∈ e '' nearArc η (x i) (x (i + 1)) := by
        rcases lt_trichotomy (j + 2) m with h1 | h1 | h1
        · refine ⟨j + 1, by omega, ?_⟩
          rw [y1 j (by omega), y1 (j + 1) h1]
          intro t ht
          have hlo := hs (j + 1)
          have hhi := hs (j + 2)
          refine key (j + 1) (by omega) _ t ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_ ?_
          · intro _
            rw [tent_of_le (by linarith [ht.2]), ← hw, ← hsq]
            nlinarith [ht.1]
          · intro _
            rw [tent_of_le (by linarith [ht.2]), ← hw, ← hsq]
            nlinarith [ht.2]
        · refine ⟨j + 1, by omega, ?_⟩
          rw [y1 j (by omega), y2 (j + 1) (by omega) (by omega),
            show 2 * m - 2 - (j + 1) = j + 1 by omega]
          intro t ht
          have hlo := hs (j + 1)
          refine key (j + 1) (by omega) _ t ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_
            (fun h2 => by omega)
          intro _
          rcases le_total t (1 / 2) with h2 | h2
          · rw [tent_of_le h2, ← hw, ← hsq]
            nlinarith [ht.1]
          · rw [tent_of_ge h2, ← hw, ← hsq]
            nlinarith [ht.2]
        · rcases Nat.lt_or_ge (j + 1 + 2) (2 * m) with h2 | h2
          · refine ⟨2 * m - 3 - j, by omega, ?_⟩
            rw [y2 j (by omega) (by omega), y2 (j + 1) (by omega) h2,
              show 2 * m - 2 - (j + 1) = 2 * m - 3 - j by omega,
              show 2 * m - 2 - j = 2 * m - 3 - j + 1 by omega]
            intro t ht
            have hlo := hs (2 * m - 3 - j)
            have hhi := hs (2 * m - 3 - j + 1)
            refine key (2 * m - 3 - j) (by omega) _ t
              ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_ ?_
            · intro _
              rw [tent_of_ge (by linarith [ht.1]), ← hw, ← hsq]
              nlinarith [ht.2]
            · intro _
              rw [tent_of_ge (by linarith [ht.1]), ← hw, ← hsq]
              nlinarith [ht.1]
          · refine ⟨0, hm, ?_⟩
            rw [y2 j (by omega) (by omega), y3 (j + 1) (by omega) h2,
              show 2 * m - 2 - j = 1 by omega]
            intro t ht
            have hlo := hs 1
            rcases le_total t 1 with h3 | h3
            · refine key 0 hm _ t ⟨by linarith [ht.1], h3⟩ (fun h4 => absurd h4 (by omega)) ?_
              intro _
              rw [tent_of_ge (by linarith [ht.1]), ← hw, zero_add, ← hsq]
              nlinarith [ht.1]
            · have heq : core E t = core E (t - 1) := by
                refine Prod.ext rfl ?_
                show (t : UnitAddCircle) = ((t - 1 : ℝ) : UnitAddCircle)
                rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
              rw [heq]
              refine key 0 hm _ (t - 1) ⟨by linarith, by linarith [ht.2]⟩
                (fun h4 => absurd h4 (by omega)) ?_
              intro _
              rw [tent_of_le (by linarith [ht.2]), ← hw, zero_add, ← hsq]
              nlinarith [ht.2]
      refine (diam_mono ?_ (hnb _ _)).trans_lt (hsmall i hi)
      rintro _ ⟨t, ht, rfl⟩
      exact hsub t ht

/-- **One stage.** If the torus `e` has `2 k` small chambers then, at the end of an isotopy of the
solid torus fixed on its boundary, every component of a Bing stage has `2 (k - 1)` small chambers
and every component of a Whitehead stage has `2 (2 k - 1)`. -/
theorem exists_stage {e : SolidTorus E → X} (he : Continuous e) {k : ℕ} {ε : ℝ}
    (hk : HasChambers e k ε) (K : StageKind) {ι : Type*} [Finite ι]
    {b : ι → SolidTorus E → SolidTorus E} (hbc : ∀ j, Continuous (b j))
    (hbi : ∀ j p, b j p ∈ torusInterior E) (hb : ∀ j, K.Allows (b j)) :
    ∃ Φ : DecompositionSpace.SupportedIsotopy (SolidTorus E) (torusInterior E),
      ∀ j, HasChambers (fun p => e (Φ.slice 1 (b j p))) (K.next k) ε := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨.refl, fun j => ?_⟩
    have h0 : K.next 0 = 0 := by cases K <;> rfl
    rw [h0]
    exact ⟨fun _ => (diam_mono (range_comp_subset_range _ _)
      (isCompact_range he).isBounded).trans_lt (hk.1 rfl), fun h => absurd h (lt_irrefl 0)⟩
  obtain ⟨x, hx, hxp, hxs⟩ := hk.2 hk0
  -- a common window width
  have hcex : ∃ c : ℝ, 0 < c ∧ c < 1 / 4 ∧ ∀ j, match K with
      | .bing => IsFolded (b j) 0 (1 / 2) c ∨ IsFolded (b j) (1 / 2) 1 c
      | .whitehead => IsFoldedTwice (b j) c := by
    have hcj : ∀ j, ∃ c : ℝ, 0 < c ∧ c < 1 / 4 ∧ match K with
        | .bing => IsFolded (b j) 0 (1 / 2) c ∨ IsFolded (b j) (1 / 2) 1 c
        | .whitehead => IsFoldedTwice (b j) c := by
      cases K <;> exact hb
    choose cj hc1 hc2 hc3 using hcj
    have := Fintype.ofFinite ι
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1 / 8, by norm_num, by norm_num, isEmptyElim⟩
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ cj Finset.univ_nonempty
    refine ⟨cj j₀, hc1 _, hc2 _, fun j => ?_⟩
    have := hc3 j
    have hle := hj₀ j (Finset.mem_univ j)
    cases K with
    | bing => exact this.imp (fun h => h.mono hle) (fun h => h.mono hle)
    | whitehead => exact IsFoldedTwice.mono this hle
  obtain ⟨c, hc0, hc4, hcb⟩ := hcex
  -- a common radius
  obtain ⟨r, hr0, hr1, hbr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ j p, ‖((b j p).1 : E)‖ ≤ r := by
    let U : Set ℝ := ⋃ j, range fun p => ‖((b j p).1 : E)‖
    have hU : IsCompact (insert (1 / 2 : ℝ) U) := (isCompact_iUnion fun j => isCompact_range
      (continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp (hbc j))))).insert _
    obtain ⟨r, hr, hmax⟩ := hU.exists_isGreatest ⟨_, mem_insert _ _⟩
    refine ⟨r, (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hmax (mem_insert _ _)), ?_,
      fun j p => hmax (mem_insert_of_mem _ (mem_iUnion.2 ⟨j, p, rfl⟩))⟩
    rcases hr with rfl | hr
    · norm_num
    · obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hr
      exact hbi j p
  -- a common thickening
  obtain ⟨η, hη0, hη1, hgap, hsmall⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      (∀ i < 2 * k, x i + 2 * η < x (i + 1)) ∧
      ∀ i < 2 * k, diam (e '' nearArc η (x i) (x (i + 1))) < ε := by
    have hsm : ∀ i : Fin (2 * k), ∃ η₀ > 0, ∀ η ≤ η₀,
        η < (x (i + 1) - x i) / 2 + 1 ∧
        diam (e '' nearArc η (x i) (x (i + 1))) < ε := fun i => by
      obtain ⟨η₀, h0, h1⟩ := exists_nearArc_small he (hx i i.2).le (hxs i i.2)
      refine ⟨min η₀ ((x (i + 1) - x i) / 2), lt_min h0 (by linarith [hx i i.2]), fun η hη => ?_⟩
      exact ⟨by linarith [hη.trans (min_le_right _ _)], h1 η (hη.trans (min_le_left _ _))⟩
    choose η₀ h0 h1 using hsm
    let S : Finset ℝ := insert (1 / 2) ((Finset.univ.image η₀) ∪
      (Finset.univ.image fun i : Fin (2 * k) => (x (i + 1) - x i) / 4))
    have hS : S.Nonempty := Finset.insert_nonempty _ _
    have hpos : 0 < S.min' hS := by
      rw [Finset.lt_min'_iff]
      intro z hz
      simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hz
      rcases hz with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · norm_num
      · exact h0 i
      · linarith [hx i i.2]
    refine ⟨S.min' hS, hpos, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have h2 : S.min' hS ≤ 1 / 2 := S.min'_le _ (Finset.mem_insert_self _ _)
      linarith
    · have h2 : S.min' hS ≤ (x (i + 1) - x i) / 4 := S.min'_le _
        (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)))
      linarith [hx i hi]
    · exact (h1 ⟨i, hi⟩ _ (S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem η₀ (Finset.mem_univ _)))))).2
  have hxlt : ∀ j ≤ 2 * k, ∀ i < j, x i + 2 * η < x j := by
    intro j hj
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      have h1 := hgap j (by omega)
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hij
      · exact h1
      · linarith [ih (by omega) i hij]
  -- the reparametrisation: the windows go near the ends of the two halves
  have g1 := hxlt k (by omega) 0 hk0
  have g2 := hxlt (2 * k) le_rfl k (by omega)
  obtain ⟨φ, hφ⟩ := DegreeOne.exists_through (k := ![-c, c, 1 / 2 - c, 1 / 2 + c])
    (p := ![x 0 - η, x 0 + η, x k - η, x k + η])
    (by rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> simp <;> linarith)
    (by simp; linarith)
    (by rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> simp <;> linarith)
    (by simp; linarith)
  have f0 : φ.toFun (-c) = x 0 - η := hφ 0
  have f1 : φ.toFun c = x 0 + η := hφ 1
  have f2 : φ.toFun (1 / 2 - c) = x k - η := hφ 2
  have f3 : φ.toFun (1 / 2 + c) = x k + η := hφ 3
  have f4 : φ.toFun (1 - c) = x (2 * k) - η := by
    rw [show (1 : ℝ) - c = -c + 1 by ring, φ.add_one, f0, hxp]; ring
  have f5 : φ.toFun (1 + c) = x (2 * k) + η := by
    rw [show (1 : ℝ) + c = c + 1 by ring, φ.add_one, f1, hxp]; ring
  obtain ⟨Φ, hsq⟩ := exists_squeeze (E := E) φ hr0 hr1 hη0 hη1
  -- a bound at a point gives one at a chamber end sent there
  have push : ∀ {s q y : ℝ}, φ.toFun q = y →
      (s ≤ q → φ.toFun s ≤ y + η) ∧ (q ≤ s → y - η ≤ φ.toFun s) := fun h =>
    ⟨fun hs => by linarith [φ.strictMono.monotone hs], fun hs => by linarith [φ.strictMono.monotone hs]⟩
  refine ⟨Φ, fun j => ?_⟩
  cases K with
  | bing =>
    rcases hcb j with ⟨Θ, hΘ⟩ | ⟨Θ, hΘ⟩
    · exact hasChambers_comp_of_folded he hk0 x (fun i hi => hgap i (by omega)) hη0.le
        (fun i hi => hsmall i (by omega)) φ (by simpa using f0) (by simpa using f1) f2 f3 hc0 Θ
        (fun p t ht => ⟨(hΘ p t ht).1, (hΘ p t ht).2.1⟩)
        (fun p t ht i _ _ q hq hqx => ⟨fun h => (push hqx).1 (((hΘ p t ht).2.2 q hq).1 h),
          fun h => (push hqx).2 (((hΘ p t ht).2.2 q hq).2 h)⟩) (hbr j) hsq
    · refine hasChambers_comp_of_folded he hk0 (fun i => x (k + i))
        (fun i hi => by simpa [← add_assoc] using hgap (k + i) (by omega)) hη0.le
        (fun i hi => by simpa [← add_assoc] using hsmall (k + i) (by omega)) φ
        (by simpa using f2) (by simpa using f3) ?_ ?_ hc0 Θ
        (fun p t ht => ⟨(hΘ p t ht).1, (hΘ p t ht).2.1⟩)
        (fun p t ht i _ _ q hq hqx => ⟨fun h => (push hqx).1 (((hΘ p t ht).2.2 q hq).1 h),
          fun h => (push hqx).2 (((hΘ p t ht).2.2 q hq).2 h)⟩) (hbr j) hsq
      · rw [f4, two_mul]
      · rw [f5, two_mul]
  | whitehead =>
    obtain ⟨Θ, hΘ⟩ := hcb j
    refine hasChambers_comp_of_folded (u := 0) (v := 1) he (by omega) x hgap hη0.le hsmall φ
      (by simpa using f0)
      (by simpa using f1) f4 f5 hc0 Θ
      (fun p t ht => ⟨(hΘ p t ht).1, by simpa using (hΘ p t ht).2.1⟩)
      (fun p t ht i hi0 him q hq hqx => ?_) (hbr j) hsq
    rw [zero_add] at hq
    by_cases hw : q ∈ Ioo (1 / 2 - c) (1 / 2 + c)
    · -- in the middle window only the end `x k` is met
      have e1 := φ.strictMono hw.1
      have e2 := φ.strictMono hw.2
      rw [f2, hqx] at e1
      rw [f3, hqx] at e2
      obtain rfl : i = k := by
        rcases lt_trichotomy i k with h | h | h
        · linarith [hxlt k (by omega) i h]
        · exact h
        · linarith [hxlt i him.le k h]
      constructor <;> intro h
      · have h' := ((hΘ p t ht).2.2 (1 / 2 + c) ⟨by linarith, by linarith⟩
          fun h => (lt_irrefl _ h.2)).1 (by linarith [hw.2])
        linarith [φ.strictMono.monotone h', f3]
      · have h' := ((hΘ p t ht).2.2 (1 / 2 - c) ⟨by linarith, by linarith⟩
          fun h => (lt_irrefl _ h.1)).2 (by linarith [hw.1])
        linarith [φ.strictMono.monotone h', f2]
    · exact ⟨fun h => (push hqx).1 (((hΘ p t ht).2.2 q hq hw).1 h),
        fun h => (push hqx).2 (((hΘ p t ht).2.2 q hq hw).2 h)⟩

end BingWhitehead
