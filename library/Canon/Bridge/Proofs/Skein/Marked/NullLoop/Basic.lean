/-
A disc with rim the knot through a band and the collar, off the knot and off the other bands.
-/
import Canon.Bridge.Proofs.Skein.Marked.NullLoop.Knot

/-!
# The null loop

A square between an arc and the wall, off `X` and meeting the arc only in its bottom, makes the
knot through the arc and the polygon bound a map of the disc which meets it only on the rim and
misses `X`.  From the rim the disc first runs to nearby parallels, straight above the polygon;
these are lifted, moved to the arc of the wall by the homotopy of the polygon, slid to the top of
the compressed square and contracted inside the top.

## Main results

* `Skein.MarkedBridge.NullLoop.WallBand.exists_nullDisc`.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge.NullLoop

variable {M : Type*}

/-- A loop given by the core part up to `1 - R / 2` and the wall part after it. -/
def glue (R : ℝ) (fc fw : ℝ × ℝ → M) (p : ℝ × ℝ) : M := if p.2 ≤ 1 - R / 2 then fc p else fw p

variable [TopologicalSpace M]

/-- Two loops on `[R / 2, 1]` are freely homotopic inside `A`. -/
def IsLoopHtpy (R : ℝ) (A : Set M) (α β : ℝ → M) : Prop :=
  ∃ H : ℝ × ℝ → M, ContinuousOn H (Icc 0 1 ×ˢ Icc (R / 2) 1) ∧
    (∀ u ∈ Icc (R / 2) 1, H (0, u) = α u) ∧ (∀ u ∈ Icc (R / 2) 1, H (1, u) = β u) ∧
    (∀ l ∈ Icc (0 : ℝ) 1, H (l, R / 2) = H (l, 1)) ∧ MapsTo H (Icc 0 1 ×ˢ Icc (R / 2) 1) A

/-- The first half of one homotopy and the second half of another make a continuous map. -/
theorem continuousOn_halves {J : Set ℝ} (hJ : IsClosed J) {H H' : ℝ × ℝ → M}
    (h : ContinuousOn H (Icc 0 1 ×ˢ J)) (h' : ContinuousOn H' (Icc 0 1 ×ˢ J))
    (he : ∀ u ∈ J, H (1, u) = H' (0, u)) :
    ContinuousOn (fun p : ℝ × ℝ => if p.1 ≤ 1 / 2 then H (2 * p.1, p.2)
      else H' (2 * p.1 - 1, p.2)) (Icc 0 1 ×ˢ J) := by
  have hu : Icc (0 : ℝ) 1 ×ˢ J = Icc (0 : ℝ) (1 / 2) ×ˢ J ∪ Icc (1 / 2 : ℝ) 1 ×ˢ J := by
    rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [hu]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod hJ) (isClosed_Icc.prod hJ)
  · refine (h.comp (f := fun p : ℝ × ℝ => (2 * p.1, p.2)) (by fun_prop)
      fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩).congr fun p hp => ?_
    simp only [if_pos hp.1.2, Function.comp_apply]
  · refine (h'.comp (f := fun p : ℝ × ℝ => (2 * p.1 - 1, p.2)) (by fun_prop)
      fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩).congr fun p hp => ?_
    simp only [Function.comp_apply]
    split_ifs with hle
    · have h1 : p.1 = 1 / 2 := le_antisymm hle hp.1.1
      rw [h1, show (2 : ℝ) * (1 / 2) = 1 by norm_num, he p.2 hp.2, sub_self]
    · rfl

/-- Homotopies are composed. -/
theorem IsLoopHtpy.trans {R : ℝ} {A : Set M} {α β γ : ℝ → M} (h : IsLoopHtpy R A α β)
    (h' : IsLoopHtpy R A β γ) : IsLoopHtpy R A α γ := by
  obtain ⟨H, hc, h0, h1, hper, hA⟩ := h
  obtain ⟨H', hc', h0', h1', hper', hA'⟩ := h'
  refine ⟨_, continuousOn_halves isClosed_Icc hc hc' fun u hu => (h1 u hu).trans (h0' u hu).symm,
    fun u hu => ?_, fun u hu => ?_, fun l hl => ?_, fun p hp => ?_⟩
  · simp [h0 u hu]
  · norm_num [h1' u hu]
  · simp only
    split_ifs with hle
    · exact hper _ ⟨by linarith [hl.1], by linarith⟩
    · exact hper' _ ⟨by linarith, by linarith [hl.2]⟩
  · simp only
    split_ifs with hle
    · exact hA ⟨⟨by linarith [hp.1.1], by linarith⟩, hp.2⟩
    · exact hA' ⟨⟨by linarith, by linarith [hp.1.2]⟩, hp.2⟩

/-- Homotopies only depend on the loops on `[R / 2, 1]`. -/
theorem IsLoopHtpy.congr {R : ℝ} {A : Set M} {α α' β β' : ℝ → M} (h : IsLoopHtpy R A α β)
    (ha : ∀ u ∈ Icc (R / 2) 1, α u = α' u) (hb : ∀ u ∈ Icc (R / 2) 1, β u = β' u) :
    IsLoopHtpy R A α' β' := by
  obtain ⟨H, hc, h0, h1, hper, hA⟩ := h
  exact ⟨H, hc, fun u hu => (h0 u hu).trans (ha u hu), fun u hu => (h1 u hu).trans (hb u hu),
    hper, hA⟩

/-- A core part and a wall part that agree at the junction make a continuous map. -/
theorem continuousOn_glue {R : ℝ} (hR : R / 2 ≤ 1 - R / 2) (hR0 : 0 ≤ R) {fc fw : ℝ × ℝ → M}
    (hc : ContinuousOn fc (Icc 0 1 ×ˢ Icc (R / 2) (1 - R / 2)))
    (hw : ContinuousOn fw (Icc 0 1 ×ˢ Icc (1 - R / 2) 1))
    (he : ∀ l ∈ Icc (0 : ℝ) 1, fc (l, 1 - R / 2) = fw (l, 1 - R / 2)) :
    ContinuousOn (glue R fc fw) (Icc 0 1 ×ˢ Icc (R / 2) 1) := by
  rw [← Icc_union_Icc_eq_Icc hR (show 1 - R / 2 ≤ (1 : ℝ) by linarith), prod_union]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
    (isClosed_Icc.prod isClosed_Icc)
  · exact hc.congr fun p hp => by simp [glue, hp.2.2]
  · refine hw.congr fun p hp => ?_
    rw [glue]
    split_ifs with hle
    · obtain ⟨l, u⟩ := p
      obtain rfl : u = 1 - R / 2 := le_antisymm hle hp.2.1
      exact he l hp.1
    · rfl

/-- A glued homotopy is one of loops inside `A`. -/
theorem isLoopHtpy_glue {R : ℝ} (hR : R / 2 < 1 - R / 2) (hR0 : 0 < R) {A : Set M}
    {fc fw : ℝ × ℝ → M}
    (hc : ContinuousOn fc (Icc 0 1 ×ˢ Icc (R / 2) (1 - R / 2)))
    (hw : ContinuousOn fw (Icc 0 1 ×ˢ Icc (1 - R / 2) 1))
    (he : ∀ l ∈ Icc (0 : ℝ) 1, fc (l, 1 - R / 2) = fw (l, 1 - R / 2))
    (hper : ∀ l ∈ Icc (0 : ℝ) 1, fc (l, R / 2) = fw (l, 1))
    (hAc : MapsTo fc (Icc 0 1 ×ˢ Icc (R / 2) (1 - R / 2)) A)
    (hAw : MapsTo fw (Icc 0 1 ×ˢ Icc (1 - R / 2) 1) A) :
    IsLoopHtpy R A (fun u => glue R fc fw (0, u)) (fun u => glue R fc fw (1, u)) := by
  refine ⟨glue R fc fw, continuousOn_glue hR.le hR0.le hc hw he, fun _ _ => rfl, fun _ _ => rfl,
    fun l hl => ?_, fun p hp => ?_⟩
  · simp [glue, hR.le, hR0, hper l hl]
  · rw [glue]
    split_ifs with hle
    · exact hAc ⟨hp.1, hp.2.1, hle⟩
    · exact hAw ⟨hp.1, (not_le.1 hle).le, hp.2.2⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {K : ℝ × ℝ × ℝ → M} {R : ℝ} {k : ℝ → M}
  {Q : ℝ × ℝ → M} {C : ℝ × M → M} {γ : ℝ → ℝ × ℝ} {X W : Set M} {v : ℕ → ℝ × ℝ} {n : ℕ}

/-- The segments below the wall part of the knot, the knot's part included. -/
def shadowSet (K : ℝ × ℝ × ℝ → M) (R : ℝ) (v : ℕ → ℝ × ℝ) (n : ℕ) : Set M :=
  {p | ∃ u ∈ Icc (1 - R / 2) 1, ∃ r ∈ Icc 0 (wallDepth R n u), p = K (r, wallPos R v n u)}

/-- The points that the parallels and their deformations may use: inside `W`, off `X`, off the
core and off the segments below the wall part of the knot. -/
def freeSet (K : ℝ × ℝ × ℝ → M) (R : ℝ) (k : ℝ → M) (X W : Set M) (v : ℕ → ℝ × ℝ) (n : ℕ) :
    Set M :=
  W \ (X ∪ k '' Icc 0 1 ∪ shadowSet K R v n)

namespace WallBand

variable (h : WallBand I K R k Q C γ X W) (hv : IsWallPolygon (wallTrace K X) γ v n)

include h hv

omit hv in
/-- A compression lands between its level and the depth `R`. -/
theorem squeeze_mem {ε r : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc 0 R) :
    R / 2 + ε * (R / 16) ≤ squeeze R ε r ∧ squeeze R ε r ≤ R := by
  have hR := h.pos
  have h0 : 0 ≤ r / R := div_nonneg hr.1 hR.le
  have h1 : r / R ≤ 1 := (div_le_one hR).2 hr.2
  have h2 : 0 ≤ R - (R / 2 + ε * (R / 16)) := by nlinarith [hε.2]
  rw [squeeze]
  constructor <;> nlinarith [mul_nonneg h0 h2, mul_le_mul_of_nonneg_right h1 h2]

/-- On the wall part the depth is at most `R / 2`, with equality only at its ends. -/
theorem wallDepth_le {u : ℝ} (hu : u ∈ Icc (1 - R / 2) 1) :
    wallDepth R n u ≤ R / 2 ∧
      (R / 2 ≤ wallDepth R n u → wallPos R v n u = γ 0 ∨ wallPos R v n u = γ 3) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.wall_ends hv
  rcases hu.1.eq_or_lt with rfl | hlt
  · exact ⟨h1.le, fun _ => Or.inl h2⟩
  rcases hu.2.eq_or_lt with rfl | hlt'
  · exact ⟨h3.le, fun _ => Or.inr h4⟩
  exact ⟨(h.wallDepth_lt hv ⟨hlt, hlt'⟩).le,
    fun h' => absurd h' (not_le.2 (h.wallDepth_lt hv ⟨hlt, hlt'⟩))⟩

/-- The compressed square is free above its bottom. -/
theorem Q_mem_freeSet {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Ioc (0 : ℝ) 1) : C (ε, Q (t, s)) ∈ freeSet K R k X W v n := by
  have hR := h.pos
  have hε' : ε ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hε
  have hts : (t, s) ∈ unitSquare := ⟨ht, hs.1.le, hs.2⟩
  refine ⟨h.C_mem ε hε' _ hts hs.1, ?_⟩
  by_cases hcol : Q (t, s) ∈ K '' collarDom R
  · obtain ⟨⟨r, x⟩, ⟨hr, -⟩, he⟩ := hcol
    rw [← he, h.C_collar ε hε' r hr x]
    obtain ⟨hsq, hsq'⟩ := h.squeeze_mem hε' hr
    rintro ((hX | ⟨t', ht', hk⟩) | ⟨u, hu, r', hr', hsh⟩)
    · exact h.Q_avoid _ hts (he ▸ (h.X_straight r hr x).2
        ((h.X_straight _ ⟨by nlinarith [hε.1], hsq'⟩ x).1 hX))
    · -- above a point over an end lies only the arc
      refine h.Q_off_core _ hts hs.1 ?_
      rw [← he]
      rcases h.eq_of_k_eq_K ht' ⟨by nlinarith [hε.1], hsq'⟩ hk with ⟨-, l, hl⟩ | ⟨-, l, hl⟩
      · refine ⟨r, ⟨hr.1, by linarith [hr.2, h.lt_half]⟩, ?_⟩
        rw [h.k_start r hr, hl, h.K_per r hr]
      · refine ⟨1 - r, ⟨by linarith [hr.2, h.lt_half], by linarith [hr.1]⟩, ?_⟩
        rw [h.k_stop r hr, hl, h.K_per r hr]
    · have hρ := (h.wallDepth_le hv hu).1
      obtain ⟨h1, -⟩ := h.K_inj _ ⟨by nlinarith [hε.1], hsq'⟩ r'
        ⟨hr'.1, by linarith [hr'.2]⟩ _ _ hsh
      nlinarith [hε.1, hr'.2]
  · rw [h.C_off ε hε' _ hcol]
    rintro ((hX | hk) | ⟨u, hu, r', hr', hsh⟩)
    · exact h.Q_avoid _ hts hX
    · exact h.Q_off_core _ hts hs.1 hk
    · exact hcol ⟨(r', wallPos R v n u),
        ⟨⟨hr'.1, by linarith [hr'.2, (h.wallDepth_le hv hu).1]⟩, mem_univ _⟩, hsh.symm⟩

/-- A point of the collar off the trace and off the two ends is free when it lies above all
points of the knot over it. -/
theorem K_mem_freeSet {r : ℝ} (hr : r ∈ Ioo 0 R) {x : ℝ × ℝ} (hx : x ∉ wallTrace K X)
    (hne : ∀ k, x ≠ γ 0 + deck k ∧ x ≠ γ 3 + deck k)
    (habove : ∀ u ∈ Icc (1 - R / 2) 1, ∀ k, x = wallPos R v n u + deck k →
      wallDepth R n u < r) :
    K (r, x) ∈ freeSet K R k X W v n := by
  have hrR : r ∈ Icc 0 R := Ioo_subset_Icc_self hr
  refine ⟨h.K_mem r ⟨hr.1, hr.2.le⟩ x, ?_⟩
  rintro ((hX | ⟨t', ht', he⟩) | ⟨u, hu, r', hr', he⟩)
  · exact hx ((h.X_straight r hrR x).1 hX)
  · rcases h.eq_of_k_eq_K ht' hrR he with ⟨-, l, hl⟩ | ⟨-, l, hl⟩
    · exact (hne l).2 hl
    · exact (hne l).1 hl
  · obtain ⟨hρ, -⟩ := h.wallDepth_le hv hu
    obtain ⟨h1, k, hk⟩ := h.K_inj r hrR r' ⟨hr'.1, by linarith [hr'.2, h.pos]⟩ _ _ he
    linarith [habove u hu k hk, hr'.2]

end WallBand

/-- The clamped time of the polygon on the parallel number `ε`. -/
def parallelClock {Y : Set (ℝ × ℝ)} (hv : IsWallPolygon Y γ v n) (R : ℝ) (p : ℝ × ℝ) : ℝ :=
  max (p.1 * hv.uA) (min (wallClock R n p.2) ((n : ℝ) - p.1 * ((n : ℝ) - hv.uB)))

/-- The level in the band of the parallel number `ε` at the first end. -/
def levelA {Y : Set (ℝ × ℝ)} (hv : IsWallPolygon Y γ v n) (ε : ℝ) : ℝ :=
  hv.cA * smoothTransition (ε * hv.uA)

/-- The level in the band of the parallel number `ε` at the last end. -/
def levelB {Y : Set (ℝ × ℝ)} (hv : IsWallPolygon Y γ v n) (ε : ℝ) : ℝ :=
  hv.cB * (1 - smoothTransition (1 - ε * ((n : ℝ) - hv.uB)))

/-- The level in the band along the parallel number `ε`. -/
def bandLevel {Y : Set (ℝ × ℝ)} (hv : IsWallPolygon Y γ v n) (R : ℝ) (p : ℝ × ℝ) : ℝ :=
  levelB hv p.1 + (p.2 - R / 2) / (1 - R) * (levelA hv p.1 - levelB hv p.1)

/-- The time in the square at the time `u` of a turn: twice as fast over the compressed collar. -/
def bandClock (R u : ℝ) : ℝ := max (min u (2 * u - R)) (2 * u - 1 + R)

/-- The parallel number `ε` of the knot. -/
def parallel (K : ℝ × ℝ × ℝ → M) (Q : ℝ × ℝ → M) (C : ℝ × M → M) {Y : Set (ℝ × ℝ)}
    (hv : IsWallPolygon Y γ v n) (R : ℝ) : ℝ × ℝ → M :=
  glue R (fun p => C (p.1, Q (bandClock R p.2, bandLevel hv R p)))
    fun p => K (wallDepth R n p.2 + p.1 * (R / 16), polyCurve v n (parallelClock hv R p))

namespace IsWallPolygon

variable {Y : Set (ℝ × ℝ)} (hv : IsWallPolygon Y γ v n)

omit [TopologicalSpace M] in
/-- The levels at the two ends are in the unit interval, positive for positive `ε`. -/
theorem level_mem {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    levelA hv ε ∈ Icc (0 : ℝ) 1 ∧ levelB hv ε ∈ Icc (0 : ℝ) 1 ∧
      (0 < ε → 0 < levelA hv ε ∧ 0 < levelB hv ε) := by
  obtain ⟨hA0, hA1⟩ := hv.uA_mem
  obtain ⟨hB0, hB1⟩ := hv.uB_mem
  have hεA : ε * hv.uA ≤ hv.uA := mul_le_of_le_one_left hA0.le hε.2
  have hεB : ε * ((n : ℝ) - hv.uB) ≤ n - hv.uB := mul_le_of_le_one_left (by linarith) hε.2
  have e1 : smoothTransition (ε * hv.uA) ≤ smoothTransition hv.uA := smoothTransition.monotone hεA
  have e2 : smoothTransition (hv.uB - ((n : ℝ) - 1)) ≤
      smoothTransition (1 - ε * ((n : ℝ) - hv.uB)) := smoothTransition.monotone (by linarith)
  have e3 := smoothTransition.nonneg (ε * hv.uA)
  have e4 := smoothTransition.le_one (1 - ε * ((n : ℝ) - hv.uB))
  have e5 := hv.small_A
  have e6 := hv.small_B
  have := hv.cA_pos
  have := hv.cB_pos
  refine ⟨⟨mul_nonneg (by linarith) e3, ?_⟩, ⟨mul_nonneg (by linarith) (by linarith), ?_⟩,
    fun hp => ⟨mul_pos (by linarith) (smoothTransition.pos_of_pos (by positivity)),
      mul_pos (by linarith) (sub_pos.2 (smoothTransition.lt_one_of_lt_one ?_))⟩⟩
  · exact (mul_le_mul_of_nonneg_left e1 (by linarith)).trans e5
  · exact (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans e6
  · nlinarith

omit [TopologicalSpace M] in
/-- The position of the parallel at the first and last ends. -/
theorem polyCurve_ends {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    polyCurve v n (ε * hv.uA) = γ 0 + levelA hv ε • (γ 1 - γ 0) ∧
      polyCurve v n ((n : ℝ) - ε * ((n : ℝ) - hv.uB)) = γ 3 + levelB hv ε • (γ 2 - γ 3) := by
  obtain ⟨hA0, hA1⟩ := hv.uA_mem
  obtain ⟨hB0, hB1⟩ := hv.uB_mem
  have hεA : ε * hv.uA ≤ hv.uA := mul_le_of_le_one_left hA0.le hε.2
  have hεB : ε * ((n : ℝ) - hv.uB) ≤ n - hv.uB := mul_le_of_le_one_left (by linarith) hε.2
  have hn : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hv.pos, Nat.cast_one]
  constructor
  · rw [polyCurve_eq_lineMap hv.pos ⟨by simpa using mul_nonneg hε.1 hA0.le, by simp; linarith⟩,
      AffineMap.lineMap_apply_module', zero_add, hv.dirA, smul_smul, hv.first, levelA,
      Nat.cast_zero, sub_zero, add_comm, mul_comm hv.cA]
  · rw [polyCurve_eq_lineMap (j := n - 1) (by have := hv.pos; omega)
      ⟨by rw [hn]; linarith, by rw [hn]; linarith [mul_nonneg hε.1 (show 0 ≤ (n : ℝ) - hv.uB by
        linarith)]⟩, Nat.sub_add_cancel hv.pos, AffineMap.lineMap_apply_module', hn, levelB,
      mul_comm hv.cB, mul_smul, ← hv.dirB, hv.last,
      show (n : ℝ) - ε * ((n : ℝ) - hv.uB) - ((n : ℝ) - 1) = 1 - ε * ((n : ℝ) - hv.uB) by ring]
    module

end IsWallPolygon

omit [TopologicalSpace M] in
/-- The clamped clock stays strictly inside for a positive parallel and is the clock away from the
clamps. -/
theorem IsWallPolygon.parallelClock_mem {Y : Set (ℝ × ℝ)} (hv : IsWallPolygon Y γ v n) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    parallelClock hv R (ε, u) ∈ Icc (ε * hv.uA) ((n : ℝ) - ε * ((n : ℝ) - hv.uB)) := by
  obtain ⟨hA0, hA1⟩ := hv.uA_mem
  obtain ⟨hB0, hB1⟩ := hv.uB_mem
  refine ⟨le_max_left _ _, max_le ?_ (min_le_right _ _)⟩
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hv.pos
  nlinarith [hε.1, hε.2]

omit [TopologicalSpace M] in
/-- The position of a parallel is off the trace and, for a positive parallel, off the ends. -/
theorem IsWallPolygon.parallelPos_avoid {Y : Set (ℝ × ℝ)} (hv : IsWallPolygon Y γ v n) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (u : ℝ) :
    polyCurve v n (parallelClock hv R (ε, u)) ∉ Y ∧
      ∀ k, polyCurve v n (parallelClock hv R (ε, u)) ≠ γ 0 + deck k ∧
        polyCurve v n (parallelClock hv R (ε, u)) ≠ γ 3 + deck k := by
  obtain ⟨hA0, hA1⟩ := hv.uA_mem
  obtain ⟨hB0, hB1⟩ := hv.uB_mem
  obtain ⟨m1, m2⟩ := hv.parallelClock_mem (Ioc_subset_Icc_self hε) u
  have p1 : 0 < ε * hv.uA := mul_pos hε.1 hA0
  have p2 : 0 < ε * ((n : ℝ) - hv.uB) := mul_pos hε.1 (by linarith)
  refine ⟨hv.avoid _, fun k => ⟨fun he => ?_, fun he => ?_⟩⟩
  · rw [← hv.first, ← polyCurve_of_nonpos (v := v) (n := n) (le_refl (0 : ℝ))] at he
    linarith [hv.injective _ ⟨by linarith, by linarith⟩ 0 ⟨le_rfl, Nat.cast_nonneg n⟩ k he]
  · rw [← hv.last, ← polyCurve_of_le (v := v) (n := n) (le_refl (n : ℝ))] at he
    linarith [hv.injective _ ⟨by linarith, by linarith⟩ n ⟨Nat.cast_nonneg n, le_rfl⟩ k he]

namespace WallBand

variable (h : WallBand I K R k Q C γ X W) (hv : IsWallPolygon (wallTrace K X) γ v n)

include h hv

/-- At the two ends of the wall part the clock is at the clamps. -/
theorem parallelClock_ends {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    parallelClock hv R (ε, 1 - R / 2) = ε * hv.uA ∧
      parallelClock hv R (ε, 1) = (n : ℝ) - ε * ((n : ℝ) - hv.uB) := by
  have hR := h.pos
  obtain ⟨-, -, h1⟩ := h.wall_before hv (show 1 - R / 2 ≤ 1 - 5 * R / 16 by linarith)
  obtain ⟨-, -, h2⟩ := h.wall_after hv (show 1 - R / 8 ≤ (1 : ℝ) by linarith)
  obtain ⟨hA0, hA1⟩ := hv.uA_mem
  obtain ⟨hB0, hB1⟩ := hv.uB_mem
  have hm := hv.parallelClock_mem (R := R) hε 1
  constructor
  · refine max_eq_left ((min_le_left _ _).trans (h1.trans (mul_nonneg hε.1 hA0.le)))
  · rw [parallelClock] at hm ⊢
    have : (n : ℝ) - ε * ((n : ℝ) - hv.uB) ≤ wallClock R n 1 := by
      linarith [mul_nonneg hε.1 (show 0 ≤ (n : ℝ) - hv.uB by linarith)]
    rw [min_eq_right this] at hm ⊢
    exact max_eq_right (by
      linarith [hm.1, le_max_left (ε * hv.uA) ((n : ℝ) - ε * ((n : ℝ) - hv.uB)), hm.2])

/-- The parallel is above every point of the knot over it. -/
theorem depth_lt_of_parallelClock {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {u u' : ℝ} {k : ℤ}
    (he : polyCurve v n (parallelClock hv R (ε, u)) = wallPos R v n u' + deck k) :
    wallDepth R n u' < wallDepth R n u + ε * (R / 16) := by
  obtain ⟨hA0, hA1⟩ := hv.uA_mem
  obtain ⟨hB0, hB1⟩ := hv.uB_mem
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hv.pos
  have hR := h.pos
  have hm := h.wallClock_strictMono hv
  obtain ⟨m1, m2⟩ := hv.parallelClock_mem (Ioc_subset_Icc_self hε) u
  set x := parallelClock hv R (ε, u) with hx
  have p1 : 0 < ε * hv.uA := mul_pos hε.1 hA0
  have p2 : 0 < ε * ((n : ℝ) - hv.uB) := mul_pos hε.1 (by linarith)
  have hc := hv.clamp_eq he
  rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hc
  -- so the clock at `u'` is the clamped clock at `u`
  have h' : wallClock R n u' = x := by
    rcases le_total (wallClock R n u') n with h4 | h4
    · rw [min_eq_left h4] at hc
      rcases le_total (wallClock R n u') 0 with h5 | h5
      · rw [max_eq_left h5] at hc; linarith
      · rw [max_eq_right h5] at hc; exact hc.symm
    · rw [min_eq_right h4, max_eq_right (Nat.cast_nonneg n)] at hc; linarith
  have hmid : wallClock R n (1 - R / 4) = 1 / 2 := by simp [wallClock]
  have hpos : 0 < ε * (R / 16) := by have := hε.1; positivity
  rcases lt_trichotomy u' u with hlt | rfl | hgt
  · -- the upper clamp is active, after the turn
    have hwl : x < wallClock R n u := h' ▸ hm hlt
    have hx' : x = (n : ℝ) - ε * ((n : ℝ) - hv.uB) := by
      rcases le_total (wallClock R n u) ((n : ℝ) - ε * ((n : ℝ) - hv.uB)) with h4 | h4
      · have : wallClock R n u ≤ x := by
          rw [hx, parallelClock, min_eq_left h4]; exact le_max_right _ _
        linarith
      · exact le_antisymm m2 (by rw [hx, parallelClock, min_eq_right h4]; exact le_max_right _ _)
    have hu1 : 1 - R / 4 ≤ u' := hm.le_iff_le.1 (by rw [hmid, h', hx']; nlinarith [hε.1, hε.2])
    linarith [h.wallDepth_strictMonoOn hv (show 1 - R / 4 ≤ u' from hu1)
      (show 1 - R / 4 ≤ u by linarith) hlt]
  · linarith
  · -- the lower clamp is active, before the turn
    have hwl : wallClock R n u < x := h' ▸ hm hgt
    have hx' : x = ε * hv.uA := by
      rw [hx, parallelClock] at hwl ⊢
      rcases le_total (ε * hv.uA)
        (min (wallClock R n u) ((n : ℝ) - ε * ((n : ℝ) - hv.uB))) with h4 | h4
      · rw [max_eq_right h4] at hwl
        linarith [min_le_left (wallClock R n u) ((n : ℝ) - ε * ((n : ℝ) - hv.uB))]
      · exact max_eq_left h4
    have hu1 : u' ≤ 1 - R / 4 := hm.le_iff_le.1 (by rw [hmid, h', hx']; nlinarith [hε.1, hε.2])
    linarith [h.wallDepth_strictAntiOn hv (show u ≤ 1 - R / 4 by linarith)
      (show u' ≤ 1 - R / 4 from hu1) hgt]

omit hv in
/-- The time in the square stays in the unit interval and starts and ends at its ends. -/
theorem bandClock_mem :
    (∀ u ∈ Icc (R / 2) (1 - R / 2), bandClock R u ∈ Icc (0 : ℝ) 1) ∧
      bandClock R (R / 2) = 0 ∧ bandClock R (1 - R / 2) = 1 := by
  have hR := h.pos
  have hR' := h.lt_half
  refine ⟨fun u hu => ⟨le_trans ?_ (le_max_left _ _), max_le ((min_le_left _ _).trans ?_) ?_⟩,
    ?_, ?_⟩
  · exact le_min (by linarith [hu.1]) (by linarith [hu.1])
  · linarith [hu.2]
  · linarith [hu.2]
  · rw [bandClock, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [bandClock, min_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-- The levels along the band part of a parallel. -/
theorem bandLevel_mem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (R / 2) (1 - R / 2)) :
    bandLevel hv R p ∈ Icc (0 : ℝ) 1 ∧ (0 < p.1 → 0 < bandLevel hv R p) := by
  have hR := h.pos
  have hR' := h.lt_half
  have hq : (p.2 - R / 2) / (1 - R) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hp.2.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hp.2.2])⟩
  obtain ⟨hA, hB, hpos⟩ := hv.level_mem hp.1
  have hcv : bandLevel hv R p = (1 - (p.2 - R / 2) / (1 - R)) * levelB hv p.1 +
      (p.2 - R / 2) / (1 - R) * levelA hv p.1 := by rw [bandLevel]; ring
  rw [hcv]
  refine ⟨convex_Icc (0 : ℝ) 1 hB hA (by linarith [hq.2]) hq.1 (by ring), fun h0 => ?_⟩
  obtain ⟨ha, hb⟩ := hpos h0
  exact convex_Ioi (0 : ℝ) hb ha (by linarith [hq.2]) hq.1 (by ring)

/-- The depth along the wall part of a parallel. -/
theorem parallelDepth_mem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (1 - R / 2) 1) :
    wallDepth R n p.2 + p.1 * (R / 16) ∈ Ioo 0 R := by
  have hR := h.pos
  have := (h.wallDepth_mem hv p.2).1
  have := (h.wallDepth_le hv hp.2).1
  exact ⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩

omit hv in
/-- The compressed ends of the square lie over the arc of the wall. -/
theorem C_Q_ends {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    C (ε, Q (1, s)) = K (R / 2 + ε * (R / 16), γ s) ∧
      C (ε, Q (0, s)) = K (R / 2 + ε * (R / 16), γ (3 - s)) ∧
      C (ε, Q (s, 1)) = K (R / 2 + ε * (R / 16), γ (2 - s)) := by
  have h0 : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, h.pos.le⟩
  have hsq : squeeze R ε 0 = R / 2 + ε * (R / 16) := by simp [squeeze]
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [h.Q_right s hs, h.C_collar ε hε 0 h0, hsq]
  · have := h.Q_left (1 - s) hs'
    rw [sub_sub_cancel] at this
    rw [this, h.C_collar ε hε 0 h0, hsq, show 2 + (1 - s) = 3 - s by ring]
  · have := h.Q_top (1 - s) hs'
    rw [sub_sub_cancel] at this
    rw [this, h.C_collar ε hε 0 h0, hsq, show 1 + (1 - s) = 2 - s by ring]

/-- The parallels form a continuous family of loops. -/
theorem continuousOn_parallel :
    ContinuousOn (parallel K Q C hv R) (Icc 0 1 ×ˢ Icc (R / 2) 1) ∧
      ∀ l ∈ Icc (0 : ℝ) 1, parallel K Q C hv R (l, R / 2) = parallel K Q C hv R (l, 1) := by
  have hR := h.pos
  have hR' := h.lt_half
  have hτ : Continuous smoothTransition := smoothTransition.continuous
  have hP : Continuous (polyCurve v n) := (contDiff_polyCurve v n).continuous
  have hlA : Continuous (levelA hv) := continuous_const.mul (hτ.comp (by fun_prop))
  have hlB : Continuous (levelB hv) :=
    continuous_const.mul (continuous_const.sub (hτ.comp (by fun_prop)))
  have hbt : Continuous fun p : ℝ × ℝ => bandClock R p.2 := by unfold bandClock; fun_prop
  have hbl : Continuous (bandLevel hv R) := by
    unfold bandLevel
    fun_prop
  have hpc : Continuous (parallelClock hv R) := by unfold parallelClock wallClock; fun_prop
  have hwd : Continuous (wallDepth R n) :=
    (contDiff_wallPair (R := R) (v := v) (n := n)).continuous.fst
  obtain ⟨hbm, hb0, hb1⟩ := h.bandClock_mem
  refine ⟨continuousOn_glue (by linarith) hR.le
    (h.C_cont.comp (continuousOn_fst.prodMk (h.Q_cont.comp (hbt.prodMk hbl).continuousOn
      fun p hp => ⟨hbm _ hp.2, (h.bandLevel_mem hv hp).1⟩)) fun p hp => ⟨hp.1, mem_univ _⟩)
    (h.K_cont.comp (((hwd.comp continuous_snd).add (continuous_fst.mul continuous_const)).prodMk
      (hP.comp hpc)).continuousOn fun p hp => ?_) fun l hl => ?_, fun l hl => ?_⟩
  · exact ⟨Ioo_subset_Icc_self (h.parallelDepth_mem hv hp), mem_univ _⟩
  · obtain ⟨hA, -, -⟩ := hv.level_mem hl
    have e2 : bandLevel hv R (l, 1 - R / 2) = levelA hv l := by
      rw [bandLevel, show (1 - R / 2 - R / 2) = 1 - R by ring, div_self (by linarith)]; ring
    simp only [hb1, e2]
    rw [(h.parallelClock_ends hv hl).1, (h.wall_ends hv).1, (hv.polyCurve_ends hl).1,
      (h.C_Q_ends hl hA).1, ← h.γ_lineA _ hA]
  · obtain ⟨-, hB, -⟩ := hv.level_mem hl
    rw [parallel, glue, glue, if_pos (by linarith), if_neg (by linarith)]
    simp only [hb0, bandLevel, sub_self, zero_div, zero_mul, add_zero]
    rw [(h.parallelClock_ends hv hl).2, (h.wall_ends hv).2.2.1, (hv.polyCurve_ends hl).2,
      (h.C_Q_ends hl hB).2.1, h.γ_lineB (3 - levelB hv l) ⟨by linarith [hB.2], by linarith [hB.1]⟩,
      sub_sub_cancel]

/-- A positive parallel is free. -/
theorem parallel_mem_freeSet {p : ℝ × ℝ} (hp : p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (R / 2) 1) :
    parallel K Q C hv R p ∈ freeSet K R k X W v n := by
  have hR := h.pos
  rw [parallel, glue]
  split_ifs with hle
  · have hp' : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (R / 2) (1 - R / 2) :=
      ⟨Ioc_subset_Icc_self hp.1, hp.2.1, hle⟩
    exact h.Q_mem_freeSet hv hp.1 (h.bandClock_mem.1 _ hp'.2)
      ⟨(h.bandLevel_mem hv hp').2 hp.1.1, (h.bandLevel_mem hv hp').1.2⟩
  · have hp' : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (1 - R / 2) 1 :=
      ⟨Ioc_subset_Icc_self hp.1, (not_le.1 hle).le, hp.2.2⟩
    obtain ⟨hY, hne⟩ := hv.parallelPos_avoid hp.1 p.2
    exact h.K_mem_freeSet hv (h.parallelDepth_mem hv hp') hY hne
      fun u _ k he => h.depth_lt_of_parallelClock hv hp.1 he

/-- The first parallel number zero is the knot. -/
theorem parallel_zero {u : ℝ} (hu : u ∈ Icc (R / 2) 1) :
    parallel K Q C hv R (0, u) = knot K R k v n h.period_pos u := by
  have hR := h.pos
  have hR' := h.lt_half
  rw [h.knot_eq hv hu, parallel, glue]
  split_ifs with hle
  · have e2 : bandLevel hv R (0, u) = 0 := by simp [bandLevel, levelA, levelB]
    have hb := h.bandClock_mem.1 u ⟨hu.1, hle⟩
    rw [knotTurn_eq_core (by linarith), e2, h.Q_bottom _ hb]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    rcases le_or_gt u R with h1 | h1
    · rw [bandClock, min_eq_right (by linarith), max_eq_left (by linarith),
        h.k_start (2 * u - R) ⟨by linarith [hu.1], by linarith⟩,
        h.k_start u ⟨by linarith [hu.1], h1⟩,
        h.C_collar 0 h0 _ ⟨by linarith [hu.1], by linarith⟩]
      congr 2
      rw [squeeze]; field_simp; ring
    rcases le_or_gt (1 - R) u with h2 | h2
    · rw [bandClock, min_eq_left (by linarith), max_eq_right (by linarith),
        ← sub_sub_cancel 1 (2 * u - 1 + R), ← sub_sub_cancel 1 u,
        h.k_stop _ ⟨by linarith, by linarith⟩, h.k_stop (1 - u) ⟨by linarith, by linarith⟩,
        h.C_collar 0 h0 _ ⟨by linarith, by linarith⟩]
      congr 2
      rw [squeeze]; field_simp; ring
    · rw [bandClock, min_eq_left (by linarith), max_eq_left (by linarith)]
      refine h.C_off 0 h0 _ fun ⟨q, hq, he⟩ => ?_
      rcases h.k_collar u ⟨by linarith [hu.1], by linarith⟩ q hq he.symm with h3 | h3 <;> linarith
  · rw [h.knotTurn_eq_wallCurve hv (by linarith [not_le.1 hle]), wallCurve, wallPos]
    simp only [zero_mul, add_zero, parallelClock, sub_zero]
    congr 2
    rcases le_total (wallClock R n u) 0 with h1 | h1
    · rw [max_eq_left ((min_le_left _ _).trans h1), polyCurve_of_nonpos h1,
        polyCurve_of_nonpos le_rfl]
    · rcases le_total (wallClock R n u) n with h2 | h2
      · rw [min_eq_left h2, max_eq_right h1]
      · rw [min_eq_right h2, max_eq_right (Nat.cast_nonneg n), polyCurve_of_le h2,
          polyCurve_of_le le_rfl]

end WallBand

/-- The time of the wall arc on the wall part of a turn. -/
def arcTime (R u : ℝ) : ℝ := 1 + (u - (1 - R / 2)) / (R / 2)

/-- The first parallel after it was raised and moved to the arc of the wall. -/
def raisedLoop (K : ℝ × ℝ × ℝ → M) (Q : ℝ × ℝ → M) (C : ℝ × M → M) {Y : Set (ℝ × ℝ)}
    (hv : IsWallPolygon Y γ v n) (R u : ℝ) : M :=
  glue R (fun p => C (1, Q (bandClock R p.2, bandLevel hv R (1, p.2))))
    (fun p => K (R / 2 + R / 16, γ (hv.time (parallelClock hv R (1, p.2))))) (1, u)

/-- The top of the compressed square closed by the arc, inside the top. -/
def topLoop (K : ℝ × ℝ × ℝ → M) (R : ℝ) (γ : ℝ → ℝ × ℝ) (u : ℝ) : M :=
  glue R (fun p => K (R / 2 + R / 16, γ (2 - bandClock R p.2)))
    (fun p => K (R / 2 + R / 16, γ (arcTime R p.2))) (1, u)

namespace WallBand

variable (h : WallBand I K R k Q C γ X W) (hv : IsWallPolygon (wallTrace K X) γ v n)

include h hv

omit hv in
/-- The time of the wall arc on the wall part stays between one and two. -/
theorem arcTime_mem {u : ℝ} (hu : u ∈ Icc (1 - R / 2) 1) : arcTime R u ∈ Icc (1 : ℝ) 2 := by
  have hR := h.pos
  have h2 : (u - (1 - R / 2)) / (R / 2) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hu.2])
  have h3 : 0 ≤ (u - (1 - R / 2)) / (R / 2) := div_nonneg (by linarith [hu.1]) (by linarith)
  exact ⟨by simp only [arcTime]; linarith, by simp only [arcTime]; linarith⟩

/-- Over the arc of the wall the collar below the depth `R` is free above the knot. -/
theorem K_arc_mem_freeSet {r τ : ℝ} (hr : r ∈ Ico (R / 2) R) (hτ : τ ∈ Ioo (0 : ℝ) 3) :
    K (r, γ τ) ∈ freeSet K R k X W v n := by
  have hR := h.pos
  have hne : ∀ k, γ τ ≠ γ 0 + deck k ∧ γ τ ≠ γ 3 + deck k := fun k =>
    ⟨fun he => hτ.1.ne' (h.γ_inj τ (Ioo_subset_Icc_self hτ) 0 ⟨le_rfl, by norm_num⟩ k he),
      fun he => hτ.2.ne (h.γ_inj τ (Ioo_subset_Icc_self hτ) 3 ⟨by norm_num, le_rfl⟩ k he)⟩
  refine h.K_mem_freeSet hv ⟨by linarith [hr.1], hr.2⟩ (h.γ_avoid τ (Ioo_subset_Icc_self hτ))
    hne fun u hu k he => ?_
  obtain ⟨hρ, hend⟩ := h.wallDepth_le hv hu
  rcases lt_or_ge (wallDepth R n u) r with h' | h'
  · exact h'
  rcases hend (by linarith [hr.1]) with hp | hp <;> rw [hp] at he
  · exact absurd he (hne k).1
  · exact absurd he (hne k).2

/-- The first parallel is lifted to the depth `R / 2 + R / 16` and moved to the arc. -/
theorem isLoopHtpy_parallel_raised :
    IsLoopHtpy R (freeSet K R k X W v n) (fun u => parallel K Q C hv R (1, u))
      (raisedLoop K Q C hv R) := by
  have hR := h.pos
  have hR' := h.lt_half
  have hRR : R / 2 < 1 - R / 2 := by linarith
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h1' : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hτ : Continuous smoothTransition := smoothTransition.continuous
  obtain ⟨hA, hB, -⟩ := hv.level_mem h01
  obtain ⟨hcA, hcB⟩ := h.parallelClock_ends hv h01
  obtain ⟨hbm, hb0, hb1⟩ := h.bandClock_mem
  have hbt : Continuous fun p : ℝ × ℝ => bandClock R p.2 := by unfold bandClock; fun_prop
  have hbl : Continuous fun p : ℝ × ℝ => bandLevel hv R (1, p.2) := by
    unfold bandLevel levelA levelB; fun_prop
  have hpc : Continuous fun p : ℝ × ℝ => parallelClock hv R (1, p.2) := by
    unfold parallelClock wallClock; fun_prop
  set c : ℝ := R / 16 with hc
  have eqA : (1 - R / 2 - R / 2) / (1 - R) = 1 := by
    rw [show 1 - R / 2 - R / 2 = 1 - R by ring, div_self (by linarith)]
  have hbl1 : bandLevel hv R (1, 1 - R / 2) = levelA hv 1 := by rw [bandLevel, eqA]; ring
  have hbl0 : bandLevel hv R (1, R / 2) = levelB hv 1 := by simp [bandLevel]
  have hcR : R / 2 + c ∈ Icc 0 R := ⟨by positivity, by linarith⟩
  set wc : ℝ → ℝ := fun u => parallelClock hv R (1, u) with hwc
  have hwcm : ∀ u, wc u ∈ Icc hv.uA hv.uB := fun u => by
    simpa [hwc] using hv.parallelClock_mem (R := R) h01 u
  have hwcA : wc (1 - R / 2) = hv.uA := by simpa [hwc] using hcA
  have hwcB : wc 1 = hv.uB := by simpa [hwc] using hcB
  have hband : ContinuousOn (fun p : ℝ × ℝ => C (1, Q (bandClock R p.2, bandLevel hv R (1, p.2))))
      (Icc 0 1 ×ˢ Icc (R / 2) (1 - R / 2)) :=
    h.C_cont.comp (continuousOn_const.prodMk (h.Q_cont.comp (hbt.prodMk hbl).continuousOn
      fun p hp => ⟨hbm _ hp.2, (h.bandLevel_mem hv (p := (1, p.2)) ⟨h01, hp.2⟩).1⟩))
      fun p _ => ⟨h01, mem_univ _⟩
  have hP : Continuous (polyCurve v n) := (contDiff_polyCurve v n).continuous
  have hwd : Continuous (wallDepth R n) :=
    (contDiff_wallPair (R := R) (v := v) (n := n)).continuous.fst
  obtain ⟨hρA, -, hρB, -⟩ := h.wall_ends hv
  obtain ⟨hpA, hpB⟩ := hv.polyCurve_ends h01
  rw [one_mul] at hpA
  rw [one_mul, sub_sub_cancel] at hpB
  have hfree : MapsTo (fun p : ℝ × ℝ => C (1, Q (bandClock R p.2, bandLevel hv R (1, p.2))))
      (Icc 0 1 ×ˢ Icc (R / 2) (1 - R / 2)) (freeSet K R k X W v n) := fun p hp => by
    obtain ⟨hm, hpos⟩ := h.bandLevel_mem hv (p := (1, p.2)) ⟨h01, hp.2⟩
    exact h.Q_mem_freeSet hv h1' (hbm _ hp.2) ⟨hpos one_pos, hm.2⟩
  have hjA : C (1, Q (1, levelA hv 1)) = K (R / 2 + c, polyCurve v n hv.uA) := by
    rw [(h.C_Q_ends h01 hA).1, one_mul, hpA, ← h.γ_lineA _ hA]
  have hjB : C (1, Q (0, levelB hv 1)) = K (R / 2 + c, polyCurve v n hv.uB) := by
    rw [(h.C_Q_ends h01 hB).2.1, one_mul, hpB,
      h.γ_lineB (3 - levelB hv 1) ⟨by linarith [hB.2], by linarith [hB.1]⟩, sub_sub_cancel]
  -- lifting
  have step1 := isLoopHtpy_glue (A := freeSet K R k X W v n) hRR hR
    (fc := fun p => C (1, Q (bandClock R p.2, bandLevel hv R (1, p.2))))
    (fw := fun p => K ((1 - p.1) * (wallDepth R n p.2 + c) + p.1 * (R / 2 + c),
      polyCurve v n (wc p.2)))
    hband
    (h.K_cont.comp ((((continuous_const.sub continuous_fst).mul
      ((hwd.comp continuous_snd).add continuous_const)).add
      (continuous_fst.mul continuous_const)).prodMk (hP.comp hpc)).continuousOn fun p hp =>
        ⟨convex_Icc 0 R (Ioo_subset_Icc_self (by
          simpa using h.parallelDepth_mem hv (p := (1, p.2)) ⟨h01, hp.2⟩)) hcR
          (by linarith [hp.1.2]) hp.1.1 (by ring), mem_univ _⟩)
    (fun l _ => by
      simp only [hwcA, hρA, hb1, hbl1]
      rw [hjA, show (1 - l) * (R / 2 + c) + l * (R / 2 + c) = R / 2 + c by ring])
    (fun l _ => by
      simp only [hwcB, hρB, hb0, hbl0]
      rw [hjB, show (1 - l) * (R / 2 + c) + l * (R / 2 + c) = R / 2 + c by ring])
    hfree
    (fun p hp => by
      obtain ⟨hY, hne⟩ := hv.parallelPos_avoid (R := R) h1' p.2
      have hd := h.parallelDepth_mem hv (p := (1, p.2)) ⟨h01, hp.2⟩
      have hρ := (h.wallDepth_le hv hp.2).1
      simp only [one_mul] at hd
      refine h.K_mem_freeSet hv
        (convex_Ioo 0 R hd ⟨by positivity, by linarith⟩ (by linarith [hp.1.2]) hp.1.1 (by ring))
        hY hne fun u _ l he => ?_
      have := h.depth_lt_of_parallelClock hv h1' he
      simp only [smul_eq_mul]
      nlinarith [hp.1.1])
  -- the homotopy of the polygon to the arc
  have step2 := isLoopHtpy_glue (A := freeSet K R k X W v n) hRR hR
    (fc := fun p => C (1, Q (bandClock R p.2, bandLevel hv R (1, p.2))))
    (fw := fun p => K (R / 2 + c, hv.homotopy (p.1, wc p.2)))
    hband
    (h.K_cont.comp (continuous_const.prodMk
      (hv.continuous_homotopy.comp (continuous_fst.prodMk hpc))).continuousOn
        fun p _ => ⟨hcR, mem_univ _⟩)
    (fun l _ => by simp only [hwcA, hb1, hbl1, hv.fix_A]; rw [hjA])
    (fun l _ => by simp only [hwcB, hb0, hbl0, hv.fix_B]; rw [hjB])
    hfree
    (fun p hp => by
      obtain ⟨hY, hne⟩ := hv.homotopy_avoid p.1 hp.1 _ (hwcm p.2)
      refine h.K_mem_freeSet hv ⟨by positivity, by linarith⟩ hY hne fun u hu l _ => ?_
      linarith [(h.wallDepth_le hv hu).1])
  refine (step1.congr (fun u _ => ?_) fun _ _ => rfl).trans
    (step2.congr (fun u _ => ?_) fun u _ => ?_)
  · simp only [glue, parallel]
    split_ifs <;> simp [hc, hwc]
  · simp only [glue]
    split_ifs <;> simp [hv.homotopy_zero]
  · simp only [glue, raisedLoop]
    split_ifs <;> simp [hv.homotopy_one, hwc, hc]

/-- The raised loop slides up to the top of the compressed square. -/
theorem isLoopHtpy_raised_top :
    IsLoopHtpy R (freeSet K R k X W v n) (raisedLoop K Q C hv R) (topLoop K R γ) := by
  have hR := h.pos
  have hR' := h.lt_half
  have hRR : R / 2 < 1 - R / 2 := by linarith
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h1' : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hτ : Continuous smoothTransition := smoothTransition.continuous
  obtain ⟨hA, hB, -⟩ := hv.level_mem h01
  obtain ⟨hcA, hcB⟩ := h.parallelClock_ends hv h01
  obtain ⟨hbm, hb0, hb1⟩ := h.bandClock_mem
  have hbt : Continuous fun p : ℝ × ℝ => bandClock R p.2 := by unfold bandClock; fun_prop
  have hbl : Continuous fun p : ℝ × ℝ => bandLevel hv R (1, p.2) := by
    unfold bandLevel levelA levelB; fun_prop
  have hpc : Continuous fun p : ℝ × ℝ => parallelClock hv R (1, p.2) := by
    unfold parallelClock wallClock; fun_prop
  set c : ℝ := R / 16 with hc
  have eqA : (1 - R / 2 - R / 2) / (1 - R) = 1 := by
    rw [show 1 - R / 2 - R / 2 = 1 - R by ring, div_self (by linarith)]
  have hbl1 : bandLevel hv R (1, 1 - R / 2) = levelA hv 1 := by rw [bandLevel, eqA]; ring
  have hbl0 : bandLevel hv R (1, R / 2) = levelB hv 1 := by simp [bandLevel]
  have hcR : R / 2 + c ∈ Icc 0 R := ⟨by positivity, by linarith⟩
  set wc : ℝ → ℝ := fun u => parallelClock hv R (1, u) with hwc
  have hwcm : ∀ u, wc u ∈ Icc hv.uA hv.uB := fun u => by
    simpa [hwc] using hv.parallelClock_mem (R := R) h01 u
  have hwcA : wc (1 - R / 2) = hv.uA := by simpa [hwc] using hcA
  have hwcB : wc 1 = hv.uB := by simpa [hwc] using hcB
  have hband : ContinuousOn (fun p : ℝ × ℝ => C (1, Q (bandClock R p.2, bandLevel hv R (1, p.2))))
      (Icc 0 1 ×ˢ Icc (R / 2) (1 - R / 2)) :=
    h.C_cont.comp (continuousOn_const.prodMk (h.Q_cont.comp (hbt.prodMk hbl).continuousOn
      fun p hp => ⟨hbm _ hp.2, (h.bandLevel_mem hv (p := (1, p.2)) ⟨h01, hp.2⟩).1⟩))
      fun p _ => ⟨h01, mem_univ _⟩
  set tl : ℝ × ℝ → ℝ := fun p => (1 - p.1) * hv.time (wc p.2) + p.1 * arcTime R p.2 with htl
  have htlm : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (1 - R / 2) 1, tl p ∈ Ioo (0 : ℝ) 3 := fun p hp =>
    convex_Ioo 0 3 (hv.time_mem _ (hwcm p.2))
      ⟨by linarith [(h.arcTime_mem hp.2).1], by linarith [(h.arcTime_mem hp.2).2]⟩
      (by linarith [hp.1.2]) hp.1.1 (by ring)
  have htlc : Continuous tl := by
    have : Continuous fun p : ℝ × ℝ => hv.time (wc p.2) := hv.continuous_time.comp hpc
    simp only [htl, arcTime]
    fun_prop
  have hlev' : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (R / 2) (1 - R / 2),
      (1 - p.1) * bandLevel hv R (1, p.2) + p.1 * 1 ∈ Ioc (0 : ℝ) 1 := fun p hp => by
    obtain ⟨hm, hpos⟩ := h.bandLevel_mem hv (p := (1, p.2)) ⟨h01, hp.2⟩
    exact convex_Ioc 0 1 ⟨hpos one_pos, hm.2⟩ ⟨one_pos, le_rfl⟩ (by linarith [hp.1.2]) hp.1.1
      (by ring)
  have hsA : hv.time hv.uA = levelA hv 1 := by rw [hv.time_A, levelA, one_mul]
  have hsB : hv.time hv.uB = 3 - levelB hv 1 := by
    rw [hv.time_B, levelB, one_mul, show hv.uB - ((n : ℝ) - 1) = 1 - ((n : ℝ) - hv.uB) by ring]
  have step3 := isLoopHtpy_glue (A := freeSet K R k X W v n) hRR hR
    (fc := fun p => C (1, Q (bandClock R p.2, (1 - p.1) * bandLevel hv R (1, p.2) + p.1 * 1)))
    (fw := fun p => K (R / 2 + c, γ (tl p)))
    (h.C_cont.comp (continuousOn_const.prodMk (h.Q_cont.comp (hbt.prodMk
      (((continuous_const.sub continuous_fst).mul hbl).add
        (continuous_fst.mul continuous_const))).continuousOn
      fun p hp => ⟨hbm _ hp.2, Ioc_subset_Icc_self (hlev' p hp)⟩))
      fun p _ => ⟨h01, mem_univ _⟩)
    (h.K_cont.comp (continuousOn_const.prodMk (h.γ_cont.comp htlc.continuousOn
      fun p hp => Ioo_subset_Icc_self (htlm p hp))) fun p _ => ⟨hcR, mem_univ _⟩)
    (fun l hl => by
      have hm : (1 - l) * levelA hv 1 + l * 1 ∈ Icc (0 : ℝ) 1 :=
        convex_Icc 0 1 hA ⟨zero_le_one, le_rfl⟩ (by linarith [hl.2]) hl.1 (by ring)
      simp only [htl, arcTime, hwcA, hb1, hbl1, hsA, sub_self, zero_div, add_zero]
      rw [(h.C_Q_ends h01 hm).1, one_mul])
    (fun l hl => by
      have hm : (1 - l) * levelB hv 1 + l * 1 ∈ Icc (0 : ℝ) 1 :=
        convex_Icc 0 1 hB ⟨zero_le_one, le_rfl⟩ (by linarith [hl.2]) hl.1 (by ring)
      simp only [htl, arcTime, hwcB, hb0, hbl0, hsB, sub_sub_cancel,
        div_self (show R / 2 ≠ 0 by positivity)]
      rw [(h.C_Q_ends h01 hm).2.1, one_mul,
        show (1 - l) * (3 - levelB hv 1) + l * (1 + 1) = 3 - ((1 - l) * levelB hv 1 + l * 1) by
          ring])
    (fun p hp => h.Q_mem_freeSet hv h1' (hbm _ hp.2) (hlev' p hp))
    (fun p hp => h.K_arc_mem_freeSet hv ⟨by linarith, by linarith⟩ (htlm p hp))
  refine step3.congr (fun u _ => ?_) fun u hu => ?_
  · simp only [glue, raisedLoop]
    split_ifs <;> simp [htl, hwc, hc]
  · simp only [glue, topLoop]
    split_ifs with h1
    · simp only [sub_self, zero_mul, zero_add, mul_one]
      rw [(h.C_Q_ends h01 (hbm u ⟨hu.1, h1⟩)).2.2, one_mul]
    · simp [htl, hc]

/-- The deformation of the first parallel to a constant: the loop inside the top contracts. -/
theorem isLoopHtpy_parallel :
    IsLoopHtpy R (freeSet K R k X W v n) (fun u => parallel K Q C hv R (1, u))
      fun _ => K (R / 2 + R / 16, γ 2) := by
  have hR := h.pos
  have hR' := h.lt_half
  obtain ⟨hbm, hb0, hb1⟩ := h.bandClock_mem
  have hcR : R / 2 + R / 16 ∈ Ico (R / 2) R := ⟨by linarith, by linarith⟩
  have hcR' : R / 2 + R / 16 ∈ Icc 0 R := ⟨by linarith, by linarith⟩
  have hfc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (R / 2) (1 - R / 2),
      (1 - p.1) * (2 - bandClock R p.2) + p.1 * 2 ∈ Icc (1 : ℝ) 2 := fun p hp =>
    convex_Icc 1 2 ⟨by linarith [(hbm _ hp.2).2], by linarith [(hbm _ hp.2).1]⟩
      ⟨one_le_two, le_rfl⟩ (by linarith [hp.1.2]) hp.1.1 (by ring)
  have hfw : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (1 - R / 2) 1,
      (1 - p.1) * arcTime R p.2 + p.1 * 2 ∈ Icc (1 : ℝ) 2 := fun p hp =>
    convex_Icc 1 2 (h.arcTime_mem hp.2) ⟨one_le_two, le_rfl⟩ (by linarith [hp.1.2]) hp.1.1 (by ring)
  have step4 := isLoopHtpy_glue (A := freeSet K R k X W v n) (show R / 2 < 1 - R / 2 by linarith)
    hR (fc := fun p => K (R / 2 + R / 16, γ ((1 - p.1) * (2 - bandClock R p.2) + p.1 * 2)))
    (fw := fun p => K (R / 2 + R / 16, γ ((1 - p.1) * arcTime R p.2 + p.1 * 2)))
    (h.K_cont.comp (continuousOn_const.prodMk (h.γ_cont.comp
      (by unfold bandClock; fun_prop) fun p hp =>
        ⟨by linarith [(hfc p hp).1], by linarith [(hfc p hp).2]⟩)) fun p _ => ⟨hcR', mem_univ _⟩)
    (h.K_cont.comp (continuousOn_const.prodMk (h.γ_cont.comp
      (by unfold arcTime; fun_prop) fun p hp =>
        ⟨by linarith [(hfw p hp).1], by linarith [(hfw p hp).2]⟩)) fun p _ => ⟨hcR', mem_univ _⟩)
    (fun l _ => by simp only [hb1, arcTime, sub_self, zero_div, add_zero]; norm_num)
    (fun l _ => by
      simp only [hb0, arcTime, sub_sub_cancel, div_self (show R / 2 ≠ 0 by positivity), sub_zero]
      norm_num)
    (fun p hp => h.K_arc_mem_freeSet hv hcR
      ⟨by linarith [(hfc p hp).1], by linarith [(hfc p hp).2]⟩)
    (fun p hp => h.K_arc_mem_freeSet hv hcR
      ⟨by linarith [(hfw p hp).1], by linarith [(hfw p hp).2]⟩)
  refine (h.isLoopHtpy_parallel_raised hv).trans ((h.isLoopHtpy_raised_top hv).trans
    (step4.congr (fun u _ => ?_) fun u _ => ?_))
  · simp only [glue, topLoop]
    split_ifs <;> simp
  · simp only [glue]
    split_ifs <;> simp

/-- **The null loop.**  The knot through the core and the polygon bounds a map of the disc whose
open part misses the knot and the segments below it, which misses `X`, and which starts straight
above the moving part of the polygon. -/
theorem exists_nullDisc :
    ∃ G : ℂ → M, ContinuousOn G (Metric.closedBall 0 1) ∧
      (∀ t : ℝ, G (Complex.exp ((2 * π * t : ℝ) * Complex.I)) =
        knot K R k v n h.period_pos (R / 2 + t * period R)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, G z ∈ W ∧ G z ∉ X) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        G z ∉ range (knot K R k v n h.period_pos) ∧ G z ∉ shadowSet K R v n) ∧
      ∀ u₁ u₂, 0 < wallClock R n u₁ → wallClock R n u₂ < n → ∃ η ∈ Ioo (0 : ℝ) 1,
        ∀ s ∈ Icc 0 η, ∀ t ∈ Icc (0 : ℝ) 1, R / 2 + t * period R ∈ Icc u₁ u₂ →
          G (discPoint (s, t)) = K (wallDepth R n (R / 2 + t * period R) + s * (R / 8),
            wallPos R v n (R / 2 + t * period R)) := by
  have hR := h.pos
  have hR' := h.lt_half
  have hT := h.period_pos
  have h1 : R / 2 + period R = 1 := by rw [period]; ring
  obtain ⟨hc, hper⟩ := h.continuousOn_parallel hv
  obtain ⟨H', hc', h0', h1', hper', hA'⟩ := h.isLoopHtpy_parallel hv
  have hcat := continuousOn_halves isClosed_Icc hc hc' fun u hu => (h0' u hu).symm
  set aff : ℝ → ℝ := fun t => R / 2 + t * period R with haff
  have haffm : ∀ t ∈ Icc (0 : ℝ) 1, aff t ∈ Icc (R / 2) 1 := fun t ht =>
    ⟨by simp only [haff]; nlinarith [ht.1], by simp only [haff]; nlinarith [ht.2]⟩
  set H : ℝ × ℝ → M := fun p =>
    if p.1 ≤ 1 / 2 then parallel K Q C hv R (2 * p.1, aff p.2)
    else H' (2 * p.1 - 1, aff p.2) with hH
  have hHc : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) :=
    hcat.comp (f := fun p : ℝ × ℝ => (p.1, aff p.2)) (by simp only [haff]; fun_prop)
      fun p hp => ⟨hp.1, haffm _ hp.2⟩
  obtain ⟨G, hGc, hGd, hGz⟩ := exists_disc_of_homotopy hHc (fun s hs => by
      simp only [hH, haff, zero_mul, add_zero, one_mul, h1]
      split_ifs with hle
      · exact hper _ ⟨by linarith [hs.1], by linarith⟩
      · exact hper' _ ⟨by linarith, by linarith [hs.2]⟩)
    fun t ht => by
      simp only [hH, show ¬(1 : ℝ) ≤ 1 / 2 by norm_num, if_false]
      norm_num
      rw [h1' _ (haffm t ht), h1' _ (haffm 0 ⟨le_rfl, zero_le_one⟩)]
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = knot K R k v n hT (aff t) := fun t ht => by
    simp [hH, h.parallel_zero hv (haffm t ht)]
  have hfree : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      H (s, t) ∈ freeSet K R k X W v n := fun s hs t ht => by
    simp only [hH]
    split_ifs with hle
    · exact h.parallel_mem_freeSet hv ⟨⟨by linarith [hs.1], by linarith⟩, haffm t ht⟩
    · exact hA' ⟨⟨by linarith, by linarith [hs.2]⟩, haffm t ht⟩
  -- the knot lies in the part that is not free
  have hgbad : ∀ u, knot K R k v n hT u ∈ W \ X ∧
      knot K R k v n hT u ∈ X ∪ k '' Icc 0 1 ∪ shadowSet K R v n := fun u => by
    rw [show knot K R k v n hT u = knotTurn K R k v n (toIcoMod hT (R / 2) u) from rfl]
    set y := toIcoMod hT (R / 2) u
    have hy : y ∈ Icc (R / 2) 1 := by
      have := toIcoMod_mem_Ico hT (R / 2) u
      exact ⟨this.1, by linarith [this.2]⟩
    rcases le_or_gt y (1 - R / 2) with hle | hlt
    · rw [knotTurn_eq_core (by linarith)]
      exact ⟨⟨h.k_mem y ⟨by linarith [hy.1], by linarith⟩,
        h.k_avoid y ⟨by linarith [hy.1], hy.2⟩⟩,
        Or.inl (Or.inr ⟨y, ⟨by linarith [hy.1], hy.2⟩, rfl⟩)⟩
    · have hdom := h.wallDom hv (u := y) ⟨by linarith, by linarith [hy.2]⟩
      rw [h.knotTurn_eq_wallCurve hv (by linarith)]
      exact ⟨⟨h.K_mem _ ⟨hdom.1.1, hdom.1.2.le⟩ _, fun hX => hv.avoid _
        ((h.X_straight _ (Ioo_subset_Icc_self hdom.1) _).1 hX)⟩,
        Or.inr ⟨y, ⟨hlt.le, hy.2⟩, _, ⟨by linarith [hdom.1.1], le_rfl⟩, rfl⟩⟩
  refine ⟨G, hGc, fun t => ?_, fun z hz => ?_, fun z hz => ?_, fun u₁ u₂ hu₁ hu₂ => ?_⟩
  · have hf := Int.fract_nonneg t
    have he : Complex.exp ((2 * π * t : ℝ) * Complex.I) = discPoint (0, Int.fract t) := by
      rw [discPoint, sub_zero, Complex.ofReal_one, one_mul, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨⌊t⌋, ?_⟩
      rw [Int.fract]
      push_cast
      ring
    rw [he, hGd 0 ⟨le_rfl, zero_le_one⟩ _ ⟨hf, (Int.fract_lt_one t).le⟩,
      hg _ ⟨hf, (Int.fract_lt_one t).le⟩, knot,
      ← (periodic_periodicExt _ hT _).sub_int_mul_eq ⌊t⌋ (x := R / 2 + t * period R)]
    congr 1
    simp only [haff, Int.fract]
    ring
  · obtain ⟨t, ht, he⟩ := hGz z
    rw [he]
    rw [mem_closedBall_zero_iff] at hz
    rcases hz.eq_or_lt with h' | h'
    · rw [h', sub_self, hg t ht]
      exact ⟨(hgbad _).1.1, (hgbad _).1.2⟩
    · obtain ⟨hW, hn⟩ := hfree (1 - ‖z‖) ⟨by linarith, by linarith [norm_nonneg z]⟩ t ht
      exact ⟨hW, fun hX => hn (Or.inl (Or.inl hX))⟩
  · obtain ⟨t, ht, he⟩ := hGz z
    rw [he]
    rw [mem_ball_zero_iff] at hz
    obtain ⟨-, hn⟩ := hfree (1 - ‖z‖) ⟨by linarith, by linarith [norm_nonneg z]⟩ t ht
    exact ⟨fun ⟨u, hu⟩ => hn (hu ▸ (hgbad u).2), fun hs => hn (Or.inr hs)⟩
  · obtain ⟨hA0, hA1⟩ := hv.uA_mem
    obtain ⟨hB0, hB1⟩ := hv.uB_mem
    refine ⟨min (1 / 2) (min (wallClock R n u₁ / 2) (((n : ℝ) - wallClock R n u₂) / 2)),
      ⟨lt_min (by norm_num) (lt_min (by linarith) (by linarith)),
        (min_le_left _ _).trans_lt (by norm_num)⟩, fun s hs t ht hu => ?_⟩
    have hs1 := hs.2.trans (min_le_left _ _)
    have hs2 := hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hs3 := hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [hGd s ⟨hs.1, by linarith⟩ t ht]
    simp only [hH, if_pos hs1]
    set u := R / 2 + t * period R
    have hm := (h.wallClock_strictMono hv).monotone
    have c1 : 2 * s * hv.uA ≤ wallClock R n u := by nlinarith [hs.1, hm hu.1]
    have c2 : wallClock R n u ≤ (n : ℝ) - 2 * s * ((n : ℝ) - hv.uB) := by
      nlinarith [hs.1, hm hu.2]
    have hgt : ¬u ≤ 1 - R / 2 := fun hle => by
      obtain ⟨-, -, h3⟩ := h.wall_before hv (show u ≤ 1 - 5 * R / 16 by linarith)
      linarith [hm hu.1]
    rw [parallel, glue, if_neg hgt, parallelClock]
    simp only
    rw [min_eq_left c2, max_eq_right c1, wallPos, show 2 * s * (R / 16) = s * (R / 8) by ring]

end WallBand

end Skein.MarkedBridge.NullLoop
