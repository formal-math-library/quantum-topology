/-
Every crossingless pairing and every number of loops come from a curve in the disc.
-/
import Canon.BarNatan.Cobordism
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Chords
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Value
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Curves in the disc with given arcs and loops

Let `k` points on the unit circle be numbered counterclockwise.  For every crossingless pairing of
them the chords between the paired points are disjoint.  Together with concentric circles around a
point off the chords they form a smooth curve in the disc, transverse to the circle, with this
pairing and with any finite number of loops.

## Main results

* `ComparisonTheorems.WehrliEmbedded.pieces_iUnion`: the components of a finite disjoint union.
* `ComparisonTheorems.WehrliEmbedded.exists_isSmoothing`: the curve.
* `ComparisonTheorems.WehrliEmbedded.side_exp_pos`: points at increasing angles are numbered
  counterclockwise.
-/

open Set Metric Function FurtherNotions BarNatan BarNatan.CylinderCobordism

namespace ComparisonTheorems.WehrliEmbedded

/-- The components of the union of finitely many disjoint closed connected sets are these sets. -/
theorem pieces_iUnion {E ι : Type*} [TopologicalSpace E] [Finite ι] {K : ι → Set E}
    (hc : ∀ i, IsClosed (K i)) (hK : ∀ i, IsConnected (K i)) (hd : Pairwise (Disjoint on K)) :
    pieces (⋃ i, K i) = range K := by
  have key : ∀ i, ∀ x ∈ K i, connectedComponentIn (⋃ j, K j) x = K i := fun i x hx => by
    have h1 : ⋃ j, K j = K i ∪ ⋃ j : {j // j ≠ i}, K j := by
      ext y
      simp only [mem_iUnion, mem_union, Subtype.exists, exists_prop]
      constructor
      · rintro ⟨j, hj⟩
        rcases eq_or_ne j i with rfl | h
        · exact Or.inl hj
        · exact Or.inr ⟨j, h, hj⟩
      · rintro (h | ⟨j, -, hj⟩)
        exacts [⟨i, h⟩, ⟨j, hj⟩]
    rw [h1, connectedComponentIn_union_left (hc i)
      (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hc j)
      (disjoint_iUnion_right.2 fun j => hd j.2.symm) hx]
    exact (connectedComponentIn_subset _ _).antisymm
      ((hK i).isPreconnected.subset_connectedComponentIn hx Subset.rfl)
  ext L
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨i, (key i x hi).symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := (hK i).nonempty
    exact ⟨x, mem_iUnion.2 ⟨i, hx⟩, key i x hx⟩

variable {k : ℕ} {p : Fin k → ℂ}

/-- The ends of one arc of a crossingless pairing lie on one side of the chord of another one. -/
theorem side_mul_side_pos (h : ∀ i j l, i < j → j < l → 0 < side (p i) (p j) (p l))
    (S : Smoothing k) {i j : Fin k} (hi : i < S.pair i) (hj : j < S.pair j) (hij : i ≠ j) :
    0 < side (p i) (p (S.pair i)) (p j) * side (p i) (p (S.pair i)) (p (S.pair j)) := by
  have hin : ∀ l, i < l → l < S.pair i → side (p i) (p (S.pair i)) (p l) < 0 := fun l h1 h2 => by
    rw [side_swap, neg_lt_zero]
    exact h _ _ _ h1 h2
  have hlo : ∀ l, l < i → 0 < side (p i) (p (S.pair i)) (p l) := fun l h1 => by
    rw [side_rotate]
    exact h _ _ _ h1 hi
  have hhi : ∀ l, S.pair i < l → 0 < side (p i) (p (S.pair i)) (p l) := fun l h1 => h _ _ _ hi h1
  rcases lt_or_gt_of_ne hij with h1 | h1
  · have h2 : j ≠ S.pair i := fun e => by
      rw [e, S.pair_pair] at hj
      exact lt_asymm hj (e ▸ h1)
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · exact mul_pos_of_neg_of_neg (hin j h1 h3) (hin _ (h1.trans hj) (S.noncrossing i j h1 h3))
    · exact mul_pos (hhi j h3) (hhi _ (h3.trans hj))
  · refine mul_pos (hlo j h1) ?_
    have h2 : S.pair j ≠ i := fun e => by
      have h3 := congrArg S.pair e
      rw [S.pair_pair] at h3
      exact lt_asymm hi (h3 ▸ h1)
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · exact hlo _ h3
    · exact hhi _ (S.noncrossing j i h1 h3)

/-- A segment is compact. -/
theorem isCompact_segment (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- A segment is connected. -/
theorem isConnected_segment (a b : ℂ) : IsConnected (segment ℝ a b) :=
  ⟨⟨a, left_mem_segment ℝ a b⟩, (convex_segment a b).isPreconnected⟩

/-- There is room for a small disc off finitely many segments. -/
theorem exists_closedBall_subset {ι : Type*} [Finite ι] (a b : ι → ℂ) :
    ∃ (w : ℂ) (r : ℝ), 0 < r ∧ closedBall w r ⊆ ball 0 1 ∧
      ∀ i, Disjoint (closedBall w r) (segment ℝ (a i) (b i)) := by
  have hd : ∀ i, Dense (segment ℝ (a i) (b i))ᶜ := fun i => by
    have h1 : ContDiff ℝ 1 fun t : ℝ => (1 - t) • a i + t • b i := by fun_prop
    refine (h1.dense_compl_range_of_finrank_lt_finrank ?_).mono (compl_subset_compl.2 ?_)
    · rw [Module.finrank_self, Complex.finrank_real_complex]
      exact one_lt_two
    · rw [segment_eq_image]
      exact image_subset_range _ _
  have ho : ∀ i, IsOpen (segment ℝ (a i) (b i))ᶜ := fun i =>
    (isCompact_segment _ _).isClosed.isOpen_compl
  obtain ⟨w, hw, hw'⟩ := (dense_iInter_of_isOpen ho hd).inter_open_nonempty (ball 0 1) isOpen_ball
    ⟨0, mem_ball_self one_pos⟩
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.1
    ((isOpen_ball.inter (isOpen_iInter_of_finite ho)).mem_nhds ⟨hw, hw'⟩)
  exact ⟨w, r, hr, hr'.trans inter_subset_left, fun i => disjoint_left.2 fun z hz =>
    mem_iInter.1 (hr' hz).2 i⟩

/-- **Curves in the disc with given arcs and loops.**  Let `k` points on the unit circle be numbered
counterclockwise, and let `S` be a crossingless pairing of them with finitely many loops.  There is
a curve in the disc which consists of the chords between the paired points and of one circle inside
the disc for each loop. -/
theorem exists_isSmoothing (hp : ∀ i, ‖p i‖ = 1) (hinj : Injective p)
    (h : ∀ i j l, i < j → j < l → 0 < side (p i) (p j) (p l)) (S : Smoothing k) :
    ∃ (T : Set ℂ) (c : S.Loop → Set ℂ), IsSmoothing (range p) T ∧ Injective c ∧
      (∀ l, c l ⊆ ball 0 1 ∧ ∃ (w : ℂ) (r : ℝ), 0 < r ∧ c l = sphere w r) ∧
      pieces T = range (fun i => segment ℝ (p i) (p (S.pair i))) ∪ range c := by
  obtain ⟨w, r, hr, hr1, hrs⟩ := exists_closedBall_subset p fun i => p (S.pair i)
  set ρ : S.Loop → ℝ := fun l => r / ((Fintype.equivFin S.Loop l : ℕ) + 1)
  have hρ : ∀ l, 0 < ρ l := fun l => div_pos hr (Nat.cast_add_one_pos _)
  have hρr : ∀ l, ρ l ≤ r := fun l => div_le_self hr.le (by simp)
  have hρi : Injective ρ := fun l l' hl => by
    have h1 := mul_left_cancel₀ hr.ne' ((div_eq_div_iff (Nat.cast_add_one_pos _).ne'
      (Nat.cast_add_one_pos _).ne').1 hl)
    exact (Fintype.equivFin S.Loop).injective
      (Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h1)).symm)
  set c : S.Loop → Set ℂ := fun l => sphere w (ρ l)
  have hcr : ∀ l, c l ⊆ closedBall w r := fun l =>
    sphere_subset_closedBall.trans (closedBall_subset_closedBall (hρr l))
  have hcd : ∀ l l', l ≠ l' → Disjoint (c l) (c l') := fun l l' hl =>
    disjoint_left.2 fun z hz hz' => hl (hρi ((mem_sphere.1 hz).symm.trans (mem_sphere.1 hz')))
  have hcc : ∀ l, IsConnected (c l) := fun l => isConnected_sphere (by simp) w (hρ l).le
  set K : {i // i < S.pair i} ⊕ S.Loop → Set ℂ :=
    Sum.elim (fun i => segment ℝ (p i) (p (S.pair i))) c
  have hKc : ∀ x, IsCompact (K x) := by
    rintro (i | l)
    exacts [isCompact_segment _ _, isCompact_sphere _ _]
  have hKn : ∀ x, IsConnected (K x) := by
    rintro (i | l)
    exacts [isConnected_segment _ _, hcc l]
  have hKd : Pairwise (Disjoint on K) := by
    rintro (i | l) (j | l') hij
    · exact disjoint_segment
        (side_mul_side_pos h S i.2 j.2 fun e => hij (congrArg _ (Subtype.ext e)))
    · exact ((hrs i).mono_left (hcr l')).symm
    · exact (hrs j).mono_left (hcr l)
    · exact hcd l l' fun e => hij (congrArg _ e)
  have hends : ∀ i, p i ≠ p (S.pair i) := fun i e => S.pair_ne i (hinj e).symm
  refine ⟨⋃ x, K x, c, ⟨finite_range p, isCompact_iUnion hKc, iUnion_subset ?_,
    isNeatCurve_iUnion (fun x => (hKc x).isClosed) hKd ?_, ?_⟩, fun l l' hl => ?_,
    fun l => ⟨(hcr l).trans hr1, w, ρ l, hρ l, rfl⟩, ?_⟩
  · rintro (i | l)
    · exact (convex_closedBall (0 : ℂ) 1).segment_subset (mem_closedBall_zero_iff.2 (hp _).le)
        (mem_closedBall_zero_iff.2 (hp _).le)
    · exact ((hcr l).trans hr1).trans ball_subset_closedBall
  · rintro (i | l)
    · exact isNeatCurve_segment (hp _) (hp _) (hends i)
    · exact isNeatCurve_sphere (hρ l) ((hcr l).trans hr1)
  · ext z
    constructor
    · rintro ⟨hz, hz1⟩
      obtain ⟨i | l, hi⟩ := mem_iUnion.1 hz
      · by_contra hne
        have h1 : z ∈ ball (0 : ℂ) 1 := openSegment_subset_ball_of_ne
          (mem_closedBall_zero_iff.2 (hp _).le) (mem_closedBall_zero_iff.2 (hp _).le) (hends i)
          (mem_openSegment_of_ne_left_right (fun e => hne ⟨_, e⟩) (fun e => hne ⟨_, e⟩) hi)
        exact (mem_ball.1 h1).ne (mem_sphere.1 hz1)
      · exact absurd (mem_sphere.1 hz1) (mem_ball.1 (hr1 (hcr l hi))).ne
    · rintro ⟨i, rfl⟩
      refine ⟨mem_iUnion.2 ?_, mem_sphere_zero_iff_norm.2 (hp i)⟩
      rcases lt_or_gt_of_ne (S.pair_ne i) with h1 | h1
      · refine ⟨Sum.inl ⟨S.pair i, by rwa [S.pair_pair]⟩, ?_⟩
        show p i ∈ segment ℝ (p (S.pair i)) (p (S.pair (S.pair i)))
        rw [S.pair_pair]
        exact right_mem_segment ℝ _ _
      · exact ⟨Sum.inl ⟨i, h1⟩, left_mem_segment ℝ _ _⟩
  · by_contra hne
    obtain ⟨x, hx⟩ := (hcc l).nonempty
    exact (hcd l l' hne).le_bot ⟨hx, hl ▸ hx⟩
  · rw [pieces_iUnion (fun x => (hKc x).isClosed) hKn hKd, Sum.elim_range]
    congr 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      rcases lt_or_gt_of_ne (S.pair_ne i) with h1 | h1
      · refine ⟨⟨S.pair i, by rwa [S.pair_pair]⟩, ?_⟩
        dsimp only
        rw [S.pair_pair, segment_symm]
      · exact ⟨⟨i, h1⟩, rfl⟩

/-- Points of the unit circle at increasing angles within one turn are numbered counterclockwise. -/
theorem side_exp_pos {a b c : ℝ} (hab : a < b) (hbc : b < c) (hca : c < a + 2 * Real.pi) :
    0 < side (Complex.exp (a * Complex.I)) (Complex.exp (b * Complex.I))
      (Complex.exp (c * Complex.I)) := by
  set x := (b - a) / 2 with hx
  set y := (c - b) / 2 with hy
  have hx0 : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hy0 : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hxy : 0 < Real.sin (x + y) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have key : side (Complex.exp (a * Complex.I)) (Complex.exp (b * Complex.I))
      (Complex.exp (c * Complex.I)) = 4 * Real.sin x * Real.sin y * Real.sin (x + y) := by
    have h1 : side (Complex.exp (a * Complex.I)) (Complex.exp (b * Complex.I))
        (Complex.exp (c * Complex.I)) = Real.sin (2 * y) + Real.sin (2 * x) -
          Real.sin (2 * (x + y)) := by
      rw [show 2 * y = c - b by linarith, show 2 * x = b - a by linarith,
        show 2 * (x + y) = c - a by linarith]
      simp only [side_eq, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_sub]
      ring
    rw [h1]
    simp only [Real.sin_two_mul, Real.sin_add, Real.cos_add]
    linear_combination -2 * Real.sin y * Real.cos y * Real.sin_sq_add_cos_sq x -
      2 * Real.sin x * Real.cos x * Real.sin_sq_add_cos_sq y
  rw [key]
  positivity

end ComparisonTheorems.WehrliEmbedded
