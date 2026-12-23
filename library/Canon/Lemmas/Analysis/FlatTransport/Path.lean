/-
Transport of a flat algebra-valued one-form along continuous paths, and its homotopy invariance.
-/
import Canon.Lemmas.Analysis.FlatTransport.Basic

/-!
# Transport of a flat form along continuous paths

Inside an open convex set where `ω` is flat, the series of the iterated integrals along a curve
depends only on its end points: it is the series `FlatTransport.seg` of the straight segment.
A continuous path in an open set has a transport, the product of the series of the segments of a
fine uniform subdivision.  It does not depend on the subdivision, it is unchanged by homotopies
with fixed end points, it turns a path followed by another into the product, and along a piecewise
smooth curve it is the series of the iterated integrals.

## Main results

* `FlatTransport.seg_mul_seg`: composition of segments in a convex set.
* `FlatTransport.transport_eq_polyProd`: independence of the subdivision.
* `FlatTransport.transport_eq_of_homotopy`: homotopy invariance.
* `FlatTransport.transport_eq_mul`: multiplicativity.
* `FlatTransport.IsCurve.transport_eq_series`: agreement with the iterated integrals.
-/

open Set MeasureTheory Metric

noncomputable section

namespace FlatTransport

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedRing B] [NormedAlgebra ℂ B]

/-- A straight segment is a curve. -/
lemma isCurve_lineMap (p q : E) : IsCurve (fun t : ℝ => AffineMap.lineMap p q t) 0 1 := by
  refine ⟨zero_le_one, AffineMap.lineMap_continuous.continuousOn, ⟨∅, countable_empty,
    fun t _ => AffineMap.hasDerivAt_lineMap.differentiableAt⟩, ?_⟩
  rw [show deriv (fun t : ℝ => AffineMap.lineMap p q t) = fun _ => q - p from
    funext fun t => AffineMap.hasDerivAt_lineMap.deriv]
  exact intervalIntegrable_const

/-- The series of the iterated integrals along the straight segment from `p` to `q`. -/
def seg (ω : E → E →L[ℂ] B) (p q : E) : PowerSeries B :=
  series ω (fun t : ℝ => AffineMap.lineMap p q t) 0 1

/-- The series of a segment of length zero is one. -/
@[simp]
lemma seg_self (ω : E → E →L[ℂ] B) (p : E) : seg ω p p = 1 := by
  refine PowerSeries.ext fun k => ?_
  cases k with
  | zero => simp [seg]
  | succ k => simp [seg, coef_succ]

variable [CompleteSpace B] {ω : E → E →L[ℂ] B} {X U : Set E}

/-- In a convex set a potential is multiplied by the series of the segment. -/
lemma IsPotential.eq_mul_seg {F : E → PowerSeries B} (hF : IsPotential ω F U)
    (hω : ContinuousOn ω U) (hU : Convex ℝ U) {p q : E} (hp : p ∈ U) (hq : q ∈ U) :
    F q = F p * seg ω p q := by
  simpa [seg] using hF.eq_mul_series hω (isCurve_lineMap p q) fun t ht => hU.lineMap_mem hp hq ht

variable (hflat : IsFlat ω X) (hUo : IsOpen U) (hUc : Convex ℝ U) (hUX : U ⊆ X)
include hflat hUo hUc hUX

/-- In a convex set where the form is flat the series of segments compose. -/
theorem seg_mul_seg {p q r : E} (hp : p ∈ U) (hq : q ∈ U) (hr : r ∈ U) :
    seg ω p q * seg ω q r = seg ω p r := by
  obtain ⟨F, hF, hFp⟩ := hflat.exists_isPotential hUo hUc hUX p
  have hω := hflat.continuousOn.mono hUX
  have h1 := hF.eq_mul_seg hω hUc hp hq
  have h2 := hF.eq_mul_seg hω hUc hq hr
  have h3 := hF.eq_mul_seg hω hUc hp hr
  rw [hFp, one_mul] at h1 h3
  rw [← h3, h2, h1]

/-- In a convex set where the form is flat the series of a curve is that of the segment between
its end points. -/
theorem IsCurve.series_eq_seg {c : ℝ → E} {a b : ℝ} (h : IsCurve c a b)
    (hcU : MapsTo c (Icc a b) U) : series ω c a b = seg ω (c a) (c b) := by
  obtain ⟨F, hF, hFp⟩ := hflat.exists_isPotential hUo hUc hUX (c a)
  have hω := hflat.continuousOn.mono hUX
  have h1 := hF.eq_mul_series hω h hcU
  have h2 := hF.eq_mul_seg hω hUc (hcU (left_mem_Icc.2 h.le)) (hcU (right_mem_Icc.2 h.le))
  rw [hFp, one_mul] at h1 h2
  rw [← h1, ← h2]

omit hflat hUo hUc hUX

/-- The product of the series of the first `m` sides of a polygon. -/
def polyProd (ω : E → E →L[ℂ] B) (z : ℕ → E) : ℕ → PowerSeries B
  | 0 => 1
  | m + 1 => polyProd ω z m * seg ω (z m) (z (m + 1))

/-- The values of `f` at the points `i / N`. -/
def sample (f : ℝ → E) (N i : ℕ) : E :=
  f ((i : ℝ) / N)

/-- Every interval of the uniform subdivision of `[0, 1]` into `N` intervals is mapped by `f` into
an open convex subset of `X`. -/
def IsFine (X : Set E) (f : ℝ → E) (N : ℕ) : Prop :=
  0 < N ∧ ∀ i < N, ∃ U : Set E, IsOpen U ∧ Convex ℝ U ∧ U ⊆ X ∧
    MapsTo f (Icc ((i : ℝ) / N) ((i + 1 : ℕ) / N)) U

omit [CompleteSpace B] in
/-- A continuous family of points of an open set lies locally in balls of a fixed radius inside
the set. -/
lemma exists_dist_ball_subset (hX : IsOpen X) {α : Type*} [PseudoMetricSpace α] {s : Set α}
    (hs : IsCompact s) {f : α → E} (hf : ContinuousOn f s) (hfX : MapsTo f s X) :
    ∃ η > 0, ∀ a ∈ s, ∃ U : Set E, IsOpen U ∧ Convex ℝ U ∧ U ⊆ X ∧
      ∀ b ∈ s, dist b a < η → f b ∈ U := by
  obtain ⟨δ, hδ, hsub⟩ := (hs.image_of_continuousOn hf).exists_thickening_subset_open hX
    hfX.image_subset
  obtain ⟨η, hη, h⟩ := uniformContinuousOn_iff.1 (hs.uniformContinuousOn_of_continuous hf) δ hδ
  exact ⟨η, hη, fun a ha => ⟨ball (f a) δ, isOpen_ball, convex_ball _ _,
    (ball_subset_thickening (mem_image_of_mem f ha) δ).trans hsub,
    fun b hb hba => mem_ball.2 (h b hb a ha hba)⟩⟩

omit [CompleteSpace B] in
/-- The points of an interval of the uniform subdivision are near its left end point. -/
lemma dist_div_lt {N i : ℕ} {η t : ℝ} (hη : 1 / η < N) (hη0 : 0 < η)
    (ht : t ∈ Icc ((i : ℝ) / N) ((i + 1 : ℕ) / N)) : dist t ((i : ℝ) / N) < η := by
  have hN : (0 : ℝ) < N := lt_trans (by positivity) hη
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
  calc t - (i : ℝ) / N ≤ ((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N := sub_le_sub_right ht.2 _
    _ = 1 / N := by push_cast; ring
    _ < η := by rw [one_div_lt hN hη0]; exact hη

omit [CompleteSpace B] in
/-- The intervals of the uniform subdivision lie in `[0, 1]`. -/
lemma Icc_div_subset {N i : ℕ} (hi : i < N) :
    Icc ((i : ℝ) / N) ((i + 1 : ℕ) / N) ⊆ Icc 0 1 :=
  Icc_subset_Icc (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hi) (Nat.cast_nonneg _))

omit [CompleteSpace B] in
/-- A path in an open set has fine subdivisions. -/
theorem exists_isFine (hX : IsOpen X) {f : ℝ → E} (hf : ContinuousOn f (Icc 0 1))
    (hfX : MapsTo f (Icc 0 1) X) : ∃ N, IsFine X f N := by
  obtain ⟨η, hη, h⟩ := exists_dist_ball_subset hX isCompact_Icc hf hfX
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  refine ⟨N, Nat.cast_pos.1 (lt_trans (by positivity : (0 : ℝ) < 1 / η) hN), fun i hi => ?_⟩
  have hsub := Icc_div_subset hi
  obtain ⟨U, ho, hc, hX', hU⟩ := h _ (hsub (left_mem_Icc.2 (by gcongr; simp)))
  exact ⟨U, ho, hc, hX', fun t ht => hU t (hsub ht) (dist_div_lt hN hη ht)⟩

omit [CompleteSpace B] in
/-- A refinement of a fine subdivision is fine. -/
lemma IsFine.mul {f : ℝ → E} {N M : ℕ} (h : IsFine X f N) (hM : 0 < M) :
    IsFine X f (N * M) := by
  refine ⟨Nat.mul_pos h.1 hM, fun j hj => ?_⟩
  obtain ⟨U, ho, hc, hX', hU⟩ := h.2 (j / M) (Nat.div_lt_iff_lt_mul hM |>.2 hj)
  refine ⟨U, ho, hc, hX', hU.mono_left (Icc_subset_Icc ?_ ?_)⟩
  all_goals
    rw [div_le_div_iff₀ (by have := h.1; positivity) (by have := h.1; positivity)]
    norm_cast
    have h1 := Nat.mul_le_mul_left N (Nat.div_mul_le_self j M)
    have h2 := Nat.mul_le_mul_left N (Nat.lt_mul_div_succ j hM)
    simp only [Nat.succ_eq_add_one] at h2
    ring_nf at h1 h2 ⊢
    linarith

open Classical in
/-- The transport of `ω` along a path `f` in `X`, defined on `[0, 1]`: the product of the series
of the segments of a fine subdivision. -/
def transport (ω : E → E →L[ℂ] B) (X : Set E) (f : ℝ → E) : PowerSeries B :=
  if h : ∃ N, IsFine X f N then polyProd ω (sample f h.choose) h.choose else 1

section

variable (hflat : IsFlat ω X)
include hflat

/-- Refining a fine subdivision does not change the product. -/
lemma polyProd_mul {f : ℝ → E} {N M : ℕ} (h : IsFine X f N) (hM : 0 < M) :
    polyProd ω (sample f (N * M)) (N * M) = polyProd ω (sample f N) N := by
  have hend : ∀ i, sample f (N * M) (i * M) = sample f N i := fun i => by
    simp only [sample, Nat.cast_mul]
    rw [mul_div_mul_right _ _ (by exact_mod_cast hM.ne')]
  suffices ∀ i ≤ N, polyProd ω (sample f (N * M)) (i * M) = polyProd ω (sample f N) i from
    this N le_rfl
  intro i
  induction i with
  | zero => simp [polyProd]
  | succ i ih =>
    intro hi
    obtain ⟨U, ho, hc, hX', hU⟩ := h.2 i hi
    have hmem : ∀ j ≤ M, sample f (N * M) (i * M + j) ∈ U := by
      intro j hj
      have hN : (0 : ℝ) < N := by exact_mod_cast h.1
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have hNM : (0 : ℝ) < ((N * M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos h.1 hM
      refine hU ⟨?_, ?_⟩
      all_goals
        rw [div_le_div_iff₀ (by assumption) (by assumption)]
        norm_cast
        nlinarith [h.1]
    have hj : ∀ j ≤ M, polyProd ω (sample f (N * M)) (i * M + j) =
        polyProd ω (sample f N) i * seg ω (sample f N i) (sample f (N * M) (i * M + j)) := by
      intro j
      induction j with
      | zero => intro; simp [hend, ih (Nat.le_of_succ_le hi)]
      | succ j ihj =>
        intro hj
        rw [← Nat.add_assoc, polyProd, ihj (Nat.le_of_succ_le hj), mul_assoc,
          seg_mul_seg hflat ho hc hX' (hend i ▸ hmem 0 (Nat.zero_le _))
            (hmem j (Nat.le_of_succ_le hj)) (Nat.add_assoc .. ▸ hmem (j + 1) hj)]
    rw [Nat.succ_mul, hj M le_rfl, ← Nat.succ_mul, hend]
    rfl

/-- The transport is the product over any fine subdivision. -/
theorem transport_eq_polyProd {f : ℝ → E} {N : ℕ} (h : IsFine X f N) :
    transport ω X f = polyProd ω (sample f N) N := by
  have hex : ∃ N, IsFine X f N := ⟨N, h⟩
  rw [transport, dif_pos hex, ← polyProd_mul hflat hex.choose_spec h.1,
    ← polyProd_mul hflat h hex.choose_spec.1, Nat.mul_comm]

/-- A constant path has transport one. -/
theorem transport_const (hX : IsOpen X) {x : E} (hx : x ∈ X) :
    transport ω X (fun _ : ℝ => x) = 1 := by
  obtain ⟨N, hN⟩ := exists_isFine hX (continuousOn_const (c := x)) (fun _ _ => hx)
  rw [transport_eq_polyProd hflat hN]
  suffices ∀ m, polyProd ω (sample (fun _ : ℝ => x) N) m = 1 from this N
  intro m
  induction m with
  | zero => rfl
  | succ m ih => simp [polyProd, ih, sample]

/-- **Homotopy invariance.** Two paths joined by a homotopy in an open set where the form is flat,
with fixed end points, have the same transport. -/
theorem transport_eq_of_homotopy (hX : IsOpen X) {H : ℝ × ℝ → E}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1)) (hHX : MapsTo H (Icc 0 1 ×ˢ Icc 0 1) X)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = H (0, 0))
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 1) = H (0, 1)) :
    transport ω X (fun t => H (0, t)) = transport ω X fun t => H (1, t) := by
  obtain ⟨η, hη, h⟩ := exists_dist_ball_subset hX (isCompact_Icc.prod isCompact_Icc) hH hHX
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hNpos : 0 < N := Nat.cast_pos.1 (lt_trans (by positivity : (0 : ℝ) < 1 / η) hN)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hNpos
  have grid : ∀ j ≤ N, (j : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hN'.le⟩
  have hsq : ∀ j ≤ N, ∀ i < N, ∃ U : Set E, IsOpen U ∧ Convex ℝ U ∧ U ⊆ X ∧
      ∀ s ∈ Icc ((j : ℝ) / N) ((j + 1 : ℕ) / N) ∩ Icc 0 1,
        MapsTo (fun t => H (s, t)) (Icc ((i : ℝ) / N) ((i + 1 : ℕ) / N)) U := by
    intro j hj i hi
    obtain ⟨U, ho, hc, hX', hU⟩ := h ((j : ℝ) / N, (i : ℝ) / N) ⟨grid j hj, grid i hi.le⟩
    refine ⟨U, ho, hc, hX', fun s hs t ht => hU _ ⟨hs.2, Icc_div_subset hi ht⟩ ?_⟩
    rw [Prod.dist_eq]
    exact max_lt (dist_div_lt hN hη hs.1) (dist_div_lt hN hη ht)
  let row : ℕ → ℝ → E := fun j t => H ((j : ℝ) / N, t)
  have left : ∀ j : ℕ, (j : ℝ) / N ≤ ((j + 1 : ℕ) : ℝ) / N := fun j => by gcongr; simp
  have fine : ∀ j ≤ N, IsFine X (row j) N := fun j hj => ⟨hNpos, fun i hi => by
    obtain ⟨U, ho, hc, hX', hU⟩ := hsq j hj i hi
    exact ⟨U, ho, hc, hX', hU _ ⟨left_mem_Icc.2 (left j), grid j hj⟩⟩⟩
  have main : ∀ j < N, transport ω X (row j) = transport ω X (row (j + 1)) := by
    intro j hj
    rw [transport_eq_polyProd hflat (fine j hj.le), transport_eq_polyProd hflat (fine (j + 1) hj)]
    have side0 : sample (row j) N 0 = sample (row (j + 1)) N 0 := by
      simp only [sample, row, Nat.cast_zero, zero_div]
      rw [h0 _ (grid j hj.le), h0 _ (grid (j + 1) hj)]
    have side1 : sample (row j) N N = sample (row (j + 1)) N N := by
      simp only [sample, row, div_self hN'.ne']
      rw [h1 _ (grid j hj.le), h1 _ (grid (j + 1) hj)]
    have step : ∀ i ≤ N, polyProd ω (sample (row j) N) i *
        seg ω (sample (row j) N i) (sample (row (j + 1)) N i) =
        polyProd ω (sample (row (j + 1)) N) i := by
      intro i
      induction i with
      | zero => intro; simp [polyProd, side0]
      | succ i ih =>
        intro hi
        obtain ⟨U, ho, hc, hX', hU⟩ := hsq j hj.le i hi
        have hj0 : (j : ℝ) / N ∈ Icc ((j : ℝ) / N) ((j + 1 : ℕ) / N) ∩ Icc 0 1 :=
          ⟨left_mem_Icc.2 (left j), grid j hj.le⟩
        have hj1 : ((j + 1 : ℕ) : ℝ) / N ∈ Icc ((j : ℝ) / N) ((j + 1 : ℕ) / N) ∩ Icc 0 1 :=
          ⟨right_mem_Icc.2 (left j), grid (j + 1) hj⟩
        have ti0 := left_mem_Icc.2 (left i)
        have ti1 := right_mem_Icc.2 (left i)
        rw [polyProd, polyProd, ← ih (Nat.le_of_succ_le hi), mul_assoc, mul_assoc]
        congr 1
        exact (seg_mul_seg hflat ho hc hX' (hU _ hj0 ti0) (hU _ hj0 ti1) (hU _ hj1 ti1)).trans
          (seg_mul_seg hflat ho hc hX' (hU _ hj0 ti0) (hU _ hj1 ti0) (hU _ hj1 ti1)).symm
    simpa [side1] using step N le_rfl
  have all : ∀ j ≤ N, transport ω X (row 0) = transport ω X (row j) := fun j => by
    induction j with
    | zero => intro; rfl
    | succ j ih => exact fun hj => (ih (Nat.le_of_succ_le hj)).trans (main j hj)
  simpa [row, div_self hN'.ne'] using all N le_rfl

/-- The transport along a path followed by a path is the product of the transports. -/
theorem transport_eq_mul (hX : IsOpen X) {f g h : ℝ → E} (hf : ContinuousOn f (Icc 0 1))
    (hfX : MapsTo f (Icc 0 1) X) (hg : ContinuousOn g (Icc 0 1)) (hgX : MapsTo g (Icc 0 1) X)
    (hhf : ∀ t ∈ Icc (0 : ℝ) 1, h (t / 2) = f t)
    (hhg : ∀ t ∈ Icc (0 : ℝ) 1, h ((1 + t) / 2) = g t) :
    transport ω X h = transport ω X f * transport ω X g := by
  obtain ⟨N₁, hN₁⟩ := exists_isFine hX hf hfX
  obtain ⟨N₂, hN₂⟩ := exists_isFine hX hg hgX
  have hfN := hN₁.mul hN₂.1
  have hgN := Nat.mul_comm N₂ N₁ ▸ hN₂.mul hN₁.1
  set N := N₁ * N₂
  have hN' : (0 : ℝ) < N := by exact_mod_cast hfN.1
  have hsf : ∀ i ≤ N, sample h (2 * N) i = sample f N i := fun i hi => by
    simp only [sample]
    rw [← hhf _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hi) hN'.le⟩, div_div]
    push_cast
    rw [mul_comm (N : ℝ)]
  have hsg : ∀ i ≤ N, sample h (2 * N) (N + i) = sample g N i := fun i hi => by
    simp only [sample]
    rw [← hhg _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hi) hN'.le⟩]
    congr 1
    push_cast
    field_simp
  have hfine : IsFine X h (2 * N) := by
    refine ⟨by have := hfN.1; omega, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i N with hiN | hiN
    · obtain ⟨U, ho, hc, hX', hU⟩ := hfN.2 i hiN
      refine ⟨U, ho, hc, hX', fun t ht => ?_⟩
      have h2t : 2 * t ∈ Icc ((i : ℝ) / N) ((i + 1 : ℕ) / N) := by
        obtain ⟨ha, hb⟩ := ht
        push_cast at ha hb ⊢
        rw [div_le_iff₀ (by positivity)] at ha
        rw [le_div_iff₀ (by positivity)] at hb
        exact ⟨by rw [div_le_iff₀ hN']; linarith, by rw [le_div_iff₀ hN']; linarith⟩
      have := hU h2t
      rwa [← hhf _ (Icc_div_subset hiN h2t), mul_div_cancel_left₀ _ two_ne_zero] at this
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hiN
      obtain ⟨U, ho, hc, hX', hU⟩ := hgN.2 k (by omega)
      refine ⟨U, ho, hc, hX', fun t ht => ?_⟩
      have h2t : 2 * t - 1 ∈ Icc ((k : ℝ) / N) ((k + 1 : ℕ) / N) := by
        obtain ⟨ha, hb⟩ := ht
        push_cast at ha hb ⊢
        rw [div_le_iff₀ (by positivity)] at ha
        rw [le_div_iff₀ (by positivity)] at hb
        exact ⟨by rw [div_le_iff₀ hN']; linarith, by rw [le_div_iff₀ hN']; linarith⟩
      have := hU h2t
      rwa [← hhg _ (Icc_div_subset (by omega) h2t),
        show (1 + (2 * t - 1)) / 2 = t by ring] at this
  rw [transport_eq_polyProd hflat hfine, transport_eq_polyProd hflat hfN,
    transport_eq_polyProd hflat hgN]
  have hfst : ∀ i ≤ N, polyProd ω (sample h (2 * N)) i = polyProd ω (sample f N) i := fun i => by
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      rw [polyProd, polyProd, ih (Nat.le_of_succ_le hi), hsf i (Nat.le_of_succ_le hi),
        hsf (i + 1) hi]
  have hsnd : ∀ i ≤ N, polyProd ω (sample h (2 * N)) (N + i) =
      polyProd ω (sample f N) N * polyProd ω (sample g N) i := fun i => by
    induction i with
    | zero => intro; simp [polyProd, hfst N le_rfl]
    | succ i ih =>
      intro hi
      rw [← Nat.add_assoc, polyProd, polyProd, ih (Nat.le_of_succ_le hi),
        hsg i (Nat.le_of_succ_le hi), Nat.add_assoc, hsg (i + 1) hi, mul_assoc]
  simpa [two_mul] using hsnd N le_rfl

/-- Along a piecewise smooth path the transport is the series of the iterated integrals. -/
theorem IsCurve.transport_eq_series (hX : IsOpen X) {c : ℝ → E} (h : IsCurve c 0 1)
    (hcX : MapsTo c (Icc 0 1) X) : transport ω X c = series ω c 0 1 := by
  obtain ⟨N, hN⟩ := exists_isFine hX h.continuousOn hcX
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN.1
  rw [transport_eq_polyProd hflat hN]
  suffices ∀ i ≤ N, polyProd ω (sample c N) i = series ω c 0 ((i : ℝ) / N) by
    simpa [div_self hN'.ne'] using this N le_rfl
  intro i
  induction i with
  | zero => intro; simp [polyProd]
  | succ i ih =>
    intro hi
    obtain ⟨U, ho, hc, hX', hU⟩ := hN.2 i hi
    have hle : (i : ℝ) / N ≤ ((i + 1 : ℕ) : ℝ) / N := by gcongr; simp
    have hsub := Icc_div_subset (N := N) hi
    rw [polyProd, ih (Nat.le_of_succ_le hi), sample, sample,
      ← (h.mono (hsub (left_mem_Icc.2 hle)).1 hle (hsub (right_mem_Icc.2 hle)).2).series_eq_seg
        hflat ho hc hX' hU,
      series_mul_series hflat.continuousOn h hcX (hsub (left_mem_Icc.2 hle)).1 hle
        (hsub (right_mem_Icc.2 hle)).2]

end

end FlatTransport

end
