/-
Mondello's bracket is invariant under a diagonal exchange of the ideal triangulation.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.Biderivation
import Canon.Surface.IdealTriangulation.Moves

/-!
# Mondello's bracket and diagonal exchanges

At every puncture the bracket weighs two ends of edges by the difference of the two ways around
the horocycle between them over their sum.  These ratios are determined by a difference equation
along the corners at the puncture.  An exchange moves the two ends of the diagonal to the other
two corners of the square and leaves all other ratios as they are, and the ends of the old and of
the new diagonal together are an average of the ends of the four sides.  With the relation of
Ptolemy for the new lambda length this gives the same bracket.

## Main results

* `Checks.DiagonalExchange.exists_ratio_succ`, `eq_ratio`: the difference equation of the ratios
  and its only solution.
* `Checks.DiagonalExchange.ratio_exchange`, `endSum_exchange`: the ratios after an exchange.
* `Checks.DiagonalExchange.mondelloBracket_exchange`: the bracket is invariant under a diagonal
  exchange.
-/

open Function Finset Teichmuller

noncomputable section

namespace Checks.DiagonalExchange

/-! ### Ratios on a cycle -/

section Cycle

variable {H : Type*} {σ : H → H} {w : H → ℝ} {q : H}

open Classical in
/-- The sum of the weights on the way from `p` to `q` along the iterates of `σ`; it is `0` when
`q` is not reached. -/
def way (σ : H → H) (w : H → ℝ) (p q : H) : ℝ :=
  if h : ∃ m, σ^[m] p = q then ∑ i ∈ range (Nat.find h), w (σ^[i] p) else 0

/-- The difference of the two ways between `p` and `q` over their sum. -/
def ratio (σ : H → H) (w : H → ℝ) (p q : H) : ℝ :=
  (way σ w q p - way σ w p q) / (way σ w p q + way σ w q p)

/-- The ratio changes its sign with the order of the points. -/
theorem ratio_swap (p q : H) : ratio σ w q p = -ratio σ w p q := by
  rw [ratio, ratio, ← neg_div, neg_sub, add_comm]

/-- A point has ratio zero to itself. -/
theorem ratio_self (p : H) : ratio σ w p p = 0 := by
  rw [ratio, sub_self, zero_div]

/-- The way forward along the cycle of `q`. -/
theorem way_iterate {j : ℕ} (hj : j < minimalPeriod σ q) :
    way σ w q (σ^[j] q) = ∑ i ∈ range j, w (σ^[i] q) := by
  classical
  have h : ∃ m, σ^[m] q = σ^[j] q := ⟨j, rfl⟩
  have hf : Nat.find h = j := (Nat.find_eq_iff h).2 ⟨rfl, fun i hi e =>
    hi.ne (iterate_injOn_Iio_minimalPeriod (hi.trans hj) hj e)⟩
  rw [way, dif_pos h]
  exact sum_congr (congrArg range (by convert hf)) fun i _ => rfl

/-- The way back along the cycle of `q` is the rest of the whole cycle. -/
theorem way_iterate_back {j : ℕ} (h0 : 0 < j) (hj : j < minimalPeriod σ q) :
    way σ w (σ^[j] q) q =
      ∑ i ∈ range (minimalPeriod σ q), w (σ^[i] q) - ∑ i ∈ range j, w (σ^[i] q) := by
  classical
  have hback : σ^[minimalPeriod σ q - j] (σ^[j] q) = q := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hj.le, iterate_minimalPeriod]
  have h : ∃ m, σ^[m] (σ^[j] q) = q := ⟨_, hback⟩
  have hf : Nat.find h = minimalPeriod σ q - j := (Nat.find_eq_iff h).2 ⟨hback, fun i hi e => by
    rw [← iterate_add_apply] at e
    have := Nat.le_of_dvd (by omega) (IsPeriodicPt.minimalPeriod_dvd e)
    omega⟩
  rw [way, dif_pos h]
  have e1 : ∑ i ∈ range (minimalPeriod σ q), w (σ^[i] q) = ∑ i ∈ range j, w (σ^[i] q) +
      ∑ i ∈ range (minimalPeriod σ q - j), w (σ^[j + i] q) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hj.le, sum_range_add]
  rw [e1, add_sub_cancel_left]
  refine sum_congr (congrArg range (by convert hf)) fun i _ => ?_
  rw [← iterate_add_apply, add_comm]

/-- The ratio along the cycle of `q`. -/
theorem ratio_iterate (hw : ∀ p, 0 < w p) {j : ℕ} (hj : j < minimalPeriod σ q) :
    ratio σ w (σ^[j] q) q = 2 * (∑ i ∈ range j, w (σ^[i] q)) /
      (∑ i ∈ range (minimalPeriod σ q), w (σ^[i] q)) - 1 + if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · simp [ratio_self]
  · have hr : (∑ i ∈ range (minimalPeriod σ q), w (σ^[i] q)) ≠ 0 :=
      (sum_pos (fun i _ => hw _) ⟨0, mem_range.2 (h0.trans hj)⟩).ne'
    rw [ratio, way_iterate hj, way_iterate_back h0 hj, if_neg h0.ne', sub_add_cancel]
    field_simp
    ring

/-- Points on different cycles have ratio zero. -/
theorem ratio_of_forall_ne [Finite H] (hσ : Injective σ) {p : H} (h : ∀ j, σ^[j] q ≠ p) :
    ratio σ w p q = 0 := by
  have h' : ¬ ∃ m, σ^[m] p = q := by
    rintro ⟨m, hm⟩
    have hp := hσ.mem_periodicPts p
    obtain ⟨n, hn, hn'⟩ := hp
    refine h (n * m - m) ?_
    rw [← hm, ← iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left m hn)]
    exact hn'.mul_const m
  rw [ratio, way, way, dif_neg h', dif_neg fun ⟨j, hj⟩ => h j hj, sub_self, zero_div]

/-- The weight of the whole cycle of `q`. -/
def total (σ : H → H) (w : H → ℝ) (q : H) : ℝ :=
  ∑ i ∈ range (minimalPeriod σ q), w (σ^[i] q)

/-- A function that is constant along `σ` is constant along its iterates. -/
theorem apply_iterate {f : H → ℝ} (hf : ∀ p, f (σ p) = f p) (j : ℕ) (p : H) :
    f (σ^[j] p) = f p := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply', hf, ih]

variable [Finite H] (hσ : Injective σ) (hw : ∀ p, 0 < w p)

include hσ hw in
/-- With positive weights the whole cycle has positive weight. -/
theorem total_pos (q : H) : 0 < total σ w q :=
  sum_pos (fun _ _ => hw _)
    ⟨0, mem_range.2 (minimalPeriod_pos_of_mem_periodicPts (hσ.mem_periodicPts q))⟩

include hσ in
/-- A point whose image lies on the cycle of `q` lies on it. -/
theorem exists_iterate_of_succ {p : H} (h : ∃ j, σ^[j] q = σ p) : ∃ j, σ^[j] q = p := by
  obtain ⟨j, hj⟩ := h
  have hN := minimalPeriod_pos_of_mem_periodicPts (hσ.mem_periodicPts q)
  refine ⟨j + (minimalPeriod σ q - 1), hσ ?_⟩
  rw [← iterate_succ_apply' σ, Nat.succ_eq_add_one,
    show j + (minimalPeriod σ q - 1) + 1 = j + minimalPeriod σ q by omega, iterate_add_apply,
    iterate_minimalPeriod, hj]

variable [DecidableEq H]

include hσ hw in
/-- **The ratios to one point solve a difference equation along `σ`.** -/
theorem exists_ratio_succ (q : H) :
    ∃ m : H → ℝ, (∀ p, m (σ p) = m p) ∧ m q ≠ 0 ∧ (∀ p, m p = 0 → ratio σ w p q = 0) ∧
      ∀ p, ratio σ w (σ p) q = ratio σ w p q + m p * w p - (if p = q then 1 else 0) -
        if σ p = q then 1 else 0 := by
  classical
  have hr := (total_pos hσ hw q).ne'
  refine ⟨fun p => if ∃ j, σ^[j] q = p then 2 / total σ w q else 0, fun p => ?_, ?_,
    fun p hp => ?_, fun p => ?_⟩
  · refine if_congr ⟨exists_iterate_of_succ hσ, ?_⟩ rfl rfl
    rintro ⟨j, hj⟩
    exact ⟨j + 1, by rw [iterate_succ_apply', hj]⟩
  · dsimp only
    rw [if_pos ⟨0, rfl⟩]
    exact div_ne_zero two_ne_zero hr
  · refine ratio_of_forall_ne hσ fun j hj => div_ne_zero two_ne_zero hr ?_
    exact (if_pos ⟨j, hj⟩).symm.trans hp
  · dsimp only
    by_cases h : ∃ j, σ^[j] q = p
    · rw [if_pos h]
      obtain ⟨j, hj, rfl⟩ : ∃ j < minimalPeriod σ q, σ^[j] q = p := by
        obtain ⟨j, rfl⟩ := h
        exact ⟨j % minimalPeriod σ q, Nat.mod_lt _
          (minimalPeriod_pos_of_mem_periodicPts (hσ.mem_periodicPts q)),
          iterate_mod_minimalPeriod_eq⟩
      have hj0 : σ^[j] q = q ↔ j = 0 := ⟨fun e => by
        by_contra h0
        exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod h0 hj e, fun e => by rw [e]; rfl⟩
      simp only [hj0]
      rw [ratio_iterate hw hj, ← iterate_succ_apply' σ]
      rcases (Nat.succ_le_of_lt hj).lt_or_eq with h1 | h1
      · have h2 : σ^[j.succ] q ≠ q := fun e =>
          not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero j) h1 e
        rw [ratio_iterate hw h1, if_neg h2, if_neg (Nat.succ_ne_zero j), sum_range_succ, total]
        ring
      · have h2 : σ^[j.succ] q = q := by
          rw [h1]
          exact iterate_minimalPeriod
        have h3 : total σ w q = ∑ i ∈ range j, w (σ^[i] q) + w (σ^[j] q) := by
          rw [total, ← h1, Nat.succ_eq_add_one, sum_range_succ]
        rw [h2, ratio_self, if_pos rfl, ← total]
        rw [h3] at hr ⊢
        field_simp
        ring
    · rw [if_neg h, if_neg fun e => h ⟨0, e.symm⟩,
        if_neg fun e => h (exists_iterate_of_succ hσ ⟨0, e.symm⟩),
        ratio_of_forall_ne hσ fun j hj => h ⟨j, hj⟩,
        ratio_of_forall_ne hσ fun j hj => h (exists_iterate_of_succ hσ ⟨j, hj⟩)]
      ring

include hσ hw in
/-- **The difference equation determines the ratios.** -/
theorem eq_ratio {L m : H → ℝ} (hm : ∀ p, m (σ p) = m p) (h0 : ∀ p, m p = 0 → L p = 0)
    (hq : L q = 0)
    (hL : ∀ p, L (σ p) = L p + m p * w p - (if p = q then 1 else 0) - if σ p = q then 1 else 0)
    (p : H) : L p = ratio σ w p q := by
  obtain ⟨m', hm', -, h0', hL'⟩ := exists_ratio_succ hσ hw q
  have hr := (total_pos hσ hw p).ne'
  -- the difference of the two solutions grows by a multiple of the weights and is periodic
  have hD : ∀ j, L (σ^[j] p) - ratio σ w (σ^[j] p) q =
      L p - ratio σ w p q + (m p - m' p) * ∑ i ∈ range j, w (σ^[i] p) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply', hL, hL', sum_range_succ, apply_iterate hm, apply_iterate hm']
      linear_combination ih
  have hmm : m p = m' p := by
    have h := hD (minimalPeriod σ p)
    rw [iterate_minimalPeriod, left_eq_add, mul_eq_zero] at h
    exact sub_eq_zero.1 (h.resolve_right hr)
  by_cases h : ∃ j, σ^[j] p = q
  · obtain ⟨j, hj⟩ := h
    have h := hD j
    rw [hj, hq, ratio_self, hmm] at h
    linarith
  · have hE : ∀ j, L (σ^[j] p) = L p + m p * ∑ i ∈ range j, w (σ^[i] p) := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 : σ (σ^[j] p) ≠ q := fun e => h ⟨j + 1, by rw [iterate_succ_apply', e]⟩
        rw [iterate_succ_apply', hL, sum_range_succ, apply_iterate hm, if_neg h1,
          if_neg fun e => h ⟨j, e⟩, ih]
        ring
    have h2 := hE (minimalPeriod σ p)
    rw [iterate_minimalPeriod, left_eq_add, mul_eq_zero] at h2
    have h3 := h2.resolve_right hr
    rw [h0 p h3, h0' p (hmm ▸ h3)]

include hσ hw in
/-- **The average of two neighbours.**  If the weights around `x` are to each other as `t` to `s`,
the ratio at `x` is the average of those at its neighbours with the weights `s` and `t`, up to a
jump at the neighbours themselves. -/
theorem ratio_average {a x : H} (hx : σ a = x) (hq : x ≠ q) {s t : ℝ} (hst : s * w a = t * w x) :
    s * (ratio σ w a q - ratio σ w x q) + t * (ratio σ w (σ x) q - ratio σ w x q) =
      (if a = q then s else 0) - if σ x = q then t else 0 := by
  obtain ⟨m, hm, -, -, hL⟩ := exists_ratio_succ hσ hw q
  have h1 := hL a
  have h2 := hL x
  have h3 := hm a
  rw [hx] at h1 h3
  rw [if_neg hq] at h1 h2
  rw [h2, h1, h3]
  split_ifs <;> linear_combination (-m a) * hst

include hσ hw in
/-- **Moving one point.**  Take the point `x` out of its place after `a` and put it after `b`,
where it divides the weight; the ratios of all other points stay. -/
theorem ratio_move {σ' : H → H} {w' : H → ℝ} (hσ' : Injective σ') (hw' : ∀ p, 0 < w' p)
    {a b x : H} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) (hx : σ a = x) (ea : σ' a = σ x)
    (eb : σ' b = x) (ex : σ' x = σ b) (eo : ∀ p, p ≠ a → p ≠ b → p ≠ x → σ' p = σ p)
    (ha : w' a = w a + w x) (hb : w b = w' b + w' x)
    (ho : ∀ p, p ≠ a → p ≠ b → p ≠ x → w' p = w p) {p : H} (hp : p ≠ x) (hq : q ≠ x) :
    ratio σ' w' p q = ratio σ w p q := by
  obtain ⟨m, hm, hmq, h0, hL⟩ := exists_ratio_succ hσ hw q
  have hne : ∀ {p}, p ≠ a → σ p ≠ x := fun h e => h (hσ (e.trans hx.symm))
  have key := eq_ratio hσ' hw' (q := q)
    (L := fun p => if p = x then ratio σ w b q + m b * w' b - (if b = q then 1 else 0) else
      ratio σ w p q) (m := fun p => if p = x then m b else m p) ?_ ?_ ?_ ?_ p
  · rw [← key, if_neg hp]
  · intro p
    by_cases h1 : p = a
    · simp only [h1, ea, if_neg (hne hax.symm), if_neg hax, hm]
      rw [← hx, hm]
    by_cases h2 : p = b
    · simp only [h2, eb, if_true, if_neg hbx]
    by_cases h3 : p = x
    · simp only [h3, ex, if_neg (hne hab.symm), if_true, hm]
    · simp only [eo p h1 h2 h3, if_neg (hne h1), if_neg h3, hm]
  · intro p h
    by_cases h3 : p = x
    · simp only [if_pos h3] at h ⊢
      rw [h0 b h, h, if_neg fun e : b = q => hmq (e ▸ h)]
      ring
    · simp only [if_neg h3] at h ⊢
      exact h0 p h
  · simp only [if_neg hq, ratio_self]
  · intro p
    by_cases h1 : p = a
    · have h4 := hL a
      rw [hx, if_neg hq.symm] at h4
      simp only [h1, ea, if_neg (hne hax.symm), if_neg hax, hL x, if_neg hq.symm, ha, h4,
        show m x = m a by rw [← hx, hm]]
      ring
    by_cases h2 : p = b
    · simp only [h2, eb, if_true, if_neg hbx, if_neg hq.symm]
      ring
    by_cases h3 : p = x
    · simp only [h3, ex, if_neg (hne hab.symm), if_true, hL b, if_neg hq.symm, hb]
      ring
    · simp only [eo p h1 h2 h3, if_neg (hne h1), if_neg h3, hL p, ho p h1 h2 h3]

end Cycle

/-- The ratios go along with a renaming of the points. -/
theorem ratio_transport {H H' : Type*} {σ : H → H} {σ' : H' → H'} {w' : H' → ℝ} (τ : H ≃ H')
    (h : Semiconj τ σ σ') (p q : H) : ratio σ' w' (τ p) (τ q) = ratio σ (w' ∘ τ) p q := by
  have key : ∀ p q, way σ' w' (τ p) (τ q) = way σ (w' ∘ τ) p q := fun p q => by
    classical
    have hiff : ∀ m, σ'^[m] (τ p) = τ q ↔ σ^[m] p = q := fun m => by
      rw [← (h.iterate_right m).eq p, τ.apply_eq_iff_eq]
    by_cases hm : ∃ m, σ^[m] p = q
    · have hm' : ∃ m, σ'^[m] (τ p) = τ q := hm.imp fun m => (hiff m).2
      rw [way, way, dif_pos hm, dif_pos hm', Nat.find_congr' (hq := hm) fun {m} => hiff m]
      exact sum_congr rfl fun i _ => congrArg w' ((h.iterate_right i).eq p).symm
    · rw [way, way, dif_neg hm, dif_neg fun ⟨m, h'⟩ => hm ⟨m, (hiff m).1 h'⟩]
  rw [ratio, ratio, key, key]

/-! ### The corners of the square -/

section Square

variable {S F E : Type*} [TopologicalSpace S] {T T' : Surface.IdealTriangulation S F E}

/-- Without boundary the next corner lies across the side that ends at the corner. -/
theorem cornerGlued_cornerSucc (hT : ∀ e, ¬ T.IsBoundaryEdge e) (p : F × Fin 3) :
    Surface.CornerGlued T.side (cornerSucc T p) p := by
  have h : ∃ q, Surface.CornerGlued T.side q p := by
    by_contra h
    refine hT (T.side p.1 (p.2 + 2)) ⟨(p.1, p.2 + 2), rfl, fun q hq => ?_⟩
    by_contra hne
    exact h ⟨q, hne, hq⟩
  rw [cornerSucc, dif_pos h]
  exact h.choose_spec

/-- A corner that is glued is the next one. -/
theorem cornerSucc_eq_of_glued (hT : ∀ e, ¬ T.IsBoundaryEdge e) {p q : F × Fin 3}
    (h : Surface.CornerGlued T.side q p) : cornerSucc T p = q := by
  obtain ⟨h1, h2⟩ := cornerGlued_cornerSucc hT p
  rcases T.side_le_two (cornerSucc T p) (p.1, p.2 + 2) q h2 h.2.symm with e | e | e
  · exact absurd e h1
  · exact absurd e.symm h.1
  · exact e

/-- Without boundary different corners have different next corners. -/
theorem cornerSucc_injective (hT : ∀ e, ¬ T.IsBoundaryEdge e) : Injective (cornerSucc T) := by
  intro p q hpq
  obtain ⟨h1, h2⟩ := cornerGlued_cornerSucc hT p
  obtain ⟨h3, h4⟩ := cornerGlued_cornerSucc hT q
  rw [← hpq] at h3 h4
  rcases T.side_le_two (p.1, p.2 + 2) (cornerSucc T p) (q.1, q.2 + 2) h2.symm h4 with e | e | e
  · exact absurd e.symm h1
  · exact absurd e h3
  · simpa [Prod.ext_iff] using e

/-- Every edge has two ends: the start of a side and the corner that follows its end. -/
theorem sum_ite_side [Fintype F] [DecidableEq E] (hT : ∀ e, ¬ T.IsBoundaryEdge e)
    (p : F × Fin 3) (u : F × Fin 3 → ℝ) :
    (∑ q, if T.side q.1 q.2 = T.side p.1 p.2 then u q else 0) =
      u p + u (cornerSucc T (p.1, p.2 + 1)) := by
  classical
  obtain ⟨h1, h2⟩ := cornerGlued_cornerSucc hT (p.1, p.2 + 1)
  have e3 : p.2 + 1 + 2 = p.2 := by rw [add_assoc]; exact add_zero _
  simp only [e3] at h1 h2
  rw [← Finset.sum_filter, show Finset.univ.filter (fun q : F × Fin 3 =>
    T.side q.1 q.2 = T.side p.1 p.2) = {p, cornerSucc T (p.1, p.2 + 1)} from ?_,
    Finset.sum_pair fun e => h1 e.symm]
  ext q
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro hq
    rcases T.side_le_two q p (cornerSucc T (p.1, p.2 + 1)) hq h2.symm with e | e | e
    · exact Or.inl e
    · exact absurd e.symm h1
    · exact Or.inr e
  · rintro (rfl | rfl)
    · rfl
    · exact h2

/-- **The next corner after the sides have moved.**  If `τ` carries the sides of `T` to those of
`T'` with the same labels, it carries the corner after `r` to the one after `p'`, where `p'` is
the end of the image of the side that ends at `r`. -/
theorem cornerSucc_transport (hT : ∀ e, ¬ T.IsBoundaryEdge e) (hT' : ∀ e, ¬ T'.IsBoundaryEdge e)
    {τ : F × Fin 3 ≃ F × Fin 3} (hτ : ∀ x, T'.side (τ x).1 (τ x).2 = T.side x.1 x.2)
    {p' r : F × Fin 3} (h : τ (r.1, r.2 + 2) = (p'.1, p'.2 + 2)) :
    cornerSucc T' p' = τ (cornerSucc T r) := by
  obtain ⟨h1, h2⟩ := cornerGlued_cornerSucc hT r
  refine cornerSucc_eq_of_glued hT' ⟨fun e => h1 (τ.injective (e.trans h.symm)), ?_⟩
  have h3 := hτ (r.1, r.2 + 2)
  rw [h] at h3
  rw [hτ, h2, h3]

end Square

/-! ### The exchange in a square -/

section Exchange

variable {S F E : Type*} [TopologicalSpace S] [DecidableEq F]
  {T T' : Surface.IdealTriangulation S F E}
  {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- The sides of the square move to their places in the new triangles: with the sides `a, b` of
the first and `c, d` of the second triangle after the diagonal, the new triangles have `b, c` and
`d, a` there. -/
def move (f₁ f₂ : F) (k₁ k₂ : Fin 3) : F × Fin 3 ≃ F × Fin 3 :=
  Equiv.swap (f₁, k₁ + 1) (f₂, k₂ + 2) * Equiv.swap (f₂, k₂ + 2) (f₂, k₂ + 1) *
    Equiv.swap (f₂, k₂ + 1) (f₁, k₁ + 2)

/-- Where the six sides of the square go. -/
theorem move_apply (hne : f₁ ≠ f₂) :
    move f₁ f₂ k₁ k₂ (f₁, k₁) = (f₁, k₁) ∧ move f₁ f₂ k₁ k₂ (f₁, k₁ + 1) = (f₂, k₂ + 2) ∧
    move f₁ f₂ k₁ k₂ (f₁, k₁ + 2) = (f₁, k₁ + 1) ∧ move f₁ f₂ k₁ k₂ (f₂, k₂) = (f₂, k₂) ∧
    move f₁ f₂ k₁ k₂ (f₂, k₂ + 1) = (f₁, k₁ + 2) ∧
    move f₁ f₂ k₁ k₂ (f₂, k₂ + 2) = (f₂, k₂ + 1) := by
  have e : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 ∧ k + 2 ≠ k + 1 ∧ k ≠ k + 1 ∧
      k ≠ k + 2 := by decide
  have e1 := e k₁
  have e2 := e k₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [move, Equiv.swap_apply_def, hne, hne.symm, e1, e2]

/-- The sides of the other triangles stay. -/
theorem move_of_ne {p : F × Fin 3} (h1 : p.1 ≠ f₁) (h2 : p.1 ≠ f₂) : move f₁ f₂ k₁ k₂ p = p := by
  have h : ∀ (f : F) k, p.1 ≠ f → p ≠ (f, k) := fun f k h e => h (by rw [e])
  simp [move, Equiv.swap_apply_def, h _ _ h1, h _ _ h2]

omit [DecidableEq F] in
/-- A corner is one of the six of the square or lies in another face. -/
theorem corner_cases (f₁ f₂ : F) (k₁ k₂ : Fin 3) (p : F × Fin 3) :
    (p = (f₁, k₁) ∨ p = (f₁, k₁ + 1) ∨ p = (f₁, k₁ + 2)) ∨
      (p = (f₂, k₂) ∨ p = (f₂, k₂ + 1) ∨ p = (f₂, k₂ + 2)) ∨ p.1 ≠ f₁ ∧ p.1 ≠ f₂ := by
  have e : ∀ k l : Fin 3, l = k ∨ l = k + 1 ∨ l = k + 2 := by decide
  simp only [Prod.ext_iff]
  have e1 := e k₁ p.2
  have e2 := e k₂ p.2
  tauto

/-- The sides of the two new triangles. -/
theorem flipSide_apply (side : F → Fin 3 → E) (hne : f₁ ≠ f₂) :
    Surface.flipSide side f₁ k₁ f₂ k₂ f₁ k₁ = side f₁ k₁ ∧
    Surface.flipSide side f₁ k₁ f₂ k₂ f₁ (k₁ + 1) = side f₁ (k₁ + 2) ∧
    Surface.flipSide side f₁ k₁ f₂ k₂ f₁ (k₁ + 2) = side f₂ (k₂ + 1) ∧
    Surface.flipSide side f₁ k₁ f₂ k₂ f₂ k₂ = side f₂ k₂ ∧
    Surface.flipSide side f₁ k₁ f₂ k₂ f₂ (k₂ + 1) = side f₂ (k₂ + 2) ∧
    Surface.flipSide side f₁ k₁ f₂ k₂ f₂ (k₂ + 2) = side f₁ (k₁ + 1) := by
  have e : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 ∧ k + 2 ≠ k + 1 ∧ k ≠ k + 1 ∧
      k ≠ k + 2 := by decide
  have e1 := e k₁
  have e2 := e k₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Surface.flipSide, hne, hne.symm, e1, e2]

/-- The other triangles keep their sides. -/
theorem flipSide_of_ne (side : F → Fin 3 → E) {f : F} (h1 : f ≠ f₁) (h2 : f ≠ f₂) (k : Fin 3) :
    Surface.flipSide side f₁ k₁ f₂ k₂ f k = side f k := by
  simp [Surface.flipSide, h1, h2]

/-- The labels move along. -/
theorem side_move (hne : f₁ ≠ f₂) (h : T'.side = Surface.flipSide T.side f₁ k₁ f₂ k₂)
    (x : F × Fin 3) :
    T'.side (move f₁ f₂ k₁ k₂ x).1 (move f₁ f₂ k₁ k₂ x).2 = T.side x.1 x.2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := move_apply (k₁ := k₁) (k₂ := k₂) hne
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := flipSide_apply (k₁ := k₁) (k₂ := k₂) T.side hne
  rcases corner_cases f₁ f₂ k₁ k₂ x with (rfl | rfl | rfl) | (rfl | rfl | rfl) | ⟨n1, n2⟩
  · rw [h1, h, g1]
  · rw [h2, h, g6]
  · rw [h3, h, g2]
  · rw [h4, h, g4]
  · rw [h5, h, g3]
  · rw [h6, h, g5]
  · rw [move_of_ne n1 n2, h, flipSide_of_ne T.side n1 n2]

omit [DecidableEq F] in
/-- Before the exchange the diagonal follows the sides `a` and `c` at its two ends. -/
theorem cornerSucc_diagonal (hT : ∀ e, ¬ T.IsBoundaryEdge e) (hne : f₁ ≠ f₂)
    (hi : T.side f₁ k₁ = T.side f₂ k₂) :
    cornerSucc T (f₁, k₁ + 1) = (f₂, k₂) ∧ cornerSucc T (f₂, k₂ + 1) = (f₁, k₁) := by
  have e : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  refine ⟨cornerSucc_eq_of_glued hT ⟨fun h => hne (congrArg Prod.fst h).symm, ?_⟩,
    cornerSucc_eq_of_glued hT ⟨fun h => hne (congrArg Prod.fst h), ?_⟩⟩
  · simp only [e, hi]
  · simp only [e, hi]

/-- **The corners after the exchange**, named by the sides that start there. -/
theorem cornerSucc_move (hT : ∀ e, ¬ T.IsBoundaryEdge e) (hT' : ∀ e, ¬ T'.IsBoundaryEdge e)
    (hne : f₁ ≠ f₂) (h : T'.side = Surface.flipSide T.side f₁ k₁ f₂ k₂)
    (hi : T.side f₁ k₁ = T.side f₂ k₂) :
    let τ := move f₁ f₂ k₁ k₂
    (cornerSucc T' (τ (f₁, k₁)) = τ (cornerSucc T (f₂, k₂ + 2)) ∧
      cornerSucc T' (τ (f₁, k₁ + 1)) = τ (cornerSucc T (f₂, k₂)) ∧
      cornerSucc T' (τ (f₁, k₁ + 2)) = τ (f₂, k₂)) ∧
    (cornerSucc T' (τ (f₂, k₂)) = τ (cornerSucc T (f₁, k₁ + 2)) ∧
      cornerSucc T' (τ (f₂, k₂ + 1)) = τ (cornerSucc T (f₁, k₁)) ∧
      cornerSucc T' (τ (f₂, k₂ + 2)) = τ (f₁, k₁)) ∧
    ∀ p : F × Fin 3, p.1 ≠ f₁ → p.1 ≠ f₂ → cornerSucc T' (τ p) = τ (cornerSucc T p) := by
  intro τ
  have e : ∀ k : Fin 3, k + 1 + 2 = k ∧ k + 2 + 2 = k + 1 := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := move_apply (k₁ := k₁) (k₂ := k₂) hne
  have key := fun p' r => cornerSucc_transport (p' := p') (r := r) hT hT' (side_move hne h)
  obtain ⟨d1, d2⟩ := cornerSucc_diagonal hT hne hi
  refine ⟨⟨key _ _ ?_, key _ _ ?_, ?_⟩, ⟨key _ _ ?_, key _ _ ?_, ?_⟩, fun p n1 n2 => key _ _ ?_⟩
  · simp only [τ, h1, e, h5]
  · simp only [τ, h2, e, h6]
  · rw [← d1]
    exact key _ _ (by simp only [τ, h3, e, h1])
  · simp only [τ, h4, e, h2]
  · simp only [τ, h5, e, h3]
  · rw [← d2]
    exact key _ _ (by simp only [τ, h6, e, h4])
  · rw [move_of_ne (p := (p.1, p.2 + 2)) n1 n2]
    simp only [τ, move_of_ne n1 n2]

omit [DecidableEq F] in
/-- Only the two sides of the diagonal have its label. -/
theorem eq_or_eq_of_side (hne : f₁ ≠ f₂) (hi : T.side f₁ k₁ = T.side f₂ k₂) {p : F × Fin 3}
    (hp : T.side p.1 p.2 = T.side f₁ k₁) : p = (f₁, k₁) ∨ p = (f₂, k₂) := by
  rcases T.side_le_two p (f₁, k₁) (f₂, k₂) hp hi with e | e | e
  · exact Or.inl e
  · exact absurd (congrArg Prod.fst e) hne
  · exact Or.inr e

/-- **The corners in lambda lengths.**  With the sides `a, b` and `c, d` after the diagonal `x`
and the new diagonal `z` with `z x = a c + b d`. -/
theorem cornerLength_move (hne : f₁ ≠ f₂) (h : T'.side = Surface.flipSide T.side f₁ k₁ f₂ k₂)
    (hi : T.side f₁ k₁ = T.side f₂ k₂) {y y' : E → ℝ}
    (hy' : ∀ e, e ≠ T.side f₁ k₁ → y' e = y e) {a b c d x z : ℝ}
    (ha : y (T.side f₁ (k₁ + 1)) = a) (hb : y (T.side f₁ (k₁ + 2)) = b)
    (hc : y (T.side f₂ (k₂ + 1)) = c) (hd : y (T.side f₂ (k₂ + 2)) = d)
    (hx : y (T.side f₁ k₁) = x) (hz : y' (T.side f₁ k₁) = z) :
    let τ := move f₁ f₂ k₁ k₂
    ((cornerLength T y (f₁, k₁) = a / (x * b) ∧ cornerLength T y (f₁, k₁ + 1) = b / (a * x) ∧
      cornerLength T y (f₁, k₁ + 2) = x / (b * a)) ∧
      cornerLength T y (f₂, k₂) = c / (x * d) ∧ cornerLength T y (f₂, k₂ + 1) = d / (c * x) ∧
      cornerLength T y (f₂, k₂ + 2) = x / (d * c)) ∧
    ((cornerLength T' y' (τ (f₁, k₁)) = b / (z * c) ∧
      cornerLength T' y' (τ (f₁, k₁ + 1)) = z / (a * d) ∧
      cornerLength T' y' (τ (f₁, k₁ + 2)) = c / (b * z)) ∧
      cornerLength T' y' (τ (f₂, k₂)) = d / (z * a) ∧
      cornerLength T' y' (τ (f₂, k₂ + 1)) = z / (c * b) ∧
      cornerLength T' y' (τ (f₂, k₂ + 2)) = a / (d * z)) ∧
    ∀ p : F × Fin 3, p.1 ≠ f₁ → p.1 ≠ f₂ → cornerLength T' y' (τ p) = cornerLength T y p := by
  intro τ
  have e : ∀ k : Fin 3, k + 1 + 2 = k ∧ k + 2 + 2 = k + 1 ∧ k + 2 + 1 = k ∧ k + 1 + 1 = k + 2 := by
    decide
  have e' : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := move_apply (k₁ := k₁) (k₂ := k₂) hne
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := flipSide_apply (k₁ := k₁) (k₂ := k₂) T.side hne
  have hs : ∀ p : F × Fin 3, p ≠ (f₁, k₁) → p ≠ (f₂, k₂) →
      y' (T.side p.1 p.2) = y (T.side p.1 p.2) :=
    fun p n1 n2 => hy' _ fun hp => (eq_or_eq_of_side hne hi hp).elim n1 n2
  have ha' : y' (T.side f₁ (k₁ + 1)) = a := (hs (f₁, k₁ + 1) (by simp) (by simp [hne])).trans ha
  have hb' : y' (T.side f₁ (k₁ + 2)) = b := (hs (f₁, k₁ + 2) (by simp) (by simp [hne])).trans hb
  have hc' : y' (T.side f₂ (k₂ + 1)) = c :=
    (hs (f₂, k₂ + 1) (by simp [hne.symm]) (by simp)).trans hc
  have hd' : y' (T.side f₂ (k₂ + 2)) = d :=
    (hs (f₂, k₂ + 2) (by simp [hne.symm]) (by simp)).trans hd
  have hx' : y (T.side f₂ k₂) = x := hi ▸ hx
  have hz' : y' (T.side f₂ k₂) = z := hi ▸ hz
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, fun p n1 n2 => ?_⟩
  iterate 6 simp only [cornerLength, e, ha, hb, hc, hd, hx, hx']
  · simp only [τ, cornerLength, h, h1, g1, g2, g3, hb', hc', hz]
  · simp only [τ, cornerLength, h, e, h2, g4, g5, g6, ha', hd', hz']
  · simp only [τ, cornerLength, h, e, h3, g1, g2, g3, hb', hc', hz]
  · simp only [τ, cornerLength, h, h4, g4, g5, g6, ha', hd', hz']
  · simp only [τ, cornerLength, h, e, h5, g1, g2, g3, hb', hc', hz]
  · simp only [τ, cornerLength, h, e, h6, g4, g5, g6, ha', hd', hz']
  · have hk : ∀ k, y' (T.side p.1 k) = y (T.side p.1 k) := fun k =>
      hs (p.1, k) (fun e => n1 (congrArg Prod.fst e)) fun e => n2 (congrArg Prod.fst e)
    simp only [τ, move_of_ne n1 n2, cornerLength, h, flipSide_of_ne T.side n1 n2, hk]

/-- **The ratios after the exchange.**  Those between ends of sides of the square or of other edges
stay, and the four ends of the two diagonals together are an average of the ends of the sides,
up to jumps at these ends. -/
theorem ratio_exchange [Finite F] (hT : ∀ e, ¬ T.IsBoundaryEdge e)
    (hT' : ∀ e, ¬ T'.IsBoundaryEdge e) (hne : f₁ ≠ f₂)
    (h : T'.side = Surface.flipSide T.side f₁ k₁ f₂ k₂) (hi : T.side f₁ k₁ = T.side f₂ k₂)
    {y y' : E → ℝ} (hy : ∀ e, 0 < y e) (hy' : ∀ e, e ≠ T.side f₁ k₁ → y' e = y e) {a b c d : ℝ}
    (ha : y (T.side f₁ (k₁ + 1)) = a) (hb : y (T.side f₁ (k₁ + 2)) = b)
    (hc : y (T.side f₂ (k₂ + 1)) = c) (hd : y (T.side f₂ (k₂ + 2)) = d)
    (hz : y' (T.side f₁ k₁) = (a * c + b * d) / y (T.side f₁ k₁)) {q : F × Fin 3}
    (hq₁ : q ≠ (f₁, k₁)) (hq₂ : q ≠ (f₂, k₂)) :
    let σ := cornerSucc T
    let L := fun p => ratio σ (cornerLength T y) p q
    let L' := fun p => ratio (cornerSucc T') (cornerLength T' y') (move f₁ f₂ k₁ k₂ p)
      (move f₁ f₂ k₁ k₂ q)
    let δ : F × Fin 3 → ℝ := fun p => if p = q then 1 else 0
    (∀ p, p ≠ (f₁, k₁) → p ≠ (f₂, k₂) → L' p = L p) ∧
      (a * c + b * d) * (L (f₁, k₁) + L (f₂, k₂) + L' (f₁, k₁) + L' (f₂, k₂)) +
        a * c * (δ (f₁, k₁ + 1) - δ (σ (f₁, k₁ + 2)) + (δ (f₂, k₂ + 1) - δ (σ (f₂, k₂ + 2)))) +
        b * d * (δ (f₁, k₁ + 2) - δ (σ (f₁, k₁)) + (δ (f₂, k₂ + 2) - δ (σ (f₂, k₂)))) =
        a * c * (L (f₁, k₁ + 1) + L (σ (f₁, k₁ + 2)) + (L (f₂, k₂ + 1) + L (σ (f₂, k₂ + 2)))) +
        b * d * (L (f₁, k₁ + 2) + L (σ (f₁, k₁)) + (L (f₂, k₂ + 2) + L (σ (f₂, k₂)))) := by
  intro σ L L' δ
  have hpos : ∀ {u : ℝ} {e}, y e = u → 0 < u := fun h => h ▸ hy _
  have ha0 := hpos ha
  have hb0 := hpos hb
  have hc0 := hpos hc
  have hd0 := hpos hd
  obtain ⟨x, hx⟩ : ∃ x, y (T.side f₁ k₁) = x := ⟨_, rfl⟩
  have hx0 := hpos hx
  rw [hx] at hz
  have hz0 : 0 < (a * c + b * d) / x := by positivity
  have hy'0 : ∀ e, 0 < y' e := fun e => by
    by_cases he : e = T.side f₁ k₁
    · rw [he, hz]
      exact hz0
    · rw [hy' e he]
      exact hy e
  have hlen : ∀ {T : Surface.IdealTriangulation S F E} {y : E → ℝ}, (∀ e, 0 < y e) → ∀ p,
      0 < cornerLength T y p := fun hy p => div_pos (hy _) (mul_pos (hy _) (hy _))
  have hσ : Injective σ := cornerSucc_injective hT
  obtain ⟨⟨⟨w1, w2, w3⟩, w4, w5, w6⟩, ⟨⟨v1, v2, v3⟩, v4, v5, v6⟩, vo⟩ :=
    cornerLength_move hne h hi hy' ha hb hc hd hx hz
  obtain ⟨d1, d2⟩ := cornerSucc_diagonal hT hne hi
  obtain ⟨⟨s1, s2, s3⟩, ⟨s4, s5, s6⟩, so⟩ := cornerSucc_move hT hT' hne h hi
  have hk : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 ∧ k + 2 ≠ k + 1 ∧ k ≠ k + 1 ∧
      k ≠ k + 2 := by decide
  have e1 := hk k₁
  have e2 := hk k₂
  -- the corners and lengths of the new triangulation in the names of the old one
  set τ := move f₁ f₂ k₁ k₂
  let σ₂ : F × Fin 3 → F × Fin 3 := fun p => τ.symm (cornerSucc T' (τ p))
  let w := cornerLength T y
  let w₂ : F × Fin 3 → ℝ := cornerLength T' y' ∘ τ
  have hL' : ∀ p, L' p = ratio σ₂ w₂ p q := fun p =>
    ratio_transport τ (fun p => τ.apply_symm_apply _) p q
  have hσ₂ : Injective σ₂ := τ.symm.injective.comp ((cornerSucc_injective hT').comp τ.injective)
  have hw : ∀ p, 0 < w p := hlen hy
  have hw₂ : ∀ p, 0 < w₂ p := fun p => hlen hy'0 _
  have t1 : σ₂ (f₁, k₁) = σ (f₂, k₂ + 2) := by simp only [σ₂, s1, Equiv.symm_apply_apply, σ]
  have t2 : σ₂ (f₁, k₁ + 1) = σ (f₂, k₂) := by simp only [σ₂, s2, Equiv.symm_apply_apply, σ]
  have t3 : σ₂ (f₁, k₁ + 2) = (f₂, k₂) := by simp only [σ₂, s3, Equiv.symm_apply_apply]
  have t4 : σ₂ (f₂, k₂) = σ (f₁, k₁ + 2) := by simp only [σ₂, s4, Equiv.symm_apply_apply, σ]
  have t5 : σ₂ (f₂, k₂ + 1) = σ (f₁, k₁) := by simp only [σ₂, s5, Equiv.symm_apply_apply, σ]
  have t6 : σ₂ (f₂, k₂ + 2) = (f₁, k₁) := by simp only [σ₂, s6, Equiv.symm_apply_apply]
  have tp : ∀ p : F × Fin 3, p.1 ≠ f₁ → p.1 ≠ f₂ → σ₂ p = σ p := fun p n1 n2 => by
    simp only [σ₂, so p n1 n2, Equiv.symm_apply_apply, σ]
  -- half way: only the end at `k₂` has moved
  let c₁ : Equiv.Perm (F × Fin 3) :=
    Equiv.swap (f₁, k₁ + 1) (f₂, k₂) * Equiv.swap (f₂, k₂) (f₁, k₁ + 2)
  let σ₁ : F × Fin 3 → F × Fin 3 := σ ∘ c₁
  let w₁ : F × Fin 3 → ℝ := fun p =>
    if p = (f₁, k₁) ∨ p = (f₂, k₂ + 1) ∨ p = (f₂, k₂ + 2) then w p else w₂ p
  have hc₁ : c₁ (f₁, k₁ + 1) = (f₂, k₂) ∧ c₁ (f₂, k₂) = (f₁, k₁ + 2) ∧
      c₁ (f₁, k₁ + 2) = (f₁, k₁ + 1) ∧
      ∀ p, p ≠ (f₁, k₁ + 1) → p ≠ (f₁, k₁ + 2) → p ≠ (f₂, k₂) → c₁ p = p := by
    refine ⟨?_, ?_, ?_, fun p n1 n2 n3 => ?_⟩
    · simp [c₁, Equiv.swap_apply_def, hne, e1]
    · simp [c₁, Equiv.swap_apply_def, hne, e1]
    · simp [c₁]
    · simp [c₁, Equiv.swap_apply_def, n1, n2, n3]
  obtain ⟨r1, r2, r3, ro⟩ := hc₁
  have hw₁ : ∀ p, 0 < w₁ p := fun p => by
    simp only [w₁]
    split_ifs
    · exact hw p
    · exact hw₂ p
  have h1 : ∀ p, p ≠ (f₂, k₂) → ratio σ₁ w₁ p q = ratio σ w p q := fun p hp => by
    refine ratio_move hσ hw (hσ.comp c₁.injective) hw₁ (a := (f₁, k₁ + 1)) (b := (f₁, k₁ + 2))
      (x := (f₂, k₂)) (by simp) (by simp [hne]) (by simp [hne]) d1 (congrArg σ r1)
      ((congrArg σ r3).trans d1) (congrArg σ r2) (fun p n1 n2 n3 => congrArg σ (ro p n1 n2 n3))
      ?_ ?_ (fun p n1 n2 n3 => ?_) hp hq₂
    · simp [w₁, w₂, w, hne, v2, w2, w4]
      field_simp
      ring
    · simp [w₁, w₂, w, hne, hne.symm, e2, v3, v4, w3]
      field_simp
    · simp only [w₁]
      split_ifs with h3
      · rfl
      · rcases corner_cases f₁ f₂ k₁ k₂ p with g | g | ⟨g1, g2⟩
        · tauto
        · tauto
        · exact vo p g1 g2
  have h2 : ∀ p, p ≠ (f₁, k₁) → ratio σ₂ w₂ p q = ratio σ₁ w₁ p q := fun p hp => by
    refine ratio_move (hσ.comp c₁.injective) hw₁ hσ₂ hw₂ (a := (f₂, k₂ + 1))
      (b := (f₂, k₂ + 2)) (x := (f₁, k₁)) (by simp) (by simp [hne.symm]) (by simp [hne.symm])
      ?_ ?_ t6 ?_ (fun p n1 n2 n3 => ?_) ?_ ?_ (fun p n1 n2 n3 => ?_) hp hq₁
    · exact (congrArg σ (ro _ (by simp [hne.symm]) (by simp [hne.symm]) (by simp))).trans d2
    · exact t5.trans (congrArg σ (ro _ (by simp) (by simp) (by simp [hne]))).symm
    · exact t1.trans (congrArg σ (ro _ (by simp [hne.symm]) (by simp [hne.symm]) (by simp))).symm
    · rcases corner_cases f₁ f₂ k₁ k₂ p with (g | g | g) | (g | g | g) | ⟨g1, g2⟩
      · exact absurd g n3
      · rw [g, t2]
        exact (congrArg σ r1).symm
      · rw [g, t3]
        exact ((congrArg σ r3).trans d1).symm
      · rw [g, t4]
        exact (congrArg σ r2).symm
      · exact absurd g n1
      · exact absurd g n2
      · have hg : ∀ k, p ≠ (f₁, k) := fun k e => g1 (congrArg Prod.fst e)
        exact (tp p g1 g2).trans
          (congrArg σ (ro p (hg _) (hg _) fun e => g2 (congrArg Prod.fst e))).symm
    · simp [w₁, w₂, w, v5, w1, w5]
      field_simp
      ring
    · simp [w₁, w₂, w, v6, v1, w6]
      field_simp
    · simp [w₁, n1, n2, n3]
  have hLL : ∀ p, p ≠ (f₁, k₁) → p ≠ (f₂, k₂) → L' p = L p := fun p n1 n2 => by
    rw [hL', h2 p n1, h1 p n2]
  refine ⟨hLL, ?_⟩
  have hδ : ∀ (p : F × Fin 3) (s : ℝ), (if p = q then s else 0) = s * δ p := fun p s => by
    simp [δ]
  have hout : ∀ p, p ≠ (f₁, k₁ + 1) → p ≠ (f₂, k₂ + 1) → L' (σ p) = L (σ p) := fun p n1 n2 =>
    hLL _ (fun e => n2 (hσ (e.trans d2.symm))) fun e => n1 (hσ (e.trans d1.symm))
  have a1 := ratio_average hσ hw (a := (f₁, k₁ + 1)) d1 hq₂.symm (s := a * c) (t := b * d) (by
    simp only [w, w2, w4]; field_simp)
  have a2 := ratio_average hσ hw (a := (f₂, k₂ + 1)) d2 hq₁.symm (s := a * c) (t := b * d) (by
    simp only [w, w1, w5]; field_simp)
  have a3 := ratio_average hσ₂ hw₂ t3 hq₂.symm (s := b * d) (t := a * c) (by
    simp only [w₂, comp_apply, v3, v4]; field_simp)
  have a4 := ratio_average hσ₂ hw₂ t6 hq₁.symm (s := b * d) (t := a * c) (by
    simp only [w₂, comp_apply, v6, v1]; field_simp)
  rw [t4] at a3
  rw [t1] at a4
  simp only [← hL', hδ] at a1 a2 a3 a4
  rw [hout _ (by simp) (by simp [hne]), hLL _ (by simp) (by simp [hne])] at a3
  rw [hout _ (by simp [hne.symm]) (by simp), hLL _ (by simp [hne.symm]) (by simp)] at a4
  simp only [L, w] at a1 a2 a3 a4 ⊢
  linear_combination (-1) * a1 - a2 - a3 - a4

/-- The sum of the ratios from the ends of the edge `e` to those of the edge `k`. -/
def endSum [Fintype F] [DecidableEq E] (T : Surface.IdealTriangulation S F E) (y : E → ℝ)
    (e k : E) : ℝ :=
  ∑ p : F × Fin 3, ∑ q : F × Fin 3, if T.side p.1 p.2 = e ∧ T.side q.1 q.2 = k then
    ratio (cornerSucc T) (cornerLength T y) p q else 0

omit [DecidableEq F] in
/-- The sum over the two ends of the edge of a side. -/
theorem sum_ite_side_and [Fintype F] [DecidableEq E] (hT : ∀ e, ¬ T.IsBoundaryEdge e)
    (p : F × Fin 3) (k : E) (K : F × Fin 3 → F × Fin 3 → ℝ) :
    (∑ p' : F × Fin 3, ∑ q : F × Fin 3,
      if T.side p'.1 p'.2 = T.side p.1 p.2 ∧ T.side q.1 q.2 = k then K p' q else 0) =
      ∑ q : F × Fin 3, if T.side q.1 q.2 = k then
        K p q + K (cornerSucc T (p.1, p.2 + 1)) q else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : T.side q.1 q.2 = k
  · simp only [hq, and_true, if_true]
    exact sum_ite_side hT p fun p' => K p' q
  · simp [hq]

/-- **The exchange of the diagonal in the sums over ends.** -/
theorem endSum_exchange [Fintype F] [DecidableEq E] (hT : ∀ e, ¬ T.IsBoundaryEdge e)
    (hT' : ∀ e, ¬ T'.IsBoundaryEdge e) (hne : f₁ ≠ f₂)
    (h : T'.side = Surface.flipSide T.side f₁ k₁ f₂ k₂) (hi : T.side f₁ k₁ = T.side f₂ k₂)
    {y y' : E → ℝ} (hy : ∀ e, 0 < y e) (hy' : ∀ e, e ≠ T.side f₁ k₁ → y' e = y e) {a b c d : E}
    (ha : T.side f₁ (k₁ + 1) = a) (hb : T.side f₁ (k₁ + 2) = b)
    (hc : T.side f₂ (k₂ + 1) = c) (hd : T.side f₂ (k₂ + 2) = d)
    (hz : y' (T.side f₁ k₁) = (y a * y c + y b * y d) / y (T.side f₁ k₁)) {k : E}
    (hk : k ≠ T.side f₁ k₁) :
    (∀ e, e ≠ T.side f₁ k₁ → endSum T' y' e k = endSum T y e k) ∧
      (y a * y c + y b * y d) * (endSum T y (T.side f₁ k₁) k + endSum T' y' (T.side f₁ k₁) k) =
        y a * y c * (endSum T y a k + endSum T y c k) +
          y b * y d * (endSum T y b k + endSum T y d k) := by
  subst ha hb hc hd
  have hq : ∀ {q : F × Fin 3}, T.side q.1 q.2 = k → q ≠ (f₁, k₁) ∧ q ≠ (f₂, k₂) := fun hq =>
    ⟨fun e => hk (by rw [← hq, e]), fun e => hk (by rw [← hq, e, hi])⟩
  have key := fun (q : F × Fin 3) (h0 : T.side q.1 q.2 = k) =>
    ratio_exchange hT hT' hne h hi hy hy' rfl rfl rfl rfl hz (hq h0).1 (hq h0).2
  -- the sums of the new triangulation in the names of the old one
  have hsum : ∀ e, endSum T' y' e k = ∑ p : F × Fin 3, ∑ q : F × Fin 3,
      if T.side p.1 p.2 = e ∧ T.side q.1 q.2 = k then
        ratio (cornerSucc T') (cornerLength T' y') (move f₁ f₂ k₁ k₂ p) (move f₁ f₂ k₁ k₂ q)
      else 0 := fun e => by
    refine (Fintype.sum_equiv (move f₁ f₂ k₁ k₂) _ _ fun p =>
      Fintype.sum_equiv (move f₁ f₂ k₁ k₂) _ _ fun q => ?_).symm
    rw [side_move hne h, side_move hne h]
  refine ⟨fun e he => ?_, ?_⟩
  · rw [hsum, endSum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    split_ifs with h0
    · exact (key q h0.2).1 p (fun e' => he (by rw [← h0.1, e'])) fun e' => he (by
        rw [← h0.1, e', hi])
    · rfl
  · have e3 : ∀ k : Fin 3, k + 1 + 1 = k + 2 ∧ k + 2 + 1 = k := by decide
    let Λ : (F × Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u => ∑ q : F × Fin 3, if T.side q.1 q.2 = k then u q else 0
        map_add' := fun u v => by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun q _ => by split_ifs <;> simp
        map_smul' := fun s u => by
          rw [RingHom.id_apply, smul_eq_mul, mul_sum]
          exact sum_congr rfl fun q _ => by split_ifs <;> simp }
    have hΛ : ∀ u v : F × Fin 3 → ℝ, (∀ q : F × Fin 3, T.side q.1 q.2 = k → u q = v q) →
        Λ u = Λ v := fun u v huv => sum_congr rfl fun q _ => by
      split_ifs with h0
      · exact huv q h0
      · rfl
    let δ : F × Fin 3 → F × Fin 3 → ℝ := fun p q => if p = q then 1 else 0
    let L : F × Fin 3 → F × Fin 3 → ℝ := ratio (cornerSucc T) (cornerLength T y)
    let L' : F × Fin 3 → F × Fin 3 → ℝ := fun p q => ratio (cornerSucc T') (cornerLength T' y')
      (move f₁ f₂ k₁ k₂ p) (move f₁ f₂ k₁ k₂ q)
    -- the jumps at the two ends of one edge cancel
    have hδ : ∀ p : F × Fin 3, Λ (δ p) = Λ (δ (cornerSucc T (p.1, p.2 + 1))) := fun p => by
      have h1 : ∀ r : F × Fin 3, Λ (δ r) = if T.side r.1 r.2 = k then 1 else 0 := fun r =>
        (sum_eq_single r (fun q _ hqr => by simp [δ, hqr.symm]) (by simp)).trans (by simp [δ])
      have h2 := (cornerGlued_cornerSucc hT (p.1, p.2 + 1)).2
      have e4 : p.2 + 1 + 2 = p.2 := by rw [add_assoc]; exact add_zero _
      simp only [e4] at h2
      rw [h1, h1, h2]
    have hs : ∀ p : F × Fin 3, endSum T y (T.side p.1 p.2) k =
        Λ (L p + L (cornerSucc T (p.1, p.2 + 1))) := fun p => sum_ite_side_and hT p k _
    have hs' : endSum T' y' (T.side f₁ k₁) k = Λ (L' (f₁, k₁) + L' (f₂, k₂)) := by
      rw [hsum, ← (cornerSucc_diagonal hT hne hi).1]
      exact sum_ite_side_and hT (f₁, k₁) k _
    have hA := hs (f₁, k₁)
    have hA1 := hs (f₁, k₁ + 1)
    have hA2 := hs (f₁, k₁ + 2)
    have hB1 := hs (f₂, k₂ + 1)
    have hB2 := hs (f₂, k₂ + 2)
    have g1 := hδ (f₁, k₁ + 1)
    have g2 := hδ (f₁, k₁ + 2)
    have g3 := hδ (f₂, k₂ + 1)
    have g4 := hδ (f₂, k₂ + 2)
    simp only [e3] at hA1 hA2 hB1 hB2 g1 g2 g3 g4
    rw [(cornerSucc_diagonal hT hne hi).1] at hA
    rw [hs', hA, hA1, hA2, hB1, hB2]
    have tot := hΛ ((y (T.side f₁ (k₁ + 1)) * y (T.side f₂ (k₂ + 1)) +
        y (T.side f₁ (k₁ + 2)) * y (T.side f₂ (k₂ + 2))) •
          (L (f₁, k₁) + L (f₂, k₂) + L' (f₁, k₁) + L' (f₂, k₂)) +
        (y (T.side f₁ (k₁ + 1)) * y (T.side f₂ (k₂ + 1))) •
          (δ (f₁, k₁ + 1) - δ (cornerSucc T (f₁, k₁ + 2)) +
            (δ (f₂, k₂ + 1) - δ (cornerSucc T (f₂, k₂ + 2)))) +
        (y (T.side f₁ (k₁ + 2)) * y (T.side f₂ (k₂ + 2))) •
          (δ (f₁, k₁ + 2) - δ (cornerSucc T (f₁, k₁)) +
            (δ (f₂, k₂ + 2) - δ (cornerSucc T (f₂, k₂)))))
      ((y (T.side f₁ (k₁ + 1)) * y (T.side f₂ (k₂ + 1))) •
          (L (f₁, k₁ + 1) + L (cornerSucc T (f₁, k₁ + 2)) +
            (L (f₂, k₂ + 1) + L (cornerSucc T (f₂, k₂ + 2)))) +
        (y (T.side f₁ (k₁ + 2)) * y (T.side f₂ (k₂ + 2))) •
          (L (f₁, k₁ + 2) + L (cornerSucc T (f₁, k₁)) +
            (L (f₂, k₂ + 2) + L (cornerSucc T (f₂, k₂))))) fun q h0 => (key q h0).2
    simp only [map_add, map_sub, map_smul, smul_eq_mul, g1, g2, g3, g4] at tot ⊢
    linear_combination tot

end Exchange

/-! ### The bracket -/

section Bracket

variable {S F E : Type*} [TopologicalSpace S] {T T' : Surface.IdealTriangulation S F E}

/-- The generalized angle is the weight of the way around the puncture. -/
theorem generalizedAngle_eq_way (T : Surface.IdealTriangulation S F E) (y : E → ℝ)
    (p q : F × Fin 3) : generalizedAngle T y p q = way (cornerSucc T) (cornerLength T y) p q := by
  unfold generalizedAngle way
  split_ifs with h
  · exact sum_congr (congrArg range (by convert rfl)) fun i _ => rfl
  · rfl

variable [Fintype F] [DecidableEq E]

/-- The bracket is antisymmetric. -/
theorem mondelloBracket_swap (T : Surface.IdealTriangulation S F E) (y : E → ℝ)
    (f g : (E → ℝ) → ℂ) : mondelloBracket T y g f = -mondelloBracket T y f g := by
  simp only [mondelloBracket, ← mul_neg, ← sum_neg_distrib, ← neg_div, neg_sub]

/-- The bracket of two lambda lengths as a sum over their ends. -/
theorem mondelloBracket_endSum (T : Surface.IdealTriangulation S F E) (y : E → ℝ) (e k : E) :
    mondelloBracket T y (fun z => (z e : ℂ)) (fun z => (z k : ℂ)) =
      ((y e * y k / 16 * endSum T y e k : ℝ) : ℂ) := by
  simp only [Teichmuller.mondelloBracket_coordinate, endSum, ratio, generalizedAngle_eq_way]

/-- **The chain rule for the bracket.** -/
theorem mondelloBracket_comp [Fintype E] {E' : Type*} [Fintype E'] [DecidableEq E']
    (T : Surface.IdealTriangulation S F E) {y : E → ℝ} {φ : (E → ℝ) → E' → ℝ}
    {f g : (E' → ℝ) → ℂ} (hφ : DifferentiableAt ℝ φ y) (hf : DifferentiableAt ℝ f (φ y))
    (hg : DifferentiableAt ℝ g (φ y)) :
    mondelloBracket T y (f ∘ φ) (g ∘ φ) = ∑ k, ∑ l,
      fderiv ℝ f (φ y) (Pi.single k 1) * (fderiv ℝ g (φ y) (Pi.single l 1) *
        mondelloBracket T y (fun z => (φ z k : ℂ)) fun z => (φ z l : ℂ)) := by
  obtain ⟨β, hβ⟩ := exists_pairing_mondelloBracket T y
  have hd : ∀ {u : (E' → ℝ) → ℂ}, DifferentiableAt ℝ u (φ y) → fderiv ℝ (u ∘ φ) y =
      ∑ k, fderiv ℝ u (φ y) (Pi.single k 1) • fderiv ℝ (fun z => (φ z k : ℂ)) y := fun {u} hu => by
    have h1 : ∀ k, fderiv ℝ (fun z => (φ z k : ℂ)) y =
        Complex.ofRealCLM.comp ((ContinuousLinearMap.proj k).comp (fderiv ℝ φ y)) := fun k =>
      (Complex.ofRealCLM.hasFDerivAt.comp y (hasFDerivAt_pi'.1 hφ.hasFDerivAt k)).fderiv
    rw [fderiv_comp y hu hφ]
    ext v
    conv_lhs => rw [ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℝ φ y v), map_sum]
    simp [h1, mul_comm]
  rw [hβ, hd hf, hd hg]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hβ,
    mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

/-- The lambda lengths after the exchange of the edge `i` in a square with the opposite sides
`a`, `c` and `b`, `d`. -/
def exchange (i a b c d : E) (y : E → ℝ) : E → ℝ := update y i ((y a * y c + y b * y d) / y i)

omit [DecidableEq E] in
/-- The differential of the new lambda length. -/
theorem hasFDerivAt_exchange [Fintype E] {i a b c d : E} {y : E → ℝ} (hi : y i ≠ 0) :
    HasFDerivAt (fun z : E → ℝ => (z a * z c + z b * z d) / z i)
      ((y c / y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ) a +
        (y a / y i) • ContinuousLinearMap.proj c +
        (y d / y i) • ContinuousLinearMap.proj b + (y b / y i) • ContinuousLinearMap.proj d -
        ((y a * y c + y b * y d) / y i ^ 2) • ContinuousLinearMap.proj i) y := by
  have hk := fun k : E => hasFDerivAt_apply (𝕜 := ℝ) k y
  refine ((((hk a).mul (hk c)).add ((hk b).mul (hk d))).mul
    ((hasDerivAt_inv hi).comp_hasFDerivAt y (hk i))).congr_fderiv ?_
  ext v
  simp
  field_simp
  ring

/-- The exchange is differentiable. -/
theorem differentiableAt_exchange [Fintype E] {i a b c d : E} {y : E → ℝ} (hi : y i ≠ 0) :
    DifferentiableAt ℝ (exchange i a b c d) y := by
  refine differentiableAt_pi.2 fun k => ?_
  by_cases hk : k = i
  · simpa [exchange, hk] using (hasFDerivAt_exchange hi).differentiableAt
  · simpa [exchange, hk] using differentiableAt_apply k y

/-- The bracket of the new lambda length with an old one. -/
theorem mondelloBracket_exchange_coordinate [Fintype E] (T : Surface.IdealTriangulation S F E)
    {i a b c d : E} {y : E → ℝ} (hi : y i ≠ 0) (l : E) :
    mondelloBracket T y (fun z => (exchange i a b c d z i : ℂ)) (fun z => (z l : ℂ)) =
      ((y l / (16 * y i) * (y a * y c * (endSum T y a l + endSum T y c l) +
        y b * y d * (endSum T y b l + endSum T y d l) -
          (y a * y c + y b * y d) * endSum T y i l) : ℝ) : ℂ) := by
  obtain ⟨β, hβ⟩ := exists_pairing_mondelloBracket T y
  have h1 : ∀ k : E, fderiv ℝ (fun z : E → ℝ => (z k : ℂ)) y =
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj k) := fun k =>
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ) k)).fderiv
  have h2 : fderiv ℝ (fun z => (exchange i a b c d z i : ℂ)) y =
      ((y c / y i : ℝ) : ℂ) • fderiv ℝ (fun z : E → ℝ => (z a : ℂ)) y +
        ((y a / y i : ℝ) : ℂ) • fderiv ℝ (fun z : E → ℝ => (z c : ℂ)) y +
        ((y d / y i : ℝ) : ℂ) • fderiv ℝ (fun z : E → ℝ => (z b : ℂ)) y +
        ((y b / y i : ℝ) : ℂ) • fderiv ℝ (fun z : E → ℝ => (z d : ℂ)) y -
        (((y a * y c + y b * y d) / y i ^ 2 : ℝ) : ℂ) •
          fderiv ℝ (fun z : E → ℝ => (z i : ℂ)) y := by
    simp only [exchange, update_self, h1]
    refine (Complex.ofRealCLM.hasFDerivAt.comp y (hasFDerivAt_exchange hi)).fderiv.trans ?_
    ext v
    simp
  rw [hβ, h2]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, ← hβ, mondelloBracket_endSum, smul_eq_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, ← Complex.ofReal_sub]
  refine congrArg _ ?_
  field_simp
  ring

omit [Fintype F] [DecidableEq E] in
/-- An exchange does not make boundary edges. -/
theorem not_isBoundaryEdge_of_exchange [DecidableEq F] {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hne : f₁ ≠ f₂)
    (h : T'.side = Surface.flipSide T.side f₁ k₁ f₂ k₂) (hT : ∀ e, ¬ T.IsBoundaryEdge e) (e : E) :
    ¬ T'.IsBoundaryEdge e := by
  rintro ⟨p, hp, hu⟩
  refine hT e ⟨(move f₁ f₂ k₁ k₂).symm p, ?_, fun q hq => ?_⟩
  · simp only [← side_move hne h, Equiv.apply_symm_apply, hp]
  · rw [← hu (move f₁ f₂ k₁ k₂ q) (by simpa only [side_move hne h] using hq),
      Equiv.symm_apply_apply]

/-- **The bracket is invariant under a diagonal exchange**, the new lambda length being given by
the relation of Ptolemy. -/
theorem mondelloBracket_exchange [Fintype E] [DecidableEq F] {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hT : ∀ e, ¬ T.IsBoundaryEdge e) (hne : f₁ ≠ f₂) (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    {y : E → ℝ} (hy : ∀ e, 0 < y e) {φ : (E → ℝ) → E → ℝ}
    (hφ : φ = exchange (T.side f₁ k₁) (T.side f₁ (k₁ + 1)) (T.side f₁ (k₁ + 2))
      (T.side f₂ (k₂ + 1)) (T.side f₂ (k₂ + 2))) {f g : (E → ℝ) → ℂ}
    (hf : DifferentiableAt ℝ f (φ y)) (hg : DifferentiableAt ℝ g (φ y)) :
    mondelloBracket T' (φ y) f g = mondelloBracket T y (f ∘ φ) (g ∘ φ) := by
  obtain ⟨-, hi, hside, -⟩ := h
  have hT' := not_isBoundaryEdge_of_exchange hne hside hT
  have hyi := (hy (T.side f₁ k₁)).ne'
  have hzi : φ y (T.side f₁ k₁) = (y (T.side f₁ (k₁ + 1)) * y (T.side f₂ (k₂ + 1)) +
      y (T.side f₁ (k₁ + 2)) * y (T.side f₂ (k₂ + 2))) / y (T.side f₁ k₁) := by
    rw [hφ, exchange, update_self]
  have hz : ∀ (z : E → ℝ) {e}, e ≠ T.side f₁ k₁ → φ z e = z e := fun z e he => by
    rw [hφ, exchange, update_of_ne he]
  have key : ∀ {e k}, k ≠ T.side f₁ k₁ →
      mondelloBracket T' (φ y) (fun z => (z e : ℂ)) (fun z => (z k : ℂ)) =
        mondelloBracket T y (fun z => (φ z e : ℂ)) fun z => (φ z k : ℂ) := fun {e k} hk => by
    obtain ⟨h1, h2⟩ := endSum_exchange hT hT' hne hside hi hy (fun e he => hz y he) rfl rfl rfl rfl
      hzi hk
    simp only [hz _ hk]
    rw [mondelloBracket_endSum, hz _ hk]
    by_cases he : e = T.side f₁ k₁
    · subst he
      rw [hφ, mondelloBracket_exchange_coordinate T hyi, ← hφ, hzi]
      refine congrArg _ ?_
      field_simp
      linear_combination (y k) * h2
    · simp only [hz _ he]
      rw [mondelloBracket_endSum, h1 e he]
  have hall : ∀ e k, mondelloBracket T' (φ y) (fun z => (z e : ℂ)) (fun z => (z k : ℂ)) =
      mondelloBracket T y (fun z => (φ z e : ℂ)) fun z => (φ z k : ℂ) := fun e k => by
    by_cases hk : k = T.side f₁ k₁
    · by_cases he : e = T.side f₁ k₁
      · rw [hk, he]
        have h0 : ∀ (T : Surface.IdealTriangulation S F E) (y : E → ℝ) (f : (E → ℝ) → ℂ),
            mondelloBracket T y f f = 0 := fun T y f =>
          CharZero.eq_neg_self_iff.1 (mondelloBracket_swap T y f f)
        rw [h0, h0]
      · rw [mondelloBracket_swap, key he, ← mondelloBracket_swap]
    · exact key hk
  rw [mondelloBracket_comp T (hφ ▸ differentiableAt_exchange hyi) hf hg]
  have hid := mondelloBracket_comp (φ := id) T' (y := φ y) differentiableAt_id hf hg
  simp only [comp_id, id_eq] at hid
  rw [hid]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hall]

end Bracket

end Checks.DiagonalExchange
