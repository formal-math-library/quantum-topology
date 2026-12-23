/-
The join of two cycles is the three-sphere.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.JoinSpace
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.GridJoin

/-!
# The join of two cycles with `n` vertices is a three-sphere

Half of the weight of the extra vertex of a cycle with `n + 1` vertices is given to each of the
vertices `n - 1` and `0`.  On two neighbouring vertices this map to the cycle with `n` vertices is
inverted by taking twice the lesser of the weights at those two vertices back to the extra one.
In both circles at once it identifies the join that carries the complement of a grid link with the
join of the halved complex, an arc going to the arc with the same ends.

## Main results

* `LowDimensionalTopology.GridJoin.exists_homeomorph_foldJoin`: the two joins are homeomorphic.
* `LowDimensionalTopology.GridJoin.nonempty_homeomorph_joinSpace`: the join is the three-sphere.
-/

noncomputable section

open Finset

open Canon.FacetComplex (realization joinFacets IsEdgeSupported edgePoint)

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ}

/-- The weights on a cycle with the weight of the extra vertex halved onto its two neighbours. -/
def foldWeight (n : ℕ) (w : ℕ → ℝ) (c : Fin n) : ℝ :=
  w c + ((if (c : ℕ) + 1 = n then w n / 2 else 0) + if (c : ℕ) = 0 then w n / 2 else 0)

/-- The lesser of the weights at the two ends of the cut cycle. -/
def foldMin [NeZero n] (u : Fin n → ℝ) : ℝ :=
  min (u 0) (u ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩)

/-- The weights on the cycle with one vertex more. -/
def unfoldWeight [NeZero n] (u : Fin n → ℝ) (k : ℕ) : ℝ :=
  if k = n then 2 * foldMin u
  else if h : k < n then
    u ⟨k, h⟩ - ((if k + 1 = n then foldMin u else 0) + if k = 0 then foldMin u else 0)
  else 0

/-- Folding both cycles of a join. -/
def foldJoin (n : ℕ) (x : ℕ → ℝ) : Vertex n → ℝ :=
  Sum.elim (foldWeight n x) (foldWeight n fun k => x (n + 1 + k))

/-- Unfolding both cycles of a join. -/
def unfoldJoin [NeZero n] (y : Vertex n → ℝ) (k : ℕ) : ℝ :=
  if k ≤ n then unfoldWeight (fun c => y (.inl c)) k
  else if k < 2 * (n + 1) then unfoldWeight (fun c => y (.inr c)) (k - (n + 1)) else 0

variable [NeZero n] {w : ℕ → ℝ} {u : Fin n → ℝ}

omit [NeZero n] in
/-- Folding keeps the total weight. -/
theorem sum_foldWeight (hn : 3 ≤ n) :
    ∑ c, foldWeight n w c = ∑ k ∈ range (n + 1), w k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [foldWeight]
  rw [Fin.sum_univ_eq_sum_range (fun k => w k + ((if k + 1 = m + 1 then w (m + 1) / 2 else 0) +
    if k = 0 then w (m + 1) / 2 else 0)), sum_add_distrib, sum_add_distrib,
    sum_range_succ _ (m + 1)]
  simp

omit [NeZero n] in
/-- Folding keeps weights non-negative. -/
theorem foldWeight_nonneg (h : ∀ k, 0 ≤ w k) (c : Fin n) : 0 ≤ foldWeight n w c := by
  have := h n
  have := h c
  unfold foldWeight
  split_ifs <;> linarith

/-- The value of the successor in a cycle. -/
theorem val_succ (c : Fin n) :
    ((c + 1 : Fin n) : ℕ) = if (c : ℕ) + 1 = n then 0 else (c : ℕ) + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Weights on two neighbours fold to weights on two neighbours. -/
theorem exists_support_foldWeight (hn : 3 ≤ n) (h : IsEdgeSupported n w) :
    ∃ s : Fin n, ∀ c, foldWeight n w c ≠ 0 → c = s ∨ c = s + 1 := by
  obtain ⟨m, hm, hsupp⟩ := h
  have h1 : ∀ k ≤ n, k ≠ m → k ≠ (m + 1) % (n + 1) → w k = 0 := fun k hk a b =>
    by_contra fun hne => (hsupp k hk hne).elim a b
  refine ⟨⟨min m (n - 1), by omega⟩, fun c hc => ?_⟩
  rw [Fin.ext_iff, Fin.ext_iff, val_succ]
  by_contra hcon
  rw [not_or] at hcon
  simp only at hcon
  have hmod : m = n ∧ (m + 1) % (n + 1) = 0 ∨ m < n ∧ (m + 1) % (n + 1) = m + 1 := by
    rcases hm.lt_or_eq with h | rfl
    · exact .inr ⟨h, Nat.mod_eq_of_lt (by omega)⟩
    · exact .inl ⟨rfl, Nat.mod_self _⟩
  have hw : w (c : ℕ) = 0 := by
    refine h1 c (by omega) ?_ ?_ <;> split_ifs at hcon <;> omega
  refine hc ?_
  unfold foldWeight
  split_ifs with ha hb hb
  · omega
  all_goals rw [hw]
  · rw [h1 n le_rfl (by split_ifs at hcon <;> omega) (by split_ifs at hcon <;> omega)]
    simp
  · rw [h1 n le_rfl (by split_ifs at hcon <;> omega) (by split_ifs at hcon <;> omega)]
    simp
  · simp

/-- Unfolded weights are non-negative. -/
theorem unfoldWeight_nonneg (hn : 3 ≤ n) (h : ∀ c, 0 ≤ u c) (k : ℕ) : 0 ≤ unfoldWeight u k := by
  have h0 : 0 ≤ foldMin u := le_min (h _) (h _)
  unfold unfoldWeight
  split_ifs with h1 h2 h3 h4 h4
  · linarith
  · omega
  · rw [add_zero, sub_nonneg]
    exact (min_le_right _ _).trans_eq (congrArg u (Fin.ext (by simp; omega)))
  · rw [zero_add, sub_nonneg]
    exact (min_le_left _ _).trans_eq (congrArg u (Fin.ext (by simp [h4])))
  · simp [h]
  · rfl

/-- Folding undoes unfolding. -/
theorem foldWeight_unfoldWeight (hn : 3 ≤ n) (c : Fin n) :
    foldWeight n (unfoldWeight u) c = u c := by
  have hc := c.isLt
  rw [foldWeight, unfoldWeight, if_neg hc.ne, dif_pos hc, unfoldWeight, if_pos rfl]
  split_ifs <;> first | omega | ring

/-- Unfolding undoes folding on two neighbours. -/
theorem unfoldWeight_foldWeight (hn : 3 ≤ n) (h0 : ∀ k, 0 ≤ w k) (h : IsEdgeSupported n w)
    {k : ℕ} (hk : k ≤ n) : unfoldWeight (foldWeight n w) k = w k := by
  have hmin : foldMin (foldWeight n w) = w n / 2 := by
    have hl : n - 1 + 1 = n := by omega
    have hl' : n - 1 ≠ 0 := by omega
    simp only [foldMin, foldWeight, Fin.val_zero, hl, hl', if_true, if_false,
      show 0 + 1 ≠ n by omega, zero_add, add_zero]
    rw [min_add_add_right]
    suffices w 0 = 0 ∨ w (n - 1) = 0 by
      rcases this with e | e <;> simp [e, h0]
    obtain ⟨m, hm, hsupp⟩ := h
    by_contra hcon
    rw [not_or] at hcon
    have a := hsupp 0 (by omega) hcon.1
    have b := hsupp (n - 1) (by omega) hcon.2
    rcases hm.lt_or_eq with hlt | rfl
    · rw [Nat.mod_eq_of_lt (show m + 1 < n + 1 by omega)] at a b
      omega
    · rw [Nat.mod_self] at a b
      omega
  rw [unfoldWeight, hmin]
  rcases eq_or_ne k n with rfl | hne
  · simp
    ring
  · rw [if_neg hne, dif_pos (lt_of_le_of_ne hk hne), foldWeight]
    ring

/-- Weights on two neighbours unfold to weights on two neighbours. -/
theorem isEdgeSupported_unfoldWeight (hn : 3 ≤ n) (h0 : ∀ c, 0 ≤ u c)
    (h : ∃ s : Fin n, ∀ c, u c ≠ 0 → c = s ∨ c = s + 1) :
    IsEdgeSupported n (unfoldWeight u) := by
  obtain ⟨s, hs⟩ := h
  have hsupp : ∀ k (hk : k < n), k ≠ s → k ≠ (if (s : ℕ) + 1 = n then 0 else (s : ℕ) + 1) →
      u ⟨k, hk⟩ = 0 := fun k hk a b => by_contra fun hne => (hs _ hne).elim
    (fun e => a (congrArg Fin.val e)) fun e => b ((congrArg Fin.val e).trans (val_succ s))
  have hμ0 : foldMin u = 0 ∨ (s : ℕ) + 1 = n := by
    by_contra hcon
    rw [not_or] at hcon
    by_cases e : (s : ℕ) = 0
    · exact hcon.1 (by
        rw [foldMin, hsupp (n - 1) (by omega) (by omega) (by rw [if_neg hcon.2]; omega),
          min_eq_right (h0 _)])
    · refine hcon.1 ?_
      rw [foldMin, show (0 : Fin n) = ⟨0, NeZero.pos n⟩ from rfl,
        hsupp 0 (NeZero.pos n) (by omega) (by rw [if_neg hcon.2]; omega), min_eq_left (h0 _)]
  have hval : ∀ k ≤ n, unfoldWeight u k ≠ 0 → k = n ∧ foldMin u ≠ 0 ∨
      ∃ hk : k < n, u ⟨k, hk⟩ ≠ 0 ∧ (k = 0 → u ⟨k, hk⟩ ≠ foldMin u) ∧
        (k + 1 = n → u ⟨k, hk⟩ ≠ foldMin u) := fun k hk hne => by
    unfold unfoldWeight at hne
    rcases hk.lt_or_eq with hlt | rfl
    · rw [if_neg hlt.ne, dif_pos hlt] at hne
      refine .inr ⟨hlt, fun e => hne ?_, fun e e' => hne ?_, fun e e' => hne ?_⟩
      · have : ∀ i : Fin n, u i = 0 → (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n → foldMin u = 0 := by
          intro i hi hor
          refine le_antisymm ?_ (le_min (h0 _) (h0 _))
          rw [← hi]
          rcases hor with hor | hor
          · exact (min_le_left _ _).trans_eq (congrArg u (Fin.ext (by simp [hor])))
          · exact (min_le_right _ _).trans_eq (congrArg u (Fin.ext (by simp; omega)))
        rw [e]
        split_ifs with a b b
        · omega
        · simp [this _ e (.inr a)]
        · simp [this _ e (.inl b)]
        · simp
      · rw [if_neg (by omega), if_pos e, zero_add, e', sub_self]
      · rw [if_pos e, if_neg (by omega), add_zero, e', sub_self]
    · simp only [if_true, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hne
      exact .inl ⟨rfl, hne⟩
  have hin : ∀ k ≤ n, unfoldWeight u k ≠ 0 → k = n ∨ k = s ∨
      k = (if (s : ℕ) + 1 = n then 0 else (s : ℕ) + 1) := fun k hk hne => by
    rcases hval k hk hne with h | ⟨hlt, hu, -⟩
    · exact .inl h.1
    · by_contra hcon
      simp only [not_or] at hcon
      exact hu (hsupp k hlt hcon.2.1 hcon.2.2)
  rcases eq_or_ne ((s : ℕ) + 1) n with hsn | hsn
  · -- the pair is the two ends of the cut
    simp only [hsn, if_true] at hin
    rcases min_choice (u 0) (u ⟨n - 1, by omega⟩) with hm | hm
    · refine ⟨n - 1, by omega, fun k hk hne => ?_⟩
      rw [Nat.mod_eq_of_lt (by omega)]
      rcases hval k hk hne with h | ⟨hlt, -, h₀, -⟩
      · omega
      · rcases hin k hk hne with h | h | h
        · omega
        · omega
        · subst h
          exact absurd hm.symm (h₀ rfl)
    · refine ⟨n, le_rfl, fun k hk hne => ?_⟩
      rw [Nat.mod_self]
      rcases hval k hk hne with h | ⟨hlt, -, -, h₁⟩
      · omega
      · rcases hin k hk hne with h | h | h
        · omega
        · subst h
          refine absurd ?_ (h₁ hsn)
          rw [foldMin, hm]
          exact congrArg u (Fin.ext (by simp; omega))
        · omega
  · refine ⟨s, by omega, fun k hk hne => ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    rw [if_neg hsn] at hin
    rcases hin k hk hne with h | h | h
    · subst h
      rcases hμ0 with h | h
      · simp [unfoldWeight, h] at hne
      · exact absurd h hsn
    · omega
    · omega

omit [NeZero n] in
/-- Folding is continuous. -/
theorem continuous_foldJoin : Continuous (foldJoin n) := by
  refine continuous_pi ?_
  rintro (c | r) <;> simp only [foldJoin, foldWeight, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> fun_prop

/-- Unfolding is continuous. -/
theorem continuous_unfoldJoin : Continuous (unfoldJoin : (Vertex n → ℝ) → ℕ → ℝ) := by
  refine continuous_pi fun k => ?_
  unfold unfoldJoin unfoldWeight foldMin
  split_ifs <;> fun_prop

/-- **The two joins are homeomorphic** by folding. -/
theorem exists_homeomorph_foldJoin (hn : 3 ≤ n) :
    ∃ e : ↥(realization (2 * (n + 1)) (joinFacets n)) ≃ₜ ↥(faceSpace (joinFaces n)),
      ∀ x, (e x : Vertex n → ℝ) = foldJoin n x := by
  have hF : ∀ x ∈ realization (2 * (n + 1)) (joinFacets n),
      foldJoin n x ∈ faceSpace (joinFaces n) := fun x hx => by
    obtain ⟨h0, -, h1, hA, hB⟩ := Canon.FacetComplex.mem_realization_joinFacets.1 hx
    refine mem_faceSpace_joinFaces.2 ⟨⟨?_, ?_⟩, exists_support_foldWeight hn hA,
      exists_support_foldWeight hn hB⟩
    · rintro (c | r)
      · exact foldWeight_nonneg h0 c
      · exact foldWeight_nonneg (fun k => h0 _) r
    · rw [two_mul, sum_range_add] at h1
      simp [foldJoin, sum_foldWeight hn, h1]
  have hB : ∀ y ∈ faceSpace (joinFaces n),
      unfoldJoin y ∈ realization (2 * (n + 1)) (joinFacets n) ∧ foldJoin n (unfoldJoin y) = y := by
    intro y hy
    obtain ⟨⟨h0, h1⟩, hA, hB⟩ := mem_faceSpace_joinFaces.1 hy
    have hl : ∀ k ≤ n, unfoldJoin y k = unfoldWeight (fun c => y (.inl c)) k :=
      fun k hk => if_pos hk
    have hr : ∀ k ≤ n, unfoldJoin y (n + 1 + k) = unfoldWeight (fun c => y (.inr c)) k := by
      intro k hk
      rw [unfoldJoin, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    have hfl : ∀ c, foldWeight n (unfoldJoin y) c = y (.inl c) := fun c => by
      rw [← foldWeight_unfoldWeight hn (u := fun c => y (.inl c)) c]
      simp only [foldWeight, hl _ c.isLt.le, hl n le_rfl]
    have hfr : ∀ c, foldWeight n (fun k => unfoldJoin y (n + 1 + k)) c = y (.inr c) := fun c => by
      rw [← foldWeight_unfoldWeight hn (u := fun c => y (.inr c)) c]
      simp only [foldWeight, hr _ c.isLt.le, hr n le_rfl]
    refine ⟨Canon.FacetComplex.mem_realization_joinFacets.2 ⟨fun k => ?_, fun k hk => ?_, ?_, ?_,
      ?_⟩, funext fun v => Sum.casesOn v hfl hfr⟩
    · unfold unfoldJoin
      split_ifs
      exacts [unfoldWeight_nonneg hn (fun c => h0 _) _, unfoldWeight_nonneg hn (fun c => h0 _) _,
        le_rfl]
    · rw [unfoldJoin, if_neg (by omega), if_neg (by omega)]
    · rw [two_mul, sum_range_add, ← sum_foldWeight hn, ← sum_foldWeight hn, sum_congr rfl
        fun c _ => hfl c, sum_congr rfl fun c _ => hfr c, ← Fintype.sum_sum_type]
      exact h1
    · obtain ⟨m, hm, h⟩ := isEdgeSupported_unfoldWeight hn (fun c => h0 (.inl c)) hA
      exact ⟨m, hm, fun k hk hne => h k hk (hl k hk ▸ hne)⟩
    · obtain ⟨m, hm, h⟩ := isEdgeSupported_unfoldWeight hn (fun c => h0 (.inr c)) hB
      exact ⟨m, hm, fun k hk hne => h k hk (hr k hk ▸ hne)⟩
  refine ⟨{
    toFun := fun x => ⟨foldJoin n x.1, hF x.1 x.2⟩
    invFun := fun y => ⟨unfoldJoin y.1, (hB y.1 y.2).1⟩
    left_inv := fun x => Subtype.ext ?_
    right_inv := fun y => Subtype.ext ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun x => rfl⟩
  · obtain ⟨h0, hz, -, hA, hB⟩ := Canon.FacetComplex.mem_realization_joinFacets.1 x.2
    funext k
    show unfoldJoin _ k = _
    unfold unfoldJoin
    split_ifs with a b
    · exact unfoldWeight_foldWeight hn h0 hA a
    · exact (unfoldWeight_foldWeight hn (fun k => h0 _) hB (by omega)).trans
        (congrArg x.1 (by omega))
    · exact (hz k (by omega)).symm
  · exact (hB y.1 y.2).2
  · exact (continuous_foldJoin.comp continuous_subtype_val).subtype_mk _
  · exact (continuous_unfoldJoin.comp continuous_subtype_val).subtype_mk _

/-- **The join of two cycles is the three-sphere.** -/
theorem nonempty_homeomorph_joinSpace (hn : 3 ≤ n) :
    Nonempty (↥(faceSpace (joinFaces n)) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨e, -⟩ := exists_homeomorph_foldJoin (n := n) hn
  obtain ⟨g, -⟩ := Canon.FacetComplex.exists_homeomorph_joinFacets (show 2 ≤ n by omega)
  exact ⟨e.symm.trans g.symm⟩

omit [NeZero n] in
/-- An edge from a column to a row folds to the arc with the same ends. -/
theorem foldJoin_edgePoint (i j : Fin n) (s : ℝ) :
    foldJoin n (edgePoint i (n + 1 + j) s) =
      Sum.elim (Pi.single i (1 - s)) (Pi.single j s) := by
  have hi := i.isLt
  have hj := j.isLt
  have hl : ∀ k ≤ n, edgePoint i (n + 1 + j) s k = if k = (i : ℕ) then 1 - s else 0 :=
    fun k hk => by simp [edgePoint, show k ≠ n + 1 + j by omega]
  have hr : ∀ k, edgePoint i (n + 1 + j) s (n + 1 + k) = if k = (j : ℕ) then s else 0 :=
    fun k => by simp [edgePoint, show n + 1 + k ≠ (i : ℕ) by omega]
  funext v
  rcases v with c | r
  · simp [foldJoin, foldWeight, hl _ c.isLt.le, hl n le_rfl, Pi.single_apply, hi.ne', Fin.ext_iff]
  · simp [foldJoin, foldWeight, hr, Pi.single_apply, hj.ne', Fin.ext_iff]

end LowDimensionalTopology.GridJoin
