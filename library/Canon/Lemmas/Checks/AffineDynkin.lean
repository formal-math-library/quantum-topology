import Canon.Lemmas.Graph.SmallNorm.Dynkin

/-!
# The connected graphs of norm two

The extended and the infinite Dynkin diagrams are the graphs that can be principal graphs in
index four. They are exactly the connected graphs without loops whose norm is two.

## Main results

* `Checks.AffineDynkin.graphNorm_eq_two_iff`: a connected graph without loops has norm `2` exactly
  if it is an extended diagram `Ã_n` (`n ≥ 1`), `D̃_n` (`n ≥ 4`), `Ẽ₆`, `Ẽ₇`, `Ẽ₈` or one of the
  infinite diagrams `A_∞`, `A_{∞,∞}`, `D_∞`.
-/

open scoped ENNReal

namespace Checks.AffineDynkin

open SmallNormGraph PointedGraph

universe u

variable {V : Type u} {W : Type*} {B : W → W → ℕ}

/-- A positive vector `x` with `B x ≤ 2 x` bounds the norm by `2`. -/
theorem graphNorm_le_two (G : PointedGraph V) (h : Iso G.adj B) (x : W → ℕ) (hx : ∀ a, 0 < x a)
    (hB : ∀ a (u : Finset W), ∑ b ∈ u, B a b * x b ≤ 2 * x a) : G.graphNorm ≤ 2 := by
  obtain ⟨e, he⟩ := h
  refine (FinsuppOpNorm.le_ofReal_of_pos (fun v w => (G.adj v w : ℝ)) G.graphNorm rfl
    (fun v w => Nat.cast_nonneg _) (fun v w => by rw [G.adj_comm]) (fun v => (x (e.symm v) : ℝ))
    (fun v => Nat.cast_pos.2 (hx _)) zero_le_two fun v u => ?_).trans_eq (by simp)
  have h2 : ∑ j ∈ u, (G.adj v j : ℝ) * x (e.symm j) =
      ∑ b ∈ u.map e.symm.toEmbedding, (B (e.symm v) b : ℝ) * x b := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ => by simp [← he]
  rw [h2]
  exact_mod_cast hB (e.symm v) (u.map e.symm.toEmbedding)

/-- The same for a finite graph, with the sums over all vertices. -/
theorem graphNorm_le_two_of_fintype [Fintype W] (G : PointedGraph V) (h : Iso G.adj B) (x : W → ℕ)
    (hx : ∀ a, 0 < x a) (hB : ∀ a, ∑ b, B a b * x b ≤ 2 * x a) : G.graphNorm ≤ 2 :=
  graphNorm_le_two G h x hx fun a u =>
    (Finset.sum_le_sum_of_subset (Finset.subset_univ u)).trans (hB a)

/-- A path forked at both ends has norm at most `2`. -/
theorem graphNorm_le_two_of_forkTwo (G : PointedGraph V) {n : ℕ} (hn : 4 ≤ n)
    (h : Iso G.adj (onFin (forkTwoAdj n) (n + 1))) : G.graphNorm ≤ 2 := by
  let x : ℕ → ℕ := fun i => if i < 2 ∨ n ≤ i + 1 then 1 else 2
  have xone : ∀ i, (i < 2 ∨ n ≤ i + 1) → x i = 1 := fun i h => if_pos h
  have xtwo : ∀ i, x i ≤ 2 := fun i => by simp only [x]; split_ifs <;> omega
  have xin : ∀ i, 2 ≤ i → i + 1 < n → x i = 2 := fun i h h' => if_neg (by omega)
  refine graphNorm_le_two_of_fintype G h (fun i => x i)
    (fun i => by simp only [x]; split_ifs <;> omega) fun a => ?_
  simp only [onFin]
  rw [Fin.sum_univ_eq_sum_range (fun b => forkTwoAdj n a b * x b) (n + 1)]
  have ha := a.isLt
  have hone : ∀ b, forkTwoAdj n a b ≤ 1 := fun b => by
    unfold forkTwoAdj forkAdj
    split_ifs <;> omega
  have hs : ∀ b, forkTwoAdj n a b ≠ 0 → forkTwoAdj n a b = 1 := fun b hb => by
    have := hone b
    omega
  rcases (by omega : (a : ℕ) < 2 ∨ n ≤ a + 1 ∨ ((a : ℕ) = 2 ∧ n = 4) ∨ ((a : ℕ) = 2 ∧ 4 < n) ∨
      (2 < (a : ℕ) ∧ a + 2 = n) ∨ (2 < (a : ℕ) ∧ a + 2 < n)) with h | h | h | h | h | h
  · refine (sum_mul_le_sum x {2} _ hone fun b _ hb => ?_).trans ?_
    · have := forkTwoAdj_eq_one_iff.1 (hs b hb)
      simp
      omega
    · rw [Finset.sum_singleton, xone _ (.inl h)]
      exact xtwo 2
  · refine (sum_mul_le_sum x {n - 2} _ hone fun b _ hb => ?_).trans ?_
    · have := forkTwoAdj_eq_one_iff.1 (hs b hb)
      simp
      omega
    · rw [Finset.sum_singleton, xone _ (.inr h)]
      exact xtwo _
  · refine (sum_mul_le_sum x {0, 1, 3, 4} _ hone fun b _ hb => ?_).trans ?_
    · have := forkTwoAdj_eq_one_iff.1 (hs b hb)
      simp
      omega
    · obtain ⟨h1, rfl⟩ := h
      simp [x, h1]
  · refine (sum_mul_le_sum x {0, 1, 3} _ hone fun b _ hb => ?_).trans ?_
    · have := forkTwoAdj_eq_one_iff.1 (hs b hb)
      simp
      omega
    · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
        xone 0 (.inl (by omega)), xone 1 (.inl (by omega)), xin a (by omega) (by omega)]
      have := xtwo 3
      omega
  · refine (sum_mul_le_sum x {n - 3, n - 1, n} _ hone fun b _ hb => ?_).trans ?_
    · have := forkTwoAdj_eq_one_iff.1 (hs b hb)
      simp
      omega
    · rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton, xone (n - 1) (.inr (by omega)), xone n (.inr (by omega)),
        xin a (by omega) (by omega)]
      have := xtwo (n - 3)
      omega
  · refine (sum_mul_le_sum x {(a : ℕ) - 1, (a : ℕ) + 1} _ hone fun b _ hb => ?_).trans ?_
    · have := forkTwoAdj_eq_one_iff.1 (hs b hb)
      simp
      omega
    · rw [Finset.sum_pair (by omega), xin a (by omega) (by omega)]
      have := xtwo ((a : ℕ) - 1)
      have := xtwo ((a : ℕ) + 1)
      omega

/-- The extended models have norm at most `2`. -/
theorem graphNorm_le_two_of_extended (G : PointedGraph V) (h : Extended G.adj) :
    G.graphNorm ≤ 2 := by
  rcases h with ⟨n, -, h⟩ | ⟨n, hn, h⟩ | h | h | h
  · refine graphNorm_le_two_of_fintype G h (fun _ => 1) (fun _ => one_pos) fun a => le_of_eq ?_
    simp only [onFin, cycleAdj, mul_one, Finset.sum_add_distrib]
    have h1 : ∀ b : Fin (n + 1), (((a : ℕ) + 1) % (n + 1) = b) ↔ b = a + 1 := fun b => by
      rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      exact eq_comm
    have h2 : ∀ b : Fin (n + 1), (((b : ℕ) + 1) % (n + 1) = a) ↔ b = a - 1 := fun b => by
      rw [eq_sub_iff_add_eq, Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    simp [h1, h2]
  · exact graphNorm_le_two_of_forkTwo G hn h
  · exact graphNorm_le_two_of_fintype G h ![1, 2, 3, 2, 1, 2, 1] (by decide) (by decide)
  · exact graphNorm_le_two_of_fintype G h ![1, 2, 3, 4, 3, 2, 1, 2] (by decide) (by decide)
  · exact graphNorm_le_two_of_fintype G h ![2, 4, 6, 5, 4, 3, 2, 1, 3] (by decide) (by decide)

/-- The infinite models have norm at most `2`. -/
theorem graphNorm_le_two_of_infinite (G : PointedGraph V) (h : Infinite G.adj) :
    G.graphNorm ≤ 2 := by
  rcases h with h | h | h
  · refine graphNorm_le_two G h (fun _ => 1) (fun _ => one_pos) fun a u => ?_
    refine (sum_mul_le_sum (fun _ => 1) {a - 1, a + 1} u (fun b => pathAdj_le_one a b)
      fun b _ hb => ?_).trans ?_
    · have := (ite_ne_right_iff.1 hb).1
      simp
      omega
    · rw [Finset.sum_const, smul_eq_mul, mul_one]
      exact Finset.card_le_two
  · refine graphNorm_le_two G h (fun _ => 1) (fun _ => one_pos) fun a u => ?_
    calc ∑ b ∈ u, intPathAdj a b * 1 ≤ ∑ b ∈ u, if b ∈ ({a - 1, a + 1} : Finset ℤ) then 1 else 0 :=
          Finset.sum_le_sum fun b _ => by
            unfold intPathAdj
            simp only [Finset.mem_insert, Finset.mem_singleton]
            split_ifs <;> omega
      _ ≤ ({a - 1, a + 1} : Finset ℤ).card := by
          rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one]
          exact Finset.card_le_card Finset.inter_subset_right
      _ ≤ 2 * 1 := Finset.card_le_two
  · refine graphNorm_le_two G h (fun i => if i < 2 then 1 else 2)
      (fun i => by split_ifs <;> omega) fun a u => ?_
    have hs : ∀ b, forkAdj a b ≠ 0 → (a + 1 = b ∧ 1 ≤ a) ∨ (b + 1 = a ∧ 1 ≤ b) ∨
        (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := fun b hb => (ite_ne_right_iff.1 hb).1
    rcases (by omega : a < 2 ∨ a = 2 ∨ 3 ≤ a) with ha | ha | ha
    · refine (sum_mul_le_sum _ {2} u (fun b => forkAdj_le_one a b) fun b _ hb => ?_).trans ?_
      · have := hs b hb
        simp
        omega
      · simp [ha]
    · subst ha
      refine (sum_mul_le_sum _ {0, 1, 3} u (fun b => forkAdj_le_one 2 b) fun b _ hb => ?_).trans ?_
      · have := hs b hb
        simp
        omega
      · simp
    · refine (sum_mul_le_sum _ {a - 1, a + 1} u (fun b => forkAdj_le_one a b)
        fun b _ hb => ?_).trans ?_
      · have := hs b hb
        simp
        omega
      · rw [Finset.sum_pair (by omega)]
        split_ifs <;> omega

/-- A graph is a model as soon as it is isomorphic to a diagram that the model is isomorphic
to. -/
theorem iso_of_underlyingIsomorphic {W' : Type*} {Γ : PointedGraph V} {D : PointedGraph W'}
    (h : Γ.UnderlyingIsomorphic D) (e : W ≃ W') (he : ∀ a b, D.adj (e a) (e b) = B a b) :
    Iso Γ.adj B := by
  obtain ⟨f, hf⟩ := h
  refine ⟨e.trans f.symm, fun a b => ?_⟩
  rw [← hf, Equiv.trans_apply, Equiv.trans_apply, f.apply_symm_apply, f.apply_symm_apply, he]

/-- A model that is isomorphic to a diagram, as a relabelling. -/
theorem exists_equiv_of_forall {W' : Type*} {D : PointedGraph W'} (hB : ∀ a b, B a b = B b a)
    (w : W) (h : ∀ M : PointedGraph W, Iso M.adj B → M.UnderlyingIsomorphic D) :
    ∃ e : W ≃ W', ∀ a b, D.adj (e a) (e b) = B a b :=
  h ⟨B, hB, w⟩ ⟨Equiv.refl W, fun _ _ => rfl⟩

/-- The graphs isomorphic to an extended diagram are the extended models. -/
theorem extended_iff (Γ : PointedGraph V) :
    Extended Γ.adj ↔
      (∃ n, 1 ≤ n ∧ Γ.UnderlyingIsomorphic (affineDynkinA n)) ∨
        (∃ n, 4 ≤ n ∧ Γ.UnderlyingIsomorphic (affineDynkinD n)) ∨
        Γ.UnderlyingIsomorphic affineDynkinE6 ∨ Γ.UnderlyingIsomorphic affineDynkinE7 ∨
        Γ.UnderlyingIsomorphic affineDynkinE8 := by
  refine ⟨Extended.underlyingIsomorphic, fun h => ?_⟩
  rcases h with ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | h | h | h
  · obtain ⟨e, he⟩ := exists_equiv_of_forall (B := onFin (cycleAdj n) (n + 1))
      (fun a b => Nat.add_comm _ _) 0 fun M => underlyingIsomorphic_affineDynkinA
    exact .inl ⟨n, hn, iso_of_underlyingIsomorphic h e he⟩
  · obtain ⟨e, he⟩ := exists_equiv_of_forall (B := onFin (forkTwoAdj n) (n + 1))
      (fun a b => by unfold onFin forkTwoAdj forkAdj; split_ifs <;> omega) 0
      fun M => underlyingIsomorphic_affineDynkinD hn
    exact .inr (.inl ⟨n, hn, iso_of_underlyingIsomorphic h e he⟩)
  · exact .inr (.inr (.inl (iso_of_underlyingIsomorphic h (Equiv.refl _) (by decide))))
  · exact .inr (.inr (.inr (.inl (iso_of_underlyingIsomorphic h (Equiv.refl _) (by decide)))))
  · exact .inr (.inr (.inr (.inr (iso_of_underlyingIsomorphic h (Equiv.ofBijective
      (![7, 6, 5, 4, 3, 2, 1, 0, 8] : Fin 9 → Fin 9) (by decide)) (by decide)))))

/-- The graphs isomorphic to an infinite diagram are the infinite models. -/
theorem infinite_iff (Γ : PointedGraph V) :
    Infinite Γ.adj ↔
      Γ.UnderlyingIsomorphic dynkinAInfty ∨ Γ.UnderlyingIsomorphic dynkinAInftyInfty ∨
        Γ.UnderlyingIsomorphic dynkinDInfty := by
  refine ⟨Infinite.underlyingIsomorphic, fun h => ?_⟩
  rcases h with h | h | h
  · refine .inl (iso_of_underlyingIsomorphic h (Equiv.refl _) fun a b => ?_)
    refine ofSimpleGraph_adj_eq _ _ (by simp only [pathAdj]; split <;> omega) ?_
    simp only [SimpleGraph.fromRel_adj, Equiv.refl_apply, pathAdj]
    split <;> omega
  · refine .inr (.inl (iso_of_underlyingIsomorphic h (Equiv.refl _) fun a b => ?_))
    refine ofSimpleGraph_adj_eq _ _ (by simp only [intPathAdj]; split <;> omega) ?_
    simp only [SimpleGraph.fromRel_adj, Equiv.refl_apply, intPathAdj]
    split <;> omega
  · refine .inr (.inr (iso_of_underlyingIsomorphic h (Equiv.refl _) fun a b => ?_))
    refine ofSimpleGraph_adj_eq _ _ (by simp only [forkAdj]; split <;> omega) ?_
    simp only [SimpleGraph.fromRel_adj, Equiv.refl_apply, forkAdj]
    split <;> omega

/-- **The graphs of norm two.** A connected graph without loops has norm `2` exactly if it is an
extended Dynkin diagram or one of the three infinite ones. -/
theorem graphNorm_eq_two_iff (Γ : PointedGraph V) (loopless : ∀ v, Γ.adj v v = 0)
    (conn : Γ.IsConnected) :
    Γ.graphNorm = 2 ↔
      ((∃ n, 1 ≤ n ∧ Γ.UnderlyingIsomorphic (affineDynkinA n)) ∨
          (∃ n, 4 ≤ n ∧ Γ.UnderlyingIsomorphic (affineDynkinD n)) ∨
          Γ.UnderlyingIsomorphic affineDynkinE6 ∨ Γ.UnderlyingIsomorphic affineDynkinE7 ∨
          Γ.UnderlyingIsomorphic affineDynkinE8) ∨
        (Γ.UnderlyingIsomorphic dynkinAInfty ∨ Γ.UnderlyingIsomorphic dynkinAInftyInfty ∨
          Γ.UnderlyingIsomorphic dynkinDInfty) := by
  rw [← extended_iff, ← infinite_iff]
  constructor
  · intro h
    rcases classify_of_graphNorm_le Γ loopless conn h.le with h' | h'
    · exact absurd h (h'.graphNorm_lt Γ).ne
    · exact h'
  · intro h
    refine le_antisymm (h.elim (graphNorm_le_two_of_extended Γ) (graphNorm_le_two_of_infinite Γ))
      (not_lt.1 fun hlt => ?_)
    obtain ⟨c, hc, hc2, hN⟩ := exists_normLE_of_graphNorm_lt Γ hlt
    exact h.elim (fun h => h.not_normLE hc hc2 hN) fun h => h.not_normLE hc hc2 hN

end Checks.AffineDynkin
