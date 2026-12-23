/-
The linking turn of two extended arcs at heights counts their crossings with signs.
-/
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.Arcs
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.PairTurn

/-!
# The crossings of two extended arcs

Two extended arcs at heights with the over segments above have as linking turn of their difference
`2πi` times the sum of the signs of the crossings between them: the box of their times is cut into
the boxes of their segments, which are free of zeros or hold one crossing.

## Main definitions

* `FloerLinks.OnePigment.MoveWrithe.Meets`: two segments of the chains make the crossing.
* `FloerLinks.OnePigment.MoveWrithe.IsBetween`: the crossing is between the arcs.

## Main results

* `FloerLinks.OnePigment.MoveWrithe.linkTurn_extendedArcs`: the count.
-/

noncomputable section

open Set Complex ComplexConjugate GlFoam FoamCat
open scoped Real
open FloerLinks.MovePlacement (EdgeChain)
open FloerLinks.SameLink (point point_eq overParam underParam overParam_mem underParam_mem
  point_overParam)

namespace FloerLinks.OnePigment.MoveWrithe

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {ε : ℝ} {C C' : EdgeChain D}

/-- The `k`-th segment of the one chain and the `l`-th of the other make the crossing `c`. -/
def Meets (C C' : EdgeChain D) (k l : ℕ) (c : Fin D.numCrossings) : Prop :=
  (0 < k ∧ k + 1 < C.length) ∧ (0 < l ∧ l + 1 < C'.length) ∧
    ((C.edge k = D.overEdge c ∧ C'.edge l = D.underEdge c) ∨
      (C.edge k = D.underEdge c ∧ C'.edge l = D.overEdge c))

/-- The crossing is made by inner segments of the two chains. -/
def IsBetween (C C' : EdgeChain D) (c : Fin D.numCrossings) : Prop :=
  ∃ k l, Meets C C' k l c

open Classical in
/-- **The crossings of two extended arcs.**  At heights with the over segments above, the linking
turn of the difference of two extended arcs is `2πi` times the sum of the signs of the crossings
between them. -/
theorem linkTurn_extendedArcs (hC : IsExtendedArc D U ε C) (hC' : IsExtendedArc D U ε C')
    (hε : IsCut D ε) (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m)
    (hne : C.edge 1 ≠ C'.edge 1) {Z Z' : ℝ → ℝ}
    (hover : ∀ c k l, Meets C C' k l c →
      (C.edge k = D.overEdge c → C'.edge l = D.underEdge c →
        Z' (C'.time l (underParam D c)) < Z (C.time k (overParam D c))) ∧
      (C.edge k = D.underEdge c → C'.edge l = D.overEdge c →
        Z (C.time k (underParam D c)) < Z' (C'.time l (overParam D c))))
    {H : ℝ × ℝ → ℝ × ℂ} {V : ℝ × ℝ → ℂ × ℂ}
    (hH : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      H p = (Z p.1 - Z' p.2, equivRealProdCLM.symm (C.path p.1 - C'.path p.2)))
    (hV : IsLiftOn H V (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    linkTurn H V 0 1 0 1 =
      2 * π * I * ∑ c, if IsBetween C C' c then (D.crossingSign c : ℂ) else 0 := by
  set L : ℝ := (C.length : ℝ)
  set L' : ℝ := (C'.length : ℝ)
  have hL : 0 < L := Nat.cast_pos.2 C.length_pos
  have hL' : 0 < L' := Nat.cast_pos.2 C'.length_pos
  have hmemI : ∀ {n : ℕ} {j : ℕ}, 0 < n → j ≤ n → (j : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun hn hj =>
    ⟨by positivity, (div_le_one (Nat.cast_pos.2 hn)).2 (Nat.cast_le.2 hj)⟩
  have hmix : ∀ a b, D.overEdge a ≠ D.underEdge b := fun a b e => Sum.inl_ne_inr
    (D.crossing_injective (a₁ := Sum.inl a) (a₂ := Sum.inr b) e)
  -- a zero is a crossing
  have hzero : ∀ {k l : ℕ} {τ σ : ℝ}, k < C.length → τ ∈ Icc (C.lo k) (C.hi k) →
      l < C'.length → σ ∈ Icc (C'.lo l) (C'.hi l) →
      (H (C.time k τ, C'.time l σ)).2 = 0 → ∃ c, Meets C C' k l c ∧
        ((C.edge k = D.overEdge c ∧ τ = overParam D c ∧ σ = underParam D c) ∨
          (C.edge k = D.underEdge c ∧ τ = underParam D c ∧ σ = overParam D c)) := by
    intro k l τ σ hk hτ hl hσ h0
    rw [hH _ ⟨C.time_mem hk hτ, C'.time_mem hl hσ⟩] at h0
    simp only [ContinuousLinearEquiv.map_eq_zero_iff, sub_eq_zero, C.path_time hk hτ,
      C'.path_time hl hσ] at h0
    rcases hC.runs_cases hC' hε hU hfit hk hτ hl hσ h0 with ⟨e, -⟩ | ⟨c, -, hk', hl', hc⟩
    · exact absurd e hne
    · exact ⟨c, ⟨hk', hl', hc.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩⟩,
        hc.imp (fun h => ⟨h.1, h.2.2⟩) fun h => ⟨h.1, h.2.2⟩⟩
  -- no zero lies on a line between two segments
  have hline : ∀ {k : ℕ} {τ : ℝ} {K : EdgeChain D}, IsExtendedArc D U ε K → 0 < k →
      k + 1 < K.length → τ ∈ Ioo (0 : ℝ) 1 → ∀ j : ℕ, K.time k τ ≠ (j : ℝ) / K.length := by
    intro k τ K _ h₀ h₁ hτ j e
    have hlo : K.lo k = 0 := if_neg h₀.ne'
    have hhi : K.hi k = 1 := if_neg h₁.ne
    rw [EdgeChain.time, hlo, hhi, sub_zero, sub_zero, div_one,
      div_left_inj' (Nat.cast_ne_zero.2 K.length_pos.ne')] at e
    have h₂ : (k : ℝ) < j := by linarith [hτ.1]
    have h₃ : (j : ℝ) < k + 1 := by linarith [hτ.2]
    have : k < j := by exact_mod_cast h₂
    have : j < k + 1 := by exact_mod_cast h₃
    omega
  have hgrid : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (∃ j : ℕ, p.1 = j / L) ∨ (∃ j : ℕ, p.2 = j / L') → (H p).2 ≠ 0 := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩ hj h0
    obtain ⟨k, hk, τ, hτ, rfl⟩ := C.exists_time hu
    obtain ⟨l, hl, σ, hσ, rfl⟩ := C'.exists_time hv
    obtain ⟨c, ⟨hk', hl', -⟩, hc⟩ := hzero hk hτ hl hσ h0
    rcases hc with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> rcases hj with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact hline hC hk'.1 hk'.2 (overParam_mem c) j hj
    · exact hline hC' hl'.1 hl'.2 (underParam_mem c) j hj
    · exact hline hC hk'.1 hk'.2 (underParam_mem c) j hj
    · exact hline hC' hl'.1 hl'.2 (overParam_mem c) j hj
  have hsides : ∀ {a b c d : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → c ∈ Icc (0 : ℝ) 1 →
      d ∈ Icc (0 : ℝ) 1 → a ≤ b → c ≤ d → (∃ j : ℕ, a = j / L) → (∃ j : ℕ, b = j / L) →
      (∃ j : ℕ, c = j / L') → (∃ j : ℕ, d = j / L') →
      IsLiftOn H V (boxSides a b c d) ∧ ∀ p ∈ boxSides a b c d, (H p).2 ≠ 0 := by
    intro a b c d ha hb hc hd hab hcd hja hjb hjc hjd
    have hsub : boxSides a b c d ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      (boxSides_subset hab hcd).trans
        (prod_mono (Icc_subset_Icc ha.1 hb.2) (Icc_subset_Icc hc.1 hd.2))
    refine ⟨hV.mono hsub, fun p hp => hgrid p (hsub hp) ?_⟩
    rcases hp with ((⟨-, h⟩ | ⟨h, -⟩) | ⟨-, h⟩) | ⟨h, -⟩ <;> rw [mem_singleton_iff] at h <;>
      simp only [h, hja, hjb, hjc, hjd, true_or, or_true]
  have hj0 : ∀ n : ℝ, ∃ j : ℕ, (0 : ℝ) = j / n := fun n => ⟨0, by simp⟩
  have hdegenerate : ∀ {a b c d : ℝ}, a ≤ b → c ≤ d →
      Icc a b ×ˢ Icc c d ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
      (∀ p ∈ Icc a b ×ˢ Icc c d, (∃ j : ℕ, p.1 = j / L) ∨ ∃ j : ℕ, p.2 = j / L') →
      linkTurn H V a b c d = 0 := fun hab hcd hsub hj =>
    linkTurn_eq_zero hab hcd (hV.mono hsub) fun p hp => hgrid p (hsub hp) (hj p hp)
  -- the rows and the cells
  have hrows : ∀ j ≤ C.length, linkTurn H V 0 ((j : ℝ) / L) 0 1 =
      ∑ k ∈ Finset.range j, linkTurn H V ((k : ℝ) / L) (((k + 1 : ℕ) : ℝ) / L) 0 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, Nat.cast_zero, zero_div]
      exact hdegenerate le_rfl zero_le_one (prod_mono (Icc_subset_Icc le_rfl zero_le_one) le_rfl)
        fun p hp => .inl ⟨0, by simpa using le_antisymm hp.1.2 hp.1.1⟩
    | succ j ih =>
      intro hj
      obtain ⟨h₁, h₂⟩ := hsides (left_mem_Icc.2 zero_le_one) (hmemI C.length_pos hj)
        (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (by positivity) zero_le_one
        (hj0 L) ⟨_, rfl⟩ (hj0 L') ⟨C'.length, (div_self hL'.ne').symm⟩
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hj), linkTurn_split_fst (by positivity)
        (div_le_div_of_nonneg_right (Nat.cast_le.2 j.le_succ) hL.le) h₁ h₂]
  have hcols : ∀ k < C.length, ∀ j ≤ C'.length,
      linkTurn H V ((k : ℝ) / L) (((k + 1 : ℕ) : ℝ) / L) 0 ((j : ℝ) / L') =
        ∑ l ∈ Finset.range j, linkTurn H V ((k : ℝ) / L) (((k + 1 : ℕ) : ℝ) / L)
          ((l : ℝ) / L') (((l + 1 : ℕ) : ℝ) / L') := by
    intro k hk j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, Nat.cast_zero, zero_div]
      exact hdegenerate (div_le_div_of_nonneg_right (Nat.cast_le.2 k.le_succ) hL.le) le_rfl
        (prod_mono (Icc_subset_Icc (by positivity) (hmemI C.length_pos hk).2)
          (Icc_subset_Icc le_rfl zero_le_one))
        fun p hp => .inr ⟨0, by simpa using le_antisymm hp.2.2 hp.2.1⟩
    | succ j ih =>
      intro hj
      obtain ⟨h₁, h₂⟩ := hsides (hmemI C.length_pos hk.le) (hmemI C.length_pos hk)
        (left_mem_Icc.2 zero_le_one) (hmemI C'.length_pos hj)
        (div_le_div_of_nonneg_right (Nat.cast_le.2 k.le_succ) hL.le) (by positivity)
        ⟨_, rfl⟩ ⟨_, rfl⟩ (hj0 L') ⟨_, rfl⟩
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hj), linkTurn_split_snd (by positivity)
        (div_le_div_of_nonneg_right (Nat.cast_le.2 j.le_succ) hL'.le) h₁ h₂]
  have hcell : ∀ k < C.length, ∀ l < C'.length,
      linkTurn H V ((k : ℝ) / L) (((k + 1 : ℕ) : ℝ) / L) ((l : ℝ) / L')
          (((l + 1 : ℕ) : ℝ) / L') =
        2 * π * I * ∑ c, if Meets C C' k l c then (D.crossingSign c : ℂ) else 0 := by
    intro k hk l hl
    have hab : (k : ℝ) / L ≤ ((k + 1 : ℕ) : ℝ) / L :=
      div_le_div_of_nonneg_right (Nat.cast_le.2 k.le_succ) hL.le
    have hcd : (l : ℝ) / L' ≤ ((l + 1 : ℕ) : ℝ) / L' :=
      div_le_div_of_nonneg_right (Nat.cast_le.2 l.le_succ) hL'.le
    have hbox : Icc ((k : ℝ) / L) (((k + 1 : ℕ) : ℝ) / L) ×ˢ
        Icc ((l : ℝ) / L') (((l + 1 : ℕ) : ℝ) / L') ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      prod_mono (Icc_subset_Icc (by positivity) (hmemI C.length_pos hk).2)
        (Icc_subset_Icc (by positivity) (hmemI C'.length_pos hl).2)
    have hparam : ∀ {K : EdgeChain D} {i : ℕ}, i < K.length → ∀ {u : ℝ},
        u ∈ Icc ((i : ℝ) / K.length) (((i + 1 : ℕ) : ℝ) / K.length) →
        ∃ τ ∈ Icc (K.lo i) (K.hi i), K.time i τ = u ∧
          τ = K.lo i + (u * K.length - i) * (K.hi i - K.lo i) := by
      intro K i hi u hu
      obtain ⟨-, hlt, -⟩ := K.lo_lt_hi hi
      have hn : (0 : ℝ) < K.length := Nat.cast_pos.2 K.length_pos
      obtain ⟨h₁, h₂⟩ := hu
      rw [div_le_iff₀ hn] at h₁
      rw [le_div_iff₀ hn] at h₂
      push_cast at h₂
      refine ⟨_, ⟨by nlinarith, by nlinarith⟩, ?_, rfl⟩
      rw [EdgeChain.time, add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.2 hlt).ne',
        add_sub_cancel, mul_div_cancel_right₀ _ hn.ne']
    by_cases hmeet : ∃ c, Meets C C' k l c
    swap
    · rw [linkTurn_eq_zero hab hcd (hV.mono hbox) fun p hp h0 => ?_, Finset.sum_eq_zero
        fun c _ => if_neg fun h => hmeet ⟨c, h⟩, mul_zero]
      obtain ⟨τ, hτ, e, -⟩ := hparam hk hp.1
      obtain ⟨σ, hσ, e', -⟩ := hparam hl hp.2
      obtain ⟨c, hc, -⟩ := hzero hk hτ hl hσ (by rw [e, e']; exact h0)
      exact hmeet ⟨c, hc⟩
    obtain ⟨c, hc⟩ := hmeet
    have huniq : ∀ c', Meets C C' k l c' → c' = c := by
      intro c' hc'
      rcases hc.2.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases hc'.2.2 with ⟨h', -⟩ | ⟨h', -⟩
      · exact Sum.inl_injective (D.crossing_injective (h'.symm.trans h))
      · exact absurd (h.symm.trans h') (hmix _ _)
      · exact absurd (h'.symm.trans h) (hmix _ _)
      · exact Sum.inr_injective (D.crossing_injective (h'.symm.trans h))
    rw [Finset.sum_eq_single c (fun c' _ h => if_neg fun hm => h (huniq c' hm))
      (fun h => absurd (Finset.mem_univ c) h), if_pos hc]
    obtain ⟨⟨hk0, hk1⟩, ⟨hl0, hl1⟩, hedge⟩ := hc
    have hlo : C.lo k = 0 := if_neg hk0.ne'
    have hhi : C.hi k = 1 := if_neg hk1.ne
    have hlo' : C'.lo l = 0 := if_neg hl0.ne'
    have hhi' : C'.hi l = 1 := if_neg hl1.ne
    obtain ⟨τ₀, σ₀, hτ₀, hσ₀, hmeet₀⟩ : ∃ τ₀ σ₀, τ₀ ∈ Ioo (0 : ℝ) 1 ∧ σ₀ ∈ Ioo (0 : ℝ) 1 ∧
        point D (C.edge k) τ₀ = point D (C'.edge l) σ₀ := by
      rcases hedge with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨_, _, overParam_mem c, underParam_mem c, by rw [h, h']; exact point_overParam c⟩
      · exact ⟨_, _, underParam_mem c, overParam_mem c,
          by rw [h, h']; exact (point_overParam c).symm⟩
    set v : ℂ := equivRealProdCLM.symm (D.head (C.edge k) - D.tail (C.edge k)) with hv
    set w : ℂ := equivRealProdCLM.symm (D.head (C'.edge l) - D.tail (C'.edge l)) with hw
    have hsnd : ∀ p ∈ Icc ((k : ℝ) / L) (((k + 1 : ℕ) : ℝ) / L) ×ˢ
        Icc ((l : ℝ) / L') (((l + 1 : ℕ) : ℝ) / L'),
        (H p).2 = (p.1 * L - k - τ₀) • v - (p.2 * L' - l - σ₀) • w := by
      intro p hp
      obtain ⟨τ, hτ, e, hτe⟩ := hparam hk hp.1
      obtain ⟨σ, hσ, e', hσe⟩ := hparam hl hp.2
      rw [hH p (hbox hp)]
      show equivRealProdCLM.symm (C.path p.1 - C'.path p.2) = _
      rw [← e, ← e', C.path_time hk hτ, C'.path_time hl hσ, hv, hw, ← map_smul, ← map_smul,
        ← map_sub]
      congr 1
      rw [hlo, hhi] at hτe
      rw [hlo', hhi'] at hσe
      show point D _ τ - point D _ σ = _
      rw [point_eq, point_eq] at hmeet₀ ⊢
      rw [← sub_eq_zero] at hmeet₀
      have hτ' : τ = p.1 * L - k := by rw [hτe]; ring
      have hσ' : σ = p.2 * L' - l := by rw [hσe]; ring
      rw [e, e', ← hτ', ← hσ', sub_smul, sub_smul]
      linear_combination (norm := module) hmeet₀
    have hne0 : ∀ p ∈ boxSides ((k : ℝ) / L) (((k + 1 : ℕ) : ℝ) / L) ((l : ℝ) / L')
        (((l + 1 : ℕ) : ℝ) / L'), (H p).2 ≠ 0 :=
      (hsides (hmemI C.length_pos hk.le) (hmemI C.length_pos hk) (hmemI C'.length_pos hl.le)
        (hmemI C'.length_pos hl) hab hcd ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩).2
    have hvw : (conj v * w).im =
        det2 (D.head (C.edge k) - D.tail (C.edge k)) (D.head (C'.edge l) - D.tail (C'.edge l)) := by
      simp [hv, hw, det2]
      ring
    have hdet := (D.crosses c).1
    have hvw0 : (conj v * w).im ≠ 0 := by
      rw [hvw]
      rcases hedge with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
      · exact hdet
      · intro e
        exact hdet (by simp only [det2] at e ⊢; linarith)
    obtain ⟨hpos, hneg⟩ := linkTurn_crossing hab hcd (hV.mono hbox) hvw0
      (σ := fun x => x * L - k - τ₀) (τ := fun y => y * L' - l - σ₀) (by fun_prop) (by fun_prop)
      (by simp [hL.ne', hτ₀.1]) (by simp [hL.ne', hτ₀.2]) (by simp [hL'.ne', hσ₀.1])
      (by simp [hL'.ne', hσ₀.2]) hsnd hne0
    have hat : ∀ p ∈ Icc ((k : ℝ) / L) (((k + 1 : ℕ) : ℝ) / L) ×ˢ
        Icc ((l : ℝ) / L') (((l + 1 : ℕ) : ℝ) / L'), (H p).2 = 0 →
        (C.edge k = D.overEdge c ∧ 0 < (H p).1) ∨ (C.edge k = D.underEdge c ∧ (H p).1 < 0) := by
      intro p hp h0
      obtain ⟨τ, hτ, e, -⟩ := hparam hk hp.1
      obtain ⟨σ, hσ, e', -⟩ := hparam hl hp.2
      obtain ⟨c', hc', hcase⟩ := hzero hk hτ hl hσ (by rw [e, e']; exact h0)
      obtain rfl := huniq c' hc'
      rw [hH p (hbox hp), ← e, ← e']
      rcases hcase with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
      · refine .inl ⟨h, sub_pos.2 ((hover c' k l hc').1 h ?_)⟩
        exact hedge.elim And.right fun h₂ => absurd (h.symm.trans h₂.1) (hmix _ _)
      · refine .inr ⟨h, sub_neg.2 ((hover c' k l hc').2 h ?_)⟩
        exact hedge.elim (fun h₂ => absurd (h₂.1.symm.trans h) (hmix _ _)) And.right
    have hou : D.overEdge c ≠ D.underEdge c := hmix c c
    rcases hedge with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [hpos fun p hp h0 => ((hat p hp h0).resolve_right fun e => hou (h.symm.trans e.1)).2,
        hvw, h, h', DrawnDiagram.crossingSign]
      unfold DrawnDiagram.IsPositive
      split_ifs <;> simp
    · rw [hneg fun p hp h0 => ((hat p hp h0).resolve_left fun e => hou (e.1.symm.trans h)).2,
        hvw, h, h', DrawnDiagram.crossingSign]
      have hswap : det2 (D.head (D.underEdge c) - D.tail (D.underEdge c))
          (D.head (D.overEdge c) - D.tail (D.overEdge c)) =
          -det2 (D.head (D.overEdge c) - D.tail (D.overEdge c))
            (D.head (D.underEdge c) - D.tail (D.underEdge c)) := by simp only [det2]; ring
      rw [hswap]
      unfold DrawnDiagram.IsPositive
      rcases lt_or_gt_of_ne hdet with hd | hd
      · rw [if_pos (neg_pos.2 hd), if_neg hd.not_gt]; simp
      · rw [if_neg (by linarith), if_pos hd]; simp
  -- the sum
  have hL1 : (C.length : ℝ) / L = 1 := div_self hL.ne'
  have hL1' : (C'.length : ℝ) / L' = 1 := div_self hL'.ne'
  have h := hrows C.length le_rfl
  rw [hL1] at h
  rw [h, Finset.sum_congr rfl (g := fun k => 2 * (π : ℂ) * I * ∑ c, ∑ l ∈ Finset.range C'.length,
    if Meets C C' k l c then (D.crossingSign c : ℂ) else 0) fun k hk => by
      have hc := hcols k (Finset.mem_range.1 hk) C'.length le_rfl
      rw [hL1'] at hc
      rw [hc, Finset.sum_congr rfl fun l hl =>
        hcell k (Finset.mem_range.1 hk) l (Finset.mem_range.1 hl), ← Finset.mul_sum,
        Finset.sum_comm],
    ← Finset.mul_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  split_ifs with hb
  · obtain ⟨k₀, l₀, hc⟩ := hb
    have hkl : ∀ {k l}, Meets C C' k l c → k = k₀ ∧ l = l₀ := by
      intro k l hkl
      obtain ⟨⟨a₀, a₁⟩, ⟨b₀, b₁⟩, h⟩ := hkl
      obtain ⟨⟨a₀', a₁'⟩, ⟨b₀', b₁'⟩, h'⟩ := hc
      rcases h with ⟨h, h₂⟩ | ⟨h, h₂⟩ <;> rcases h' with ⟨h', h₂'⟩ | ⟨h', h₂'⟩
      · exact ⟨C.edge_inj k (by omega) k₀ (by omega) (h.trans h'.symm),
          C'.edge_inj l (by omega) l₀ (by omega) (h₂.trans h₂'.symm)⟩
      · exact absurd (hC.eq_of_inner hC' a₀ a₁ b₀' b₁' (h.trans h₂'.symm)).2 hne
      · exact absurd (hC.eq_of_inner hC' a₀ a₁ b₀' b₁' (h.trans h₂'.symm)).2 hne
      · exact ⟨C.edge_inj k (by omega) k₀ (by omega) (h.trans h'.symm),
          C'.edge_inj l (by omega) l₀ (by omega) (h₂.trans h₂'.symm)⟩
    obtain ⟨⟨k0, k1⟩, ⟨l0, l1⟩, hedge⟩ := hc
    rw [Finset.sum_eq_single k₀, Finset.sum_eq_single l₀,
      if_pos ⟨⟨k0, k1⟩, ⟨l0, l1⟩, hedge⟩]
    · exact fun l _ hl => if_neg fun h => hl (hkl h).2
    · exact fun h => absurd (Finset.mem_range.2 (by omega)) h
    · exact fun k _ hk => Finset.sum_eq_zero fun l _ => if_neg fun h => hk (hkl h).1
    · exact fun h => absurd (Finset.mem_range.2 (by omega)) h
  · exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ =>
      if_neg fun h => hb ⟨k, l, h⟩

end FloerLinks.OnePigment.MoveWrithe
