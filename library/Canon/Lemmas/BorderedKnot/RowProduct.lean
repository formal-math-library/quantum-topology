/-
The product of the bimodule of a row with the type D structure above it.
-/
import Canon.Lemmas.BorderedKnot.CrossingNegative
import Canon.Lemmas.BorderedKnot.MaximumBimodule
import Canon.Lemmas.BorderedKnot.MinimumBimodule
import Canon.Lemmas.BorderedKnot.PairingChains
import Canon.Lemmas.BorderedKnot.RowPairing

/-!
# A row below a type D structure

A type D structure graded by a pairing of its points, tensored with the bimodule of a crossing,
a maximum or a minimum, is a type D structure graded by the pairing below that row.  Below a
minimum the product is defined as long as the ends of the minimum are not paired with each other:
then every chain of arcs and pairs leaves below the minimum.

## Main results

* `BorderedKnot.positiveCrossing_box`, `BorderedKnot.negativeCrossing_box`,
  `BorderedKnot.maximum_box`, `BorderedKnot.minimum_box`: a row below a type D structure.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k m₂ k₂ : ℕ} {S S₂ : Finset ℕ} {f : ℕ → ℕ}
variable {A : DAOperations m k S 0 0 ∅}

namespace DAOperations

/-- A type D structure with a share of a grading at each point, balanced on each pair, is
graded by the pairing. -/
theorem isGradedBy_of_halves {B : DAOperations m k S 0 0 ∅} (hB : B.IsDABimodule)
    (hm : IsOrientedMatching m S 0 ∅ (Sum.map f id)) (H : B.Gen → ℕ → ℚ)
    (hsum : ∀ g, B.alexander g = ∑ t ∈ Finset.Icc 1 m, H g t)
    (hbal : ∀ g as h, ∀ b : PureElement m k S, coeff (B.op g as h) b ≠ 0 →
      ∀ t ∈ Finset.Icc 1 m, H g t + H g (f t) = H h t + H h (f t) +
        ((if t ∈ S then -1 else 1) * (b.totalWeight t : ℚ) +
          (if f t ∈ S then -1 else 1) * (b.totalWeight (f t) : ℚ)) / 2) :
    B.IsGradedBy (Sum.map f id) := by
  refine ⟨hm, hB.maslov_op, fun g => Sum.elim (fun t => H g t + H g (f t)) fun _ => 0,
    fun g p hp => ?_, fun g => ?_, fun g as h b hb p hp => ?_⟩
  · rcases p with t | t
    · simp only [Sum.map_inl, Sum.elim_inl, (pairing_spec hm (Finset.inl_mem_disjSum.1 hp)).2.1]
      ring
    · rfl
  · have h2 : ∑ t ∈ Finset.Icc 1 m, H g (f t) = ∑ t ∈ Finset.Icc 1 m, H g t :=
      Finset.sum_nbij' f f (fun t ht => (pairing_spec hm ht).1)
        (fun t ht => (pairing_spec hm ht).1) (fun t ht => (pairing_spec hm ht).2.1)
        (fun t ht => (pairing_spec hm ht).2.1) fun _ _ => rfl
    simp only [boundaryPoints, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_add_distrib, Finset.sum_const_zero, add_zero, h2, hsum]
    ring
  · rcases p with t | t
    · have := hbal g as h b hb t (Finset.inl_mem_disjSum.1 hp)
      simp only [Sum.map_inl, Sum.elim_inl, mul_zero, add_zero]
      linarith
    · simp [boundaryPoints] at hp

variable {i c : ℕ}

/-- A bimodule of a crossing below a type D structure is graded by the pairing below the
crossing. -/
theorem isGradedBy_box_crossing {X : DAOperations m k₂ S₂ m k S}
    (hX : X.IsGradedBy (crossingArcs i)) (hA : A.IsGradedBy (Sum.map f id))
    (hB : (X.box A).IsDABimodule) :
    (X.box A).IsGradedBy (Sum.map (crossingPairing i f) id) := by
  obtain ⟨hWX, -, gX, hX1, hX2, hX3⟩ := hX
  obtain ⟨hm, γ, hA1, hA2, hA3⟩ := exists_pairing_grading hA
  have hin : ∀ {t}, t ∈ Finset.Icc 1 m → Equiv.swap i (i + 1) t ∈ Finset.Icc 1 m :=
    fun {t} ht => Finset.inr_mem_disjSum.1 (hWX (Sum.inl t) (Finset.inl_mem_disjSum.2 ht)).1
  refine isGradedBy_of_halves hB (crossingPairing_isOrientedMatching hWX hm)
    (fun g t => gX g.1.1 (Sum.inl t) + γ g.1.2 (Equiv.swap i (i + 1) t) / 2) (fun g => ?_)
    fun g as h b hb t ht => ?_
  · have e1 : ∑ s ∈ Finset.Icc 1 m, gX g.1.1 (Sum.inr s) =
        ∑ t ∈ Finset.Icc 1 m, gX g.1.1 (Sum.inl t) := by
      rw [← sum_swap_Icc (fun s => gX g.1.1 (Sum.inr s)) hin]
      exact Finset.sum_congr rfl fun t ht => hX1 g.1.1 _ (Finset.inl_mem_disjSum.2 ht)
    show X.alexander g.1.1 + A.alexander g.1.2 = _
    rw [hX2, hA2, Finset.sum_add_distrib, ← Finset.sum_div, sum_swap_Icc (γ g.1.2) hin]
    simp only [boundaryPoints, Finset.sum_disjSum, e1]
    ring
  · obtain ⟨steps, -, hp, hx⟩ := exists_steps_of_box hb
    have hu : Equiv.swap i (i + 1) t ∈ Finset.Icc 1 m := hin ht
    have hu' := (pairing_spec hm hu).1
    have hv : crossingPairing i f t ∈ Finset.Icc 1 m := hin hu'
    have e1 := hX3 _ _ _ b hx (Sum.inl t) (Finset.inl_mem_disjSum.2 ht)
    have e2 := hX3 _ _ _ b hx (Sum.inl (crossingPairing i f t)) (Finset.inl_mem_disjSum.2 hv)
    have e3 := hA3 steps _ _ hp _ hu
    simp only [crossingArcs, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add, add_zero,
      swap_crossingPairing] at e1 e2
    simp only [swap_crossingPairing, hA1 _ _ hu]
    linarith

/-- A bimodule of a maximum below a type D structure is graded by the pairing below the
maximum. -/
theorem isGradedBy_box_maximum (hc : 1 ≤ c) (hcm : c ≤ m + 1)
    {X : DAOperations (m + 2) k₂ S₂ m k S} (hX : X.IsGradedBy (maximumArcs c))
    (hA : A.IsGradedBy (Sum.map f id)) (hB : (X.box A).IsDABimodule) :
    (X.box A).IsGradedBy (Sum.map (maximumPairing c f) id) := by
  obtain ⟨hWX, -, gX, hX1, hX2, hX3⟩ := hX
  obtain ⟨hm, γ, hA1, hA2, hA3⟩ := exists_pairing_grading hA
  refine isGradedBy_of_halves hB (maximumPairing_isOrientedMatching hc hcm hWX hm)
    (fun g t => if t = c ∨ t = c + 1 then gX g.1.1 (Sum.inl t) / 2
      else gX g.1.1 (Sum.inl t) + γ g.1.2 (dropEnds c t) / 2) (fun g => ?_)
    fun g as h b hb t ht => ?_
  · have e1 : ∑ s ∈ Finset.Icc 1 m, gX g.1.1 (Sum.inr s) =
        ∑ s ∈ Finset.Icc 1 m, gX g.1.1 (Sum.inl (shiftUp c s)) :=
      Finset.sum_congr rfl fun s hs => (hX1 g.1.1 _ (Finset.inr_mem_disjSum.2 hs)).symm
    show X.alexander g.1.1 + A.alexander g.1.2 = _
    rw [hX2, hA2]
    simp only [boundaryPoints, Finset.sum_disjSum, e1, sum_shiftUp hc hcm, shiftUp_ne, or_self,
      if_false, dropEnds_shiftUp, Finset.sum_add_distrib, ← Finset.sum_div, true_or, or_true,
      if_true]
    ring
  · obtain ⟨steps, -, hp, hx⟩ := exists_steps_of_box hb
    have e1 := hX3 _ _ _ b hx (Sum.inl t) (Finset.inl_mem_disjSum.2 ht)
    by_cases h1 : t = c
    · subst h1
      have hg : ∀ Z : X.Gen, gX Z (Sum.inl (t + 1)) = gX Z (Sum.inl t) := fun Z => by
        simpa [maximumArcs] using hX1 Z _ (Finset.inl_mem_disjSum.2 ht)
      simp only [maximumArcs, Sum.elim_inl, if_true, mul_zero, add_zero] at e1
      simp only [maximumPairing, Nat.succ_ne_self, if_true, or_true, true_or, hg]
      linarith
    by_cases h2 : t = c + 1
    · subst h2
      have hg : ∀ Z : X.Gen, gX Z (Sum.inl c) = gX Z (Sum.inl (c + 1)) := fun Z => by
        simpa [maximumArcs] using hX1 Z _ (Finset.inl_mem_disjSum.2 ht)
      simp only [maximumArcs, Sum.elim_inl, h1, if_false, if_true, mul_zero, add_zero] at e1
      simp only [maximumPairing, h1, if_false, if_true, or_true, true_or, hg]
      linarith
    have hu := dropEnds_mem_Icc hc hcm ht h1 h2
    obtain ⟨hu', -⟩ := pairing_spec hm hu
    have e2 := hX3 _ _ _ b hx (Sum.inl (shiftUp c (f (dropEnds c t))))
      (Finset.inl_mem_disjSum.2 (shiftUp_mem_Icc hu'))
    have e3 := hA3 steps _ _ hp _ hu
    simp only [maximumArcs, Sum.elim_inl, Sum.elim_inr, h1, h2, shiftUp_ne, if_false, mul_zero,
      zero_add, add_zero] at e1 e2
    rw [show (if t < c then t else t - 2) = dropEnds c t from rfl] at e1
    rw [show (if shiftUp c (f (dropEnds c t)) < c then shiftUp c (f (dropEnds c t)) else
      shiftUp c (f (dropEnds c t)) - 2) = f (dropEnds c t) from dropEnds_shiftUp _ _] at e2
    simp only [maximumPairing, h1, h2, if_false, shiftUp_ne, or_self, dropEnds_shiftUp,
      hA1 _ _ hu]
    linarith

/-- A bimodule of a minimum below a type D structure whose pairing does not join the ends of the
minimum is graded by the pairing below the minimum. -/
theorem isGradedBy_box_minimum (hc : 1 ≤ c) (hcm : c + 1 ≤ m)
    {X : DAOperations (m - 2) k₂ S₂ m k S} (hX : X.IsGradedBy (minimumArcs c))
    (hA : A.IsGradedBy (Sum.map f id)) (hf : f c ≠ c + 1) (hB : (X.box A).IsDABimodule) :
    (X.box A).IsGradedBy (Sum.map (minimumPairing c f) id) := by
  obtain ⟨hWX, -, gX, hX1, hX2, hX3⟩ := hX
  obtain ⟨hm, γ, hA1, hA2, hA3⟩ := exists_pairing_grading hA
  have hc0 : c ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨hc, by omega⟩
  have hc1 : c + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, hcm⟩
  refine isGradedBy_of_halves hB (minimumPairing_isOrientedMatching hc hcm hWX hm hf)
    (fun g t => gX g.1.1 (Sum.inl t) +
      if f (shiftUp c t) = c ∨ f (shiftUp c t) = c + 1 then
        γ g.1.2 (shiftUp c t) + gX g.1.1 (Sum.inr c) / 2
      else γ g.1.2 (shiftUp c t) / 2) (fun g => ?_) fun g as h b hb t ht => ?_
  · show X.alexander g.1.1 + A.alexander g.1.2 = _
    rw [hX2, hA2]
    simp only [boundaryPoints, Finset.sum_disjSum, Finset.sum_add_distrib]
    have hz : gX g.1.1 (Sum.inr (c + 1)) = gX g.1.1 (Sum.inr c) := by
      simpa [minimumArcs] using hX1 g.1.1 _ (Finset.inr_mem_disjSum.2 hc0)
    obtain ⟨a1, a2, a3, -⟩ := pairing_spec hm hc0
    obtain ⟨b1, b2, b3, -⟩ := pairing_spec hm hc1
    have hf' : f (c + 1) ≠ c := fun e => hf ((congrArg f e).symm.trans b2)
    have hab : f c ≠ f (c + 1) := fun e => by
      have := (a2.symm.trans (congrArg f e)).trans b2
      omega
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    have hn : n + 2 - 2 = n := rfl
    have e1 : ∑ t ∈ Finset.Icc 1 (n + 2 - 2), gX g.1.1 (Sum.inl t) =
        ∑ t ∈ Finset.Icc 1 n, gX g.1.1 (Sum.inr (shiftUp c t)) :=
      Finset.sum_congr rfl fun t ht => (hX1 g.1.1 _ (Finset.inl_mem_disjSum.2 ht)).symm
    set G := γ g.1.2
    set z := gX g.1.1 (Sum.inr c)
    have hterm : ∀ t ∈ Finset.Icc 1 n,
        (if f (shiftUp c t) = c ∨ f (shiftUp c t) = c + 1 then G (shiftUp c t) + z / 2
          else G (shiftUp c t) / 2) = G (shiftUp c t) / 2 +
            ((if t = dropEnds c (f c) then (G c + z) / 2 else 0) +
              if t = dropEnds c (f (c + 1)) then (G (c + 1) + z) / 2 else 0) := by
      intro t ht
      have hs := shiftUp_mem_Icc (c := c) ht
      have he : ∀ e, f (f e) = e → f e ≠ c → f e ≠ c + 1 →
          (t = dropEnds c (f e) ↔ f (shiftUp c t) = e) := fun e h1 h2 h3 => by
        constructor
        · rintro rfl
          rw [shiftUp_dropEnds h2 h3, h1]
        · intro h
          rw [← h, (pairing_spec hm hs).2.1, dropEnds_shiftUp]
      simp only [he c a2 a3 hf, he (c + 1) b2 hf' b3]
      by_cases h1 : f (shiftUp c t) = c
      · have hg := hA1 g.1.2 _ hs
        rw [h1] at hg
        simp [h1, G, hg]
        ring
      by_cases h2 : f (shiftUp c t) = c + 1
      · have hg := hA1 g.1.2 _ hs
        rw [h2] at hg
        simp [h2, G, hg]
        ring
      simp [h1, h2]
    simp only [hn] at *
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (dropEnds_mem_Icc hc (by omega) a1 a3 hf),
      if_pos (dropEnds_mem_Icc hc (by omega) b1 hf' b3), ← Finset.sum_div,
      sum_shiftUp hc (by omega) G, sum_shiftUp hc (by omega) fun s => gX g.1.1 (Sum.inr s), ← e1,
      hz]
    ring
  · obtain ⟨steps, -, hp, hx⟩ := exists_steps_of_box hb
    obtain ⟨hs, ht', hcase⟩ := minimumPairing_cases hc hcm hm hf ht
    have e1 := hX3 _ _ _ b hx (Sum.inl t) (Finset.inl_mem_disjSum.2 ht)
    have e2 := hX3 _ _ _ b hx (Sum.inl (minimumPairing c f t)) (Finset.inl_mem_disjSum.2 ht')
    have e3 := hA3 steps _ _ hp _ hs
    simp only [minimumArcs, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add, add_zero] at e1 e2
    rcases hcase with ⟨n1, n2, he⟩ | ⟨e, e', hee, hte, hte', hs'⟩
    · rw [he] at e2
      have h4 : f (f (shiftUp c t)) = shiftUp c t := (pairing_spec hm hs).2.1
      simp only [he, n1, n2, h4, shiftUp_ne, or_self, if_false, hA1 _ _ hs]
      linarith
    · have hs'' : shiftUp c (minimumPairing c f t) ∈ Finset.Icc 1 m := by
        rw [← hs']
        rcases hee with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact (pairing_spec hm hc1).1
        · exact (pairing_spec hm hc0).1
      have e4 := hA3 steps _ _ hp _ hs''
      have e5 := hX3 _ _ _ b hx (Sum.inr c) (Finset.inr_mem_disjSum.2 hc0)
      simp only [minimumArcs, Sum.elim_inr, if_true, mul_zero, add_zero] at e5
      have hec : (e = c ∨ e = c + 1) ∧ (e' = c ∨ e' = c + 1) := by omega
      simp only [hte, hte', if_pos hec.1, if_pos hec.2]
      rw [hte] at e3
      rw [hte'] at e4
      rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

/-- A bimodule of a minimum settles a type D structure whose pairing does not join the ends of
the minimum. -/
theorem settled_minimum (hc : 1 ≤ c) (hcm : c + 1 ≤ m)
    {X : DAOperations (m - 2) k₂ S₂ m k S} (hX : X.IsGradedBy (minimumArcs c))
    (hA : A.IsGradedBy (Sum.map f id)) (hf : f c ≠ c + 1) (hAD : A.IsDABimodule) :
    Settled X A := by
  refine settled_of_chains hX hAD hA fun s _ => ?_
  have hout : ∀ r, r ≠ c → r ≠ c + 1 →
      ∃ u, Chain (minimumArcs c) f (minimumArcs c (Sum.inr r)) u := fun r h h' => by
    simp only [minimumArcs, Sum.elim_inr, h, h', if_false]
    exact ⟨_, Chain.out _⟩
  by_cases n : s ≠ c ∧ s ≠ c + 1
  · exact hout s n.1 n.2
  have hm := hA.1
  obtain ⟨-, -, a3, -⟩ := pairing_spec hm (Finset.mem_Icc.2 ⟨hc, (by omega : c ≤ m)⟩)
  obtain ⟨-, b2, b3, -⟩ := pairing_spec hm (Finset.mem_Icc.2 ⟨(by omega : 1 ≤ c + 1), hcm⟩)
  have hf' : f (c + 1) ≠ c := fun e => hf ((congrArg f e).symm.trans b2)
  simp only [not_and_or, not_not] at n
  rcases n with rfl | rfl
  · obtain ⟨u, hu⟩ := hout _ hf' b3
    refine ⟨u, ?_⟩
    simpa [minimumArcs] using Chain.turn _ _ hu
  · obtain ⟨u, hu⟩ := hout _ a3 hf
    refine ⟨u, ?_⟩
    simpa [minimumArcs] using Chain.turn _ _ hu

end DAOperations

variable {i c : ℕ}

/-- An operation of a positive crossing with more than two inputs is zero. -/
theorem positiveCrossing_op_long (X Y : CrossingState m k i) (as : List (PureElement m k S))
    (h : 2 < as.length) : (positiveCrossing m k S i).op X as Y = 0 := by
  by_contra hne
  obtain ⟨b, hb⟩ := exists_coeff_ne_zero hne
  obtain ⟨-, -, -, -, d, -, hcase⟩ := positiveCrossing_coeff_cases hb
  rcases hcase with ⟨rfl, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩ <;> simp_all

/-- A positive crossing below a type D structure. -/
theorem positiveCrossing_box (hi : 1 ≤ i) (him : i + 1 ≤ m)
    (hP : (positiveCrossing m k S i).IsDABimodule) (hAD : A.IsDABimodule)
    (hA : A.IsGradedBy (Sum.map f id)) :
    (positiveCrossing m k S i).IsBoxDefined A ∧
      ((positiveCrossing m k S i).box A).IsDABimodule ∧
      ((positiveCrossing m k S i).box A).IsGradedBy (Sum.map (crossingPairing i f) id) := by
  have hs : Settled (positiveCrossing m k S i) A :=
    settled_of_length 2 fun g as g' h => positiveCrossing_op_long g g' as h
  exact ⟨hs.isBoxDefined, hs.isDABimodule_box hP hAD,
    isGradedBy_box_crossing (positiveCrossing_isGradedBy hi him) hA (hs.isDABimodule_box hP hAD)⟩

/-- A negative crossing below a type D structure. -/
theorem negativeCrossing_box (hi : 1 ≤ i) (him : i + 1 ≤ m)
    (hP : (negativeCrossing m k S i).IsDABimodule) (hAD : A.IsDABimodule)
    (hA : A.IsGradedBy (Sum.map f id)) :
    (negativeCrossing m k S i).IsBoxDefined A ∧
      ((negativeCrossing m k S i).box A).IsDABimodule ∧
      ((negativeCrossing m k S i).box A).IsGradedBy (Sum.map (crossingPairing i f) id) := by
  have hs : Settled (negativeCrossing m k S i) A := settled_of_length 2 fun g as g' h =>
    (congrArg opposite (positiveCrossing_op_long (m := m) (k := k) (S := S) g' g _
      (by simpa using h))).trans (map_zero _)
  exact ⟨hs.isBoxDefined, hs.isDABimodule_box hP hAD,
    isGradedBy_box_crossing (negativeCrossing_isGradedBy hi him) hA (hs.isDABimodule_box hP hAD)⟩

/-- A maximum below a type D structure. -/
theorem maximum_box (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hcm : c ≤ m + 1) (up : Bool)
    (hAD : A.IsDABimodule) (hA : A.IsGradedBy (Sum.map f id)) :
    (maximum m k S c up).IsBoxDefined A ∧ ((maximum m k S c up).box A).IsDABimodule ∧
      ((maximum m k S c up).box A).IsGradedBy (Sum.map (maximumPairing c f) id) := by
  have hs : Settled (maximum m k S c up) A :=
    settled_of_length 1 fun g as g' h => maximum_op_long g g' as h
  have hB := hs.isDABimodule_box (maximum_isDABimodule hS hc hcm) hAD
  exact ⟨hs.isBoxDefined, hB,
    isGradedBy_box_maximum hc hcm (maximum_isGradedBy hS hc hcm) hA hB⟩

/-- A minimum below a type D structure whose pairing does not join its two ends. -/
theorem minimum_box
    (hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule)
    (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hcm : c + 1 ≤ m) (hone : c ∈ S ↔ c + 1 ∉ S)
    (hAD : A.IsDABimodule) (hA : A.IsGradedBy (Sum.map f id)) (hf : f c ≠ c + 1) :
    (reducedMinimumOver m k (minimumPoints c S) c S).IsBoxDefined A ∧
      ((reducedMinimumOver m k (minimumPoints c S) c S).box A).IsDABimodule ∧
      ((reducedMinimumOver m k (minimumPoints c S) c S).box A).IsGradedBy
        (Sum.map (minimumPairing c f) id) := by
  have hXA := minimum_isGradedBy hcross hc hcm hS hone
  have hs := settled_minimum hc hcm hXA hA hf hAD
  have hB := hs.isDABimodule_box (minimum_isDABimodule hcross hc hcm hS hone) hAD
  exact ⟨hs.isBoxDefined, hB, isGradedBy_box_minimum hc hcm hXA hA hf hB⟩

end BorderedKnot
