/-
A maximum passes a leftmost minimum below a type D structure.
-/
import Canon.Lemmas.BorderedKnot.Invariance.AssociativityChains
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.MaximumFirstRelabel
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.Step
import Canon.Lemmas.BorderedKnot.Invariance.Windows

/-!
# A maximum passes a leftmost minimum

A leftmost minimum settles a maximum to its right: outputs of the maximum without input are free
of both legs, so there is at most one more of them than the weights at the legs allow.  The
products of the two orders can be bracketed, so the move keeps products up to equivalence.

## Main results

* `BorderedKnot.MaximumFirst.settled_minimum_maximum`: the minimum settles the maximum.
* `BorderedKnot.isInvariantMove_maximumFirst`: the move.
-/

namespace BorderedKnot

open SliceState SliceAlgebra Diagram DAOperations MinimumQuotient MinimumVertex

attribute [local instance] Classical.propDecidable

namespace MaximumFirst

variable {n j d : ℕ} {S : Finset ℕ} {u : Bool}

/-- The upward points below a leftmost minimum lie on its line. -/
theorem minimumPoints_one_subset {m : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 (m + 2)) :
    minimumPoints 1 T ⊆ Finset.Icc 1 m := fun t ht => by
  simp only [minimumPoints_eq_image, Finset.mem_image, Finset.mem_erase] at ht
  obtain ⟨s, ⟨h2, h1, hs⟩, rfl⟩ := ht
  have := Finset.mem_Icc.1 (hT hs)
  rw [Finset.mem_Icc]
  split_ifs <;> omega

/-- The upward points below a maximum lie on its line. -/
theorem maximumPoints_subset {m c : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 m) (hc : 1 ≤ c)
    (hcm : c ≤ m + 1) : maximumPoints c u T ⊆ Finset.Icc 1 (m + 2) := fun t ht => by
  simp only [maximumPoints, Finset.mem_insert, Finset.mem_image] at ht
  rw [Finset.mem_Icc]
  rcases ht with rfl | ⟨s, hs, rfl⟩
  · split_ifs <;> omega
  · have := Finset.mem_Icc.1 (hT hs)
    unfold shiftUp
    split_ifs <;> omega

/-- The weights of the outputs of a maximum: those of the inputs away from its ends, and at most
two for each output at its ends. -/
theorem path_weights {m k c : ℕ} (steps : List (maximum m k S c u).Step) (g g' : MaxGen m k c)
    (h : (maximum m k S c u).pathCoeff g steps g' ≠ 0) :
    (∀ t, inputWeight ((maximum m k S c u).outputsOf steps) (shiftUp c t) =
        inputWeight (steps.map fun s => s.1).flatten t) ∧
      inputWeight ((maximum m k S c u).outputsOf steps) c ≤ 2 * steps.length ∧
      inputWeight ((maximum m k S c u).outputsOf steps) (c + 1) ≤ 2 * steps.length := by
  rw [show steps.length = ((maximum m k S c u).outputsOf steps).length from
    (List.length_map ..).symm]
  refine path_induction (fun _ as l _ => (∀ t, inputWeight l (shiftUp c t) = inputWeight as t) ∧
    inputWeight l c ≤ 2 * l.length ∧ inputWeight l (c + 1) ≤ 2 * l.length)
    (fun _ => ⟨fun t => rfl, by simp [inputWeight], by simp [inputWeight]⟩)
    (fun w as b w' v l w'' hb hv => ?_) steps g g' h
  obtain ⟨v1, v2, v3⟩ := hv
  simp only [inputWeight, List.map_cons, List.sum_cons, List.length_cons] at v1 v2 v3 ⊢
  obtain ⟨-, -, ⟨rfl, -, hd⟩ | ⟨a, rfl, hw, hg⟩⟩ := maximum_coeff_cases hb
  · obtain ⟨h1, h2, -⟩ := totalWeight_turned (b := b) (hd.imp_left (·.2))
    have h3 : b.totalWeight c ≤ 2 := by
      rcases hd with ⟨-, hw, hg⟩ | ⟨hw, hg⟩ <;>
        simp only [PureElement.totalWeight, hw, hg] <;>
        cases u <;> simp [SlicePure.raise, maxEnds]
    refine ⟨fun t => ?_, by omega, by omega⟩
    simp [h1 t, v1 t]
  · obtain ⟨h1, h2, h3⟩ := totalWeight_pushed hw hg
    refine ⟨fun t => ?_, by omega, by omega⟩
    simp [h1 t, v1 t]

/-- Elements that are not free of both legs are no more than their weights there. -/
theorem length_le_legWeight {m k : ℕ} {T : Finset ℕ} :
    ∀ l : List (PureElement m k T), (∀ b ∈ l, ¬ LegFree b) →
      l.length ≤ inputWeight l 1 + inputWeight l 2
  | [], _ => by simp
  | a :: l, h => by
    have ih := length_le_legWeight l fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha : 1 ≤ a.totalWeight 1 + a.totalWeight 2 := by
      have h0 := h a List.mem_cons_self
      simp only [LegFree, PureElement.totalWeight] at h0 ⊢
      by_contra hlt
      apply h0
      split_ifs at hlt <;> first | omega | exact ⟨by omega, by omega, by assumption, by assumption⟩
    simp only [inputWeight, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- A leftmost minimum settles a maximum to its right. -/
theorem settled_minimum_maximum {m₃ : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (n + 2)) (hd : 1 ≤ d)
    (hdn : d ≤ n + 1) :
    Settled (firstMinimum (n + 2 + 2) (j + 1 + 1) m₃ (maximumPoints (d + 2) u S))
      (maximum (n + 2) (j + 1) S (d + 2) u) := by
  refine settled_of_bound (maximum_isDABimodule hS (by omega) (by omega)) fun x y as => ?_
  refine ⟨∑ t ∈ maximumPoints (d + 2) u S ∩ Finset.Icc 1 (n + 2 + 2),
    (inputWeight as (dropEnds (d + 2) t) + 2 * (inputWeight as 1 + inputWeight as 2 + 2)),
    fun x' y' steps hfl hp l hw _ hlen hne => Finset.sum_le_sum fun t ht => ?_⟩
  obtain ⟨v1, v2, v3⟩ := path_weights steps y y' hp
  rw [hfl] at v1
  have hnum : steps.length ≤ inputWeight as 1 + inputWeight as 2 + 2 := by
    rcases Nat.lt_or_ge l.length 2 with hl | hl
    · omega
    rw [firstMinimum_op_ne_nil _ _ (by rintro rfl; simp at hl)] at hne
    split_ifs at hne with hr
    · have h := length_le_legWeight l fun b hb hf =>
        not_spells_of_legFree hl ⟨b, hb, hf⟩ hr.2.2
      have h1 := v1 1
      have h2 := v1 2
      rw [show shiftUp (d + 2) 1 = 1 by simp [shiftUp]] at h1
      rw [show shiftUp (d + 2) 2 = 2 by simp [shiftUp]; omega] at h2
      rw [hw, hw, h1, h2] at h
      omega
    · exact absurd rfl hne
  by_cases h1 : t = d + 2
  · subst h1
    omega
  by_cases h2 : t = d + 2 + 1
  · subst h2
    omega
  have := v1 (dropEnds (d + 2) t)
  rw [shiftUp_dropEnds h1 h2] at this
  omega

/-- A maximum below a leftmost minimum settles what the minimum settles. -/
theorem settled_maxOfMin {A : DAOperations (n + 2) (j + 1) S 0 0 ∅}
    (h : Settled (firstMinimum (n + 2) (j + 1) (minimumPoints 1 S) S) A) :
    Settled (maxOfMin n j d S u) A := by
  intro p c as
  obtain ⟨N, hN⟩ := h p.1.2 c as
  refine ⟨N + 2, fun k hk steps hs q => ?_⟩
  have hlen : (A.outputsOf steps).length = k :=
    (List.length_map ..).trans (length_of_mem_stepsOf k c as steps hs)
  have key : ∀ l : List (PureElement (n + 2) (j + 1) S), l ≠ [] →
      (firstMinimum (n + 2) (j + 1) (minimumPoints 1 S) S).op p.1.2 l q.1.2 = 0 →
        (maxOfMin n j d S u).op p l q = 0 := fun l hl h0 =>
    (box_op_of_length_one (fun g as g' h => maximum_op_long g g' as h) p q l).trans
      (by rw [h0, map_zero, if_neg fun h => hl h.1, zero_add])
  obtain ⟨h1, h2⟩ := hN k (by omega) steps hs q.1.2
  refine ⟨key _ (fun e => by simp [e] at hlen; omega) h1, fun l hl => key l ?_ (h2 l hl)⟩
  rintro rfl
  have := Coefficients.pList_length mulCoef _ _ hl
  simp [hlen] at this
  omega

/-- Either order below a type D structure gives the same product up to names. -/
theorem maximumFirst_box {f g : ℕ → ℕ} (hd : 1 ≤ d) (hdn : d ≤ n + 1)
    (hS : S ⊆ Finset.Icc 1 (n + 2)) (hone : 1 ∈ S ↔ 1 + 1 ∉ S)
    {A : DAOperations (n + 2) (j + 1) S 0 0 ∅} (hA : A.IsDABimodule)
    (hAf : A.IsGradedBy (Sum.map f id)) (hf : f 1 ≠ 1 + 1)
    (hf' : maximumPairing (d + 2) f 1 ≠ 1 + 1) :
    IsEquivalentD g
      ((maximum n j (minimumPoints 1 S) d u).box
        ((firstMinimum (n + 2) (j + 1) (minimumPoints 1 S) S).box A))
      ((firstMinimum (n + 2 + 2) (j + 1 + 1) (maximumPoints d u (minimumPoints 1 S))
          (maximumPoints (d + 2) u S)).box ((maximum (n + 2) (j + 1) S (d + 2) u).box A)) := by
  have hcross : ∀ {m k : ℕ} (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule := fun _ _ _ _ => positiveCrossing_isDABimodule
  -- the lower order
  have hS₁ : minimumPoints 1 S ⊆ Finset.Icc 1 n := minimumPoints_one_subset hS
  have hY := minimum_isDABimodule (k := j + 1) hcross le_rfl (by omega) hS hone
  have hYW := minimum_isGradedBy (k := j + 1) hcross le_rfl (by omega) hS hone
  have hYc := carries_minimumArcs hY hYW le_rfl (by omega) hAf.1 hf
  have hQ := maximum_isDABimodule (k := j) (up := u) hS₁ hd hdn
  have hYA : Settled (firstMinimum (n + 2) (j + 1) (minimumPoints 1 S) S) A := hYc.settled hA hAf
  have hQA := settled_maxOfMin (d := d) (u := u) hYA
  have e₂ := box_assoc_of_length 1 (fun g as g' h => maximum_op_long g g' as h) hQ hY hA hYA hQA
  -- the upper order
  have hM : maximumPoints (d + 2) u S ⊆ Finset.Icc 1 (n + 2 + 2) :=
    maximumPoints_subset hS (by omega) (by omega)
  have hleg : 1 ∈ maximumPoints (d + 2) u S ↔ 1 + 1 ∉ maximumPoints (d + 2) u S := by
    rw [mem_maximumPoints_low hd (t := 1) (by omega),
      mem_maximumPoints_low hd (t := 1 + 1) le_rfl]
    exact hone
  have hX : (firstMinimum (n + 2 + 2) (j + 1 + 1) (maximumPoints d u (minimumPoints 1 S))
      (maximumPoints (d + 2) u S)).IsDABimodule ∧
      (firstMinimum (n + 2 + 2) (j + 1 + 1) (maximumPoints d u (minimumPoints 1 S))
        (maximumPoints (d + 2) u S)).IsGradedBy (minimumArcs 1) := by
    rw [← minimumPoints_maximumPoints hd]
    exact ⟨minimum_isDABimodule hcross le_rfl (by omega) hM hleg,
      minimum_isGradedBy hcross le_rfl (by omega) hM hleg⟩
  have hP := carries_maximumArcs (maximum_isDABimodule (k := j + 1) (up := u) hS
    (by omega : 1 ≤ d + 2) (by omega)) (maximum_isGradedBy hS (by omega) (by omega)) (by omega)
    (by omega) hAf.1
  have hXc := carries_minimumArcs hX.1 hX.2 le_rfl (by omega) hP.matching hf'
  have hrel := minOfMax_isRelabelledTo (n := n) (j := j) (S := S) (u := u) hd
  have hleft : Settled (minOfMax n j d S u) A := by
    obtain ⟨e, he⟩ := hrel
    intro p c as
    obtain ⟨N, hN⟩ := hQA (e p) c as
    refine ⟨N, fun k hk steps hs q => ?_⟩
    simp only [← he.op]
    exact hN k hk steps hs (e q)
  have e₁ := box_assoc_of_chains hX.1 hX.2 hP.bimodule hP.adapted hA hAf hP.points hP.matching
    hP.out hP.leave hXc.leave (settled_minimum_maximum hS hd hdn) hleft
  exact .trans _ _ _ (.symm _ _ (.rel _ _ (Or.inr e₂)))
    (.trans _ _ _ (.symm _ _ (.rel _ _ (Or.inr (hrel.box_outer A)))) (.rel _ _ (Or.inr e₁)))

end MaximumFirst

/-- A maximum passes the leftmost minimum. -/
theorem isInvariantMove_maximumFirst (d : ℕ) (hd : 1 ≤ d) (u : Bool) :
    IsInvariantMove [Piece.cap (d + 2) u, Piece.cup 1] [Piece.cup 1, Piece.cap d u] := by
  suffices key : ∀ (m k : ℕ) (S : Finset ℕ) (X : DAOperations m k S 0 0 ∅) (f : ℕ → ℕ)
      (cX : X.Gen → List Corner) (e : Prop) (hl : ∀ g g', (cX g).length = (cX g').length)
      (ht : IsIteratedProduct X cX e), S ⊆ Finset.Icc 1 m → (1 ∈ S ↔ 1 + 1 ∉ S) →
      d + 1 ≤ m → 1 ≤ k → X.IsDABimodule → X.IsGradedBy (Sum.map f id) → f 1 ≠ 1 + 1 →
        maximumPairing (d + 2) f 1 ≠ 1 + 1 → ∀ g, PartialProduct.EquivalentAlong g
          ([Piece.cap (d + 2) u, Piece.cup 1].foldl PartialProduct.addPiece
            ⟨m, k, S, X, cX, e, hl, ht⟩)
          ([Piece.cup 1, Piece.cap d u].foldl PartialProduct.addPiece
            ⟨m, k, S, X, cX, e, hl, ht⟩) by
    intro l m A f hA hx hy hcx hcy
    obtain ⟨N, k, S, X, cX, e, hl, ht⟩ := A
    obtain ⟨-, hn, hS, hk, hX, hXf⟩ := hA
    dsimp only at hn hS hk hX hXf
    subst hn hS
    simp only [lineAfter_cons, Option.bind_eq_some_iff] at hy
    obtain ⟨l₁, h₁, l₂, h₂, -⟩ := hy
    obtain ⟨-, -, hcl, hlen, -⟩ := Piece.nextLine_spec h₁
    obtain ⟨-, hone⟩ := minimumPoints_of_nextLine h₁
    obtain ⟨-, -, hdl, -⟩ := Piece.nextLine_spec h₂
    simp only [Elementary.ends] at hcl hlen hdl
    exact key _ k _ X f cX e hl ht (upwardPoints_subset l) hone (by omega) (by omega) hX hXf
      (hcy.1 rfl) (hcx.2.1 rfl) _
  intro m k S X f cX e hl ht hS hone hm hk hX hXf hf hf' g
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [List.foldl_cons, List.foldl_nil, Piece.cup, Piece.cap,
    PartialProduct.addPiece_max (show 1 ≤ d + 2 by omega), PartialProduct.addPiece_max hd,
    PartialProduct.addPiece_min le_rfl]
  exact equivalentAlong_minimum (MaximumFirst.minimumPoints_maximumPoints hd)
    (MaximumFirst.maximumFirst_box hd (by omega) hS hone hX hXf hf hf') _ _ _ _

end BorderedKnot
