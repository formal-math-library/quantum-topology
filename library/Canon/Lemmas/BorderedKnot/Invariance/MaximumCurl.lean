/-
A curl at a maximum.
-/
import Canon.Lemmas.BorderedKnot.Duality.Inverse
import Canon.Lemmas.BorderedKnot.Invariance.RowPairs

/-!
# A curl at a maximum

A crossing of the two ends of a maximum has only its northern corner, and exchanges the outputs
at the two ends.  So the maximum with the crossing below it is the maximum with the other
direction, up to the names of the generators.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.curl_relabelled`: the bimodules.
* `BorderedKnot.isInvariantMove_curl`: the move.
-/

namespace BorderedKnot

open SliceState SliceAlgebra DAOperations Diagram

attribute [local instance] Classical.propDecidable

variable {m k c : ℕ} {S : Finset ℕ} {u : Bool}

/-- Exchanging the ends of a maximum gives the upward points of the other direction. -/
theorem image_swap_maximumPoints (c : ℕ) (u : Bool) (S : Finset ℕ) :
    (maximumPoints c u S).image (Equiv.swap c (c + 1)) = maximumPoints c (!u) S := by
  rw [maximumPoints, Finset.image_insert, Finset.image_image, maximumPoints]
  congr 1
  · cases u <;> simp
  · refine Finset.image_congr fun t _ => ?_
    simp only [Function.comp_apply]
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> unfold shiftUp <;> split_ifs <;> omega

/-- An element pushed through the crossing between northern corners. -/
noncomputable def turnOver (i : ℕ) (x y : IdemState m k) (b : PureElement m k S) :
    SliceAlgebra m k (S.image (Equiv.swap i (i + 1))) :=
  if b.left = x ∧ b.right = y then
    pureOf x y (fun t => (b.totalWeight (Equiv.swap i (i + 1) t) : ℤ))
      (b.gens.image (Equiv.swap i (i + 1)))
  else 0

/-- Between northern corners the positive crossing reads one element by exchanging the two
points. -/
theorem positiveCrossing_op_north (i : ℕ) {X Y : CrossingState m k i}
    (hX : X.corner = .north) (hY : Y.corner = .north) (b : PureElement m k S) :
    (positiveCrossing m k S i).op X [b] Y = turnOver i X.upper Y.upper b := by
  have hlow : ∀ Z : CrossingState m k i, Z.corner = .north → Z.lower = Z.upper := fun Z hZ =>
    Subtype.ext (by
      show Z.corner.lowerState i Z.upper.1 = _
      rw [hZ]
      rfl)
  simp only [positiveCrossing, turnOver, Composable, crossingOne, hX, hY, reduceCtorEq,
    if_false, crossingMoves, if_true, crossingOutput, hlow X hX, hlow Y hY,
    Finset.sdiff_empty, Corner.grading, sub_self, Int.zero_ediv]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  congr 1
  funext t
  split_ifs <;> simp

/-- Between northern corners the negative crossing reads one element by exchanging the two
points. -/
theorem negativeCrossing_op_north (i : ℕ) {X Y : CrossingState m k i}
    (hX : X.corner = .north) (hY : Y.corner = .north) (b : PureElement m k S) :
    (negativeCrossing m k S i).op X [b] Y = turnOver i X.upper Y.upper b := by
  show opposite ((positiveCrossing m k S i).op Y [b.opposite] X) = _
  rw [positiveCrossing_op_north i hY hX]
  unfold turnOver
  rw [show b.opposite.left = b.right from rfl, show b.opposite.right = b.left from rfl]
  by_cases h : b.left = X.upper ∧ b.right = Y.upper
  · rw [if_pos h, if_pos h.symm]
    show opposite (pureOf _ _ (fun t => (b.totalWeight _ : ℤ)) (b.gens.image _)) = _
    unfold pureOf
    split_ifs
    · rw [opposite_ofOption, ← PureElement.ofData_opposite]
    · rw [map_zero]
  · rw [if_neg h, if_neg fun h' => h h'.symm, map_zero]

/-- The generator over a generator of the maximum. -/
def curlEquiv (hc : 1 ≤ c) (hcm : c ≤ m + 1) :
    MaxGen m k c ≃ {g : CrossingState (m + 2) (k + 1) c × MaxGen m k c // g.1.upper = g.2.1} where
  toFun y := ⟨(⟨(.north, y.1), ⟨⟨hc, by omega⟩, y.2.2.1⟩⟩, y), rfl⟩
  invFun g := g.1.2
  left_inv _ := rfl
  right_inv g := by
    obtain ⟨⟨⟨⟨q, z⟩, hz⟩, y⟩, e⟩ := g
    change z = y.1 at e
    subst e
    have hmem : c ∈ y.1.1 := y.2.2.1
    cases q
    · rfl
    · exact absurd hmem hz.2
    · exact absurd hmem hz.2.1
    · exact absurd hmem hz.2.1

/-- An element given by data, pushed through the crossing between northern corners. -/
theorem extend_turnOver_ofData (i : ℕ) (x y : IdemState m k) (W : ℕ → ℕ) (J : Finset ℕ)
    (hiff : PureElement.IsAllowed m S x.1 y.1 W J ↔
      PureElement.IsAllowed m (S.image (Equiv.swap i (i + 1))) x.1 y.1
        (fun t => W (Equiv.swap i (i + 1) t)) (J.image (Equiv.swap i (i + 1)))) :
    extend (turnOver i x y) (ofOption (PureElement.ofData (S := S) x y W J)) =
      ofOption (PureElement.ofData x y (fun t => W (Equiv.swap i (i + 1) t))
        (J.image (Equiv.swap i (i + 1)))) := by
  by_cases h : PureElement.IsAllowed m S x.1 y.1 W J
  · rw [show PureElement.ofData (S := S) x y W J =
      some ⟨x, y, W, J, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩ from dif_pos h,
      ofOption, extend_basisElem, turnOver, if_pos ⟨rfl, rfl⟩]
    refine pureOf_eq _ _ _ _ _ fun t => ?_
    have hmem : t ∈ J.image (Equiv.swap i (i + 1)) ↔ Equiv.swap i (i + 1) t ∈ J := by
      conv_lhs => rw [← Equiv.swap_apply_self i (i + 1) t]
      exact (Equiv.injective _).mem_finset_image
    simp [PureElement.totalWeight, hmem]
  · rw [show PureElement.ofData (S := S) x y W J = none from dif_neg h,
      show PureElement.ofData (S := S.image (Equiv.swap i (i + 1))) x y
        (fun t => W (Equiv.swap i (i + 1) t)) (J.image (Equiv.swap i (i + 1))) = none from
        dif_neg (mt hiff.2 h)]
    simp [ofOption]

/-- Data that do not see the exchange are allowed on both sides of it. -/
theorem isAllowed_swap_iff {i : ℕ} {x y : Finset ℕ} {W : ℕ → ℕ} {J : Finset ℕ}
    (hW : W i = W (i + 1)) (hJ : i ∉ J ∧ i + 1 ∉ J) :
    PureElement.IsAllowed m S x y W J ↔
      PureElement.IsAllowed m (S.image (Equiv.swap i (i + 1))) x y
        (fun t => W (Equiv.swap i (i + 1) t)) (J.image (Equiv.swap i (i + 1))) := by
  have e1 : (fun t => W (Equiv.swap i (i + 1) t)) = W := funext fun t => by
    rw [Equiv.swap_apply_def]
    split_ifs with h h'
    · rw [h, hW]
    · rw [h', hW]
    · rfl
  have e2 : J.image (Equiv.swap i (i + 1)) = J := by
    refine (Finset.image_congr fun t ht => ?_).trans Finset.image_id
    exact Equiv.swap_apply_of_ne_of_ne (fun e => hJ.1 (e ▸ ht)) fun e => hJ.2 (e ▸ ht)
  have e3 : J ⊆ S ∩ Finset.Icc 1 m ↔ J ⊆ S.image (Equiv.swap i (i + 1)) ∩ Finset.Icc 1 m := by
    simp only [Finset.subset_iff, Finset.mem_inter, mem_image_swap]
    refine forall₂_congr fun t ht => ?_
    have h1 : t ≠ i := fun e => hJ.1 (e ▸ ht)
    have h2 : t ≠ i + 1 := fun e => hJ.2 (e ▸ ht)
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [e1, e2]
  unfold PureElement.IsAllowed
  rw [e3]

/-- A loop at an end of a maximum never vanishes. -/
theorem isAllowed_loop {T : Finset ℕ} {z : IdemState (m + 2) (k + 1)} (hz : c ∈ z.1)
    (hc : 1 ≤ c) (hcm : c ≤ m + 1) (e e' : ℕ) (he : e = c ∨ e = c + 1) (he' : e' ∈ T)
    (hI : e' ∈ Finset.Icc 1 (m + 2)) :
    PureElement.IsAllowed (m + 2) T z.1 z.1 (SlicePure.raise e fun _ => 0) {e'} := by
  refine ⟨fun t => by simp, fun t => ?_, fun t ht => ?_, ?_, ?_⟩
  · simp only [SlicePure.raise, sub_self, sub_zero]
    split <;> decide
  · have : t ≠ e := by omega
    simp [SlicePure.raise, this]
  · simp [Finset.singleton_subset_iff, he', Finset.mem_Icc.1 hI]
  · rintro (hc' | ⟨i, j, hij, -, hi, hj, h⟩)
    · refine hc' fun a => ?_
      have := countFrom_eq_succ_add_ind z.1 a
      have h0 : 0 ≤ ind z.1 a := by unfold ind; split <;> norm_num
      omega
    · have h1 := (h (i + 1) (by omega) (by omega)).2
      have h2 := (h j hij le_rfl).2
      simp only [SlicePure.raise] at h1 h2
      split_ifs at h1 h2 <;> simp only [Finset.inter_self] at hi hj
      all_goals first
        | omega
        | (rcases he with he | he
           · exact hj (by rwa [show j = c by omega])
           · exact hi (by rwa [show i = c by omega]))

/-- Whatever acts as the crossing between northern corners turns a maximum above it into the
maximum of the other direction. -/
theorem curl_relabelled_of_north (hc : 1 ≤ c) (hcm : c ≤ m + 1)
    {M : CrossingState (m + 2) (k + 1) c → ℤ} {A : CrossingState (m + 2) (k + 1) c → ℚ}
    {op : CrossingState (m + 2) (k + 1) c →
      List (PureElement (m + 2) (k + 1) (maximumPoints c u S)) →
      CrossingState (m + 2) (k + 1) c →
      SliceAlgebra (m + 2) (k + 1) ((maximumPoints c u S).image (Equiv.swap c (c + 1)))}
    (hM : ∀ g, g.corner = .north → M g = 0) (hA : ∀ g, g.corner = .north → A g = 0)
    (hlong : ∀ g as g', 2 < as.length → op g as g' = 0)
    (hnil : ∀ X Y : CrossingState (m + 2) (k + 1) c, X.corner = .north → op X [] Y = 0)
    (hone : ∀ X Y : CrossingState (m + 2) (k + 1) c, X.corner = .north → Y.corner = .north →
      ∀ b, op X [b] Y = turnOver c X.upper Y.upper b)
    (htwo : ∀ X Y : CrossingState (m + 2) (k + 1) c, X.corner = .north → Y.corner = .north →
      ∀ b b', op X [b, b'] Y = 0) :
    (((⟨CrossingState (m + 2) (k + 1) c, inferInstance, CrossingState.lower, CrossingState.upper,
        M, A, op⟩ : DAOperations (m + 2) (k + 1)
          ((maximumPoints c u S).image (Equiv.swap c (c + 1)))
          (m + 2) (k + 1) (maximumPoints c u S)).box (maximum m k S c u)).retarget
      (image_swap_maximumPoints c u S)).IsRelabelledTo (maximum m k S c (!u)) := by
  have hcm' : 1 ≤ c ∧ c + 1 ≤ m + 2 := ⟨hc, by omega⟩
  let P : DAOperations (m + 2) (k + 1) ((maximumPoints c u S).image (Equiv.swap c (c + 1)))
      (m + 2) (k + 1) (maximumPoints c u S) :=
    ⟨CrossingState (m + 2) (k + 1) c, inferInstance, CrossingState.lower, CrossingState.upper,
      M, A, op⟩
  have key : ∀ (y z : MaxGen m k c) (as : List (PureElement m k S)),
      (maximum m k S c (!u)).op y as z = castAlgebra (image_swap_maximumPoints c u S)
        ((P.box (maximum m k S c u)).op (curlEquiv hc hcm y) as (curlEquiv hc hcm z)) :=
      fun y z as => by
    let X : P.Gen := (⟨(.north, y.1), ⟨hcm', y.2.2.1⟩⟩ : CrossingState (m + 2) (k + 1) c)
    let Y : P.Gen := (⟨(.north, z.1), ⟨hcm', z.2.2.1⟩⟩ : CrossingState (m + 2) (k + 1) c)
    refine Eq.trans ?_ (congrArg (castAlgebra _) (box_op_single_only (X := P) hlong as
      (hnil X Y rfl) fun b b' => htwo X Y rfl rfl b b')).symm
    show _ = castAlgebra _
      (extend (fun b => P.op X [b] Y) ((maximum m k S c u).op y as z))
    rw [show (fun b => P.op X [b] Y) = turnOver c y.1 z.1 from
      funext fun b => hone X Y rfl rfl b]
    rcases as with _ | ⟨a, _ | ⟨a', r⟩⟩
    · rw [maximum_op_nil, maximum_op_nil]
      unfold turned
      by_cases hyz : y = z
      · subst hyz
        have hb : (maxEnds c u).1 ∈ maximumPoints c u S ∧
            (maxEnds c u).1 ∈ Finset.Icc 1 (m + 2) := by
          cases u <;> simp [maxEnds, maximumPoints] <;> omega
        have hb' : (maxEnds c u).2 ∈ (maximumPoints c u S).image (Equiv.swap c (c + 1)) ∧
            (maxEnds c u).2 ∈ Finset.Icc 1 (m + 2) := by
          rw [image_swap_maximumPoints]
          cases u <;> simp [maxEnds, maximumPoints] <;> omega
        rw [if_pos rfl, if_pos rfl, extend_turnOver_ofData, castAlgebra_ofData]
        · congr 2
          · funext t
            rw [Equiv.swap_apply_def]
            cases u <;> simp [SlicePure.raise, maxEnds] <;> split_ifs <;> omega
          · cases u <;> simp [maxEnds]
        · refine iff_of_true (isAllowed_loop y.2.2.1 hc hcm _ _ (by cases u <;> simp [maxEnds])
            hb.1 hb.2) ?_
          convert isAllowed_loop (T := (maximumPoints c u S).image (Equiv.swap c (c + 1)))
            y.2.2.1 hc hcm (maxEnds c u).1 (maxEnds c u).2 (by cases u <;> simp [maxEnds])
            hb'.1 hb'.2 using 1
          · funext t
            rw [Equiv.swap_apply_def]
            cases u <;> simp [SlicePure.raise, maxEnds] <;> split_ifs <;> omega
          · cases u <;> simp [maxEnds]
      · rw [if_neg hyz, if_neg hyz]
        split_ifs with he
        · rw [extend_turnOver_ofData _ _ _ _ _ (isAllowed_swap_iff (by simp) (by simp)),
            castAlgebra_ofData]
          congr 2
          funext t
          rw [Equiv.swap_apply_def]
          split_ifs <;> omega
        · simp [ofOption]
    · rw [maximum_op_single, maximum_op_single]
      unfold pushed
      split_ifs with he
      · have hn : c ∉ a.gens.image (shiftUp c) ∧ c + 1 ∉ a.gens.image (shiftUp c) := by
          constructor <;>
            · intro h
              obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h
              unfold shiftUp at hs
              split_ifs at hs <;> omega
        rw [extend_turnOver_ofData _ _ _ _ _ (isAllowed_swap_iff (by simp [spreadAt]) hn),
          castAlgebra_ofData]
        have hJ : (a.gens.image (shiftUp c)).image (Equiv.swap c (c + 1)) =
            a.gens.image (shiftUp c) := by
          refine (Finset.image_congr fun t ht => ?_).trans Finset.image_id
          have h1 : t ≠ c := fun e => hn.1 (e ▸ ht)
          have h2 : t ≠ c + 1 := fun e => hn.2 (e ▸ ht)
          exact Equiv.swap_apply_of_ne_of_ne h1 h2
        rw [hJ]
        congr 2
        funext t
        rw [Equiv.swap_apply_def]
        split_ifs <;> simp [spreadAt, *]
      · simp [ofOption]
    · rw [maximum_op_long y z _ (by simp), maximum_op_long y z _ (by simp), map_zero,
        map_zero]
  refine isRelabelledTo_retarget _ (curlEquiv hc hcm).symm (fun g => ?_) (fun g => ?_)
    (fun g => ?_) (fun g => ?_) fun g as g' => ?_
  all_goals obtain ⟨y, rfl⟩ := (curlEquiv hc hcm).surjective g
  · exact (Subtype.ext rfl : y.1 = _)
  · rfl
  · show (0 : ℤ) = M _ + 0
    rw [hM _ rfl, add_zero]
  · show (0 : ℚ) = A _ + 0
    rw [hA _ rfl, add_zero]
  · obtain ⟨z, rfl⟩ := (curlEquiv hc hcm).surjective g'
    exact key y z as

/-- The northern corner at the two ends of a maximum has no gradings. -/
theorem grading_north_swap_maximumPoints (u : Bool) (S : Finset ℕ) (c : ℕ) :
    Corner.north.maslov ((maximumPoints c u S).image (Equiv.swap c (c + 1))) c = 0 ∧
      Corner.north.alexander ((maximumPoints c u S).image (Equiv.swap c (c + 1))) c = 0 := by
  have hn : ∀ w : Bool, ¬ (c + if w then 1 else 0) ∈ S.image (shiftUp c) := fun w h => by
    obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h
    unfold shiftUp at hs
    cases w <;> simp at hs <;> split_ifs at hs <;> omega
  have h0 : c ∉ S.image (shiftUp c) := by simpa using hn false
  have h1 : c + 1 ∉ S.image (shiftUp c) := by simpa using hn true
  rw [image_swap_maximumPoints]
  cases u <;>
    simp [maximumPoints, h0, h1, Corner.maslov, Corner.alexander, Corner.betweenOutgoing,
      Corner.grading]

/-- A crossing of the ends of a maximum below it gives the maximum of the other direction. -/
theorem curl_relabelled (p : Bool) (hc : 1 ≤ c) (hcm : c ≤ m + 1) :
    (((crossingOf p (m + 2) (k + 1) (maximumPoints c u S) c).box (maximum m k S c u)).retarget
      (image_swap_maximumPoints c u S)).IsRelabelledTo (maximum m k S c (!u)) := by
  obtain ⟨hM, hA⟩ := grading_north_swap_maximumPoints u S c
  have hnil : ∀ X Y : CrossingState (m + 2) (k + 1) c, X.corner = .north →
      (positiveCrossing (m + 2) (k + 1) (maximumPoints c u S) c).op X [] Y = 0 := fun X Y hX => by
    rw [CrossingLocal.op_nil, if_neg fun h => by rcases h.1 with e | e <;> simp [hX] at e]
  have hnil' : ∀ X Y : CrossingState (m + 2) (k + 1) c, X.corner = .north →
      (positiveCrossing (m + 2) (k + 1) (maximumPoints c u S) c).op Y [] X = 0 := fun X Y hX => by
    rw [CrossingLocal.op_nil, if_neg fun h => by
      obtain ⟨h1, h2, -⟩ := h
      simp [hX] at h2]
  cases p
  · exact curl_relabelled_of_north (M := fun g => -(g.corner.maslov _ c))
      (A := fun g => -(g.corner.alexander _ c)) hc hcm (fun g h => by simp [h, hM])
      (fun g h => by simp [h, hA])
      (crossingOf_length false)
      (fun X Y hX => (congrArg opposite (hnil' X Y hX)).trans (map_zero _))
      (fun X Y hX hY b => negativeCrossing_op_north c hX hY b)
      fun X Y hX hY b b' => by
        show opposite ((positiveCrossing _ _ _ c).op Y [b'.opposite, b.opposite] X) = 0
        simp [positiveCrossing, crossingTwo, hY]
  · exact curl_relabelled_of_north (M := fun g => g.corner.maslov _ c)
      (A := fun g => g.corner.alexander _ c) hc hcm (fun g h => by simp [h, hM])
      (fun g h => by simp [h, hA]) (crossingOf_length true) hnil
      (fun X Y hX hY b => positiveCrossing_op_north c hX hY b)
      fun X Y hX _ b b' => by simp [crossingTwo, hX]

variable {f : ℕ → ℕ}

/-- The window of a maximum with a crossing of its ends is equivalent to the other maximum. -/
theorem exists_window_curl (p : Bool) (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hcm : c ≤ m + 1)
    (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id))
    (hg : ∀ t ∈ Finset.Icc 1 (m + 2),
      pairingBelow [(.max, c, u), Piece.crossing p c] f t = maximumPairing c f t) :
    ∃ (P : DAOperations (m + 2) (k + 1) (maximumPoints c (!u) S) m k S),
      IsWindow [(.max, c, u), Piece.crossing p c] f P (maximumArcs c) ∧
        P.IsEquivalentAlong (maximumArcs c) (maximum m k S c (!u)) := by
  have hT := isWindow_max (k := k) u hS hc hcm hf
  have hX := isWindow_crossing (k := k + 1) p hc (by omega : c + 1 ≤ m + 2) hT.carries.matching
  have hs : Settled (crossingOf p (m + 2) (k + 1) (maximumPoints c u S) c) (maximum m k S c u) :=
    settled_of_length 2 (crossingOf_length p)
  have hB := (hs.isDABimodule_box hX.carries.bimodule hT.carries.bimodule)
  have hrel := curl_relabelled (m := m) (k := k) (u := u) (S := S) p hc hcm
  generalize hboxdef :
    (crossingOf p (m + 2) (k + 1) (maximumPoints c u S) c).box (maximum m k S c u) = B at hB hrel
  have hRW := maximum_isGradedBy (k := k) (up := !u) hS hc hcm
  have hBP : ∀ (T : Finset ℕ) (h : (maximumPoints c u S).image (Equiv.swap c (c + 1)) = T),
      (B.retarget h).IsDABimodule := by
    rintro T rfl
    exact hB
  have hP := hBP _ (image_swap_maximumPoints c u S)
  have hPW := hrel.isGradedBy hRW
  have hC : B.Carries (maximumArcs c) f (pairingBelow [(.max, c, u), Piece.crossing p c] f) :=
    Carries.of_retarget ((carries_maximumArcs hP hPW hc hcm hf).congr hg)
  subst hboxdef
  exact ⟨_, (hT.append hX hs hC).cast (image_swap_maximumPoints c u S),
    Duality.isEquivalentAlong_of_relabelled hP (maximum_isDABimodule hS hc hcm) hPW hrel⟩

/-- A curl at a maximum may be taken away. -/
theorem isInvariantMove_curl (p : Bool) (c : ℕ) (u : Bool) :
    IsInvariantMove [(.max, c, u), Piece.crossing p c] [(.max, c, !u)] := by
  refine isInvariantMove_of_windows fun l n k f _ hx hy hf _ _ => ?_
  rw [lineAfter_cons, Option.bind_eq_some_iff] at hy
  obtain ⟨n', hn, h'⟩ := hy
  obtain rfl : n' = n := Option.some.inj h'
  have hy : lineAfter [(Elementary.max, c, !u)] l = some n' := by
    rw [lineAfter_cons, hn]
    rfl
  obtain ⟨-, hc, hcl, hlen, -, -⟩ := Piece.nextLine_spec hn
  have hc : 1 ≤ c := hc
  have hcm : c ≤ l.length + 1 := by simp [Elementary.ends] at hcl; omega
  have hline : IsPairedLine l.length f := fun t ht =>
    ⟨(pairing_spec hf ht).1, (pairing_spec hf ht).2.1, (pairing_spec hf ht).2.2.1⟩
  have hg := ((PieceMove.curl p c u).isCircleFree_and_pairing hx hy hline).2
  have hlen : n'.length = l.length + 2 := by simp [Elementary.ends] at hlen; omega
  refine ⟨fun t ht => (hg t ht).symm, k + 1, ?_⟩
  rw [hlen] at hg ⊢
  rw [← maximumPoints_of_nextLine hn]
  obtain ⟨P, hP, hPQ⟩ :=
    exists_window_curl (k := k) (u := u) p (upwardPoints_subset l) hc hcm hf hg
  exact ⟨P, _, _, _, hP, isWindow_max (!u) (upwardPoints_subset l) hc hcm hf, hPQ⟩

end BorderedKnot
