/-
A minimum on the moves to the left of its legs.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Clear
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Legs

/-!
# A minimum on the moves to its left

A minimum at `p + 1` puts out a variable for the variable at `p` when that interval is occupied:
no zigzag starts there and the two crossings take the variable two places to the right, where
the minimum at `p` reads it as a loop.  A variable further to the left passes the crossings when
`p` is free.  A move back and forth has the variable as product and its value, without exterior
generators, no differential, so by the structure equation neither move is killed.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.MinimaFirst.KeepsNoGens`: no exterior generators come out where none go in.

## Main results

* `BorderedKnot.MinimaFirst.minimum_variable`: the variable at the point left of the legs.
* `BorderedKnot.MinimaFirst.minimum_three_lowMove`: the moves at the first two points.
-/

namespace BorderedKnot.MinimaFirst

open SliceState SliceAlgebra DAOperations MinimumStack

attribute [local instance] Classical.propDecidable

variable {m k p : ℕ} {S S₂ : Finset ℕ}

/-- No exterior generators come out where none go in. -/
def KeepsNoGens (M : DAOperations (m - 2) (k - 1) S₂ m k S) : Prop :=
  ∀ x (as : List (PureElement m k S)) y, (∀ a ∈ as, a.gens = ∅) →
    ∀ b, coeff (M.op x as y) b ≠ 0 → b.gens = ∅

/-- Crossings put out no exterior generators where none go in. -/
theorem crossing_steps_noGens {i : ℕ} (l : List (positiveCrossing m k S i).Step)
    (X Y : CrossingState m k i) (h : (positiveCrossing m k S i).pathCoeff X l Y ≠ 0)
    (hin : ∀ a ∈ (l.map fun s => s.1).flatten, a.gens = ∅) :
    ∀ b ∈ (positiveCrossing m k S i).outputsOf l, b.gens = ∅ :=
  path_induction (Y := positiveCrossing m k S i)
    (fun _ u out _ => (∀ a ∈ u, a.gens = ∅) → ∀ b ∈ out, b.gens = ∅)
    (fun _ _ b hb => by simp at hb)
    (fun X u b Z v out Y hb hv hall c hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · obtain ⟨-, -, -, -, d, hd, -⟩ := positiveCrossing_coeff_cases hb
        have h0 : (u.map fun a => a.gens.card).sum = 0 := List.sum_eq_zero fun n hn => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
          simp [hall a (List.mem_append_left _ ha)]
        exact Finset.card_eq_zero.1 (by omega)
      · exact hv (fun a ha => hall a (List.mem_append_right _ ha)) c hc) l X Y h hin

open MinimumQuotient in
/-- A minimum puts out no exterior generators where none go in. -/
theorem minimum_keepsNoGens : ∀ c, 1 ≤ c → c + 1 ≤ m → ∀ S, S ⊆ Finset.Icc 1 m →
    (c ∈ S ↔ c + 1 ∉ S) → KeepsNoGens (reducedMinimumOver m k (minimumPoints c S) c S) := by
  have hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule := fun _ _ _ _ => positiveCrossing_isDABimodule
  intro c
  induction c with
  | zero => intro h; omega
  | succ p ih =>
    intro _ hm S hS hone
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · intro x as y has b hb
      obtain ⟨a, l, rfl, -, -, -, -, -, -, hg⟩ := firstMinimum_coeff hb
      rw [hg, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨-, e, he, hje⟩ := mem_outGens.1 hj
      simp [has e he] at hje
    have hM := ih hp (by omega) (innerPoints p S) (innerPoints_subset hS hp hm)
      (innerPoints_legs hone)
    obtain ⟨h1, h2, h3⟩ := minimum_laws hcross p hp (by omega) (innerPoints p S)
      (innerPoints_subset hS hp hm) (innerPoints_legs hone) (k := k)
    rw [minimumPoints_innerPoints] at hM h1 h2 h3
    rw [minimum_succ p hp]
    obtain ⟨f, hf⟩ := exists_eq_minimumOf m k (minimumPoints (p + 1) S) p (innerPoints p S)
    rw [hf] at hM h1 h2 h3 ⊢
    have hX := stack_isDABimodule hp hm (hcross _ _ (by omega) hm) (hcross _ _ hp (by omega)) h1
    have hP := isCancellable hp hm h1 hX h2 h3
    intro x as y has b hb
    obtain ⟨g, rfl⟩ := (nextGen_bijective (f := f) hp hm).2 x
    obtain ⟨h, rfl⟩ := (nextGen_bijective (f := f) hp hm).2 y
    rw [nextMinimum_op hp hm g h as] at hb
    refine hP.cancel_induction (fun _ as _ b => (∀ a ∈ as, a.gens = ∅) → b.gens = ∅)
      (fun g as h b hb has => ?_) (fun g u t s v h b₁ b₂ b e₁ _ e₂ hmul has => ?_)
      g as h b hb has
    · obtain ⟨sB, hflB, hpB, hbB⟩ := exists_steps_of_box hb
      obtain ⟨sA, hflA, hpA, hbA⟩ := exists_steps_of_box hbB
      have hoB := crossing_steps_noGens sB _ _ hpB (hflB ▸ has)
      exact hM _ _ _ (crossing_steps_noGens sA _ _ hpA (hflA ▸ hoB)) b hbA
    · unfold PureElement.mul at hmul
      split_ifs at hmul
      rw [(PureElement.eq_of_ofData hmul).2.2.2, e₁ fun a ha => has a (List.mem_append_left _ ha),
        e₂ fun a ha => has a (List.mem_append_right _ ha), Finset.empty_union]

/-- An element with twice the weight of a shift at one point and nothing else. -/
def IsVariable (t : ℕ) (u : PureElement m k S) : Prop :=
  (∀ s, u.weight s = if s = t then 2 else 0) ∧ u.gens = ∅

/-- The doubled weights of a variable. -/
theorem IsVariable.totalWeight {t : ℕ} {u : PureElement m k S} (h : IsVariable t u) (s : ℕ) :
    u.totalWeight s = if s = t then 2 else 0 := by
  simp [PureElement.totalWeight, h.1 s, h.2]

variable {f : {z : IdemState m k // IsPreferred m p z.1} →
  List (PureElement m k (innerPoints p S)) →
    {z : IdemState m k // IsPreferred m p z.1} → SliceAlgebra (m - 2) (k - 1) S₂}

/-- Above a paired generator the interval at `p` is free. -/
theorem notMem_top_of_pair {s t : (stack (inner S f)).Gen} (hst : Pairs s t) :
    p ∉ (top t).1 := by
  have h := kind_spec t
  rcases grades_pair hst with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] at h <;> exact h.1

/-- No zigzag starts from an occupied interval at `p` on a loop. -/
theorem cancel_op_loop (hX : (stack (inner S f)).IsDABimodule)
    (hP : (stack (inner S f)).IsCancellable Pairs) (g : ((stack (inner S f)).cancel Pairs).Gen)
    {a : PureElement m k S} (hp : p ∈ (top g.1).1) (ha : a.right = top g.1) :
    ((stack (inner S f)).cancel Pairs).op g [a] g = (stack (inner S f)).op g.1 [a] g.1 := by
  refine (finsum_eq_single _ ([], [a]) ?_).trans ?_
  · rintro ⟨r, last⟩ hne
    dsimp only
    split_ifs with hfl
    swap
    · rfl
    rcases r with _ | ⟨⟨u, t, s⟩, r⟩
    · exact absurd (by simpa using hfl) hne
    by_contra hz
    obtain ⟨b, hb⟩ := exists_coeff_ne_zero hz
    simp only [zigzag] at hb
    split_ifs at hb with hst
    swap
    · exact hb rfl
    obtain ⟨b₁, b₂, hb₁, -, -⟩ := exists_mul_of_coeff_ne_zero hb
    have hc := hX.incoming _ _ _ fun h0 => hP.coeff_op_of_reduced hb₁ (by rw [h0]; rfl)
    simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hfl
    refine notMem_top_of_pair hst ?_
    rcases List.append_eq_singleton_iff.1 hfl with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact (show top g.1 = top t from hc) ▸ hp
    · exact (show top g.1 = top t from ha.symm.trans hc.2) ▸ hp
  · rw [if_pos (by simp), zigzag, reduced, if_neg (by simp), add_zero]

/-- The only steps of a southern corner on one input without exterior generators. -/
theorem south_steps_unique {i : ℕ} {X Y : CrossingState m k i} (hX : X.corner = .south)
    {a : PureElement m k S} (ha : a.gens = ∅)
    {E : PureElement m k (S.image (Equiv.swap i (i + 1)))}
    (hop : (positiveCrossing m k S i).op X [a] Y = basisElem E)
    (steps : List (positiveCrossing m k S i).Step) (hfl : (steps.map fun s => s.1).flatten = [a])
    (hc : (positiveCrossing m k S i).pathCoeff X steps Y ≠ 0) : steps = [([a], E, Y)] := by
  obtain ⟨-, hlen⟩ := south_stays steps _ _ hX hc (by simp [hfl, ha]) (by simp [hfl])
  rw [hfl, List.length_singleton] at hlen
  obtain ⟨⟨u, b, Z⟩, rfl⟩ := List.length_eq_one_iff.1 hlen
  obtain rfl : u = [a] := by simpa using hfl
  simp only [pathCoeff] at hc
  split_ifs at hc with hZ
  · subst hZ
    rw [mul_one] at hc
    rw [eq_of_coeff_basisElem hop hc]
    rfl
  · exact absurd (mul_zero _) hc

/-- A variable where a crossing keeps its side corner. -/
theorem crossing_op_variable {i t : ℕ} (hi : i + 1 ≤ m) {X : CrossingState m k i}
    (hX : X.corner ≠ .south) {u : PureElement m k S} (hu : IsVariable t u)
    (hl : u.left = X.upper) (hr : u.right = X.upper) (ht : 1 ≤ t ∧ t ≤ m)
    (hmv : crossingMoves (u.weight i) (u.weight (i + 1)) X.corner X.corner)
    (hmem : Equiv.swap i (i + 1) t - 1 ∈ X.lower.1 ∨ Equiv.swap i (i + 1) t ∈ X.lower.1) :
    ∃ v, (positiveCrossing m k S i).op X [u] X = basisElem v ∧
      IsVariable (Equiv.swap i (i + 1) t) v ∧ v.left = X.lower ∧ v.right = X.lower := by
  obtain ⟨v, vl, vr, vg, vw⟩ := exists_variable (S := S.image (Equiv.swap i (i + 1))) X.lower
    (t := Equiv.swap i (i + 1) t) (Finset.mem_Icc.2 (by
      have h1 := X.2.1
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega)) hmem
  refine ⟨v, op_moves_out hX u ⟨hl, hr⟩ hu.2 hmv v vl vr vg fun s => ?_, ⟨vw, vg⟩, vl, vr⟩
  rw [vw, hu.1, show crossingShift i X.corner X.corner s = 0 by
    cases X.corner <;> simp [crossingShift, Corner.grading]]
  have hs : Equiv.swap i (i + 1) s = t ↔ s = Equiv.swap i (i + 1) t := Equiv.swap_apply_eq_iff
  simp only [hs, add_zero]

/-- A variable at a point left of the crossings passes a southern corner. -/
theorem crossing_op_variable_south {i t : ℕ} {X : CrossingState m k i}
    (hX : X.corner = .south) {u : PureElement m k S} (hu : IsVariable t u)
    (hl : u.left = X.upper) (hr : u.right = X.upper) (ht : 1 ≤ t ∧ t < i)
    (hmem : t - 1 ∈ X.upper.1 ∨ t ∈ X.upper.1) :
    ∃ v, (positiveCrossing m k S i).op X [u] X = basisElem v ∧ IsVariable t v ∧
      v.left = X.lower ∧ v.right = X.lower := by
  have hlow : X.lower = X.upper := Subtype.ext (by
    show Corner.lowerState i X.upper.1 X.corner = _
    rw [hX]; rfl)
  obtain ⟨v, vl, vr, vg, vw⟩ := exists_variable (S := S.image (Equiv.swap i (i + 1))) X.lower
    (t := t) (Finset.mem_Icc.2 (by have := X.2.1; omega)) (hlow ▸ hmem)
  refine ⟨v, positiveCrossing_op_south hX hX u ⟨hl, hr⟩ hu.2 ?_ v vl vr vg fun s => ?_,
    ⟨vw, vg⟩, vl, vr⟩
  · rw [hu.1, hu.1, if_neg (by omega), if_neg (by omega)]
  · rw [vw, hu.1, Equiv.swap_apply_def]
    split_ifs <;> omega

/-- A minimum at `p + 1` takes the variable at `p` to a variable when the interval is occupied. -/
theorem stack_op_variable (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hM : ReadsLow p (inner S f))
    {g : (stack (inner S f)).Gen} (hg : kind g = (.west, .north))
    (hmem : p + 1 + 1 ∈ (top g).1) {u : PureElement m k S} (hu : IsVariable p u)
    (hl : u.left = top g) (hr : u.right = top g) : (stack (inner S f)).op g [u] g ≠ 0 := by
  have s := kind_spec g
  rw [hg] at s
  obtain ⟨s1, s2⟩ := s
  obtain ⟨hA, hB⟩ := Prod.ext_iff.1 hg
  have hlow : (lowerCrossing g).lower.1 = (top g).1 :=
    (congrArg (fun q => Corner.lowerState p (top g).1 q) hB :)
  have hbot : (bottom g).1 = insert (p + 1) ((top g).1.erase p) := by
    rw [bottom_eq, hg]
    simp [Corner.lowerState]
  obtain ⟨v, hv, hvv, vl, vr⟩ := crossing_op_variable (X := lowerCrossing g) (by omega)
    (hB.trans_ne (by decide)) hu hl hr ⟨hp, by omega⟩
    (by rw [show (lowerCrossing g).corner = .north from hB]; exact trivial)
    (Or.inl (by rw [Equiv.swap_apply_left, hlow]; simpa using s1))
  rw [Equiv.swap_apply_left] at hvv
  obtain ⟨w, hw, hwv, wl, wr⟩ := crossing_op_variable (X := upperCrossing g) hm
    (hA.trans_ne (by decide)) hvv (vl.trans (meet g)) (vr.trans (meet g)) ⟨by omega, by omega⟩
    (by
      rw [show (upperCrossing g).corner = .west from hA, hvv.1, hvv.1]
      simp [crossingMoves])
    (Or.inl (by rw [Equiv.swap_apply_left, bottom_lower, hbot]; simp))
  rw [Equiv.swap_apply_left] at hwv
  rw [show (stack (inner S f)).op g [u] g = _ from box_op_eq_of_unique [([u], v, lowerCrossing g)]
    rfl (pathCoeff_single hv) fun st h1 h2 => side_steps_unique (hB.trans_ne (by decide))
      (hB.trans_ne (by decide)) hu.2 hv st h1 h2]
  rw [show ((inner S f).box (positiveCrossing m k (betweenPoints p S) (p + 1))).op g.1.1
      ((positiveCrossing m k S p).outputsOf [([u], v, lowerCrossing g)]) g.1.1 = _ from
    box_op_eq_of_unique [([v], w, upperCrossing g)] rfl (pathCoeff_single hw)
      fun st h1 h2 => side_steps_unique (hA.trans_ne (by decide)) (hA.trans_ne (by decide))
        hvv.2 hw st h1 h2]
  refine ne_of_eq_of_ne (((hM g.1.1.1.1 g.1.1.1.1 [w]
    (List.forall_mem_singleton.2 fun t ht => by
      rw [hwv.totalWeight, if_neg (by omega)])).2 w rfl).trans
    (if_pos ⟨wl.trans (bottom_lower g), wr.trans (bottom_lower g)⟩)) ?_
  obtain ⟨o, ol, or', og, ow⟩ := exists_variable (S := S₂)
    (belowMinimum (bottom g) g.1.1.1.1.2) (t := p) (Finset.mem_Icc.2 ⟨hp, by omega⟩)
    (Or.inr ((mem_belowMinimum_of_le g.1.1.1.1.2 le_rfl).2
      (show p + 1 + 1 ∈ (bottom g).1 by rw [hbot]; simp [hmem]; omega)))
  rw [show MinimumQuotient.outWeight [w] = o.weight by
      funext t
      rw [ow]
      simp only [MinimumQuotient.outWeight, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, hwv.1]
      split_ifs <;> omega,
    show MinimumQuotient.outGens [w] = o.gens by simp [MinimumQuotient.outGens, hwv.2, og]]
  refine ne_of_eq_of_ne (congrArg ofOption
    ((congrArg₂ (fun a b => PureElement.ofData a b o.weight o.gens) ol.symm or'.symm).trans
      (PureElement.ofData_self o))) ?_
  exact Finsupp.single_ne_zero.2 one_ne_zero

/-- Two generators above one state are the same. -/
theorem minimum_right_injective (c : ℕ) :
    Function.Injective (reducedMinimumOver m k S₂ c S).right := by
  obtain ⟨f, hf⟩ := exists_eq_minimumOf m k S₂ c S
  rw [hf]
  exact fun _ _ e => Subtype.ext e

/-- A minimum takes the variable at the point left of its legs to a nonzero value when that
interval is occupied and the one right of the legs also. -/
theorem minimum_variable (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hS : S ⊆ Finset.Icc 1 m)
    (hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S)
    (x : (reducedMinimumOver m k (minimumPoints (p + 1) S) (p + 1) S).Gen)
    {u : PureElement m k S} (hu : IsVariable p u)
    (hl : u.left = (reducedMinimumOver m k (minimumPoints (p + 1) S) (p + 1) S).right x)
    (hr : u.right = (reducedMinimumOver m k (minimumPoints (p + 1) S) (p + 1) S).right x)
    (h0 : p ∈ u.left.1) (h2 : p + 1 + 1 ∈ u.left.1) :
    (reducedMinimumOver m k (minimumPoints (p + 1) S) (p + 1) S).op x [u] x ≠ 0 := by
  have hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule := fun _ _ _ _ => positiveCrossing_isDABimodule
  have hM := minimum_readsLow (k := k) p hp (by omega) (innerPoints p S)
    (innerPoints_subset hS hp hm) (innerPoints_legs hone)
  obtain ⟨h1, h2', h3⟩ := minimum_laws hcross p hp (by omega) (innerPoints p S)
    (innerPoints_subset hS hp hm) (innerPoints_legs hone) (k := k)
  rw [minimumPoints_innerPoints] at hM h1 h2' h3
  revert x
  rw [minimum_succ p hp]
  obtain ⟨f, hf⟩ := exists_eq_minimumOf m k (minimumPoints (p + 1) S) p (innerPoints p S)
  rw [hf] at hM h1 h2' h3 ⊢
  intro x hl hr
  have hX := stack_isDABimodule hp hm (hcross _ _ (by omega) hm) (hcross _ _ hp (by omega)) h1
  have hP := isCancellable hp hm h1 hX h2' h3
  obtain ⟨g, rfl⟩ := (nextGen_bijective (f := f) hp hm).2 x
  have hl' : u.left = top g.1 := hl
  rw [hl'] at h0 h2
  have hk : kind g.1 = (.west, .north) :=
    ((isUnpaired_iff hp hm g.1).1 g.2).resolve_right fun e => by
      have s := kind_spec g.1
      rw [e] at s
      exact s.1 h0
  rw [nextMinimum_op hp hm g g, cancel_op_loop hX hP g h0 hr]
  exact stack_op_variable hp hm hM hk h2 hu hl hr

/-- A variable further left passes the two crossings. -/
theorem minimum_variable_past {t : ℕ} (ht1 : 1 ≤ t) (ht : t < p) (hm : p + 1 + 1 ≤ m)
    (hS : S ⊆ Finset.Icc 1 m) (hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S)
    (x : (reducedMinimumOver m k (minimumPoints (p + 1) S) (p + 1) S).Gen)
    {u : PureElement m k S} (hu : IsVariable t u)
    (hl : u.left = (reducedMinimumOver m k (minimumPoints (p + 1) S) (p + 1) S).right x)
    (hr : u.right = (reducedMinimumOver m k (minimumPoints (p + 1) S) (p + 1) S).right x)
    (h0 : p ∉ u.left.1) (ht0 : t ∈ u.left.1)
    (hinner : ∀ (z : (reducedMinimumOver m k (minimumPoints p (innerPoints p S)) p (innerPoints p S)).Gen)
      (v : PureElement m k (innerPoints p S)), IsVariable t v →
      v.left = (reducedMinimumOver m k (minimumPoints p (innerPoints p S)) p (innerPoints p S)).right z →
      v.right = (reducedMinimumOver m k (minimumPoints p (innerPoints p S)) p (innerPoints p S)).right z →
      t ∈ v.left.1 → p + 1 ∈ v.left.1 →
        (reducedMinimumOver m k (minimumPoints p (innerPoints p S)) p (innerPoints p S)).op z [v] z ≠ 0) :
    (reducedMinimumOver m k (minimumPoints (p + 1) S) (p + 1) S).op x [u] x ≠ 0 := by
  have hp : 1 ≤ p := by omega
  have hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule := fun _ _ _ _ => positiveCrossing_isDABimodule
  obtain ⟨h1, h2, h3⟩ := minimum_laws hcross p hp (by omega) (innerPoints p S)
    (innerPoints_subset hS hp hm) (innerPoints_legs hone) (k := k)
  rw [minimumPoints_innerPoints] at hinner h1 h2 h3
  revert x
  rw [minimum_succ p hp]
  obtain ⟨f, hf⟩ := exists_eq_minimumOf m k (minimumPoints (p + 1) S) p (innerPoints p S)
  rw [hf] at hinner h1 h2 h3 ⊢
  intro x hl hr
  have hX := stack_isDABimodule hp hm (hcross _ _ (by omega) hm) (hcross _ _ hp (by omega)) h1
  have hP := isCancellable hp hm h1 hX h2 h3
  obtain ⟨g, rfl⟩ := (nextGen_bijective (f := f) hp hm).2 x
  have hl' : u.left = top g.1 := hl
  rw [hl'] at h0 ht0
  have hg : kind g.1 = (.east, .south) :=
    ((isUnpaired_iff hp hm g.1).1 g.2).resolve_left fun e => by
      have s := kind_spec g.1
      rw [e] at s
      exact h0 s.1
  rw [nextMinimum_op hp hm g g, cancel_op_clear hp hm h2 hP g g fun a ha v h4 _ => by
    obtain rfl := List.mem_singleton.1 ha
    rw [hu.totalWeight, if_neg (by omega)]]
  obtain ⟨hA, hB⟩ := Prod.ext_iff.1 hg
  have hlow : (lowerCrossing g.1).lower.1 = (top g.1).1 :=
    (congrArg (fun q => Corner.lowerState p (top g.1).1 q) hB :)
  have hbot : (bottom g.1).1 = insert (p + 1) ((top g.1).1.erase (p + 1 + 1)) := by
    rw [bottom_eq, hg]
    simp [Corner.lowerState]
  obtain ⟨v, hv, hvv, vl, vr⟩ := crossing_op_variable_south (X := lowerCrossing g.1) hB hu hl hr
    ⟨ht1, ht⟩ (Or.inr ht0)
  have hs : Equiv.swap (p + 1) (p + 1 + 1) t = t :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  obtain ⟨w, hw, hwv, wl, wr⟩ := crossing_op_variable (X := upperCrossing g.1) hm
    (hA.trans_ne (by decide)) hvv (vl.trans (meet g.1)) (vr.trans (meet g.1)) ⟨ht1, by omega⟩
    (by
      rw [show (upperCrossing g.1).corner = .east from hA, hvv.1, hvv.1]
      simp [crossingMoves, show p + 1 ≠ t by omega])
    (Or.inr (by rw [hs, bottom_lower, hbot]; simp [ht0]; omega))
  rw [hs] at hwv
  rw [show (stack (inner S f)).op g.1 [u] g.1 = _ from
    box_op_eq_of_unique [([u], v, lowerCrossing g.1)] rfl (pathCoeff_single hv)
      fun st e1 e2 => south_steps_unique hB hu.2 hv st e1 e2]
  rw [show ((inner S f).box (positiveCrossing m k (betweenPoints p S) (p + 1))).op g.1.1.1
      ((positiveCrossing m k S p).outputsOf [([u], v, lowerCrossing g.1)]) g.1.1.1 = _ from
    box_op_eq_of_unique [([v], w, upperCrossing g.1)] rfl (pathCoeff_single hw)
      fun st e1 e2 => side_steps_unique (hA.trans_ne (by decide)) (hA.trans_ne (by decide))
        hvv.2 hw st e1 e2]
  refine hinner g.1.1.1.1.1 w hwv (wl.trans (bottom_lower g.1)) (wr.trans (bottom_lower g.1)) ?_ ?_
  all_goals rw [wl, bottom_lower, hbot]
  · simp [ht0]; omega
  · simp

/-- A variable that is not killed keeps the moves that make it up. -/
theorem moves_ne_zero {c t : ℕ} {M : DAOperations (m - 2) (k - 1) S₂ m k S}
    (hM : M.IsDABimodule) (hflat : IsFlatMinimum c M) (hgr : ∀ v, M.maslov v = 0)
    (hno : KeepsNoGens M) (hinj : Function.Injective M.right) {x y : M.Gen}
    {a b u : PureElement m k S} (ha : IsMove t a) (hb : IsMove t b) (hal : a.left = M.right x)
    (har : a.right = M.right y) (hbl : b.left = M.right y) (hbr : b.right = M.right x)
    (hu : IsVariable t u) (hul : u.left = M.right x) (hur : u.right = M.right x)
    (hne : M.op x [u] x ≠ 0) : M.op x [a] y ≠ 0 ∧ M.op y [b] x ≠ 0 := by
  have hab : PureElement.mul a b = some u := by
    rw [PureElement.mul, if_pos ⟨har.trans hbl.symm, by simp [ha.2, hb.2]⟩]
    refine Eq.trans ?_ (PureElement.ofData_self u)
    rw [hal, hbr, hul, hur, ha.2, hb.2, hu.2, Finset.empty_union]
    congr 1
    funext s
    rw [ha.1, hb.1, hu.1]
    split_ifs <;> rfl
  have hnil : ∀ x y, M.op x [] y = 0 := fun x y => by_contra fun h0 => by
    obtain ⟨v, hv⟩ := exists_coeff_ne_zero h0
    have h1 := hM.maslov_op x [] y v hv
    obtain rfl := eq_idem_of_flat hM hflat (fun t _ _ => by simp [inputWeight]) hv
    simp [hgr, (PureElement.idem_gradings (M.left x)).1] at h1
  have hd : differential (M.op x [a, b] x) = 0 := by
    unfold differential
    unfold extend
    refine (Finsupp.linearCombination_apply (ZMod 2) _).trans (Finset.sum_eq_zero fun v hv => ?_)
    have := hno x [a, b] x (by simp [ha.2, hb.2]) v (Finsupp.mem_support_iff.1 hv)
    simp [this]
  have hrel := hM.structure_eq x [a, b] x
  simp only [relation, hd, zero_add, List.length_cons, List.length_nil] at hrel
  rw [Finset.sum_eq_zero (fun j _ => ?_), zero_add, Fin.sum_univ_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hrel
  swap
  · fin_cases j <;> simp [differential_basisElem, ha.2, hb.2]
  simp only [mul_def, mulHom_basisElem] at hrel
  simp only [Fin.val_zero, List.getElem_cons_zero, List.getElem_cons_succ, hab, ofOption,
    extend_basisElem, List.take, List.drop, List.nil_append] at hrel
  simp only [← mul_def, hnil, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
    zero_add] at hrel
  rw [Finset.sum_eq_single y (fun z _ hz => ?_) (by simp)] at hrel
  swap
  · by_cases hv : M.op x [a] z = 0
    · rw [hv, zero_mul]
    · exact absurd (hinj ((hM.incoming x [a] z hv).2.symm.trans har)) hz
  constructor <;> intro h0
  · rw [h0, zero_mul, add_zero] at hrel
    exact hne hrel
  · rw [h0, mul_zero, add_zero] at hrel
    exact hne hrel

/-- A minimum at the third point puts out a nonzero value on a move at the first two points. -/
theorem minimum_three_lowMove (hS : S ⊆ Finset.Icc 1 m) (hone : 3 ∈ S ↔ 4 ∉ S)
    (x y : (reducedMinimumOver m k (minimumPoints 3 S) 3 S).Gen) {t : ℕ} (ht : t = 1 ∨ t = 2)
    {f : PureElement m k S} (hf : IsMove t f)
    (hl : f.left = (reducedMinimumOver m k (minimumPoints 3 S) 3 S).right x)
    (hr : f.right = (reducedMinimumOver m k (minimumPoints 3 S) 3 S).right y) (h4 : 4 ∈ f.left.1)
    (h2 : t = 1 → 2 ∉ f.left.1) :
    (reducedMinimumOver m k (minimumPoints 3 S) 3 S).op x [f] y ≠ 0 := by
  have hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule := fun _ _ _ _ => positiveCrossing_isDABimodule
  have hm : 4 ≤ m := by
    revert x
    obtain ⟨F, hF⟩ := exists_eq_minimumOf m k (minimumPoints 3 S) 3 S
    rw [hF]
    intro x _
    exact x.2.1.2
  obtain ⟨hM, hflat, -⟩ :=
    minimum_laws (k := k) hcross 3 (by omega) hm S hS hone
  have hgr : ∀ v, (reducedMinimumOver m k (minimumPoints 3 S) 3 S).maslov v = 0 := by
    obtain ⟨F, hF⟩ := exists_eq_minimumOf m k (minimumPoints 3 S) 3 S
    rw [hF]
    exact fun _ => rfl
  have hno := minimum_keepsNoGens (k := k) 3 (by omega) hm S hS hone
  have hvar : ∀ (z : (reducedMinimumOver m k (minimumPoints 3 S) 3 S).Gen) (u : PureElement m k S),
      IsVariable t u → u.left = (reducedMinimumOver m k (minimumPoints 3 S) 3 S).right z →
        u.right = (reducedMinimumOver m k (minimumPoints 3 S) 3 S).right z → t ∈ u.left.1 → 4 ∈ u.left.1 →
          (t = 1 → 2 ∉ u.left.1) → (reducedMinimumOver m k (minimumPoints 3 S) 3 S).op z [u] z ≠ 0 := by
    intro z u hu e1 e2 h0 e4 e5
    rcases ht with rfl | rfl
    · exact minimum_variable_past (p := 2) le_rfl (by omega) hm hS hone z hu e1 e2 (e5 rfl) h0
        fun w v hv v1 v2 v3 v4 => minimum_variable (p := 1) le_rfl (by omega)
          (innerPoints_subset hS (by omega) hm) (innerPoints_legs hone) w hv v1 v2 v3 v4
    · exact minimum_variable (p := 2) (by omega) hm hS hone z hu e1 e2 h0 e4
  have hmove := move_cases hf (by omega)
  have ht' : t ∈ Finset.Icc 1 m := Finset.mem_Icc.2 (by omega)
  rcases hmove with ⟨h1, h0, hy⟩ | ⟨h0, h1, hy⟩
  · obtain ⟨a, al, ar, ha⟩ := exists_move (S := S) (x := f.right) (y := f.left) (a := t - 1)
      (b := t) (t := t) (by rw [hy]; simp) (by rw [hy]; simp; omega)
      (Finset.ext fun v => by rw [hy]; simp; grind) (Or.inr ⟨rfl, by omega⟩) ht'
    obtain ⟨u, ul, ur, ug, uw⟩ := exists_variable (S := S) f.right ht'
      (Or.inr (by rw [hy]; simp))
    exact (moves_ne_zero hM hflat hgr hno (minimum_right_injective 3) ha hf (al.trans hr)
      (ar.trans hl) hl hr ⟨uw, ug⟩ (ul.trans hr) (ur.trans hr)
      (hvar y u ⟨uw, ug⟩ (ul.trans hr) (ur.trans hr) (by rw [ul, hy]; simp)
        (by rw [ul, hy]; simp [h4]; omega)
        (fun e => by rw [ul, hy]; simp [h2 e, e]))).2
  · obtain ⟨b, bl, br, hb⟩ := exists_move (S := S) (x := f.right) (y := f.left) (a := t)
      (b := t - 1) (t := t) (by rw [hy]; simp) (by rw [hy]; simp; omega)
      (Finset.ext fun v => by rw [hy]; simp; grind) (Or.inl ⟨rfl, by omega⟩) ht'
    obtain ⟨u, ul, ur, ug, uw⟩ := exists_variable (S := S) f.left ht' (Or.inr h0)
    exact (moves_ne_zero hM hflat hgr hno (minimum_right_injective 3) hf hb hl hr
      (bl.trans hr) (br.trans hl) ⟨uw, ug⟩ (ul.trans hl) (ur.trans hl)
      (hvar x u ⟨uw, ug⟩ (ul.trans hl) (ur.trans hl) (by rw [ul]; exact h0)
        (by rw [ul]; exact h4) (fun e => by rw [ul]; exact h2 e))).1

end BorderedKnot.MinimaFirst
