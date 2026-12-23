/-
The operations of a leftmost minimum as transferred operations.
-/
import Canon.Lemmas.BorderedKnot.MinimumStructure

/-!
# The operations of a leftmost minimum

The operations of the minimum at `c = 1`, read off from its operation graph, are the operations
transferred from the quotient module, so they satisfy the structure equation.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.MinimumQuotient.transfer_lift`: the operations lift to the transferred ones.
* `BorderedKnot.minimum_one_structure_eq`: the structure equation at `c = 1`.
-/

open Finsupp

namespace BorderedKnot

open SliceState SlicePure SliceAlgebra Coefficients

attribute [local instance] Classical.propDecidable

namespace MinimumQuotient

open MinimumLowering MinimumVertex

variable {m k : ℕ} {S S₂ : Finset ℕ}

/-- The exterior generators put out for a list of inputs. -/
def outGens (as : List (PureElement m k S)) : Finset ℕ :=
  (((as.map fun a : PureElement m k S => a.gens).foldr (· ∪ ·) ∅).filter (2 < ·)).image (· - 2)

/-- The monomial weight put out for a list of inputs. -/
def outWeight (as : List (PureElement m k S)) (t : ℕ) : ℕ :=
  if t = 0 then 0 else (as.map fun a => a.weight (t + 2)).sum

/-- An exterior generator is put out when an input has it two places to the right. -/
theorem mem_outGens {as : List (PureElement m k S)} {j : ℕ} :
    j ∈ outGens as ↔ 1 ≤ j ∧ ∃ a ∈ as, j + 2 ∈ a.gens := by
  simp only [outGens, Finset.mem_image, Finset.mem_filter, mem_foldr_gens]
  constructor
  · rintro ⟨i, ⟨⟨a, ha, hi⟩, h2⟩, rfl⟩
    exact ⟨by omega, a, ha, by rwa [show i - 2 + 2 = i by omega]⟩
  · rintro ⟨hj, a, ha, h⟩
    exact ⟨j + 2, ⟨⟨a, ha, h⟩, by omega⟩, by omega⟩

/-- The inputs end where the last one does. -/
theorem composable_iff : ∀ (as : List (PureElement m k S)) (a : PureElement m k S)
    (x y : IdemState m k), DAOperations.Composable x (a :: as) y ↔
      DAOperations.Composable x (a :: as) (lastRight a as) ∧ y = lastRight a as
  | [], a, x, y => by simp [DAOperations.Composable, lastRight, eq_comm]
  | b :: as, a, x, y => by
    show a.left = x ∧ DAOperations.Composable a.right (b :: as) y ↔
      (a.left = x ∧ DAOperations.Composable a.right (b :: as) (lastRight b as)) ∧
        y = lastRight b as
    rw [composable_iff as b a.right y, and_assoc]

/-- The data put out are those of a pure element, up to vanishing. -/
theorem out_data {as : List (PureElement m k S)} {x y : MinGen m k}
    (hc : DAOperations.Composable x.1 as y.1) (hS₂ : S₂ = minimumPoints 1 S) :
    (∀ t, |countFrom (belowMinimum x.1 x.2).1 t - countFrom (belowMinimum y.1 y.2).1 t| ≤
        outWeight as t) ∧
      (∀ t, Even ((outWeight as t : ℤ) -
        (countFrom (belowMinimum x.1 x.2).1 t - countFrom (belowMinimum y.1 y.2).1 t))) ∧
      (∀ t, t = 0 ∨ m - 2 < t → outWeight as t = 0) ∧
      outGens as ⊆ S₂ ∩ Finset.Icc 1 (m - 2) := by
  obtain ⟨h1, h2, h3⟩ := sum_of_composable as x.1 y.1 hc
  refine ⟨fun t => ?_, fun t => ?_, fun t ht => ?_, fun j hj => ?_⟩
  · rcases t with _ | t
    · simp [countFrom_zero, (belowMinimum x.1 x.2).card, (belowMinimum y.1 y.2).card]
    · rw [(isLowering_belowMinimum x).countFrom_eq (by omega),
        (isLowering_belowMinimum y).countFrom_eq (by omega)]
      simpa [outWeight] using h1 (t + 1 + 2)
  · rcases t with _ | t
    · simp [outWeight, countFrom_zero, (belowMinimum x.1 x.2).card, (belowMinimum y.1 y.2).card]
    · rw [(isLowering_belowMinimum x).countFrom_eq (by omega),
        (isLowering_belowMinimum y).countFrom_eq (by omega)]
      simpa [outWeight] using h2 (t + 1 + 2)
  · rcases ht with rfl | ht
    · simp [outWeight]
    · rw [outWeight, if_neg (by omega)]
      exact h3 (t + 2) (Or.inr (by omega))
  · obtain ⟨hj1, a, -, ha⟩ := mem_outGens.1 hj
    have hm := a.gens_subset ha
    simp only [Finset.mem_inter, Finset.mem_Icc] at hm
    refine Finset.mem_inter.2 ⟨?_, Finset.mem_Icc.2 ⟨hj1, by omega⟩⟩
    subst hS₂
    rw [minimumPoints_eq_image]
    exact Finset.mem_image.2 ⟨j + 2, Finset.mem_erase.2 ⟨by omega, Finset.mem_erase.2
      ⟨by omega, hm.1⟩⟩, by simp⟩

/-- The bimodule of a leftmost minimum, with the type of its generators in sight. -/
noncomputable abbrev firstMinimum (m k : ℕ) (S₂ S : Finset ℕ) :
    DAOperations (m - 2) (k - 1) S₂ m k S where
  Gen := MinGen m k
  fintype := (reducedMinimumOver m k S₂ 1 S).fintype
  left z := belowMinimum z.1 z.2
  right z := z.1
  maslov _ := 0
  alexander _ := 0
  op := minimumFirstOp S₂

/-- The operations of a leftmost minimum with at least one input. -/
theorem firstMinimum_op_cons (x y : MinGen m k) (a : PureElement m k S)
    (as : List (PureElement m k S)) :
    (firstMinimum m k S₂ S).op x (a :: as) y =
      if Fits ∅ x.1 a as ∧ y.1 = lastRight a as ∧
          Spells (decide (2 ∈ S)) (ofState (decide (2 ∈ S)) x.1.1) (a :: as) then
        ofOption (PureElement.ofData (belowMinimum x.1 x.2) (belowMinimum y.1 y.2)
          (outWeight (a :: as)) (outGens (a :: as)))
      else 0 := by
  show minimumFirstOp S₂ x (a :: as) y = _
  unfold minimumFirstOp
  by_cases hc : DAOperations.Composable x.1 (a :: as) y.1
  swap
  · rw [if_neg fun h => hc h.1, if_neg fun h => hc ((composable_iff as a x.1 y.1).2
      ⟨h.1.1, h.2.1⟩)]
  obtain ⟨hlast, hy⟩ := (composable_iff as a x.1 y.1).1 hc
  simp only [← spells_ofState (decide (2 ∈ S)) x y (a :: as) hc]
  by_cases hp : (a :: as).Pairwise fun (a b : PureElement m k S) =>
      ∀ j ∈ a.gens, 2 < j → j ∉ b.gens
  swap
  · rw [if_neg fun h => hp h.2.1, if_neg fun h => hp h.1.2.1]
  refine if_congr ⟨fun h => ⟨⟨hlast, hp, by simp⟩, hy, h.2.2⟩, fun h => ⟨hc, hp, h.2.2⟩⟩ ?_ rfl
  refine pureOf_eq _ _ _ (outWeight (a :: as)) _ fun t => ?_
  rcases t with _ | t
  · simp [outWeight]
    intros
    omega
  · rw [if_neg (Nat.succ_ne_zero t), inputWeight_eq _ hp _ (by omega), outWeight,
      if_neg (Nat.succ_ne_zero t)]
    push_cast
    congr 1
    refine if_congr ?_ rfl rfl
    rw [mem_foldr_gens, ← outGens, mem_outGens]
    simp

/-- There is no operation without input. -/
theorem firstMinimum_op_nil (x y : MinGen m k) : (firstMinimum m k S₂ S).op x [] y = 0 := by
  show minimumFirstOp S₂ x [] y = 0
  unfold minimumFirstOp
  exact if_neg fun h => by
    rcases h.2.2 with ⟨a, ha, -⟩ | hp
    · cases ha
    · exact hp

/-- The downward leg carries no exterior generator. -/
theorem dn_notMem (h12 : 1 ∈ S ↔ 2 ∉ S) : dn (decide (2 ∈ S)) ∉ S := by
  by_cases h : 2 ∈ S <;> simp [h, dn, h12]

/-- A product with an output is an output, up to vanishing. -/
theorem basisElem_mul_out (b : PureElement (m - 2) (k - 1) S₂) {as : List (PureElement m k S)}
    {x y : MinGen m k} (hb : b.right = belowMinimum x.1 x.2)
    (hc : DAOperations.Composable x.1 as y.1) (hS₂ : S₂ = minimumPoints 1 S) :
    basisElem b * ofOption (PureElement.ofData (S := S₂) (belowMinimum x.1 x.2)
        (belowMinimum y.1 y.2) (outWeight as) (outGens as)) =
      if Disjoint b.gens (outGens as) then
        ofOption (PureElement.ofData b.left (belowMinimum y.1 y.2)
          (fun t => b.weight t + outWeight as t) (b.gens ∪ outGens as))
      else 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := out_data hc hS₂
  rw [show basisElem b = ofOption (some b) from rfl, ofOption_mul_ofOption]
  by_cases hd : Disjoint b.gens (outGens as)
  · rw [if_pos hd]
    refine congrArg ofOption (PureElement.option_ext ?_)
    rw [PureElement.map_bind_mul, PureElement.map_ofData _ _ _ _ h1 h2 h3 h4]
    have hq : IsPure (m - 2) ⟨(belowMinimum x.1 x.2).1, (belowMinimum y.1 y.2).1, outWeight as,
        outGens as⟩ :=
      ⟨(belowMinimum x.1 x.2).le, (belowMinimum y.1 y.2).le,
        (belowMinimum x.1 x.2).card.trans (belowMinimum y.1 y.2).card.symm, h1⟩
    have hsum := b.isPure.comp hq (congrArg Subtype.val hb) ∅
    rw [PureElement.map_ofData b.left (belowMinimum y.1 y.2)
      (fun t => b.weight t + outWeight as t) (b.gens ∪ outGens as) hsum.min_le (fun t => ?_)
      (fun t ht => by simp [b.support t ht, h3 t ht]) (Finset.union_subset b.gens_subset h4)]
    · simp only [Option.map_some, Option.bind_some]
      unfold SlicePure.keep
      by_cases hv : Vanishes (m - 2) (belowMinimum x.1 x.2).1 (belowMinimum y.1 y.2).1
          (outWeight as)
      · rw [if_pos hv, Option.bind_none, if_pos]
        exact vanishes_comp_right b.isPure hq (congrArg Subtype.val hb) hv
      · rw [if_neg hv, Option.bind_some, SlicePure.mul, if_pos ⟨congrArg Subtype.val hb, hd⟩]
        rfl
    · have := (b.parity t).add (h2 t)
      rw [hb, Int.even_iff] at this
      rw [Int.even_iff]
      push_cast
      omega
  · rw [if_neg hd]
    unfold PureElement.ofData
    split <;> simp [ofOption, PureElement.mul, hd]

/-- The operations of a leftmost minimum lift to the transferred operations. -/
theorem transfer_lift (h12 : 1 ∈ S ↔ 2 ∉ S) (hS₂ : S₂ = minimumPoints 1 S)
    (b : PureElement (m - 2) (k - 1) S₂) (x : MinGen m k) (hb : b.right = belowMinimum x.1 x.2)
    (a : PureElement m k S) (as : List (PureElement m k S)) :
    transfer (moduleOp (decide (2 ∈ S)) m PureElement.toPure) (incl _ m) (proj _ m) (homMap _ m)
        (coreDiff _ m) (a :: as) (lift (decide (2 ∈ S)) (b, x)) =
      ∑ y : MinGen m k, spread (fun e => lift (decide (2 ∈ S)) (e, y))
        (toFinsupp (basisElem b * (firstMinimum m k S₂ S).op x (a :: as) y)) := by
  set r := decide (2 ∈ S) with hr
  have hS : dn r ∉ S := dn_notMem h12
  obtain ⟨q, hq, e⟩ := exists_lift (r := r) (p := (b, x)) hb
  obtain ⟨hu, -⟩ := hasState_of_core m q.1.2.1 q.1.2.2.1 q.2
  have hright : q.1.1.right = x.1.1 := by rw [hq]; rfl
  rw [hright] at hu
  rw [e, transfer_cons, show incl r m (single q 1) = single q.1 1 by simp [incl],
    show moduleOp r m PureElement.toPure [a] (single q.1 1) = act r m q.1.1 a.toPure by
      simp [moduleOp],
    walk hS as a q.1.2.1 q.1.2.2.1 hright hu]
  have hqg : ∀ j, 2 < j → (j ∈ q.1.1.gens ↔ j - 2 ∈ b.gens) := fun j hj => by
    rw [hq]
    have : j ≠ up r := by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
    simp only [liftData, coreElem, Finset.mem_union, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro (⟨-, i, hi, rfl⟩ | h)
      · simpa using hi
      · split_ifs at h <;> simp [this] at h
    · exact fun h => Or.inl ⟨this, j - 2, h, by omega⟩
  have hfits : Fits q.1.1.gens x.1 a as ↔
      Fits ∅ x.1 a as ∧ Disjoint b.gens (outGens (a :: as)) := by
    constructor
    · rintro ⟨f1, f2, f3⟩
      refine ⟨⟨f1, f2, by simp⟩, Finset.disjoint_left.2 fun j hj hj' => ?_⟩
      obtain ⟨hj1, c, hc, hjc⟩ := mem_outGens.1 hj'
      exact f3 c hc (j + 2) ((hqg _ (by omega)).2 (by simpa using hj)) (by omega) hjc
    · rintro ⟨⟨f1, f2, -⟩, hd⟩
      refine ⟨f1, f2, fun c hc j hj hj2 hjc => Finset.disjoint_left.1 hd ((hqg j hj2).1 hj) ?_⟩
      exact mem_outGens.2 ⟨by omega, c, hc, by rwa [show j - 2 + 2 = j by omega]⟩
  by_cases hcond : Fits q.1.1.gens x.1 a as ∧ Spells r (ofState r x.1.1) (a :: as)
  swap
  · rw [if_neg hcond, Finset.sum_eq_zero fun y _ => ?_]
    rw [firstMinimum_op_cons]
    split_ifs with h
    · rw [basisElem_mul_out b hb ((composable_iff as a x.1 y.1).2 ⟨h.1.1, h.2.1⟩) hS₂,
        if_neg fun hd => hcond ⟨hfits.2 ⟨h.1, hd⟩, h.2.2⟩, map_zero, map_zero]
    · rw [mul_zero, map_zero, map_zero]
  obtain ⟨hF, hSp⟩ := hcond
  obtain ⟨hF0, hd⟩ := hfits.1 hF
  rw [if_pos ⟨hF, hSp⟩]
  set P := coreElem r q.1.1.left (lastRight a as).1
    (fun t => q.1.1.weight t + ((a :: as).map fun c => c.weight t).sum)
    (q.1.1.gens ∪ (((a :: as).map fun c => c.gens).foldr (· ∪ ·) ∅)) with hP
  by_cases hpref : IsPreferred m 1 (lastRight a as).1
  swap
  · rw [Finset.sum_eq_zero fun y _ => ?_]
    · by_cases hk : Adm r m P ∧ LeftLifted P ∧ ¬ Lost m P
      · exfalso
        have h1 := (hasState_of_core m hk.1 hk.2.1 (core_coreElem r _ _ _ _)).2
        have hleft : q.1.1.left = liftState b.left.1 := by rw [hq]; rfl
        have hcl : Close (liftState b.left.1) (lastRight a as).1 := by
          by_contra hh
          exact hk.2.2 (Or.inl (Or.inl (by
            show ¬ Close q.1.1.left (lastRight a as).1
            rwa [hleft])))
        obtain ⟨-, h02⟩ := preferred_of_close hcl (hleft ▸ hk.1.pure.card_eq) h1
        exact hpref ⟨⟨le_rfl, x.2.1.2⟩, h1, h02⟩
      · rw [cls, dif_neg hk, map_zero]
    · rw [firstMinimum_op_cons, if_neg (fun h => hpref (by rw [← h.2.1]; exact y.2)), mul_zero,
        map_zero, map_zero]
  rw [Finset.sum_eq_single (⟨lastRight a as, hpref⟩ : MinGen m k)
    (fun y _ hy => by
      rw [firstMinimum_op_cons, if_neg fun h => hy (Subtype.ext h.2.1), mul_zero, map_zero, map_zero])
    (by simp)]
  set y : MinGen m k := ⟨lastRight a as, hpref⟩
  have hc := (composable_iff as a x.1 y.1).2 ⟨hF0.1, rfl⟩
  rw [firstMinimum_op_cons, if_pos ⟨hF0, rfl, hSp⟩, basisElem_mul_out b hb hc hS₂, if_pos hd]
  obtain ⟨o1, o2, o3, o4⟩ := out_data hc hS₂
  rw [spread_lift]
  · refine congrArg (proj r m ∘ cls r m) (pure_ext (by rw [hP, hq]; rfl) rfl (fun t => ?_) ?_)
    · simp only [hP, liftData, coreElem]
      split_ifs with e1 e2 <;> try rfl
      rw [hq]
      simp only [liftData, coreElem, if_neg e1, if_neg e2, outWeight]
      by_cases ht : t - 2 = 0
      · rw [if_pos ht]
        have : t = 0 := by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
        subst this
        rw [(sum_of_composable _ _ _ hc).2.2 0 (Or.inl rfl)]
      · rw [if_neg ht, show t - 2 + 2 = t by omega]
    · simp only [hP, liftData, coreElem]
      congr 1
      ext j
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image, mem_foldr_gens]
      refine and_congr_right fun hj => ?_
      by_cases h2 : 2 < j
      · rw [hqg j h2]
        constructor
        · rintro (h | ⟨c, hc', hjc⟩)
          · exact ⟨j - 2, Or.inl h, by omega⟩
          · exact ⟨j - 2, Or.inr (mem_outGens.2 ⟨by omega, c, hc',
              by rwa [show j - 2 + 2 = j by omega]⟩), by omega⟩
        · rintro ⟨i, h | h, rfl⟩
          · exact Or.inl (by simpa using h)
          · obtain ⟨-, c, hc', hic⟩ := mem_outGens.1 h
            exact Or.inr ⟨c, hc', hic⟩
      · constructor
        · intro h
          exfalso
          rcases h with h | ⟨c, -, hjc⟩
          · rw [hq] at h
            simp only [liftData, coreElem, Finset.mem_union, Finset.mem_erase,
              Finset.mem_image] at h
            rcases h with ⟨-, i, hi, rfl⟩ | h
            · have := (Finset.mem_Icc.1 (Finset.mem_inter.1 (b.gens_subset hi)).2).1
              omega
            · split_ifs at h <;> simp [hj] at h
          · have hm := c.gens_subset hjc
            simp only [Finset.mem_inter, Finset.mem_Icc] at hm
            have : j ≠ dn r := fun e' => hS (e' ▸ hm.1)
            rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
        · rintro ⟨i, h | h, rfl⟩
          · have := (Finset.mem_Icc.1 (Finset.mem_inter.1 (b.gens_subset h)).2).1
            omega
          · have := (mem_outGens.1 h).1
            omega
  · intro t
    have := abs_le.1 (b.min_le t)
    have := abs_le.1 (o1 t)
    rw [abs_le]
    rw [hb] at *
    push_cast
    omega
  · intro t
    have := (b.parity t).add (o2 t)
    rw [hb, Int.even_iff] at this
    rw [Int.even_iff]
    push_cast
    omega
  · exact fun t ht => by simp [b.support t ht, o3 t ht]
  · exact Finset.union_subset b.gens_subset o4

/-- The differential of an output lifts to the differential of the retract. -/
theorem coreDiff_lift (r : Bool) (b : PureElement (m - 2) (k - 1) S₂) (x : MinGen m k)
    (hb : b.right = belowMinimum x.1 x.2) :
    coreDiff r m (lift r (b, x)) = spread (fun e => lift r (e, x)) (diffCoef b) := by
  obtain ⟨q, hq, e⟩ := exists_lift (r := r) (p := (b, x)) hb
  have hpos : ∀ j ∈ b.gens, 1 ≤ j := fun j hj =>
    (Finset.mem_Icc.1 (Finset.mem_inter.1 (b.gens_subset hj)).2).1
  rw [e, show coreDiff r m (single q 1) = proj r m (bdry r m q.1.1) by simp [coreDiff, incl],
    bdry_eq, map_add, map_sum]
  have hz : cls r m (if up r ∈ q.1.1.gens then turn (up r) q.1.1 else twist r q.1.1) = 0 := by
    refine cls_of_both ?_ ?_
    all_goals rcases q.2 with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> simp [h, turn, twist, raise, e1, e2]
  rw [hz, map_zero, add_zero]
  have hg : q.1.1.gens.erase (up r) = b.gens.image (· + 2) := by
    ext j
    rw [hq]
    simp only [liftData, coreElem, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hj, ⟨-, h⟩ | h⟩
      · exact h
      · split_ifs at h <;> simp [hj] at h
    · rintro ⟨i, hi, rfl⟩
      have : i + 2 ≠ up r := by
        have := hpos i hi
        rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
      exact ⟨this, Or.inl ⟨this, i, hi, rfl⟩⟩
  rw [hg, Finset.sum_image fun _ _ _ _ h => Nat.add_right_cancel h, diffCoef,
    show differential (basisElem b) = ∑ j ∈ b.gens, ofOption (PureElement.deriv j b) by
      simp [differential], map_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold PureElement.deriv
  rw [if_pos hj, hb]
  rw [spread_lift b.left x (SlicePure.raise j b.weight) (b.gens.erase j)]
  · refine congrArg (proj r m ∘ cls r m) (pure_ext ?_ ?_ (fun t => ?_) ?_)
    · rw [hq]; rfl
    · rw [hq]; rfl
    · rw [hq]
      simp only [turn, liftData, coreElem, SlicePure.raise]
      have := hpos j hj
      have hju : j + 2 ≠ up r ∧ j + 2 ≠ dn r := by
        rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
      split_ifs <;> omega
    · rw [hq]
      simp only [turn, liftData, coreElem]
      rw [Finset.image_erase (add_left_injective 2), Finset.erase_union_distrib,
        Finset.erase_right_comm]
      congr 1
      refine Finset.erase_eq_of_notMem ?_
      have := hpos j hj
      split_ifs <;> simp
      rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
  · intro t
    have := abs_le.1 (b.min_le t)
    rw [hb] at this
    rw [abs_le]
    simp only [SlicePure.raise]
    push_cast
    split_ifs <;> omega
  · intro t
    have := b.parity t
    rw [hb, Int.even_iff] at this
    rw [Int.even_iff]
    simp only [SlicePure.raise]
    push_cast
    split_ifs <;> omega
  · intro t ht
    have := (Finset.mem_Icc.1 (Finset.mem_inter.1 (b.gens_subset hj)).2)
    simp [SlicePure.raise, b.support t ht]
    omega
  · exact (Finset.erase_subset _ _).trans b.gens_subset

/-- The lift of the unit at a generator. -/
noncomputable def base (r : Bool) (x : MinGen m k) : Retained r m →₀ ZMod 2 :=
  lift (S₂ := S₂) r (PureElement.idem (belowMinimum x.1 x.2), x)

/-- Operations go to pairs that lead to their generators. -/
theorem opSum_mem (hS₂ : S₂ = minimumPoints 1 S) (x : MinGen m k)
    (as : List (PureElement m k S)) :
    (firstMinimum m k S₂ S).opSum x as ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {p : PureElement (m - 2) (k - 1) S₂ × MinGen m k |
        Leads p} := by
  refine sum_mem fun (y : MinGen m k) _ => ?_
  rcases as with _ | ⟨a, as⟩
  · rw [firstMinimum_op_nil, map_zero, mapDomain_zero]
    exact zero_mem _
  rw [firstMinimum_op_cons]
  split_ifs
  · unfold PureElement.ofData
    split
    · rw [ofOption, toFinsupp_basisElem, mapDomain_single]
      exact Finsupp.single_mem_supported _ _ rfl
    · simp [ofOption]
  · simp

/-- A linear extension stays in a set of basis elements when the function does. -/
theorem spread_mem {X Y : Type*} {P : Set Y} {f : X → Y →₀ ZMod 2} {v : X →₀ ZMod 2}
    (h : ∀ a ∈ v.support, f a ∈ Finsupp.supported (ZMod 2) (ZMod 2) P) :
    spread f v ∈ Finsupp.supported (ZMod 2) (ZMod 2) P := by
  rw [spread_apply]
  exact sum_mem fun a ha => Submodule.smul_mem _ _ (h a ha)

/-- A product ends where the second factor does. -/
theorem mulCoef_mem (b e : PureElement (m - 2) (k - 1) S₂) :
    mulCoef b e ∈ Finsupp.supported (ZMod 2) (ZMod 2)
      {u : PureElement (m - 2) (k - 1) S₂ | u.right = e.right} := by
  unfold mulCoef PureElement.mul PureElement.ofData
  split_ifs <;> simp [ofOption, Finsupp.single_mem_supported]

/-- A derivative ends where the element does. -/
theorem diffCoef_mem (b : PureElement (m - 2) (k - 1) S₂) :
    diffCoef b ∈ Finsupp.supported (ZMod 2) (ZMod 2)
      {u : PureElement (m - 2) (k - 1) S₂ | u.right = b.right} := by
  rw [diffCoef, show differential (basisElem b) = ∑ j ∈ b.gens, ofOption (PureElement.deriv j b) by
    simp [differential], map_sum]
  refine sum_mem fun j hj => ?_
  unfold PureElement.deriv PureElement.ofData
  split_ifs <;> simp [ofOption, Finsupp.single_mem_supported]

/-- The sum over the cuts of what is at the last cut only. -/
theorem splitSum_last {α M : Type*} [AddCommMonoid M] (g : List α → M) (as : List α) :
    splitSum (fun u v => if v = [] then g u else 0) as = g as := by
  induction as generalizing g with
  | nil => simp [splitSum]
  | cons a r ih => simpa [splitSum] using ih fun u => g (a :: u)

/-- The lifted operations are the transferred ones applied to the lifted generator. -/
theorem spread_opSum_lift (h12 : 1 ∈ S ↔ 2 ∉ S) (hS₂ : S₂ = minimumPoints 1 S) (x : MinGen m k)
    (as : List (PureElement m k S)) :
    spread (lift (decide (2 ∈ S))) ((firstMinimum m k S₂ S).opSum x as) =
      transfer (moduleOp (decide (2 ∈ S)) m PureElement.toPure) (incl _ m) (proj _ m) (homMap _ m)
        (coreDiff _ m) as (base (S₂ := S₂) (decide (2 ∈ S)) x) := by
  refine (DAOperations.spread_opSum (firstMinimum m k S₂ S) (lift (decide (2 ∈ S))) x as).trans ?_
  rcases as with _ | ⟨a, as⟩
  · rw [transfer, if_pos rfl, base, coreDiff_lift _ _ _ rfl,
      show diffCoef (PureElement.idem (belowMinimum x.1 x.2) : PureElement _ _ S₂) = 0 by
        simp [diffCoef, differential, PureElement.idem], map_zero]
    exact Finset.sum_eq_zero fun (y : MinGen m k) _ => by rw [firstMinimum_op_nil, map_zero, map_zero]
  · rw [base, transfer_lift h12 hS₂ _ _ rfl]
    refine Finset.sum_congr rfl fun (y : MinGen m k) _ => ?_
    congr 2
    rw [firstMinimum_op_cons]
    split_ifs
    · unfold PureElement.ofData
      split
      · rw [ofOption, mul_def, mulHom_basisElem, idem_mul, if_pos rfl, ofOption]
      · rw [ofOption, mul_zero]
    · rw [mul_zero]

/-- A composite of two transferred operations on a lifted generator. -/
theorem transfer_comp_base (h12 : 1 ∈ S ↔ 2 ∉ S) (hS₂ : S₂ = minimumPoints 1 S) (x : MinGen m k)
    (u v : List (PureElement m k S)) :
    transfer (moduleOp (decide (2 ∈ S)) m PureElement.toPure) (incl _ m) (proj _ m) (homMap _ m)
        (coreDiff _ m) v
        (transfer (moduleOp (decide (2 ∈ S)) m PureElement.toPure) (incl _ m) (proj _ m)
          (homMap _ m) (coreDiff _ m) u (base (S₂ := S₂) (decide (2 ∈ S)) x)) =
      spread (lift (decide (2 ∈ S))) (pairing mulCoef (firstMinimum m k S₂ S).opSum x u v +
        if v = [] then spread (onFst diffCoef) ((firstMinimum m k S₂ S).opSum x u) else 0) := by
  set r := decide (2 ∈ S) with hr
  set T := transfer (moduleOp r m PureElement.toPure) (incl r m) (proj r m) (homMap r m)
    (coreDiff r m) v with hT
  rw [← spread_opSum_lift h12 hS₂ x u, map_add, pairing, spread_spread]
  have hlin : ∀ w : PureElement (m - 2) (k - 1) S₂ × MinGen m k →₀ ZMod 2,
      T (spread (lift r) w) = spread (fun p => T (lift r p)) w := fun w => by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w w' hw hw' => simp [hw, hw']
    | single p c =>
      rw [show single p c = c • single p 1 by simp, map_smul, map_smul, map_smul, spread_single,
        spread_single]
  rw [hlin]
  have hmem := opSum_mem hS₂ x u
  rw [Finsupp.mem_supported] at hmem
  rcases v with _ | ⟨a, v⟩
  · rw [if_pos rfl, spread_spread, spread_eq_zero (f := fun a => spread (lift r) _) fun p _ => by
      rw [show (firstMinimum m k S₂ S).opSum p.2 [] = 0 from
        Finset.sum_eq_zero fun (y : MinGen m k) _ => by
          rw [firstMinimum_op_nil, map_zero, mapDomain_zero], map_zero, map_zero], zero_add]
    refine spread_congr fun p hp => ?_
    rw [hT, transfer, if_pos rfl, onFst, spread_mapDomain]
    exact coreDiff_lift r p.1 p.2 (hmem hp)
  · rw [if_neg (List.cons_ne_nil a v), map_zero, add_zero]
    refine spread_congr fun p hp => ?_
    rw [hT, hr, transfer_lift h12 hS₂ p.1 p.2 (hmem hp) a v, spread_spread,
      DAOperations.spread_opSum]
    refine Finset.sum_congr rfl fun (y : MinGen m k) _ => ?_
    rw [toFinsupp_mul, toFinsupp_basisElem, spread_single, spread_spread]
    exact spread_congr fun e _ => by rw [spread_mapDomain]

/-- The structure relation of a leftmost minimum in terms of coefficients. -/
theorem relation_opSum (h12 : 1 ∈ S ↔ 2 ∉ S) (hS₂ : S₂ = minimumPoints 1 S) (x : MinGen m k)
    (as : List (PureElement m k S)) :
    Coefficients.relation mulCoef diffCoef mulCoef diffCoef (firstMinimum m k S₂ S).opSum x as =
      0 := by
  set M := firstMinimum m k S₂ S
  set r := decide (2 ∈ S) with hr
  refine eq_zero_of_spread_lift (r := r) (v := Coefficients.relation mulCoef diffCoef mulCoef
    diffCoef M.opSum x as) ?_ ?_
  · have hop := fun z bs => opSum_mem (S := S) (k := k) (m := m) hS₂ z bs
    suffices h : Coefficients.relation mulCoef diffCoef mulCoef diffCoef M.opSum x as ∈
        Finsupp.supported (ZMod 2) (ZMod 2) {p : PureElement (m - 2) (k - 1) S₂ × MinGen m k |
          Leads p} from fun p hp => (Finsupp.mem_supported _ _).1 h hp
    unfold Coefficients.relation
    refine add_mem (add_mem (spread_mem fun p hp => ?_) (spread_mem fun bs _ => hop x bs)) ?_
    · refine (Finsupp.mem_supported _ _).2 fun e he => ?_
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (mapDomain_support he)
      exact ((Finsupp.mem_supported _ _).1 (diffCoef_mem p.1) hb).trans
        ((Finsupp.mem_supported _ _).1 (hop x as) hp)
    · rw [splitSum_eq_sum]
      refine sum_mem fun j _ => spread_mem fun p _ => spread_mem fun e he => ?_
      refine (Finsupp.mem_supported _ _).2 fun d hd => ?_
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (mapDomain_support hd)
      exact ((Finsupp.mem_supported _ _).1 (mulCoef_mem p.1 e.1) hb).trans
        ((Finsupp.mem_supported _ _).1 (hop p.2 _) he)
  · have hf : ∀ a : PureElement m k S, Adm r m a.toPure := fun a =>
      ⟨a.isPure, a.parity, fun hm => dn_notMem h12 (Finset.mem_inter.1 (a.gens_subset hm)).1⟩
    have hmul : ∀ a a' : PureElement m k S, mapDomain PureElement.toPure (mulCoef a a') =
        (SlicePure.mul m a.toPure a'.toPure).elim 0 fun u => single u 1 := fun a a' => by
      rw [← PureElement.map_mul]
      cases h : PureElement.mul a a' <;> simp [mulCoef, h, ofOption]
    have hd : ∀ a : PureElement m k S, mapDomain PureElement.toPure (diffCoef a) =
        ∑ j ∈ a.toPure.gens, (SlicePure.deriv m j a.toPure).elim 0 fun u => single u 1 :=
      fun a => by
      rw [diffCoef, show differential (basisElem a) =
        ∑ j ∈ a.gens, ofOption (PureElement.deriv j a) by simp [differential], map_sum,
        Finsupp.mapDomain_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← PureElement.map_deriv]
      cases h : PureElement.deriv j a <;> simp [ofOption]
    have h := LinearMap.congr_fun (transfer_relation r m PureElement.toPure mulCoef diffCoef hf
      hmul hd as) (base (S₂ := S₂) r x)
    simp only [LinearMap.add_apply, LinearMap.zero_apply] at h
    set T := transfer (moduleOp r m PureElement.toPure) (incl r m) (proj r m) (homMap r m)
      (coreDiff r m)
    have happ : ∀ v : List (PureElement m k S) →₀ ZMod 2,
        Coefficients.extend T v (base (S₂ := S₂) r x) =
          spread (lift r) (spread (M.opSum x) v) := fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v v' hv hv' => simp [hv, hv']
      | single bs c =>
        rw [show single bs c = c • single bs 1 by simp, map_smul, map_smul, map_smul,
          LinearMap.smul_apply, spread_single]
        congr 1
        refine Eq.trans ?_ (spread_opSum_lift h12 hS₂ x bs).symm
        simp [Coefficients.extend, T]
        rfl
    rw [happ, show splitSum (fun u v => T v ∘ₗ T u) as (base (S₂ := S₂) r x) =
      splitSum (fun u v => T v (T u (base (S₂ := S₂) r x))) as from
        map_splitSum (AddMonoidHom.mk' (fun L : (Retained r m →₀ ZMod 2) →ₗ[ZMod 2]
          (Retained r m →₀ ZMod 2) => L (base (S₂ := S₂) r x)) fun _ _ => rfl) _ as,
      splitSum_congr as fun u v => transfer_comp_base h12 hS₂ x u v] at h
    rw [show splitSum (fun u v => spread (lift r) (pairing mulCoef M.opSum x u v +
        if v = [] then spread (onFst diffCoef) (M.opSum x u) else 0)) as =
      spread (lift r) (splitSum (fun u v => pairing mulCoef M.opSum x u v +
        if v = [] then spread (onFst diffCoef) (M.opSum x u) else 0) as) from
        (map_splitSum (spread (lift r)).toAddMonoidHom _ as).symm,
      splitSum_add, splitSum_last, ← map_add] at h
    refine (congrArg _ ?_).trans h
    unfold Coefficients.relation
    abel

end MinimumQuotient

open MinimumQuotient in
/-- The bimodule of a leftmost minimum satisfies the structure equation. -/
theorem minimum_one_structure_eq (m k : ℕ) (S : Finset ℕ) (h12 : 1 ∈ S ↔ 1 + 1 ∉ S)
    (x : (reducedMinimumOver m k (minimumPoints 1 S) 1 S).Gen) (as : List (PureElement m k S))
    (y : (reducedMinimumOver m k (minimumPoints 1 S) 1 S).Gen) :
    (reducedMinimumOver m k (minimumPoints 1 S) 1 S).relation x as y = 0 :=
  ((firstMinimum m k (minimumPoints 1 S) S).relation_eq_zero_iff x as).1
    (relation_opSum h12 rfl x as) y

end BorderedKnot
