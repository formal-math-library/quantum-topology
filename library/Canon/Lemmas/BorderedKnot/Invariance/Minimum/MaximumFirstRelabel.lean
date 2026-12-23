/-
A maximum passes a leftmost minimum without changing the bimodule.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Equivalence
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.MaximumFirstSteps
import Canon.Lemmas.BorderedKnot.Invariance.ShortBox

/-!
# A maximum passes a leftmost minimum

The product of a leftmost minimum below a maximum at `d + 2` and the product of a maximum at `d`
below that minimum have the same operations, up to the names of their generators.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.MaximumFirst.minOfMax`, `BorderedKnot.MaximumFirst.maxOfMin`: the two products.

## Main results

* `BorderedKnot.MaximumFirst.minOfMax_isRelabelledTo`: the two differ by a renaming.
-/

namespace BorderedKnot.MaximumFirst

open SliceState SliceAlgebra MinimumQuotient MinimumVertex DAOperations LegWalk

attribute [local instance] Classical.propDecidable

variable {n j d : ℕ} {S : Finset ℕ} {u : Bool}

/-- The leftmost minimum below a maximum at `d + 2`. -/
noncomputable abbrev minOfMax (n j d : ℕ) (S : Finset ℕ) (u : Bool) :
    DAOperations (n + 2) (j + 1) (maximumPoints d u (minimumPoints 1 S)) (n + 2) (j + 1) S :=
  (firstMinimum (n + 2 + 2) (j + 1 + 1) (maximumPoints d u (minimumPoints 1 S))
    (maximumPoints (d + 2) u S)).box (maximum (n + 2) (j + 1) S (d + 2) u)

/-- A maximum at `d` below the leftmost minimum. -/
noncomputable abbrev maxOfMin (n j d : ℕ) (S : Finset ℕ) (u : Bool) :
    DAOperations (n + 2) (j + 1) (maximumPoints d u (minimumPoints 1 S)) (n + 2) (j + 1) S :=
  (maximum n j (minimumPoints 1 S) d u).box (firstMinimum (n + 2) (j + 1) (minimumPoints 1 S) S)

/-- The upward points below the two products agree. -/
theorem minimumPoints_maximumPoints (hd : 1 ≤ d) :
    minimumPoints 1 (maximumPoints (d + 2) u S) = maximumPoints d u (minimumPoints 1 S) := by
  have h1 : shiftUp (d + 2) 1 = 1 := by simp [shiftUp]
  have h2 : shiftUp (d + 2) 2 = 2 := by simp [shiftUp]; omega
  simp only [minimumPoints_eq_image, maximumPoints, show (1 : ℕ) + 1 = 2 from rfl]
  rw [Finset.erase_insert_of_ne (by split_ifs <;> omega),
    Finset.erase_insert_of_ne (by split_ifs <;> omega), Finset.image_insert]
  congr 1
  · cases u <;> simp
  · rw [show (S.image (shiftUp (d + 2))).erase 1 = (S.erase 1).image (shiftUp (d + 2)) by
        rw [Finset.image_erase (shiftUp_injective _), h1],
      show ((S.erase 1).image (shiftUp (d + 2))).erase 2 =
          ((S.erase 1).erase 2).image (shiftUp (d + 2)) by
        rw [Finset.image_erase (shiftUp_injective _) (S.erase 1), h2],
      Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun a ha => ?_
    have ha' := Finset.mem_erase.1 ha
    have := Finset.mem_erase.1 ha'.2
    simp only [Function.comp_apply, shiftUp]
    split_ifs <;> omega

/-- Data with a vanishing weight are those of no pure element. -/
theorem ofData_eq_none {m k : ℕ} {T : Finset ℕ} {x y : IdemState m k} {W : ℕ → ℕ} {J : Finset ℕ}
    (hv : Vanishes m x.1 y.1 W) :
    (PureElement.ofData x y W J : Option (PureElement m k T)) = none :=
  dif_neg fun h => h.2.2.2.2 hv

/-- An input is read and spread between two generators: the data of the output. -/
noncomputable def outOf (d : ℕ) (u : Bool) (z z' : IdemState (n + 2) (j + 1))
    (as : List (PureElement (n + 2) (j + 1) S)) :
    SliceAlgebra (n + 2) (j + 1) (maximumPoints d u (minimumPoints 1 S)) :=
  ofOption (PureElement.ofData z z' (spreadAt d (outWeight as))
    ((outGens as).image (shiftUp d)))

/-- The inputs are read by the minimum. -/
def Read {m k : ℕ} {T : Finset ℕ} (x y : MinGen m k) (as : List (PureElement m k T)) : Prop :=
  Composable x.1 as y.1 ∧ (as.Pairwise fun a b => ∀ i ∈ a.gens, 2 < i → i ∉ b.gens) ∧
    Spells (decide (2 ∈ T)) (ofState (decide (2 ∈ T)) x.1.1) as

/-- A leftmost minimum on a list of inputs that is not empty. -/
theorem firstMinimum_op_ne_nil {m k : ℕ} {T T' : Finset ℕ} (x y : MinGen m k)
    {as : List (PureElement m k T)} (has : as ≠ []) :
    (firstMinimum m k T' T).op x as y =
      if Read x y as then
        ofOption (PureElement.ofData (belowMinimum x.1 x.2) (belowMinimum y.1 y.2) (outWeight as)
          (outGens as))
      else 0 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil has
  rw [firstMinimum_op_cons]
  refine if_congr ⟨fun h => ⟨(composable_iff l a _ _).2 ⟨h.1.1, h.2.1⟩, h.1.2.1, h.2.2⟩,
    fun h => ?_⟩ rfl rfl
  obtain ⟨h1, h2⟩ := (composable_iff l a _ _).1 h.1
  exact ⟨⟨h1, h.2.1, by simp⟩, h2, h.2.2⟩

/-- A maximum below a leftmost minimum reads and spreads. -/
theorem maxOfMin_op_cons (hd : 1 ≤ d) (p q : (maxOfMin n j d S u).Gen)
    {as : List (PureElement (n + 2) (j + 1) S)} (has : as ≠ []) :
    (maxOfMin n j d S u).op p as q =
      if Read p.1.2 q.1.2 as ∧ countFrom p.1.1.1.1 d = countFrom q.1.1.1.1 d then
        outOf d u p.1.1.1 q.1.1.1 as
      else 0 := by
  obtain ⟨⟨z, x⟩, hz⟩ := p
  obtain ⟨⟨z', y⟩, hz'⟩ := q
  refine (box_op_of_length_one (fun g as g' h => maximum_op_long g g' as h)
    (X := maximum n j (minimumPoints 1 S) d u) ⟨(z, x), hz⟩ ⟨(z', y), hz'⟩ as).trans ?_
  rw [if_neg fun h => has h.1, zero_add]
  show extend _ ((firstMinimum (n + 2) (j + 1) (minimumPoints 1 S) S).op x as y) = _
  rw [firstMinimum_op_ne_nil x y has]
  by_cases hr : Read x y as
  swap
  · rw [if_neg hr, map_zero, if_neg fun h => hr h.1]
  rw [if_pos hr]
  obtain ⟨o1, o2, o3, o4⟩ := out_data hr.1 (S₂ := minimumPoints 1 S) rfl
  have hmap := PureElement.map_ofData (S := minimumPoints 1 S) (belowMinimum x.1 x.2)
    (belowMinimum y.1 y.2) _ _ o1 o2 o3 o4
  cases hout : PureElement.ofData (S := minimumPoints 1 S) (belowMinimum x.1 x.2)
      (belowMinimum y.1 y.2) (outWeight as) (outGens as) with
  | none =>
    rw [hout, SlicePure.keep] at hmap
    split_ifs at hmap with hv
    · rw [ofOption, map_zero]
      split_ifs with hc
      · refine (congrArg ofOption (ofData_eq_none ?_)).symm
        exact vanishes_spread hd (z := z) (z' := z') (x := x) (y := y) hz hz' hc.2 hv
      · rfl
    · cases hmap
  | some b =>
    obtain ⟨b1, b2, b3, b4⟩ := PureElement.eq_of_ofData hout
    rw [ofOption, extend_basisElem]
    refine (maximum_op_single (up := u) z b z').trans ?_
    unfold pushed
    by_cases hc : countFrom z.1.1 d = countFrom z'.1.1 d
    · rw [if_pos ⟨hc, b1.trans hz.symm, b2.trans hz'.symm⟩, if_pos ⟨hr, hc⟩, b3, b4]
      rfl
    · rw [if_neg (fun h => hc h.1), if_neg (fun h : Read x y as ∧ _ => hc h.2)]
      rfl

/-- The state in the middle of a generator is preferred. -/
theorem preferred_middle (p : (minOfMax n j d S u).Gen) :
    IsPreferred (n + 2 + 2) 1 p.1.2.1.1 :=
  congrArg Subtype.val (show p.1.1.1 = p.1.2.1 from p.2) ▸ p.1.1.2

/-- The state below a generator. -/
theorem belowMinimum_outer (p : (minOfMax n j d S u).Gen) :
    belowMinimum p.1.1.1 p.1.1.2 = belowMinimum p.1.2.1 (preferred_middle p) := by
  obtain ⟨⟨⟨x, hx⟩, g⟩, e⟩ := p
  obtain rfl : x = g.1 := e
  rfl

/-- The generator of the other product with the same two outer states. -/
noncomputable def rename (hd : 1 ≤ d) (p : (minOfMax n j d S u).Gen) :
    (maxOfMin n j d S u).Gen :=
  ⟨(⟨belowMinimum p.1.2.1 (preferred_middle p), allowed_below p.1.2 hd (preferred_middle p)⟩,
      ⟨aboveMaximum p.1.2.1 p.1.2.2, preferred_above p.1.2 hd (preferred_middle p)⟩),
    aboveMaximum_below p.1.2 hd (preferred_middle p)⟩

/-- A generator is fixed by the two outer states. -/
theorem rename_bijective (hd : 1 ≤ d) :
    Function.Bijective (rename (n := n) (j := j) (d := d) (S := S) (u := u) hd) := by
  refine ⟨fun p q h => ?_, fun q => ?_⟩
  · have h1 := congrArg (fun r : (maxOfMin n j d S u).Gen => countFrom r.1.1.1.1 d) h
    have h2 := congrArg (fun r : (maxOfMin n j d S u).Gen => r.1.2.1) h
    simp only [rename] at h1 h2
    rw [countFrom_below p.1.2 hd, countFrom_below q.1.2 hd] at h1
    have hg : p.1.2 = q.1.2 := maxGen_ext h2 h1
    exact Subtype.ext (Prod.ext (Subtype.ext ((show p.1.1.1 = p.1.2.1 from p.2).trans
      ((congrArg Subtype.val hg).trans (show q.1.1.1 = q.1.2.1 from q.2).symm))) hg)
  · obtain ⟨⟨z, x⟩, hz⟩ := q
    obtain ⟨g, hp, h1, h2⟩ := exists_middle hd z x hz
    exact ⟨⟨(⟨g.1, hp⟩, g), rfl⟩, Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))⟩

/-- The outer minimum reads the steps as it reads the inputs. -/
theorem minimum_op_pushed (hd : 1 ≤ d) (g g' : MaxGen (n + 2) (j + 1) (d + 2))
    (hg : IsPreferred (n + 2 + 2) 1 g.1.1) (hg' : IsPreferred (n + 2 + 2) 1 g'.1.1)
    {as : List (PureElement (n + 2) (j + 1) S)} (has : as ≠ [])
    (steps : List (maximum (n + 2) (j + 1) S (d + 2) u).Step)
    (hfl : (steps.map fun s => s.1).flatten = as)
    (hp : (maximum (n + 2) (j + 1) S (d + 2) u).pathCoeff g steps g' ≠ 0) :
    (firstMinimum (n + 2 + 2) (j + 1 + 1) (maximumPoints d u (minimumPoints 1 S))
        (maximumPoints (d + 2) u S)).op ⟨g.1, hg⟩
        ((maximum (n + 2) (j + 1) S (d + 2) u).outputsOf steps) ⟨g'.1, hg'⟩ =
      if (Read ⟨aboveMaximum g.1 g.2, preferred_above g hd hg⟩
          ⟨aboveMaximum g'.1 g'.2, preferred_above g' hd hg'⟩ as ∧
            countFrom g.1.1 (d + 2) = countFrom g'.1.1 (d + 2)) ∧ steps.length = as.length then
        outOf d u (belowMinimum g.1 hg) (belowMinimum g'.1 hg') as
      else 0 := by
  obtain ⟨c1, c2, c3, -⟩ := path_pushed hd steps g g' hp
  rw [hfl] at c2 c3
  set l := (maximum (n + 2) (j + 1) S (d + 2) u).outputsOf steps with hl
  have hlen : l.length = steps.length := List.length_map ..
  have hne : l ≠ [] := fun e => has (by
    rw [← hfl, show steps = [] from List.length_eq_zero_iff.1 (by rw [← hlen, e]; rfl)]
    rfl)
  rw [firstMinimum_op_ne_nil (⟨g.1, hg⟩ : MinGen (n + 2 + 2) (j + 1 + 1)) ⟨g'.1, hg'⟩ hne]
  have hv : ofState (decide (2 ∈ S)) g.1.1 =
      ofState (decide (2 ∈ S)) (aboveMaximum g.1 g.2).1 := by
    simp only [ofState, mem_above g (Nat.zero_le d)]
  rcases c3 with ⟨hf, he⟩ | ⟨hfree, hlt⟩
  · rw [outWeight_pushed hd hf, outGens_pushed hd hf]
    refine if_congr ⟨fun h => ⟨⟨⟨c2, (pairwise_pushed hd hf).1 h.2.1, ?_⟩, he⟩,
        hlen.symm.trans hf.length_eq.symm⟩,
      fun h => ⟨c1, (pairwise_pushed hd hf).2 h.1.1.2.1, ?_⟩⟩ rfl rfl
    · have := (spells_pushed hd hf _ _).1 h.2.2
      rwa [decide_right_up hd, hv] at this
    · refine (spells_pushed hd hf _ _).2 ?_
      rw [decide_right_up hd, hv]
      exact h.1.1.2.2
  · rw [if_neg fun h => not_spells_of_legFree (by
      have := List.length_pos_iff.2 has
      omega) hfree h.2.2, if_neg fun h => by omega]

/-- A leftmost minimum below a maximum reads and spreads. -/
theorem minOfMax_op_cons (hd : 1 ≤ d) (p q : (minOfMax n j d S u).Gen)
    {as : List (PureElement (n + 2) (j + 1) S)} (has : as ≠ []) :
    (minOfMax n j d S u).op p as q =
      if Read (rename hd p).1.2 (rename hd q).1.2 as ∧
          countFrom p.1.2.1.1 (d + 2) = countFrom q.1.2.1.1 (d + 2) then
        outOf d u (belowMinimum p.1.2.1 (preferred_middle p))
          (belowMinimum q.1.2.1 (preferred_middle q)) as
      else 0 := by
  obtain ⟨⟨⟨x, hx⟩, g⟩, e⟩ := p
  obtain ⟨⟨⟨y, hy⟩, g'⟩, e'⟩ := q
  obtain rfl : x = g.1 := e
  obtain rfl : y = g'.1 := e'
  set C := Read ⟨aboveMaximum g.1 g.2, preferred_above g hd hx⟩
    ⟨aboveMaximum g'.1 g'.2, preferred_above g' hd hy⟩ as ∧
      countFrom g.1.1 (d + 2) = countFrom g'.1.1 (d + 2) with hC
  set O := outOf d u (belowMinimum g.1 hx) (belowMinimum g'.1 hy) as with hO
  show ((firstMinimum (n + 2 + 2) (j + 1 + 1)
      (maximumPoints d u (minimumPoints 1 S)) (maximumPoints (d + 2) u S)).box
    (maximum (n + 2) (j + 1) S (d + 2) u)).op ⟨(⟨g.1, hx⟩, g), rfl⟩ as ⟨(⟨g'.1, hy⟩, g'), rfl⟩ =
      if C then O else 0
  have hone : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  have hterm : ∀ steps, boxTerm (firstMinimum (n + 2 + 2) (j + 1 + 1)
      (maximumPoints d u (minimumPoints 1 S)) (maximumPoints (d + 2) u S))
      (maximum (n + 2) (j + 1) S (d + 2) u) (⟨g.1, hx⟩, g) as (⟨g'.1, hy⟩, g') steps =
        if ((steps.map fun s => s.1).flatten = as ∧ steps.length = as.length ∧
          (maximum (n + 2) (j + 1) S (d + 2) u).pathCoeff g steps g' ≠ 0) ∧ C then O else 0 :=
      fun steps => by
    rw [boxTerm]
    by_cases hfl : (steps.map fun s => s.1).flatten = as
    swap
    · rw [if_neg hfl, if_neg fun h => hfl h.1.1]
    rw [if_pos hfl]
    by_cases hp : (maximum (n + 2) (j + 1) S (d + 2) u).pathCoeff g steps g' = 0
    · exact (smul_eq_zero_of_left hp _).trans (if_neg fun h => h.1.2.2 hp).symm
    refine Eq.trans (congrArg₂ (· • ·) (hone _ hp)
      (minimum_op_pushed hd g g' hx hy has steps hfl hp)) ((one_smul _ _).trans ?_)
    exact if_congr ⟨fun h => ⟨⟨hfl, h.2, hp⟩, h.1⟩, fun h => ⟨h.2, h.1.2.1⟩⟩ rfl rfl
  by_cases hboth : C ∧ O ≠ 0
  swap
  · refine (box_op_eq_zero_of_forall (Y := maximum (n + 2) (j + 1) S (d + 2) u)
      (firstMinimum (n + 2 + 2) (j + 1 + 1) (maximumPoints d u (minimumPoints 1 S))
        (maximumPoints (d + 2) u S))
      (p := ⟨(⟨g.1, hx⟩, g), rfl⟩) (q := ⟨(⟨g'.1, hy⟩, g'), rfl⟩)
      (as := as) fun steps => (hterm steps).trans ?_).trans ?_
    rotate_left
    · split_ifs with h
      · exact (Classical.not_not.1 fun h0 => hboth ⟨h, h0⟩).symm
      · rfl
    · split_ifs with h
      · exact Classical.not_not.1 fun h0 => hboth ⟨h.2, h0⟩
      · rfl
  obtain ⟨⟨⟨hcomp, hpair, hsp⟩, he⟩, hne⟩ := hboth
  have hnv : ¬ Vanishes (n + 2) (belowMinimum g.1 hx).1 (belowMinimum g'.1 hy).1
      (spreadAt d (outWeight as)) := fun hv =>
    hne (congrArg ofOption (ofData_eq_none hv))
  have hleft : ∀ a ∈ as, HasLift d (countFrom g.1.1 (d + 2)) a.left := fun a ha => by
    rw [← countFrom_below g hd hx]
    exact hasLift_of_mem (z := ⟨belowMinimum g.1 hx, allowed_below g hd hx⟩)
      (z' := ⟨belowMinimum g'.1 hy, allowed_below g' hd hy⟩)
      (x := ⟨aboveMaximum g.1 g.2, preferred_above g hd hx⟩)
      (y := ⟨aboveMaximum g'.1 g'.2, preferred_above g' hd hy⟩) hd (aboveMaximum_below g hd hx)
      (aboveMaximum_below g' hd hy)
      ((countFrom_below g hd hx).trans (he.trans (countFrom_below g' hd hy).symm)) hcomp hsp hnv ha
  obtain ⟨σ, hfl, hlen, hp⟩ := exists_steps (u := u) as g g' he hcomp
    (forall_right as _ _ hcomp hleft ⟨g', rfl, he.symm⟩)
    (not_vanishes_push hd hx hy he hcomp hsp hnv)
  refine (box_op_eq_boxTerm (Y := maximum (n + 2) (j + 1) S (d + 2) u)
    (firstMinimum (n + 2 + 2) (j + 1 + 1) (maximumPoints d u (minimumPoints 1 S))
      (maximumPoints (d + 2) u S))
    (p := ⟨(⟨g.1, hx⟩, g), rfl⟩) (q := ⟨(⟨g'.1, hy⟩, g'), rfl⟩)
    (as := as) σ fun steps hs => (hterm steps).trans (if_neg fun h => hs ?_)).trans ?_
  rotate_left
  · rw [hterm, if_pos ⟨⟨hfl, hlen, hp⟩, ⟨hcomp, hpair, hsp⟩, he⟩,
      if_pos ⟨⟨hcomp, hpair, hsp⟩, he⟩]
  exact steps_unique hd steps σ g g' h.1.2.2 hp (h.1.1.trans hfl.symm)
    (by rw [h.1.1]; exact h.1.2.1) (by rw [hfl]; exact hlen)

/-- The differential of a maximum at `d + 2` is seen below the minimum. -/
theorem out_turned (hd : 1 ≤ d) (g g' : MaxGen (n + 2) (j + 1) (d + 2))
    (hg : IsPreferred (n + 2 + 2) 1 g.1.1) (hg' : IsPreferred (n + 2 + 2) 1 g'.1.1) :
    ((turned S u g g').bind fun b => PureElement.ofData (S := maximumPoints d u (minimumPoints 1 S))
        (belowMinimum g.1 hg) (belowMinimum g'.1 hg') (outWeight [b]) (outGens [b])) =
      if aboveMaximum g.1 g.2 = aboveMaximum g'.1 g'.2 then
        turned (minimumPoints 1 S) u ⟨belowMinimum g.1 hg, allowed_below g hd hg⟩
          ⟨belowMinimum g'.1 hg', allowed_below g' hd hg'⟩
      else none := by
  by_cases ha : aboveMaximum g.1 g.2 = aboveMaximum g'.1 g'.2
  swap
  · have hne : g ≠ g' := fun e => ha (e ▸ rfl)
    rw [if_neg ha, turned, if_neg hne, if_neg ha]
    rfl
  rw [if_pos ha]
  have hinj : (⟨belowMinimum g.1 hg, allowed_below g hd hg⟩ : MaxGen n j d) =
      ⟨belowMinimum g'.1 hg', allowed_below g' hd hg'⟩ ↔ g = g' := by
    refine ⟨fun e => maxGen_ext ha ?_, fun e => by subst e; rfl⟩
    rw [← countFrom_below g hd hg, ← countFrom_below g' hd hg']
    exact congrArg (fun z : MaxGen n j d => countFrom z.1.1 d) e
  have hab : aboveMaximum (m := n) (k := j) (belowMinimum g.1 hg) (allowed_below g hd hg) =
      aboveMaximum (m := n) (k := j) (belowMinimum g'.1 hg') (allowed_below g' hd hg') := by
    rw [aboveMaximum_below g hd hg, aboveMaximum_below g' hd hg']
    exact Subtype.ext (by simp only [belowMinimum, ha])
  cases hb : turned S u g g' with
  | some b =>
    rw [Option.bind_some]
    unfold turned at hb ⊢
    by_cases hgg : g = g'
    · rw [if_pos hgg] at hb
      rw [if_pos (hinj.2 hgg)]
      obtain ⟨-, -, hw, hG⟩ := PureElement.eq_of_ofData hb
      congr 1
      · funext t
        cases u <;>
          simp [outWeight, hw, SlicePure.raise, maxEnds] <;> intros <;> omega
      · ext t
        rw [mem_outGens]
        cases u <;> simp [hG, maxEnds] <;> omega
    · rw [if_neg hgg, if_pos ha] at hb
      rw [if_neg fun e => hgg (hinj.1 e), if_pos hab]
      obtain ⟨-, -, hw, hG⟩ := PureElement.eq_of_ofData hb
      congr 1
      · funext t
        simp [outWeight, hw]
        intros
        omega
      · ext t
        simp [mem_outGens, hG]
  | none =>
    rw [Option.bind_none]
    have hmap := map_turned (S := S) (up := u) g g'
    rw [hb] at hmap
    have hg2 := g.2.1.2
    have hl := isLowering_belowMinimum (⟨g.1, hg⟩ : MinGen (n + 2 + 2) (j + 1 + 1))
    have hl' := isLowering_belowMinimum (⟨g'.1, hg'⟩ : MinGen (n + 2 + 2) (j + 1 + 1))
    have key : ∀ V W : ℕ → ℕ, SlicePure.IsPure (n + 2 + 2) ⟨g.1.1, g'.1.1, V, ∅⟩ →
        V 1 = 0 → V 2 = 0 → (∀ t, 1 ≤ t → W t = V (t + 2)) →
          Vanishes (n + 2 + 2) g.1.1 g'.1.1 V →
            Vanishes (n + 2) (belowMinimum g.1 hg).1 (belowMinimum g'.1 hg').1 W :=
      fun V W hV h1 h2 hW hv => by
      obtain ⟨hp, hvan⟩ := vanishes_step MinimumLowering.zero_notMem_liftState
        (isPure_start hl g.1.le (liftState_le (belowMinimum g.1 hg).le)) hV
        (free_of_preferred (preferred_of_gen (⟨g.1, hg⟩ : MinGen (n + 2 + 2) (j + 1 + 1))) h1 h2)
      exact vanishes_below (n := n + 2 + 2) (by omega)
        (preferred_of_gen (⟨g'.1, hg'⟩ : MinGen (n + 2 + 2) (j + 1 + 1))) hl' hp
        (fun t ht => by rw [hW t ht, zero_add]) (hvan (Or.inr hv))
    unfold turned
    by_cases hgg : g = g'
    · subst hgg
      rw [if_pos rfl, SlicePure.maxLoop, SlicePure.keep] at hmap
      rw [if_pos rfl]
      split_ifs at hmap with hv
      · refine (ofData_eq_none ?_).symm
        refine key _ _ ⟨g.1.le, g.1.le, rfl, fun t => by simp⟩ ?_ ?_ (fun t ht => ?_) hv
        · cases u <;> simp [SlicePure.raise, maxEnds]
        · cases u <;> simp [SlicePure.raise, maxEnds]; omega
        · cases u <;> simp [SlicePure.raise, maxEnds]
      · cases hmap
    · rw [if_neg hgg, if_pos ha, SlicePure.maxSwitch, SlicePure.keep] at hmap
      rw [if_neg fun e => hgg (hinj.1 e), if_pos hab]
      split_ifs at hmap with hv
      · refine (ofData_eq_none ?_).symm
        refine key _ _ (SlicePure.IsPure.switch (by omega) hg2 (maxPair_aboveMaximum g.1 g.2)
          (ha ▸ maxPair_aboveMaximum g'.1 g'.2) (aboveMaximum g.1 g.2).le) ?_ ?_ (fun t ht => ?_) hv
        · simp
        · simp; omega
        · simp
      · cases hmap

/-- Without inputs both products turn. -/
theorem op_nil_eq (hd : 1 ≤ d) (p q : (minOfMax n j d S u).Gen) :
    (maxOfMin n j d S u).op (rename hd p) [] (rename hd q) = (minOfMax n j d S u).op p [] q := by
  obtain ⟨⟨⟨x, hx⟩, g⟩, e⟩ := p
  obtain ⟨⟨⟨y, hy⟩, g'⟩, e'⟩ := q
  obtain rfl : x = g.1 := e
  obtain rfl : y = g'.1 := e'
  rw [box_op_of_length_one fun g as g' h => maximum_op_long g g' as h, firstMinimum_op_nil,
    map_zero, add_zero]
  simp only [rename, true_and]
  set R := (turned S u g g').bind fun b =>
    PureElement.ofData (S := maximumPoints d u (minimumPoints 1 S)) (belowMinimum g.1 hx)
      (belowMinimum g'.1 hy) (outWeight [b]) (outGens [b]) with hR
  have hsum : (minOfMax n j d S u).op ⟨(⟨g.1, hx⟩, g), rfl⟩ [] ⟨(⟨g'.1, hy⟩, g'), rfl⟩ =
      ofOption R := by
    have hzero : ∀ steps, boxTerm (firstMinimum (n + 2 + 2) (j + 1 + 1)
        (maximumPoints d u (minimumPoints 1 S)) (maximumPoints (d + 2) u S))
        (maximum (n + 2) (j + 1) S (d + 2) u) (⟨g.1, hx⟩, g) [] (⟨g'.1, hy⟩, g') steps ≠ 0 →
          ∃ b, turned S u g g' = some b ∧ steps = [([], b, g')] := fun steps h => by
      rw [boxTerm] at h
      split_ifs at h with hfl
      swap
      · exact absurd rfl h
      obtain ⟨hp, hX⟩ := smul_ne_zero_iff.1 h
      obtain ⟨-, -, h3, -⟩ := path_pushed hd steps g g' hp
      rcases steps with _ | ⟨⟨v, b, z⟩, _ | ⟨s, r⟩⟩
      · exact absurd (firstMinimum_op_nil _ _) hX
      · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil] at hfl
        subst hfl
        simp only [pathCoeff] at hp
        obtain ⟨hb, hz⟩ := mul_ne_zero_iff.1 hp
        obtain rfl : z = g' := by
          by_contra hne
          exact hz (if_neg hne)
        refine ⟨b, ?_, rfl⟩
        replace hb : coeff (ofOption (turned S u g z)) b ≠ 0 :=
          maximum_op_nil (up := u) g z ▸ hb
        exact eq_some_of_coeff_ne_zero hb
      · rw [hfl] at h3
        rcases h3 with ⟨hf, -⟩ | ⟨hfree, -⟩
        · exact absurd hf.length_eq (by simp [outputsOf])
        · refine absurd ?_ hX
          rw [firstMinimum_op_ne_nil _ _ (by simp), if_neg]
          exact fun hh => not_spells_of_legFree (by simp [outputsOf]) hfree hh.2.2
    show ((firstMinimum (n + 2 + 2) (j + 1 + 1)
        (maximumPoints d u (minimumPoints 1 S)) (maximumPoints (d + 2) u S)).box
      (maximum (n + 2) (j + 1) S (d + 2) u)).op ⟨(⟨g.1, hx⟩, g), rfl⟩ []
        ⟨(⟨g'.1, hy⟩, g'), rfl⟩ = _
    cases hb : turned S u g g' with
    | none =>
      refine (box_op_eq_zero_of_forall _ fun steps => by_contra fun h => by
        obtain ⟨b, hb', -⟩ := hzero steps h
        rw [hb] at hb'
        cases hb').trans ?_
      rw [hR, hb]
      rfl
    | some b =>
      refine (box_op_eq_boxTerm _ [([], b, g')] fun steps hs => by_contra fun h => by
        obtain ⟨b', hb', rfl⟩ := hzero steps h
        rw [hb] at hb'
        exact hs (by cases hb'; rfl)).trans ?_
      rw [hR, hb, Option.bind_some, boxTerm]
      have hcoeff : coeff ((maximum (n + 2) (j + 1) S (d + 2) u).op g [] g') b = 1 :=
        (congrArg (coeff · b) (maximum_op_nil (up := u) g g')).trans (by
          rw [hb, ofOption, coeff_eq, toFinsupp_basisElem, Finsupp.single_eq_same])
      have hne : coeff ((maximum (n + 2) (j + 1) S (d + 2) u).op g [] g') b ≠ 0 := by
        rw [hcoeff]; exact one_ne_zero
      obtain ⟨b1, b2, hkind⟩ := maximum_coeff_cases hne
      refine (if_pos rfl).trans ?_
      simp only [pathCoeff]
      refine Eq.trans (congrArg₂ (· • ·)
        ((congrArg₂ (· * ·) hcoeff (if_pos (by trivial))).trans (one_mul 1))
        (firstMinimum_op_ne_nil (⟨g.1, hx⟩ : MinGen (n + 2 + 2) (j + 1 + 1)) ⟨g'.1, hy⟩
          (as := [b]) (by simp))) ((one_smul _ _).trans (if_pos ?_))
      refine ⟨⟨b1, b2⟩, List.pairwise_singleton _ _, _, Or.inl ⟨⟨b, rfl, rfl, ?_⟩,
        (values_ofState _ _).2⟩⟩
      rcases hkind with ⟨-, -, hk⟩ | ⟨a, ha, -⟩
      · rcases hk with ⟨-, hw, hg⟩ | ⟨hw, hg⟩
        · cases u <;> simp [hw, hg, maxEnds, SlicePure.raise] <;>
            split_ifs <;> simp <;> omega
        · simp [hw, hg]
          omega
      · cases ha
  rw [hsum, hR, out_turned hd g g' hx hy]
  by_cases ha : aboveMaximum g.1 g.2 = aboveMaximum g'.1 g'.2
  · rw [if_pos ha, if_pos (Subtype.ext ha), maximum_op_nil]
  · rw [if_neg ha, if_neg fun e => ha (congrArg Subtype.val e)]
    rfl

/-- A leftmost minimum below a maximum is a maximum below the minimum, up to names. -/
theorem minOfMax_isRelabelledTo (hd : 1 ≤ d) :
    (minOfMax n j d S u).IsRelabelledTo (maxOfMin n j d S u) := by
  refine ⟨Equiv.ofBijective _ (rename_bijective hd), fun p => (belowMinimum_outer p).symm,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun p as q => ?_⟩
  show (maxOfMin n j d S u).op (rename hd p) as (rename hd q) = _
  by_cases has : as = []
  · subst has
    exact op_nil_eq hd p q
  rw [maxOfMin_op_cons hd _ _ has, minOfMax_op_cons hd p q has]
  refine if_congr (and_congr_right' ?_) rfl rfl
  simp only [rename, countFrom_below p.1.2 hd, countFrom_below q.1.2 hd]

end BorderedKnot.MaximumFirst
