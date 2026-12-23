/-
The steps that contribute to a box product of bimodules.
-/
import Canon.Lemmas.BorderedKnot.OperationsBridge
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finset.Sigma

/-!
# The steps of a box product

For a list of inputs only finitely many sequences of a given number of steps contribute.  Iterated
operations are the sums over them, and so are the parts of a box product.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DAOperations.iterate_eq_sum_steps`: iterates as sums over steps.
* `BorderedKnot.DAOperations.sliceAt_term`: the parts of a box product as sums of `boxTerm`.
* `BorderedKnot.DAOperations.mem_stepsOf`: every contributing sequence is counted.
-/

open Finsupp

namespace BorderedKnot.DAOperations

open Coefficients SliceAlgebra

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
variable (Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)

/-- The generator a sequence of steps leads to. -/
def endOf : Y.Gen → List Y.Step → Y.Gen
  | h, [] => h
  | _, s :: r => endOf s.2.2 r

/-- The outputs of a sequence of steps. -/
def outputsOf (steps : List Y.Step) : List (PureElement m₂ k₂ S₂) :=
  steps.map fun s => s.2.1

open Classical in
/-- The sequences of `n` steps from a generator that read the given inputs and have a nonzero
coefficient at each step. -/
noncomputable def stepsOf : ℕ → Y.Gen → List (PureElement m₁ k₁ S₁) → Finset (List Y.Step)
  | 0, _, as => if as = [] then {[]} else ∅
  | n + 1, h, as =>
    (((Finset.range (as.length + 1)).sigma fun j => (Finset.univ : Finset Y.Gen).sigma fun z =>
      (toFinsupp (Y.op h (as.take j) z)).support.sigma fun _ => stepsOf n z (as.drop j))).image
        fun t => (as.take t.1, t.2.2.1, t.2.1) :: t.2.2.2

variable {Y}

open Classical in
/-- The contribution of a sequence of steps of `Y` to an operation of a box product: the steps
read off the inputs, and their outputs are fed to `X`. -/
noncomputable def boxTerm (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂)
    (Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (p : X.Gen × Y.Gen)
    (as : List (PureElement m₁ k₁ S₁)) (q : X.Gen × Y.Gen) (steps : List Y.Step) :
    SliceAlgebra m₃ k₃ S₃ :=
  if (steps.map fun s => s.1).flatten = as then
    Y.pathCoeff p.2 steps q.2 • X.op p.1 (steps.map fun s => s.2.1) q.1
  else 0

open Classical in
/-- The defining property of the sequences of steps. -/
theorem mem_stepsOf (h : Y.Gen) (steps : List Y.Step) (as : List (PureElement m₁ k₁ S₁)) :
    steps ∈ Y.stepsOf steps.length h as ↔
      (steps.map fun s => s.1).flatten = as ∧ Y.pathCoeff h steps (Y.endOf h steps) ≠ 0 := by
  induction steps generalizing h as with
  | nil => by_cases has : as = [] <;> simp [stepsOf, has, endOf, pathCoeff, eq_comm]
  | cons s r ih =>
    obtain ⟨u, b, z⟩ := s
    simp only [List.length_cons, stepsOf, Finset.mem_image, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_univ, true_and, List.map_cons, List.flatten_cons, endOf, pathCoeff,
      Finsupp.mem_support_iff]
    constructor
    · rintro ⟨⟨j, z', b', r'⟩, ⟨hj, hb, hr⟩, e⟩
      simp only [List.cons.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
      obtain ⟨hfl, hc⟩ := (ih z' (as.drop j)).1 hr
      exact ⟨by rw [hfl, List.take_append_drop], mul_ne_zero hb hc⟩
    · rintro ⟨hfl, hc⟩
      obtain ⟨hb, hr⟩ := mul_ne_zero_iff.1 hc
      subst hfl
      refine ⟨⟨u.length, z, b, r⟩, ⟨?_, ?_, ?_⟩, ?_⟩
      · simp
      · simpa [coeff_eq] using hb
      · simpa using (ih z _).2 ⟨rfl, hr⟩
      · simp

open Classical in
/-- The sequences counted have the given length. -/
theorem length_of_mem_stepsOf (n : ℕ) (h : Y.Gen) (as : List (PureElement m₁ k₁ S₁)) :
    ∀ steps ∈ Y.stepsOf n h as, steps.length = n := by
  induction n generalizing h as with
  | zero =>
    intro steps hs
    simp only [stepsOf] at hs
    split_ifs at hs <;> simp_all
  | succ n ih =>
    intro steps hs
    simp only [stepsOf, Finset.mem_image, Finset.mem_sigma] at hs
    obtain ⟨⟨j, z, b, r⟩, ⟨-, -, -, hr⟩, rfl⟩ := hs
    simp [ih z _ r hr]

open Classical in
/-- Iterated operations are sums over sequences of steps. -/
theorem iterate_eq_sum_steps (n : ℕ) (h : Y.Gen) (as : List (PureElement m₁ k₁ S₁)) :
    iterate Y.opSum n h as = ∑ steps ∈ Y.stepsOf n h as,
      single (Y.outputsOf steps, Y.endOf h steps) (Y.pathCoeff h steps (Y.endOf h steps)) := by
  induction n generalizing h as with
  | zero =>
    by_cases has : as = [] <;> simp [iterate, stepsOf, has, outputsOf, endOf, pathCoeff]
  | succ n ih =>
    rw [stepsOf, Finset.sum_image]
    · rw [iterate_succ, splitSum_eq_sum, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [spread_opSum, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [spread_apply, Finset.sum_sigma, Finsupp.sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [prepend, ih, consFst, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single,
        Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, outputsOf, endOf, pathCoeff,
        List.map_cons, coeff_eq]
    · rintro ⟨j, z, b, r⟩ hj ⟨j', z', b', r'⟩ hj' e
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range] at hj hj'
      simp only [List.cons.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨ej, rfl, rfl⟩, rfl⟩ := e
      have hlen := congrArg List.length ej
      simp only [List.length_take] at hlen
      obtain rfl : j = j' := by omega
      rfl

open Classical in
/-- A coefficient at another end vanishes. -/
theorem pathCoeff_eq_zero (steps : List Y.Step) :
    ∀ h h', Y.endOf h steps ≠ h' → Y.pathCoeff h steps h' = 0 := by
  induction steps with
  | nil => intro h h' hne; simp_all [endOf, pathCoeff]
  | cons s r ih =>
    intro h h' hne
    obtain ⟨u, b, z⟩ := s
    simp [pathCoeff, ih z h' hne]

open Classical in
/-- The runs of steps that read given inputs and end at a given generator with a nonzero
coefficient are among the finitely many counted ones. -/
theorem mem_stepsOf_of_pathCoeff_ne_zero {y z : Y.Gen} {steps : List Y.Step}
    {as : List (PureElement m₁ k₁ S₁)} (hfl : (steps.map fun s => s.1).flatten = as)
    (hc : Y.pathCoeff y steps z ≠ 0) : steps ∈ Y.stepsOf steps.length y as := by
  have he : Y.endOf y steps = z := by
    by_contra he
    exact hc (pathCoeff_eq_zero steps y z he)
  exact (mem_stepsOf y steps as).2 ⟨hfl, he ▸ hc⟩

open Classical in
/-- The multiplicity of a sequence of outputs, as a finite sum over the runs of that length. -/
theorem multiplicity_eq_sum (y : Y.Gen) (as : List (PureElement m₁ k₁ S₁))
    (bs : List (PureElement m₂ k₂ S₂)) (z : Y.Gen) :
    Y.multiplicity y as bs z =
      ∑ steps ∈ (Y.stepsOf bs.length y as).filter (fun s => Y.outputsOf s = bs),
        Y.pathCoeff y steps z := by
  rw [multiplicity, finsum_eq_sum_of_support_subset (s := (Y.stepsOf bs.length y as).filter
    fun s => Y.outputsOf s = bs)]
  · refine Finset.sum_congr rfl fun steps hs => ?_
    rw [Finset.mem_filter] at hs
    have hl := length_of_mem_stepsOf _ y as steps hs.1
    rw [if_pos ⟨((mem_stepsOf y steps as).1 (hl ▸ hs.1)).1, hs.2⟩]
  · intro steps hs
    rw [Function.mem_support] at hs
    split_ifs at hs with h
    · have hm := mem_stepsOf_of_pathCoeff_ne_zero h.1 hs
      rw [show steps.length = bs.length by rw [← h.2, List.length_map]] at hm
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hm, h.2⟩)
    · exact absurd rfl hs

open Classical in
/-- A sequence of outputs of nonzero multiplicity comes from a run of steps with a nonzero
coefficient. -/
theorem exists_steps_of_multiplicity_ne_zero {y z : Y.Gen} {as : List (PureElement m₁ k₁ S₁)}
    {bs : List (PureElement m₂ k₂ S₂)} (h : Y.multiplicity y as bs z ≠ 0) :
    ∃ steps : List Y.Step, (steps.map fun s => s.1).flatten = as ∧
      (steps.map fun s => s.2.1) = bs ∧ Y.pathCoeff y steps z ≠ 0 := by
  rw [multiplicity_eq_sum] at h
  obtain ⟨steps, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_filter] at hs
  have hl := length_of_mem_stepsOf _ y as steps hs.1
  exact ⟨steps, ((mem_stepsOf y steps as).1 (hl ▸ hs.1)).1, hs.2, hne⟩

open Classical in
/-- The zeroth iterate keeps the generator and reads no input. -/
theorem multiplicity_nil (y z : Y.Gen) (as : List (PureElement m₁ k₁ S₁)) :
    Y.multiplicity y as [] z = if as = [] ∧ y = z then 1 else 0 := by
  rw [multiplicity_eq_sum]
  by_cases h : as = [] <;> simp [stepsOf, h, outputsOf, pathCoeff, Finset.filter_singleton]

open Classical in
/-- The multiplicities of the next iterate: the first operation reads an initial piece of the
inputs and puts out the first element, and the iterate before it does the rest. -/
theorem multiplicity_cons (y z : Y.Gen) (as : List (PureElement m₁ k₁ S₁))
    (b : PureElement m₂ k₂ S₂) (bs : List (PureElement m₂ k₂ S₂)) :
    Y.multiplicity y as (b :: bs) z = ∑ j ∈ Finset.range (as.length + 1), ∑ w : Y.Gen,
      coeff (Y.op y (as.take j) w) b * Y.multiplicity w (as.drop j) bs z := by
  rw [multiplicity_eq_sum, List.length_cons, stepsOf, Finset.sum_filter, Finset.sum_image]
  · rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_sigma, multiplicity_eq_sum, Finset.sum_filter, Finset.mul_sum,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [outputsOf, List.map_cons, List.cons.injEq, pathCoeff, ite_and, coeff_eq]
    rw [Finset.sum_ite_eq']
    by_cases hr : List.map (fun s : Y.Step => s.2.1) r = bs <;>
      by_cases hb : toFinsupp (Y.op y (as.take j) w) b = 0 <;> simp [hr, hb]
  · rintro ⟨j, z, b, r⟩ hj ⟨j', z', b', r'⟩ hj' e
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range] at hj hj'
    simp only [List.cons.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨ej, rfl, rfl⟩, rfl⟩ := e
    have hlen := congrArg List.length ej
    simp only [List.length_take] at hlen
    obtain rfl : j = j' := by omega
    rfl

variable (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂)

open Classical in
/-- An operation of a box product is the sum over the runs of steps, where this sum is finite. -/
theorem box_op_eq_finsum (p : (X.box Y).Gen) (as : List (PureElement m₁ k₁ S₁))
    (q : (X.box Y).Gen) (hfin : (Function.support (boxTerm X Y p.1 as q.1)).Finite) :
    (X.box Y).op p as q = ∑ᶠ steps, boxTerm X Y p.1 as q.1 steps := by
  set F := hfin.toFinset with hF
  have hfib : ∀ bs, Y.multiplicity p.1.2 as bs q.1.2 • X.op p.1.1 bs q.1.1 =
      ∑ steps ∈ F.filter (fun s => Y.outputsOf s = bs), boxTerm X Y p.1 as q.1 steps := by
    intro bs
    rw [multiplicity_eq_sum, Finset.sum_smul]
    refine (Finset.sum_congr rfl fun steps hs => ?_).trans
      (Finset.sum_subset (fun steps hs => ?_) fun steps hs hn => ?_).symm
    · rw [Finset.mem_filter] at hs
      have hl := length_of_mem_stepsOf _ _ as steps hs.1
      rw [boxTerm, if_pos ((mem_stepsOf _ steps as).1 (hl ▸ hs.1)).1, ← hs.2]
      rfl
    · rw [Finset.mem_filter, hF, Set.Finite.mem_toFinset, Function.mem_support, boxTerm] at hs
      obtain ⟨hne, hbs⟩ := hs
      split_ifs at hne with hfl
      · have hm := mem_stepsOf_of_pathCoeff_ne_zero hfl
          fun h0 : Y.pathCoeff p.1.2 steps q.1.2 = 0 => hne (by rw [h0, zero_smul])
        rw [show steps.length = bs.length by rw [← hbs, outputsOf, List.length_map]] at hm
        exact Finset.mem_filter.2 ⟨hm, hbs⟩
      · exact absurd rfl hne
    · rw [Finset.mem_filter] at hs hn
      rw [hF, Set.Finite.mem_toFinset, Function.mem_support] at hn
      by_contra hne
      exact hn ⟨hne, hs.2⟩
  show ∑ᶠ bs, Y.multiplicity p.1.2 as bs q.1.2 • X.op p.1.1 bs q.1.1 = _
  rw [finsum_eq_sum _ hfin, ← hF, finsum_eq_sum_of_support_subset (s := F.image Y.outputsOf),
    ← Finset.sum_fiberwise_of_maps_to (g := Y.outputsOf) (t := F.image Y.outputsOf)
      fun s hs => Finset.mem_image_of_mem _ hs]
  · exact Finset.sum_congr rfl fun bs _ => hfib bs
  · intro bs hbs
    rw [Function.mem_support, hfib] at hbs
    obtain ⟨steps, hs, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbs
    rw [Finset.mem_filter] at hs
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨steps, hs.1, hs.2⟩)

/-- An operation of a box product to which at most one run of steps contributes. -/
theorem box_op_eq_boxTerm {p q : (X.box Y).Gen} {as : List (PureElement m₁ k₁ S₁)}
    (s₀ : List Y.Step) (h : ∀ steps, steps ≠ s₀ → boxTerm X Y p.1 as q.1 steps = 0) :
    (X.box Y).op p as q = boxTerm X Y p.1 as q.1 s₀ := by
  rw [box_op_eq_finsum X p as q ((Set.finite_singleton s₀).subset fun steps hs =>
    Set.mem_singleton_iff.2 (by_contra fun hne => hs (h steps hne))), finsum_eq_single _ s₀ h]

/-- An operation of a box product to which no run of steps contributes. -/
theorem box_op_eq_zero_of_forall {p q : (X.box Y).Gen} {as : List (PureElement m₁ k₁ S₁)}
    (h : ∀ steps, boxTerm X Y p.1 as q.1 steps = 0) : (X.box Y).op p as q = 0 :=
  (box_op_eq_boxTerm X [] fun steps _ => h steps).trans (h [])

variable {X}

open Classical in
/-- The part of a box product with `n` steps, as a sum of the contributions of the steps. -/
theorem sliceAt_term (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂) (n : ℕ) (g : X.Gen) (h : Y.Gen)
    (as : List (PureElement m₁ k₁ S₁)) (q : X.Gen × Y.Gen) :
    sliceAt q (term X.opSum Y.opSum n (g, h) as) =
      toFinsupp (∑ steps ∈ Y.stepsOf n h as, boxTerm X Y (g, h) as q steps) := by
  have hthen : ∀ p : List (PureElement m₂ k₂ S₂) × Y.Gen,
      sliceAt q (thenOp X.opSum g p) = if p.2 = q.2 then toFinsupp (X.op g p.1 q.1) else 0 := by
    intro p
    simp only [thenOp, DAOperations.opSum, Finsupp.mapDomain_finsetSum, ← Finsupp.mapDomain_comp,
      map_sum, Function.comp_def]
    obtain ⟨q1, q2⟩ := q
    by_cases hp : p.2 = q2
    · subst hp
      rw [Finset.sum_eq_single q1]
      · simp [sliceAt_mapDomain]
      · intro y _ hy
        simp [sliceAt_mapDomain, hy]
      · simp
    · rw [if_neg hp]
      exact Finset.sum_eq_zero fun y _ => by simp [sliceAt_mapDomain, hp]
  rw [term, iterate_eq_sum_steps, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun steps hs => ?_
  obtain rfl := length_of_mem_stepsOf n h as steps hs
  obtain ⟨hfl, -⟩ := (mem_stepsOf h steps as).1 hs
  rw [show single (Y.outputsOf steps, Y.endOf h steps)
      (Y.pathCoeff h steps (Y.endOf h steps)) = Y.pathCoeff h steps (Y.endOf h steps) •
        single (Y.outputsOf steps, Y.endOf h steps) 1 by simp, map_smul, map_smul, spread_single,
    hthen, boxTerm, if_pos hfl, map_smul]
  split_ifs with he
  · rw [← show Y.endOf h steps = q.2 from he]; rfl
  · rw [pathCoeff_eq_zero steps h q.2 he, zero_smul, smul_zero]

end BorderedKnot.DAOperations
