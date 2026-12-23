/-
The long sequences out of a generator and the finiteness of a box product.
-/
import Canon.Lemmas.BorderedKnot.BoxSteps

/-!
# When a box product is defined

When the outer bimodule kills the long sequences of outputs of the inner one, every operation of
the box product is a finite sum.  For type DA bimodules the converse holds as well.

## Main results

* `BorderedKnot.DAOperations.IsBoxDefined.finite_support`: the sums are finite.
* `BorderedKnot.DAOperations.isBoxDefined_iff_finite_support`: type DA bimodules are compatible
  exactly when the sums in the definition of their product are finite.
-/

namespace BorderedKnot.DAOperations

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}

open Classical in
/-- For compatible bimodules each operation of the box product is a finite sum. -/
theorem IsBoxDefined.finite_support {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂}
    {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (h : X.IsBoxDefined Y) (p : (X.box Y).Gen)
    (as : List (PureElement m₁ k₁ S₁)) (q : (X.box Y).Gen) :
    (Function.support fun bs : List (PureElement m₂ k₂ S₂) =>
      Y.multiplicity p.1.2 as bs q.1.2 • X.op p.1.1 bs q.1.1).Finite := by
  obtain ⟨N, hN⟩ := h p as
  refine ((Finset.range N).biUnion fun n =>
    (Y.stepsOf n p.1.2 as).image Y.outputsOf).finite_toSet.subset fun bs hs => ?_
  rw [Function.mem_support] at hs
  have hm : Y.multiplicity p.1.2 as bs q.1.2 ≠ 0 := fun h0 => hs (by rw [h0, zero_smul])
  have hlt : bs.length < N := by
    by_contra hlt
    exact hs (smul_eq_zero_of_right _ (hN bs (not_lt.1 hlt) q.1.2 hm q.1.1))
  obtain ⟨steps, hfl, hbs, hc⟩ := exists_steps_of_multiplicity_ne_zero hm
  have hl : steps.length = bs.length := by rw [← hbs, List.length_map]
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨bs.length, Finset.mem_range.2 hlt,
    Finset.mem_image.2 ⟨steps, hl ▸ mem_stepsOf_of_pathCoeff_ne_zero hfl hc, hbs⟩⟩)

/-- A list of inputs leads from one state to at most one state. -/
theorem Composable.unique {as : List (PureElement m₁ k₁ S₁)} {x y z : IdemState m₁ k₁}
    (h : Composable x as y) (h' : Composable x as z) : y = z := by
  induction as generalizing x with
  | nil => exact h.symm.trans h'
  | cons a as ih => exact ih h.2 h'.2

open Classical in
/-- The elements that a run of steps puts out lead from the state of the first generator to that
of the last. -/
theorem composable_of_pathCoeff_ne_zero {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
    (hY : Y.IsDABimodule) {y z : Y.Gen} {steps : List Y.Step} (h : Y.pathCoeff y steps z ≠ 0) :
    Composable (Y.left y) (steps.map fun s => s.2.1) (Y.left z) := by
  induction steps generalizing y with
  | nil => exact congrArg Y.left (by by_contra hne; exact h (if_neg hne))
  | cons s r ih =>
    obtain ⟨as, b, w⟩ := s
    obtain ⟨hb, hr⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h₁, h₂⟩ := hY.outgoing _ _ _ _ hb
    exact ⟨h₁, h₂ ▸ ih hr⟩

open Classical in
/-- Type DA bimodules are compatible exactly when the sums in the definition of their box tensor
product are finite, so that the product can be formed. -/
theorem isBoxDefined_iff_finite_support {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂}
    {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (hX : X.IsDABimodule) (hY : Y.IsDABimodule) :
    X.IsBoxDefined Y ↔ ∀ (p : (X.box Y).Gen) (as : List (PureElement m₁ k₁ S₁))
      (q : (X.box Y).Gen), (Function.support fun bs : List (PureElement m₂ k₂ S₂) =>
        Y.multiplicity p.1.2 as bs q.1.2 • X.op p.1.1 bs q.1.1).Finite := by
  refine ⟨fun h => h.finite_support, fun h p as => ?_⟩
  have hfin := Set.finite_iUnion fun q => (h p as q).image List.length
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun bs hlen z hz x' => by_contra fun hx => ?_⟩
  obtain ⟨steps, -, rfl, hc⟩ := exists_steps_of_multiplicity_ne_zero hz
  have hq : X.right x' = Y.left z :=
    (hX.incoming _ _ _ hx).unique (p.2 ▸ composable_of_pathCoeff_ne_zero hY hc)
  have := hN (Set.mem_iUnion.2
    ⟨⟨(x', z), hq⟩, _, mt (isUnit_iff_ne_zero.2 hz).smul_eq_zero.1 hx, rfl⟩)
  omega

end BorderedKnot.DAOperations
