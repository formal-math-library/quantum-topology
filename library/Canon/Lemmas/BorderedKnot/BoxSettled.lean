/-
When a box product is defined: bounds on the weights between two bimodules.
-/
import Canon.Lemmas.BorderedKnot.BoxBimodule

/-!
# Bounded weights settle a box product

The Maslov degree fixes the number of steps once the weights at the upward points between the two
bimodules are bounded.  They are determined when every such point runs through the inner
bimodule to a point of its incoming line.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DAOperations.settled_of_bound`: bounded weights settle the pair.
* `BorderedKnot.DAOperations.settled_of_through`: an inner bimodule whose arcs all run through.
-/

namespace BorderedKnot.DAOperations

open SliceAlgebra Coefficients

attribute [local instance] Classical.propDecidable

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
variable {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- A product of two pure elements is the only term of its linear form. -/
theorem mul_of_mem_mulCoef {m k : ℕ} {S : Finset ℕ} {a b c : PureElement m k S}
    (hc : c ∈ (mulCoef a b).support) : PureElement.mul a b = some c := by
  rw [mulCoef] at hc
  cases hm : PureElement.mul a b with
  | none => simp [hm, ofOption] at hc
  | some r =>
    rw [hm, ofOption, toFinsupp_basisElem] at hc
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hc)]

/-- The Maslov gradings of a list are bounded below by the weights at the upward points. -/
theorem neg_upwardWeight_le_sum_maslov {m k : ℕ} {S : Finset ℕ} :
    ∀ l : List (PureElement m k S),
      -((∑ t ∈ S ∩ Finset.Icc 1 m, inputWeight l t : ℕ) : ℤ) ≤ (l.map PureElement.maslov).sum
  | [] => by simp [inputWeight]
  | a :: l => by
    have ih := neg_upwardWeight_le_sum_maslov l
    simp only [inputWeight, List.map_cons, List.sum_cons, Finset.sum_add_distrib,
      PureElement.maslov] at ih ⊢
    push_cast at ih ⊢
    linarith [Int.natCast_nonneg a.gens.card]

open Classical in
/-- When the weights at the upward points between two bimodules are bounded on what the outer one
reads, the pair is settled. -/
theorem settled_of_bound (hY : Y.IsDABimodule)
    (hB : ∀ g h as, ∃ B : ℕ, ∀ g' h' steps, (steps.map fun s => s.1).flatten = as →
      Y.pathCoeff h steps h' ≠ 0 → ∀ l : List (PureElement m₂ k₂ S₂),
        (∀ t, inputWeight l t = inputWeight (Y.outputsOf steps) t) →
        (l.map PureElement.maslov).sum = ((Y.outputsOf steps).map PureElement.maslov).sum →
          steps.length ≤ l.length + 1 → X.op g l g' ≠ 0 →
            ∑ t ∈ S₂ ∩ Finset.Icc 1 m₂, inputWeight (Y.outputsOf steps) t ≤ B) :
    Settled X Y := fun g h as => by
  obtain ⟨B, hB⟩ := hB g h as
  refine ⟨(Finset.univ.sup fun h' => (Y.maslov h - Y.maslov h' +
    (as.map PureElement.maslov).sum + as.length + B).toNat) + 1, fun n hn steps hs g' => ?_⟩
  obtain rfl := length_of_mem_stepsOf n h as steps hs
  obtain ⟨hfl, hc⟩ := (mem_stepsOf h steps as).1 hs
  have hbal := path_induction (fun h u l h' => (l.map PureElement.maslov).sum + l.length +
      Y.maslov h' = Y.maslov h + (u.map PureElement.maslov).sum + u.length)
    (fun h => by simp)
    (fun h u b z v l h' hb hv => by
      have := hY.maslov_op h u z b hb
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.map_append,
        List.sum_append, List.length_append, Nat.cast_add, Nat.cast_one]
      omega) steps _ _ hc
  rw [hfl, show (Y.outputsOf steps).length = steps.length from List.length_map ..] at hbal
  have key : ∀ l : List (PureElement m₂ k₂ S₂),
      (∀ t, inputWeight l t = inputWeight (Y.outputsOf steps) t) →
      (l.map PureElement.maslov).sum = ((Y.outputsOf steps).map PureElement.maslov).sum →
        steps.length ≤ l.length + 1 → X.op g l g' = 0 := fun l hw hm hl => by_contra fun hne => by
    have h1 := hB g' _ steps hfl hc l hw hm hl hne
    have h2 := neg_upwardWeight_le_sum_maslov (Y.outputsOf steps)
    have h3 := Finset.le_sup (f := fun h' => (Y.maslov h - Y.maslov h' +
      (as.map PureElement.maslov).sum + as.length + B).toNat)
      (Finset.mem_univ (Y.endOf h steps))
    omega
  refine ⟨key _ (fun _ => rfl) rfl (by simp [outputsOf]),
    fun l hl => key l (fun t => ?_) ?_ (by
      have := pList_length mulCoef _ l hl
      simp [outputsOf] at this
      omega)⟩
  · exact pList_balance mulCoef (fun a : PureElement m₂ k₂ S₂ => a.totalWeight t)
      (fun a b c hc => PureElement.totalWeight_mul (mul_of_mem_mulCoef hc) t) _ l hl
  · exact pList_balance mulCoef (fun a : PureElement m₂ k₂ S₂ => a.maslov)
      (fun a b c hc => PureElement.maslov_mul (mul_of_mem_mulCoef hc)) _ l hl

/-- The arcs of the inner bimodule all run from one line to the other. -/
def RunsThrough (m₂ m₁ : ℕ) (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) : Prop :=
  (∀ t ∈ Finset.Icc 1 m₂, ∃ s, W (Sum.inl t) = Sum.inr s) ∧
    ∀ s ∈ Finset.Icc 1 m₁, ∃ t, W (Sum.inr s) = Sum.inl t

open Classical in
/-- Along steps, the weight at a point that runs through changes with the refined grading. -/
theorem through_balance {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {gr : Y.Gen → ℕ ⊕ ℕ → ℚ}
    (hgr : ∀ x as y, ∀ b : PureElement m₂ k₂ S₂, coeff (Y.op x as y) b ≠ 0 →
      ∀ p ∈ boundaryPoints m₂ m₁,
        let σ : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => if t ∈ S₂ then -1 else 1)
          (fun t => if t ∈ S₁ then -1 else 1)
        let out : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => (b.totalWeight t : ℚ) / 2) (fun _ => 0)
        let inp : ℕ ⊕ ℕ → ℚ := Sum.elim (fun _ => 0) (fun t => (inputWeight as t : ℚ) / 2)
        gr x p + (σ p * inp p + σ (W p) * inp (W p)) =
          gr y p + (σ p * out p + σ (W p) * out (W p)))
    {t s : ℕ} (ht : t ∈ Finset.Icc 1 m₂) (hts : W (Sum.inl t) = Sum.inr s)
    (steps : List Y.Step) (h h' : Y.Gen) (hc : Y.pathCoeff h steps h' ≠ 0) :
    gr h (Sum.inl t) +
        (if s ∈ S₁ then -1 else 1) * ((inputWeight (steps.map fun a => a.1).flatten s : ℚ) / 2) =
      gr h' (Sum.inl t) +
        (if t ∈ S₂ then -1 else 1) * ((inputWeight (Y.outputsOf steps) t : ℚ) / 2) :=
  path_induction (fun h u l h' => gr h (Sum.inl t) +
      (if s ∈ S₁ then -1 else 1) * ((inputWeight u s : ℚ) / 2) =
    gr h' (Sum.inl t) + (if t ∈ S₂ then -1 else 1) * ((inputWeight l t : ℚ) / 2))
    (fun h => by simp [inputWeight])
    (fun h u b z v l h' hb hv => by
      have := hgr h u z b hb (Sum.inl t) (Finset.inl_mem_disjSum.2 ht)
      simp only [hts, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add, add_zero] at this
      simp only [inputWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        Nat.cast_add, add_div, mul_add] at this hv ⊢
      linarith) steps h h' hc

open Classical in
/-- An inner bimodule whose arcs run through settles every outer one. -/
theorem settled_of_through (hY : Y.IsDABimodule) {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hA : Y.IsGradedBy W)
    (hW : RunsThrough m₂ m₁ W) : Settled X Y := by
  obtain ⟨-, -, gr, -, -, hgr⟩ := hA
  refine settled_of_bound hY fun g h as => ?_
  have hex : ∀ h', ∃ B : ℕ, ∀ steps : List Y.Step, (steps.map fun a => a.1).flatten = as →
      Y.pathCoeff h steps h' ≠ 0 →
        ∑ t ∈ S₂ ∩ Finset.Icc 1 m₂, inputWeight (Y.outputsOf steps) t ≤ B := fun h' => by
    by_cases hx : ∃ steps, (steps.map fun a => a.1).flatten = as ∧ Y.pathCoeff h steps h' ≠ 0
    · obtain ⟨steps₀, hfl₀, hc₀⟩ := hx
      refine ⟨∑ t ∈ S₂ ∩ Finset.Icc 1 m₂, inputWeight (Y.outputsOf steps₀) t,
        fun steps hfl hc => le_of_eq (Finset.sum_congr rfl fun t ht => ?_)⟩
      obtain ⟨ht2, ht⟩ := Finset.mem_inter.1 ht
      obtain ⟨s, hts⟩ := hW.1 t ht
      have h1 := through_balance hgr ht hts steps h h' hc
      have h2 := through_balance hgr ht hts steps₀ h h' hc₀
      rw [hfl, if_pos ht2] at h1
      rw [hfl₀, if_pos ht2] at h2
      exact_mod_cast (show (inputWeight (Y.outputsOf steps) t : ℚ) =
        inputWeight (Y.outputsOf steps₀) t by linarith)
    · exact ⟨0, fun steps hfl hc => absurd ⟨steps, hfl, hc⟩ hx⟩
  choose B hB using hex
  exact ⟨Finset.univ.sup B, fun _ h' steps hfl hc _ _ _ _ _ =>
    (hB h' steps hfl hc).trans (Finset.le_sup (Finset.mem_univ h'))⟩

end BorderedKnot.DAOperations
