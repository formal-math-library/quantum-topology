/-
Chains of arcs and pairs settle a bimodule below a type D structure.
-/
import Canon.Lemmas.BorderedKnot.BoxSettled
import Canon.Lemmas.BorderedKnot.RowPairing
import Mathlib.Data.Rat.Floor

/-!
# Chains of arcs and pairs

The arcs of a bimodule and the pairs of the type D structure above it make chains.  When every
upward point between the two lies on a chain that leaves at an outgoing point, the weights
between them are bounded by the weights of the output, so the box product is defined.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DAOperations.exists_pairing_grading`: the balance of a type D structure on steps.
* `BorderedKnot.DAOperations.exists_length_bound`: what the outer bimodule reads is short.
* `BorderedKnot.DAOperations.settled_of_chains`: the box product is defined.
-/

namespace BorderedKnot

/-- From a point on the lines of a bimodule with arcs `W` below a line with pairs `f`, pairs and
arcs in turn lead to the outgoing point `u`. -/
inductive Chain (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (f : ℕ → ℕ) : ℕ ⊕ ℕ → ℕ → Prop
  /-- an outgoing point ends the chain -/
  | out (u : ℕ) : Chain W f (Sum.inl u) u
  /-- an incoming point goes on to the other end of the arc at its partner -/
  | turn (s u : ℕ) (h : Chain W f (W (Sum.inr (f s))) u) : Chain W f (Sum.inr s) u

namespace DAOperations

open SliceAlgebra

attribute [local instance] Classical.propDecidable

variable {m₂ k₂ m k : ℕ} {S₂ S : Finset ℕ} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {f : ℕ → ℕ}
variable {X : DAOperations m₂ k₂ S₂ m k S} {A : DAOperations m k S 0 0 ∅}

/-- The refined grading of a graded type D structure, with the balance along steps. -/
theorem exists_pairing_grading (hA : A.IsGradedBy (Sum.map f id)) :
    IsOrientedMatching m S 0 ∅ (Sum.map f id) ∧ ∃ γ : A.Gen → ℕ → ℚ,
      (∀ x, ∀ t ∈ Finset.Icc 1 m, γ x (f t) = γ x t) ∧
      (∀ x, A.alexander x = (∑ t ∈ Finset.Icc 1 m, γ x t) / 2) ∧
      ∀ (steps : List A.Step) h h', A.pathCoeff h steps h' ≠ 0 → ∀ t ∈ Finset.Icc 1 m,
        γ h t = γ h' t +
          ((if t ∈ S then -1 else 1) * (inputWeight (A.outputsOf steps) t : ℚ) +
            (if f t ∈ S then -1 else 1) * (inputWeight (A.outputsOf steps) (f t) : ℚ)) / 2 := by
  obtain ⟨hm, -, gr, h1, h2, h3⟩ := hA
  refine ⟨hm, fun x t => gr x (Sum.inl t), fun x t ht => h1 x _ (Finset.inl_mem_disjSum.2 ht),
    fun x => ?_, fun steps h h' hc t ht => ?_⟩
  · rw [h2]
    simp [boundaryPoints]
  · exact path_induction (fun h _ l h' => gr h (Sum.inl t) = gr h' (Sum.inl t) +
        ((if t ∈ S then -1 else 1) * (inputWeight l t : ℚ) +
          (if f t ∈ S then -1 else 1) * (inputWeight l (f t) : ℚ)) / 2)
      (fun h => by simp [inputWeight])
      (fun h u b z v l h' hb hv => by
        have := h3 h u z b hb (Sum.inl t) (Finset.inl_mem_disjSum.2 ht)
        simp only [Sum.map_inl, Sum.elim_inl, mul_zero, add_zero] at this
        simp only [inputWeight, List.map_cons, List.sum_cons, Nat.cast_add] at hv ⊢
        linarith) steps h h' hc

/-- Along steps the Maslov degrees add up, each step lowering them by one. -/
theorem path_maslov {m₁ k₁ : ℕ} {S₁ : Finset ℕ} {Y : DAOperations m k S m₁ k₁ S₁}
    (hY : Y.IsDABimodule) (steps : List Y.Step) (h h' : Y.Gen)
    (hc : Y.pathCoeff h steps h' ≠ 0) :
    ((Y.outputsOf steps).map PureElement.maslov).sum + (Y.outputsOf steps).length + Y.maslov h' =
      Y.maslov h + ((steps.map fun s => s.1).flatten.map PureElement.maslov).sum +
        (steps.map fun s => s.1).flatten.length :=
  path_induction (fun h u l h' => (l.map PureElement.maslov).sum + l.length +
      Y.maslov h' = Y.maslov h + (u.map PureElement.maslov).sum + u.length)
    (fun h => by simp)
    (fun h u b z v l h' hb hv => by
      have := hY.maslov_op h u z b hb
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.map_append,
        List.sum_append, List.length_append, Nat.cast_add, Nat.cast_one]
      omega) steps _ _ hc

/-- Lists of given Maslov degree, balanced on the pairs above, that the outer bimodule reads are
of bounded length, when the chain of every upward point leaves at an outgoing point. -/
theorem exists_length_bound (hX : X.IsGradedBy W)
    (hm : IsOrientedMatching m S 0 ∅ (Sum.map f id))
    (hch : ∀ s ∈ S ∩ Finset.Icc 1 m, ∃ u, Chain W f (W (Sum.inr s)) u)
    (R : List (PureElement m k S) → Prop) (μ : ℤ) (δ : ℕ → ℚ)
    (hμ : ∀ r, R r → (r.map PureElement.maslov).sum + r.length = μ)
    (hδ : ∀ r, R r → ∀ t ∈ Finset.Icc 1 m,
      δ t = ((if t ∈ S then -1 else 1) * (inputWeight r t : ℚ) +
        (if f t ∈ S then -1 else 1) * (inputWeight r (f t) : ℚ)) / 2) (g g' : X.Gen) :
    ∃ B : ℕ, ∀ r, R r → ∀ l : List (PureElement m k S),
      (∀ t, inputWeight l t = inputWeight r t) →
      (l.map PureElement.maslov).sum = (r.map PureElement.maslov).sum →
        r.length ≤ l.length + 1 → X.op g l g' ≠ 0 → r.length ≤ B := by
  obtain ⟨hW, hmas, gr, -, -, hgr⟩ := hX
  have key : ∀ p u, Chain W f p u → ∀ s ∈ S ∩ Finset.Icc 1 m, W (Sum.inr s) = p →
      ∃ B : ℚ, ∀ r, R r → ∀ l : List (PureElement m k S),
        (∀ t, inputWeight l t = inputWeight r t) →
        (l.map PureElement.maslov).sum = (r.map PureElement.maslov).sum →
          r.length ≤ l.length + 1 → X.op g l g' ≠ 0 → (inputWeight r s : ℚ) ≤ B := by
    intro p u hc
    induction hc with
    | out u =>
      intro s hs hp
      obtain ⟨hsS, hs⟩ := Finset.mem_inter.1 hs
      have hb0 : Sum.inr s ∈ boundaryPoints m₂ m := Finset.inr_mem_disjSum.2 hs
      obtain ⟨h1, -, -, hor⟩ := hW _ hb0
      rw [hp] at h1 hor
      have hu := Finset.inl_mem_disjSum.1 h1
      have huS : u ∈ S₂ := by simpa [IsUpward, hsS] using hor
      refine ⟨(((m₂ : ℤ) + 2 - (X.maslov g - X.maslov g' + μ) : ℤ) : ℚ) +
        2 * (gr g (Sum.inr s) - gr g' (Sum.inr s)), fun r hr l hw hl hlen hne => ?_⟩
      obtain ⟨b, hb⟩ := exists_coeff_ne_zero hne
      have e' : (b.totalWeight u : ℤ) ≤ (m₂ : ℤ) + 2 - (X.maslov g - X.maslov g' + μ) := by
        have h1 := hmas g l g' b hb
        have h2 : b.gens.card ≤ m₂ :=
          (Finset.card_le_card (b.gens_subset.trans Finset.inter_subset_right)).trans (by simp)
        have h3 := Finset.single_le_sum (f := fun s => (b.totalWeight s : ℤ))
          (fun s _ => Int.natCast_nonneg _) (Finset.mem_inter.2 ⟨huS, hu⟩)
        have := hμ r hr
        simp only [PureElement.maslov] at *
        omega
      replace e' : (b.totalWeight u : ℚ) ≤
          (((m₂ : ℤ) + 2 - (X.maslov g - X.maslov g' + μ) : ℤ) : ℚ) := by exact_mod_cast e'
      have e := hgr g l g' b hb (Sum.inr s) hb0
      simp only [hp, Sum.elim_inl, Sum.elim_inr, hsS, huS, if_true, hw, mul_zero, zero_add,
        add_zero] at e
      linarith
    | turn t u hc ih =>
      intro s hs hp
      obtain ⟨hsS, hs⟩ := Finset.mem_inter.1 hs
      have hb0 : Sum.inr s ∈ boundaryPoints m₂ m := Finset.inr_mem_disjSum.2 hs
      obtain ⟨h1, -, -, hor⟩ := hW _ hb0
      rw [hp] at h1 hor
      have ht := Finset.inr_mem_disjSum.1 h1
      have htS : t ∉ S := by simpa [IsUpward, hsS] using hor
      obtain ⟨d1, -, -, d4⟩ := pairing_spec hm ht
      obtain ⟨B, hB⟩ := ih (f t) (Finset.mem_inter.2 ⟨d4.2 htS, d1⟩) rfl
      refine ⟨B + 2 * δ t + 2 * (gr g (Sum.inr s) - gr g' (Sum.inr s)),
        fun r hr l hw hl hlen hne => ?_⟩
      have e' := hB r hr l hw hl hlen hne
      obtain ⟨b, hb⟩ := exists_coeff_ne_zero hne
      have e := hgr g l g' b hb (Sum.inr s) hb0
      have e'' := hδ r hr t ht
      simp only [hp, Sum.elim_inr, hsS, htS, if_true, if_false, hw, mul_zero, add_zero] at e
      rw [if_neg htS, if_pos (d4.2 htS)] at e''
      linarith
  have hpt : ∀ s ∈ S ∩ Finset.Icc 1 m, ∃ B : ℕ, ∀ r, R r → ∀ l : List (PureElement m k S),
      (∀ t, inputWeight l t = inputWeight r t) →
      (l.map PureElement.maslov).sum = (r.map PureElement.maslov).sum →
        r.length ≤ l.length + 1 → X.op g l g' ≠ 0 → inputWeight r s ≤ B := fun s hs => by
    obtain ⟨u, hu⟩ := hch s hs
    obtain ⟨B, hB⟩ := key _ u hu s hs rfl
    exact ⟨⌈B⌉₊, fun r hr l hw hl hlen hne => by
      exact_mod_cast (hB r hr l hw hl hlen hne).trans (Nat.le_ceil B)⟩
  choose B hB using hpt
  refine ⟨(μ + ((∑ s ∈ (S ∩ Finset.Icc 1 m).attach, B s.1 s.2 : ℕ) : ℤ)).toNat,
    fun r hr l hw hl hlen hne => ?_⟩
  have h1 : ∑ t ∈ S ∩ Finset.Icc 1 m, inputWeight r t ≤
      ∑ s ∈ (S ∩ Finset.Icc 1 m).attach, B s.1 s.2 := by
    rw [← Finset.sum_attach]
    exact Finset.sum_le_sum fun s _ => hB s.1 s.2 r hr l hw hl hlen hne
  have h2 := neg_upwardWeight_le_sum_maslov r
  have := hμ r hr
  omega

/-- A bimodule settles a type D structure when the chain of every upward point between them
leaves at an outgoing point. -/
theorem settled_of_chains (hX : X.IsGradedBy W) (hA : A.IsDABimodule)
    (hAf : A.IsGradedBy (Sum.map f id))
    (hch : ∀ s ∈ S ∩ Finset.Icc 1 m, ∃ u, Chain W f (W (Sum.inr s)) u) :
    Settled X A := fun g h as => by
  obtain ⟨hm, γ, -, -, hγ⟩ := exists_pairing_grading hAf
  choose B hB using fun p : X.Gen × A.Gen => exists_length_bound hX hm hch
    (fun r => ∃ steps : List A.Step, (steps.map fun a => a.1).flatten = as ∧
      A.pathCoeff h steps p.2 ≠ 0 ∧ A.outputsOf steps = r)
    (A.maslov h - A.maslov p.2 + (as.map PureElement.maslov).sum + as.length)
    (fun t => γ h t - γ p.2 t)
    (by
      rintro r ⟨steps, hfl, hc, rfl⟩
      have hbal := path_maslov hA steps _ _ hc
      rw [hfl] at hbal
      omega)
    (by
      rintro r ⟨steps, -, hc, rfl⟩ t ht
      have := hγ steps h p.2 hc t ht
      linarith) g p.1
  refine ⟨Finset.univ.sup B + 1, fun n hn steps hs g' => ?_⟩
  obtain rfl := length_of_mem_stepsOf n h as steps hs
  obtain ⟨hfl, hc⟩ := (mem_stepsOf h steps as).1 hs
  have hout : (A.outputsOf steps).length = steps.length := List.length_map ..
  have key : ∀ l : List (PureElement m k S),
      (∀ t, inputWeight l t = inputWeight (A.outputsOf steps) t) →
      (l.map PureElement.maslov).sum = ((A.outputsOf steps).map PureElement.maslov).sum →
        steps.length ≤ l.length + 1 → X.op g l g' = 0 := fun l hw hm' hl => by_contra fun hne => by
    have h1 := hB (g', A.endOf h steps) (A.outputsOf steps) ⟨steps, hfl, hc, rfl⟩ l hw hm'
      (hout.le.trans hl) hne
    have h2 := Finset.le_sup (f := B) (Finset.mem_univ (g', A.endOf h steps))
    omega
  refine ⟨key _ (fun _ => rfl) rfl (by omega), fun l hl => key l (fun t => ?_) ?_ ?_⟩
  · exact Coefficients.pList_balance mulCoef (fun a : PureElement m k S => a.totalWeight t)
      (fun a b c hc => PureElement.totalWeight_mul (mul_of_mem_mulCoef hc) t) _ l hl
  · exact Coefficients.pList_balance mulCoef (fun a : PureElement m k S => a.maslov)
      (fun a b c hc => PureElement.maslov_mul (mul_of_mem_mulCoef hc)) _ l hl
  · have := Coefficients.pList_length mulCoef _ l hl
    omega

end DAOperations

end BorderedKnot
