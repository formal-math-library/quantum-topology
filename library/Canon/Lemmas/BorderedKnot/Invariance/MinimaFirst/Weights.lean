/-
Where two minima at the left end read their inputs.
-/
import Canon.Lemmas.BorderedKnot.Duality.WordImage
import Canon.Lemmas.BorderedKnot.MinimumBimodule

/-!
# Where two minima at the left end read their inputs

When a minimum joins the first two points and another the next two, the weights at the two legs of
either agree and the other weights pass four places to the left.  An operation on a list with a
term in the dual basis has one Maslov degree to spend, so it has weight at the legs of one of the
minima only or at none of the legs, and four in all at most.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.MinimaFirst.IsFlatPair`: the weights of a bimodule of two minima at the left end.

## Main results

* `BorderedKnot.MinimaFirst.isFlatPair_box`: a product of two flat minima is such a bimodule.
* `BorderedKnot.MinimaFirst.weights_of_coeff`: where the weights of a term are.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ}

namespace PureElement

/-- The Maslov grading point by point over the upward points. -/
theorem neg_maslov_eq (p : PureElement m k S) :
    -p.maslov =
      ∑ t ∈ S ∩ Finset.Icc 1 m, ((p.totalWeight t : ℤ) - if t ∈ p.gens then 1 else 0) := by
  rw [Finset.sum_sub_distrib, Finset.sum_boole,
    show (S ∩ Finset.Icc 1 m).filter (· ∈ p.gens) = p.gens from
      (Finset.filter_mem_eq_inter ..).trans (Finset.inter_eq_right.2 p.gens_subset), maslov]
  ring

/-- Each weighted upward point costs one degree at least, and half its weight. -/
theorem upward_cost (p : PureElement m k S) :
    0 ≤ -p.maslov ∧ (∀ t ∈ S ∩ Finset.Icc 1 m, (p.totalWeight t : ℤ) ≤ 2 * -p.maslov) ∧
      ∀ s ∈ S ∩ Finset.Icc 1 m, ∀ t ∈ S ∩ Finset.Icc 1 m, s ≠ t →
        p.totalWeight s ≠ 0 → p.totalWeight t ≠ 0 → 2 ≤ -p.maslov := by
  have hnn : ∀ t, 0 ≤ (p.totalWeight t : ℤ) - if t ∈ p.gens then 1 else 0 := fun t => by
    simp only [totalWeight]
    split_ifs <;> omega
  refine ⟨?_, fun t ht => ?_, fun s hs t ht hne hs0 ht0 => ?_⟩ <;> rw [neg_maslov_eq p]
  · exact Finset.sum_nonneg fun t _ => hnn t
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun t _ => hnn t) ht) zero_le_two)
    simp only [totalWeight]
    split_ifs <;> omega
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := {s, t})
      (Finset.insert_subset_iff.2 ⟨hs, Finset.singleton_subset_iff.2 ht⟩) fun t _ _ => hnn t)
    rw [Finset.sum_pair hne]
    simp only [totalWeight] at hs0 ht0 ⊢
    split_ifs at * <;> omega

end PureElement

namespace MinimaFirst

variable {k₂ : ℕ} {T : Finset ℕ}

/-- The weights at the two legs of either minimum agree and the others move four places. -/
def IsFlatPair (X : DAOperations (m - 2 - 2) k₂ T m k S) : Prop :=
  ∀ p as q, ∀ b : PureElement (m - 2 - 2) k₂ T, coeff (X.op p as q) b ≠ 0 →
    inputWeight as 1 = inputWeight as 2 ∧ inputWeight as 3 = inputWeight as 4 ∧
      ∀ t ∈ Finset.Icc 1 (m - 2 - 2), b.totalWeight t = inputWeight as (t + 4)

/-- Outputs of a flat minimum weigh what its inputs weigh away from the legs. -/
theorem steps_weight {c : ℕ} {S₂ : Finset ℕ} {M : DAOperations (m - 2) (k - 1) S₂ m k S}
    (hflat : IsFlatMinimum c M) (steps : List M.Step) (x y : M.Gen)
    (h : M.pathCoeff x steps y ≠ 0) :
    inputWeight (steps.map fun s => s.1).flatten c =
        inputWeight (steps.map fun s => s.1).flatten (c + 1) ∧
      ∀ t ∈ Finset.Icc 1 (m - 2),
        inputWeight (M.outputsOf steps) t =
          inputWeight (steps.map fun s => s.1).flatten (shiftUp c t) := by
  refine path_induction (Y := M) (fun _ as l _ => inputWeight as c = inputWeight as (c + 1) ∧
    ∀ t ∈ Finset.Icc 1 (m - 2), inputWeight l t = inputWeight as (shiftUp c t))
    (fun _ => ⟨rfl, fun t _ => by simp [inputWeight]⟩)
    (fun x u b z v l y hb hv => ?_) steps x y h
  obtain ⟨h1, h2⟩ := hflat _ _ _ b hb
  obtain ⟨v1, v2⟩ := hv
  simp only [inputWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    at h1 h2 v1 v2 ⊢
  exact ⟨by omega, fun t ht => by rw [h2 t ht, v2 t ht]⟩

/-- A product of two flat minima, the inner one at the first or at the third point. -/
theorem isFlatPair_box (hm : 4 ≤ m) {c : ℕ} (hc : c = 1 ∨ c = 3) {S₂ : Finset ℕ}
    {M : DAOperations (m - 2) (k - 1) S₂ m k S} (hM : IsFlatMinimum c M)
    {M' : DAOperations (m - 2 - 2) (k - 1 - 1) T (m - 2) (k - 1) S₂}
    (hM' : IsFlatMinimum 1 M') : IsFlatPair (M'.box M) := by
  intro p as q b hb
  obtain ⟨steps, hfl, hp, hb'⟩ := exists_steps_of_box hb
  obtain ⟨h1, h2⟩ := steps_weight hM steps _ _ hp
  obtain ⟨e1, e2⟩ := hM' _ _ _ b hb'
  rw [hfl] at h1 h2
  rw [h2 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩), h2 2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]
    at e1
  have key : ∀ t ∈ Finset.Icc 1 (m - 2 - 2), b.totalWeight t = inputWeight as (t + 4) :=
    fun t ht => by
      obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.1 ht
      rw [e2 t ht, show shiftUp 1 t = t + 2 by simp [shiftUp]; omega,
        h2 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]
      congr 1
      rcases hc with rfl | rfl <;> simp [shiftUp]; omega
  rcases hc with rfl | rfl <;>
    (simp [shiftUp] at h1 e1; exact ⟨by omega, by omega, key⟩)

/-- Where the weights of an operation with a term in the dual basis are. -/
theorem weights_of_coeff {X : DAOperations (m - 2 - 2) k₂ T m k S} (hX : X.IsDABimodule)
    (hflat : IsFlatPair X) (hgr : ∀ p, X.maslov p = 0)
    (hT : ∀ t ∈ Finset.Icc 1 (m - 2 - 2), (t ∈ T ↔ t + 4 ∈ S)) (h12 : 1 ∈ S ↔ 1 + 1 ∉ S)
    (h34 : 3 ∈ S ↔ 3 + 1 ∉ S) (hm : 4 ≤ m) {p q : X.Gen} {w : List (PureElement m k S)}
    {b : PureElement (m - 2 - 2) k₂ T} (hb : coeff (X.op p w q) b ≠ 0)
    {u : Duality.DualElement m k S} (hu : coeff (Duality.wordMap w) u ≠ 0) :
    (∀ t, inputWeight w t = u.totalWeight t) ∧
      ((∀ t, t ≤ 4 → inputWeight w t = 0) ∧ (∑ t ∈ Finset.Icc 1 m, inputWeight w t) ≤ 2 ∨
        (∃ d, (d = 1 ∨ d = 3) ∧ inputWeight w d = inputWeight w (d + 1) ∧
          (inputWeight w d = 1 ∨ inputWeight w d = 2) ∧
          (∀ t, t ≠ d → t ≠ d + 1 → inputWeight w t = 0) ∧ u.maslov = -1)) := by
  have hwu := Duality.data_of_coeff_wordMap hu
  refine ⟨hwu, ?_⟩
  obtain ⟨e12, e34, hfar⟩ := hflat p w q b hb
  have hdeg := hX.maslov_op p w q b hb
  have hw' := Duality.wordDegree_of_coeff hu
  rw [hgr p, hgr q] at hdeg
  simp only [Duality.wordDegree] at hw'
  obtain ⟨u0, u2, uu⟩ := u.upward_cost
  obtain ⟨b0, b2, bb⟩ := b.upward_cost
  have hsupp : ∀ t, t = 0 ∨ m < t → inputWeight w t = 0 := fun t ht => by
    have hg : t ∉ u.gens := fun e => by
      have := Finset.mem_Icc.1 (Finset.mem_inter.1 (u.gens_subset e)).2
      omega
    simp [hwu, PureElement.totalWeight, u.support t ht, hg]
  -- the downward points are upward for the element, the upward far ones for the output
  have hdown : ∀ t, 1 ≤ t → t ≤ m → t ∉ S → t ∈ (Finset.Icc 1 m \ S) ∩ Finset.Icc 1 m :=
    fun t h h' h'' => by simp [h, h', h'']
  have hup : ∀ t, 5 ≤ t → t ≤ m → t ∈ S → t - 4 ∈ T ∩ Finset.Icc 1 (m - 2 - 2) ∧
      b.totalWeight (t - 4) = inputWeight w t := fun t h h' h'' => by
    have hI : t - 4 ∈ Finset.Icc 1 (m - 2 - 2) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have e : t - 4 + 4 = t := by omega
    exact ⟨Finset.mem_inter.2 ⟨(hT _ hI).2 (e.symm ▸ h''), hI⟩, by rw [hfar _ hI, e]⟩
  by_cases hlegs : inputWeight w 1 = 0 ∧ inputWeight w 3 = 0
  · left
    have hlow : ∀ t, t ≤ 4 → inputWeight w t = 0 := fun t ht => by
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl
      exacts [hsupp 0 (Or.inl rfl), hlegs.1, e12 ▸ hlegs.1, hlegs.2, e34 ▸ hlegs.2]
    refine ⟨hlow, ?_⟩
    -- one point at most carries weight
    by_cases hz : ∀ t ∈ Finset.Icc 1 m, inputWeight w t = 0
    · rw [Finset.sum_eq_zero hz]
      omega
    push Not at hz
    obtain ⟨t, ht, ht0⟩ := hz
    obtain ⟨ht1, htm⟩ := Finset.mem_Icc.1 ht
    have ht5 : 5 ≤ t := by by_contra h; exact ht0 (hlow t (by omega))
    rw [Finset.sum_eq_single t (fun s hs hne => ?_) (fun h => absurd ht h)]
    · by_cases hS : t ∈ S
      · have := b2 _ (hup t ht5 htm hS).1
        rw [(hup t ht5 htm hS).2] at this
        omega
      · have := u2 t (hdown t ht1 htm hS)
        rw [← hwu] at this
        omega
    · by_contra hs0
      obtain ⟨hs1, hsm⟩ := Finset.mem_Icc.1 hs
      have hs5 : 5 ≤ s := by by_contra h; exact hs0 (hlow s (by omega))
      by_cases hS : t ∈ S <;> by_cases hS' : s ∈ S
      · have := bb _ (hup t ht5 htm hS).1 _ (hup s hs5 hsm hS').1 (by omega)
          ((hup t ht5 htm hS).2.symm ▸ ht0) ((hup s hs5 hsm hS').2.symm ▸ hs0)
        omega
      · have h1 := b2 _ (hup t ht5 htm hS).1
        rw [(hup t ht5 htm hS).2] at h1
        have h2 := u2 s (hdown s hs1 hsm hS')
        rw [← hwu] at h2
        omega
      · have h1 := b2 _ (hup s hs5 hsm hS').1
        rw [(hup s hs5 hsm hS').2] at h1
        have h2 := u2 t (hdown t ht1 htm hS)
        rw [← hwu] at h2
        omega
      · have := uu t (hdown t ht1 htm hS) s (hdown s hs1 hsm hS') (Ne.symm hne)
          (by rwa [← hwu]) (by rwa [← hwu])
        omega
  right
  obtain ⟨d, hd, hd0⟩ : ∃ d, (d = 1 ∨ d = 3) ∧ inputWeight w d ≠ 0 := by
    by_cases h : inputWeight w 1 = 0
    · exact ⟨3, Or.inr rfl, fun e => hlegs ⟨h, e⟩⟩
    · exact ⟨1, Or.inl rfl, h⟩
  have hde : inputWeight w d = inputWeight w (d + 1) := by
    rcases hd with rfl | rfl
    exacts [e12, e34]
  obtain ⟨v, hv, hvd, hv0⟩ : ∃ v, (v = d ∨ v = d + 1) ∧ v ∉ S ∧
      inputWeight w v = inputWeight w d := by
    by_cases h : d ∈ S
    · exact ⟨d + 1, Or.inr rfl, by rcases hd with rfl | rfl <;> simp_all, hde.symm⟩
    · exact ⟨d, Or.inl rfl, h, rfl⟩
  have hvm : 1 ≤ v ∧ v ≤ m := by rcases hd with rfl | rfl <;> omega
  have hmem := hdown v hvm.1 hvm.2 hvd
  have h2 := u2 v hmem
  rw [← hwu, hv0] at h2
  have hone : u.maslov = -1 := by omega
  refine ⟨d, hd, hde, by omega, fun t h1 h2' => ?_, hone⟩
  by_contra ht0
  rcases (show t = 0 ∨ m < t ∨ (1 ≤ t ∧ t ≤ m) by omega) with h | h | ⟨ht1, htm⟩
  · exact ht0 (hsupp t (Or.inl h))
  · exact ht0 (hsupp t (Or.inr h))
  by_cases hS : t ∈ S
  · by_cases ht5 : 5 ≤ t
    · have := b2 _ (hup t ht5 htm hS).1
      rw [(hup t ht5 htm hS).2] at this
      omega
    · -- then the downward leg of that pair has weight too
      obtain ⟨s, hs, hsS, hs0⟩ : ∃ s, (s ≠ v ∧ 1 ≤ s ∧ s ≤ m) ∧ s ∉ S ∧
          inputWeight w s ≠ 0 := by
        rcases hd with rfl | rfl <;> rcases (show t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with
          rfl | rfl | rfl | rfl <;> first
          | omega
          | exact ⟨4, ⟨by omega, by omega, hm⟩, h34.1 hS, by omega⟩
          | exact ⟨3, ⟨by omega, by omega, by omega⟩, fun e => h34.1 e hS, by omega⟩
          | exact ⟨2, ⟨by omega, by omega, by omega⟩, h12.1 hS, by omega⟩
          | exact ⟨1, ⟨by omega, by omega, by omega⟩, fun e => h12.1 e hS, by omega⟩
      have := uu v hmem s (hdown s hs.2.1 hs.2.2 hsS) hs.1.symm (by rw [← hwu]; omega)
        (by rwa [← hwu])
      omega
  · have := uu v hmem t (hdown t ht1 htm hS) (by omega) (by rw [← hwu]; omega)
      (by rwa [← hwu])
    omega

end MinimaFirst

end BorderedKnot
