/-
A closed braid together with one connecting set for every letter of its word is connected.
-/
import Canon.Braid.Closure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.Strand
import Canon.Lemmas.Braid.StrandCrossing
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Connecting the strands of a closed braid

Let `w` be a word in the Artin generators in which every generator occurs, and suppose that for
every letter of `w` a connected set is given that meets, at some angle of the letter, the two
strands of the closed braid of `w` that the letter exchanges.  Then the closed braid together
with these sets is connected: every strand is connected, a letter joins the strands in its two
slots, and every pair of neighbouring slots is joined by some letter.

## Main results

* `Braid.ClosedBraid.strand_equiv_of_letters`: the combinatorial statement, for an equivalence
  relation on the strands.
* `Braid.ClosedBraid.isConnected_carrier_union`: the closed braid with the connecting sets is
  connected.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Braid

namespace ClosedBraid

variable {n : ℕ}

/-- The part of a strand of a closed braid over one full turn is connected. -/
theorem isConnected_strandArc (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    IsConnected ((fun θ : ℝ => cyl (strandPos w k θ) θ) '' Icc 0 (2 * Real.pi)) :=
  (isConnected_Icc (by positivity)).image _
    (contDiff_cyl (contDiff_strandPos w k) contDiff_id).continuous.continuousOn

/-- A closed braid is the union of the parts of its strands over one full turn. -/
theorem carrier_eq_iUnion_strandArc {w : List (Fin (n - 1) × Bool)} {m : ℕ} {f : Fin m → Fin n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h : IsClosedBraidFrom w f L) :
    L.carrier = ⋃ k : Fin n, (fun θ : ℝ => cyl (strandPos w k θ) θ) '' Icc 0 (2 * Real.pi) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [IsClosedBraid.carrier_eq ⟨f, h⟩]
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_Icc]
  constructor
  · rintro ⟨k, θ, rfl⟩
    have h0 : 0 ≤ θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
      have := Int.floor_le (θ / (2 * Real.pi))
      rw [le_div_iff₀ hpi] at this
      linarith
    have h1 : θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi := by
      have := (Int.lt_floor_add_one (θ / (2 * Real.pi))).le
      rw [div_le_iff₀ hpi] at this
      linarith
    refine ⟨(strandPerm w ^ ⌊θ / (2 * Real.pi)⌋) k,
      θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi), ⟨h0, h1⟩, ?_⟩
    have h2 := apply_add_int_mul_two_pi (strandPerm w) (strandPos w) (strandPos_add_two_pi w)
      ⌊θ / (2 * Real.pi)⌋ k (θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi))
    have h3 := cyl_add_int_mul_two_pi (strandPos w k θ)
      (θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)) ⌊θ / (2 * Real.pi)⌋
    rw [sub_add_cancel] at h2 h3
    rw [← h2, ← h3]
  · rintro ⟨k, θ, -, rfl⟩
    exact ⟨k, θ, rfl⟩

/-- If the two strands that a letter exchanges are equivalent, for every letter of a word in
which every generator occurs, then all strands are equivalent. -/
theorem strand_equiv_of_letters {w : List (Fin (n - 1) × Bool)}
    (hw : ∀ i : Fin (n - 1), ∃ b, (i, b) ∈ w) {E : Fin n → Fin n → Prop} (hE : Equivalence E)
    (h : ∀ j : Fin w.length, ∃ k k' : Fin n,
      (strandPerm (w.take j) k).val = (w.get j).1.val ∧
        (strandPerm (w.take j) k').val = (w.get j).1.val + 1 ∧ E k k') (k k' : Fin n) :
    E k k' := by
  -- every strand is equivalent to the strand that starts in the slot that it occupies
  have hA : ∀ d : ℕ, d ≤ w.length → ∀ k : Fin n, E k (strandPerm (w.take d) k) := by
    intro d
    induction d with
    | zero => exact fun _ k => hE.refl k
    | succ d ih =>
      intro hd k
      have ihd := ih (by omega)
      obtain ⟨k₀, k₀', h₀, h₀', hE₀⟩ := h ⟨d, by omega⟩
      have hstep := strandPerm_take_succ w ⟨d, by omega⟩ k
      simp only at hstep h₀ h₀'
      rw [hstep]
      by_cases h1 : (strandPerm (w.take d) k).val = (w.get ⟨d, by omega⟩).1.val
      · have hk : k = k₀ := (strandPerm (w.take d)).injective (Fin.ext (h1.trans h₀.symm))
        have h2 : BraidGroup.adjSwap n (w.get ⟨d, by omega⟩).1 (strandPerm (w.take d) k) =
            strandPerm (w.take d) k₀' :=
          Fin.ext ((adjSwap_val_left _ h1).trans h₀'.symm)
        rw [h2, hk]
        exact hE.trans hE₀ (ihd k₀')
      · by_cases h1' : (strandPerm (w.take d) k).val = (w.get ⟨d, by omega⟩).1.val + 1
        · have hk : k = k₀' := (strandPerm (w.take d)).injective (Fin.ext (h1'.trans h₀'.symm))
          have h2 : BraidGroup.adjSwap n (w.get ⟨d, by omega⟩).1 (strandPerm (w.take d) k) =
              strandPerm (w.take d) k₀ :=
            Fin.ext ((adjSwap_val_right _ h1').trans h₀.symm)
          rw [h2, hk]
          exact hE.trans (hE.symm hE₀) (ihd k₀)
        · have h2 : BraidGroup.adjSwap n (w.get ⟨d, by omega⟩).1 (strandPerm (w.take d) k) =
              strandPerm (w.take d) k :=
            Fin.ext (adjSwap_val_other _ h1 h1')
          rw [h2]
          exact ihd k
  -- neighbouring slots are equivalent
  have hB : ∀ (a : ℕ) (ha : a + 1 < n), E ⟨a, by omega⟩ ⟨a + 1, ha⟩ := by
    intro a ha
    obtain ⟨b, hb⟩ := hw ⟨a, by omega⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hb
    obtain ⟨k₀, k₀', h₀, h₀', hE₀⟩ := h j
    rw [hj] at h₀ h₀'
    have e1 := hA j j.isLt.le k₀
    have e2 := hA j j.isLt.le k₀'
    have e3 : strandPerm (w.take j) k₀ = ⟨a, by omega⟩ := Fin.ext h₀
    have e4 : strandPerm (w.take j) k₀' = ⟨a + 1, ha⟩ := Fin.ext h₀'
    rw [e3] at e1
    rw [e4] at e2
    exact hE.trans (hE.symm e1) (hE.trans hE₀ e2)
  -- every slot is equivalent to the first one
  have hC : ∀ (a : ℕ) (ha : a < n), E ⟨0, by omega⟩ ⟨a, ha⟩ := by
    intro a
    induction a with
    | zero => exact fun _ => hE.refl _
    | succ a ih => exact fun ha => hE.trans (ih (by omega)) (hB a ha)
  exact hE.trans (hE.symm (hC k.val k.isLt)) (hC k'.val k'.isLt)

/-- **Connectivity.** The closed braid of a word in which every generator occurs, together with
one connected set for each letter that meets, at some angle of the letter, the two strands that
the letter exchanges, is connected. -/
theorem isConnected_carrier_union (hn : 0 < n) {w : List (Fin (n - 1) × Bool)}
    (hw : ∀ i : Fin (n - 1), ∃ b, (i, b) ∈ w) {m : ℕ} {f : Fin m → Fin n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h : IsClosedBraidFrom w f L)
    (J : Fin w.length → Set (EuclideanSpace ℝ (Fin 3))) (hJ : ∀ j, IsConnected (J j))
    (hJ' : ∀ j : Fin w.length,
      ∃ θ ∈ Icc (2 * Real.pi * (j / w.length)) (2 * Real.pi * ((j + 1) / w.length)),
        ∃ k k' : Fin n, (strandPerm (w.take j) k).val = (w.get j).1.val ∧
          (strandPerm (w.take j) k').val = (w.get j).1.val + 1 ∧
          cyl (strandPos w k θ) θ ∈ J j ∧ cyl (strandPos w k' θ) θ ∈ J j) :
    IsConnected (L.carrier ∪ ⋃ j, J j) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the family of the strands and of the connecting sets
  set s : Fin n ⊕ Fin w.length → Set (EuclideanSpace ℝ (Fin 3)) :=
    Sum.elim (fun k => (fun θ : ℝ => cyl (strandPos w k θ) θ) '' Icc 0 (2 * Real.pi)) J
  have hunion : L.carrier ∪ ⋃ j, J j = ⋃ a, s a := by
    rw [carrier_eq_iUnion_strandArc h, iUnion_sum]
    rfl
  rw [hunion]
  have hsymm : ∀ a b : Fin n ⊕ Fin w.length, (s a ∩ s b).Nonempty → (s b ∩ s a).Nonempty := by
    intro a b hab
    rwa [inter_comm]
  have hS : ∀ a b : Fin n ⊕ Fin w.length,
      Relation.ReflTransGen (fun a b : Fin n ⊕ Fin w.length => (s a ∩ s b).Nonempty) a b →
        Relation.ReflTransGen (fun a b : Fin n ⊕ Fin w.length => (s a ∩ s b).Nonempty) b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih
  -- the connecting set of a letter meets the two strands of the letter
  have hmeet : ∀ j : Fin w.length, ∃ k k' : Fin n,
      (strandPerm (w.take j) k).val = (w.get j).1.val ∧
        (strandPerm (w.take j) k').val = (w.get j).1.val + 1 ∧
        (s (Sum.inl k) ∩ s (Sum.inr j)).Nonempty ∧ (s (Sum.inl k') ∩ s (Sum.inr j)).Nonempty := by
    intro j
    obtain ⟨θ, hθ, k, k', h1, h2, h3, h4⟩ := hJ' j
    have hlen : (0 : ℝ) < w.length := by
      have := j.isLt
      exact_mod_cast (by omega : 0 < w.length)
    have hθ' : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      refine ⟨le_trans (by positivity) hθ.1, hθ.2.trans ?_⟩
      have : ((j : ℝ) + 1) / w.length ≤ 1 := by
        rw [div_le_one hlen]
        exact_mod_cast j.isLt
      nlinarith
    exact ⟨k, k', h1, h2, ⟨_, ⟨θ, hθ', rfl⟩, h3⟩, ⟨_, ⟨θ, hθ', rfl⟩, h4⟩⟩
  -- all strands are joined
  have hE : Equivalence fun k k' : Fin n => Relation.ReflTransGen
      (fun a b : Fin n ⊕ Fin w.length => (s a ∩ s b).Nonempty) (Sum.inl k) (Sum.inl k') :=
    ⟨fun _ => Relation.ReflTransGen.refl, fun hab => hS _ _ hab, fun hab hbc => hab.trans hbc⟩
  have hall := strand_equiv_of_letters hw hE (fun j => by
    obtain ⟨k, k', h1, h2, h3, h4⟩ := hmeet j
    exact ⟨k, k', h1, h2, (Relation.ReflTransGen.single h3).trans
      (hS _ _ (Relation.ReflTransGen.single h4))⟩)
  have hbase : ∀ a, Relation.ReflTransGen
      (fun a b : Fin n ⊕ Fin w.length => (s a ∩ s b).Nonempty) (Sum.inl ⟨0, hn⟩) a := by
    rintro (k | j)
    · exact hall _ k
    · obtain ⟨k, k', h1, h2, h3, h4⟩ := hmeet j
      exact (hall _ k).tail h3
  refine ⟨?_, IsPreconnected.iUnion_of_reflTransGen ?_
    fun a b => (hS _ _ (hbase a)).trans (hbase b)⟩
  · exact ⟨_, mem_iUnion.2 ⟨Sum.inl ⟨0, hn⟩, ⟨0, ⟨le_rfl, hpi.le⟩, rfl⟩⟩⟩
  · rintro (k | j)
    · exact (isConnected_strandArc w k).isPreconnected
    · exact (hJ j).isPreconnected

end ClosedBraid

end Braid
