/-
The resolution of the violated diagrams into a triple with the red strand first.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.LastStrandStep
import Canon.FoamCategories.Webster.Proofs.OneRed.ReversalShift

/-!
# The violated part at a red strand first

For one red strand standing left of `n` black strands, the diagrams into it that factor through
violated triples are resolved in `n` steps. Only in the last step is the red strand rightmost, at
the triple read from the right, shifted by the degree of the reversal.

## Main statements

* `FloerLinks.Webster.OneRed.isResolved_violatedPart`: the resolved violated part.
-/

noncomputable section

namespace FloerLinks.Webster.OneRed

universe u v

open Canon Canon.Stendhal
open Canon.StendhalAlgebra (e x tau)
open scoped Classical

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin 1 → I → ℕ)

/-- **At a triple with the red strand first and `n` black strands the violated part is resolved
in `n` steps, whose last is the reversed triple shifted by the reversal and whose others have the
red strand at neither end.** -/
theorem isResolved_violatedPart (l : List I) : ∀ {ν : I →₀ ℕ} (z : Triple ν 1),
    z.1 = none :: l.map some →
      IsResolved (e P lam) (StendhalAlgebra.degreePiece P lam ν) l.length
        (fun p t c => if p + 1 = l.length then t = tripleRev z ∧ c = reversalShift D lam l
          else t.1.head? ≠ some none ∧ t.1.getLast? ≠ some none)
        (fun _ : Unit => 0) (asColumn (violatedPart P lam z)) := by
  induction l using List.reverseRecOn with
  | nil =>
    intro ν z hz
    have hK : violatedPart P lam z = {0} := by
      refine Set.ext fun r => ⟨fun hr => ?_, fun hr => ?_⟩
      · have h := AddsLastStrand.mem_span_violated hr.2
        rw [Set.eq_empty_of_forall_notMem (s := {y | ∃ u b, Triple.IsViolated u ∧
          y = e P lam u * b}) fun y hy => ?_, Ideal.span_empty] at h
        · exact h
        · obtain ⟨u, b, ⟨i, m, hm⟩, -⟩ := hy
          have hc := u.redCount_eq
          have hl := u.length_eq
          have hzl := z.length_eq
          simp [hz] at hzl
          simp [hm, hzl] at hl
          simp [hm, hl, redCount] at hc
      · rw [Set.mem_singleton_iff.1 hr]
        exact ⟨mul_zero _, map_zero _⟩
    rw [hK]
    exact Set.ext fun v => ⟨fun hv => funext fun _ => hv, fun hv => congrFun hv ()⟩
  | append_singleton l j ih =>
    intro ν z hz
    let μ : I →₀ ℕ := Multiset.toFinsupp (l : Multiset I)
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Triple μ 1, z₀.1 = none :: l.map some :=
      ⟨⟨none :: l.map some, by
        rw [Multiset.replicate_one, ← Multiset.cons_coe, add_comm, Multiset.singleton_add]
        simp [μ, ← Multiset.map_coe]⟩, rfl⟩
    obtain rfl : ν = μ + Finsupp.single j 1 := by
      refine Finsupp.orderIsoMultiset.injective
        (Multiset.map_injective (Option.some_injective I) ?_)
      change Multiset.map some (Finsupp.toMultiset ν) = Multiset.map some (Finsupp.toMultiset _)
      have h := z.2
      rw [hz, Multiset.replicate_one, ← Multiset.cons_coe, add_comm,
        Multiset.singleton_add] at h
      refine ((Multiset.cons_inj_right none).1 h).symm.trans ?_
      simp [μ, map_add, ← Multiset.coe_add]
    obtain rfl : (lastStrand lam μ j).extend z₀ = z :=
      Triple.ext (by rw [AddsLastStrand.extend_val, hz₀, hz]; simp)
    have hne : ∀ w : Triple μ 1, w.1 ≠ [] := fun w hw => by
      have := w.length_eq
      simp [hw] at this
    have hrev : ∀ w : Triple μ 1, w = tripleRev z₀ →
        consTriple j w = tripleRev ((lastStrand lam μ j).extend z₀) := by
      rintro w rfl
      refine Triple.ext ?_
      rw [consTriple_val]
      show some j :: z₀.1.reverse = ((lastStrand lam μ j).extend z₀).1.reverse
      simp [AddsLastStrand.extend_val]
    have hlastz : l ≠ [] → z₀.1.getLast? ≠ some none := fun hl h => by
      obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
      rw [hz₀, List.map_cons, List.getLast?_cons_cons] at h
      obtain ⟨i, -, hi⟩ := List.mem_map.1 (List.mem_of_getLast? h : none ∈ (a :: l').map some)
      exact Option.some_ne_none i hi
    have hconsLast : ∀ w : Triple μ 1, w.1.getLast? ≠ some none →
        (consTriple j w).1.getLast? ≠ some none := fun w hw => by
      obtain ⟨q, m, hm⟩ := List.exists_cons_of_ne_nil (hne w)
      rw [consTriple_val, hm, List.getLast?_cons_cons, ← hm]
      exact hw
    rw [List.length_append, List.length_singleton]
    refine (isResolved_violatedPart_extend (j := j) (ih z₀ hz₀)).imp fun p hp t c h => ?_
    have hδ : reversalShift D lam (l ++ [j]) = reversalShift D lam l +
        D.d j * QuantumGroup.HighestWeightTensor.strandWeight D lam z₀.1 j := by
      rw [reversalShift_append_singleton, hz₀, mul_strandWeight_eq]
    rcases h with ⟨s, hs, rfl, hS⟩ | ⟨rfl, rfl, rfl⟩ | ⟨q, s, rfl, rfl, hS⟩
    · rw [if_neg (by omega)]
      refine ⟨?_, by rw [AddsLastStrand.getLast?_extend]; simp⟩
      rw [AddsLastStrand.extend_val, List.head?_append_of_ne_nil _ (hne _)]
      split_ifs at hS with hp'
      · obtain ⟨rfl, -⟩ := hS
        rw [show (tripleRev z₀).1 = z₀.1.reverse from rfl, List.head?_reverse]
        exact hlastz (List.ne_nil_of_length_pos (by omega))
      · exact hS.1
    · rcases l.eq_nil_or_concat with rfl | ⟨l', a, rfl⟩
      · rw [if_pos (by simp), hδ]
        refine ⟨hrev _ (Triple.ext ?_), by simp [reversalShift]⟩
        show z₀.1 = z₀.1.reverse
        simp [hz₀]
      · rw [if_neg (by simp)]
        exact ⟨by simp, hconsLast _ (hlastz (by simp))⟩
    · split_ifs at hS with hq
      · obtain ⟨rfl, hc⟩ := hS
        rw [if_pos (by omega), hδ, ← hc]
        exact ⟨hrev _ rfl, by abel⟩
      · rw [if_neg (by omega)]
        exact ⟨by simp, hconsLast _ hS.2⟩

end FloerLinks.Webster.OneRed

end
