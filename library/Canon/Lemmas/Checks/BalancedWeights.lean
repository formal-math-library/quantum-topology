import Canon.Surface.IdealTriangulation.Balanced
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Balanced weights are intersection numbers of closed curves

On a surface without boundary with an ideal triangulation, an integer weight on the edges is
balanced exactly when there is a homology class of the surface modulo two whose intersection number
with each edge is the weight of the edge modulo two. Such a class is represented by finitely many
closed curves that cross the edges transversally, so the statement proved here is that the balanced
weights are, modulo two, the numbers of crossings of such curves with the edges.
-/

open Equiv Function

namespace Checks.BalancedWeights

/-- Two fixed-point free involutions of a finite set exchange the two colours of some colouring
of the set. -/
theorem exists_set_of_involutions {O : Type*} [Finite O] {τ ρ : Perm O} (hτ : τ * τ = 1)
    (hρ : ρ * ρ = 1) (hτ' : ∀ s, τ s ≠ s) (hρ' : ∀ s, ρ s ≠ s) :
    ∃ J : Set O, ∀ s, (τ s ∈ J ↔ s ∉ J) ∧ (ρ s ∈ J ↔ s ∉ J) := by
  have hτi : τ⁻¹ = τ := inv_eq_of_mul_eq_one_left hτ
  have hρi : ρ⁻¹ = ρ := inv_eq_of_mul_eq_one_left hρ
  have hconj : τ * (ρ * τ) * τ⁻¹ = (ρ * τ)⁻¹ := by
    rw [mul_inv_rev, hτi, hρi, mul_assoc, mul_assoc, hτ, mul_one]
  have hpow : ∀ (l : ℤ) (s : O), ((ρ * τ) ^ (-l)) (τ s) = τ (((ρ * τ) ^ l) s) := fun l s => by
    rw [zpow_neg, ← inv_zpow, ← hconj, conj_zpow]
    simp
  -- an orbit of `ρ * τ` does not contain a point together with its image under `τ`
  have hne : ∀ s, ¬ Perm.SameCycle (ρ * τ) s (τ s) := by
    rintro s ⟨m, hm⟩
    obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' m
    · refine hτ' (((ρ * τ) ^ l) s) ?_
      rw [← hpow, ← hm, ← Perm.mul_apply, ← zpow_add]
      congr 2
      ring
    · refine hρ' (τ (((ρ * τ) ^ l) s)) ?_
      rw [← Perm.mul_apply, ← hpow, ← hm, ← Perm.mul_apply, ← Perm.mul_apply, ← zpow_add,
        ← zpow_one_add]
      congr 2
      ring
  have hττ : ∀ s, τ (τ s) = s := fun s => by rw [← Perm.mul_apply, hτ, Perm.one_apply]
  have hρρ : ∀ s, ρ (ρ s) = s := fun s => by rw [← Perm.mul_apply, hρ, Perm.one_apply]
  obtain ⟨m, ⟨c⟩⟩ := Finite.exists_equiv_fin (Quotient (Perm.SameCycle.setoid (ρ * τ)))
  let d : O → Fin m := fun s => c ⟦s⟧
  have hd : ∀ s t, d s = d t ↔ Perm.SameCycle (ρ * τ) s t := fun s t =>
    c.injective.eq_iff.trans Quotient.eq
  have hd1 : ∀ s, d s ≠ d (τ s) := fun s h => hne s ((hd _ _).1 h)
  have hd2 : ∀ s, d (ρ s) = d (τ s) := fun s => ((hd _ _).2 ⟨1, by simp [hττ]⟩).symm
  have hd3 : ∀ s, d (τ (ρ s)) = d s := fun s => (hd _ _).2 ⟨1, by simp [hττ, hρρ]⟩
  refine ⟨{s | d s < d (τ s)}, fun s => ⟨?_, ?_⟩⟩
  · simp only [Set.mem_ofPred_eq, hττ, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hd1 s).symm⟩
  · simp only [Set.mem_ofPred_eq, hd2, hd3, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hd1 s).symm⟩

universe u

variable {F : Type u} {E : Type*}

/-- **Balanced weights are the intersection numbers of closed curves.** Let the sides of finitely
many triangles be labelled by edges so that each edge is the label of exactly two sides, as for an
ideal triangulation of a surface without boundary. A finite family of closed curves on this
surface that cross the edges transversally consists of arcs in the triangles: `I` is the set of
arcs, the arc `i` runs in one triangle from its side `enter i` to its side `leave i`, and there it
crosses the edge and is continued by the arc `next i` of the triangle on the other side of the
edge. A weight is balanced exactly when, modulo two, its values are the numbers of times that the
curves of some such family cross the edges. -/
theorem mem_balancedExponents_iff_exists_curves [Finite F] {side : F → Fin 3 → E}
    (hside : ∀ e, {s : F × Fin 3 | side s.1 s.2 = e}.ncard = 2) (k : E → ℤ) :
    k ∈ Surface.balancedExponents side ↔
      ∃ (I : Type u) (_ : Finite I) (next : Perm I) (enter leave : I → F × Fin 3),
        (∀ i, (enter i).1 = (leave i).1 ∧ enter (next i) ≠ leave i ∧
          side (enter (next i)).1 (enter (next i)).2 = side (leave i).1 (leave i).2) ∧
        ∀ e, k e ≡ {i | side (leave i).1 (leave i).2 = e}.ncard [ZMOD 2] := by
  classical
  -- the other side with the same label
  have hpartner : ∀ s : F × Fin 3, ∃ t, t ≠ s ∧ side t.1 t.2 = side s.1 s.2 ∧
      ∀ t', t' ≠ s → side t'.1 t'.2 = side s.1 s.2 → t' = t := fun s => by
    obtain ⟨x, y, hxy, h⟩ := Set.ncard_eq_two.1 (hside (side s.1 s.2))
    have hmem : ∀ t : F × Fin 3, side t.1 t.2 = side s.1 s.2 ↔ t = x ∨ t = y := fun t => by
      simpa using Set.ext_iff.1 h t
    rcases (hmem s).1 rfl with rfl | rfl
    · exact ⟨y, hxy.symm, (hmem y).2 (.inr rfl), fun t ht h => ((hmem t).1 h).resolve_left ht⟩
    · exact ⟨x, hxy, (hmem x).2 (.inl rfl), fun t ht h => ((hmem t).1 h).resolve_right ht⟩
  choose ρ hρ1 hρ2 hρ3 using hpartner
  have hρρ : ∀ s, ρ (ρ s) = s := fun s => (hρ3 (ρ s) s (hρ1 s).symm (hρ2 s).symm).symm
  constructor
  · intro hk
    -- in a triangle with a side of odd weight there is exactly one other side of odd weight
    have hother : ∀ s : F × Fin 3, Odd (k (side s.1 s.2)) →
        ∃ j, j ≠ s.2 ∧ Odd (k (side s.1 j)) ∧ ∀ j', j' ≠ s.2 → Odd (k (side s.1 j')) → j' = j := by
      rintro ⟨f, j⟩ hj
      have hBool : ∀ c : Fin 3 → Bool, (c 0 ^^ c 1 ^^ c 2) = false → ∀ j, c j = true →
          ∃ j', j' ≠ j ∧ c j' = true ∧ ∀ j'', j'' ≠ j → c j'' = true → j'' = j' := by decide
      have hf := hk f
      simpa using hBool (fun j => decide (Odd (k (side f j)))) (by
        rw [add_assoc, Int.even_add, Int.even_add] at hf
        simp only [← Int.not_even_iff_odd]
        by_cases h0 : Even (k (side f 0)) <;> by_cases h1 : Even (k (side f 1)) <;>
          by_cases h2 : Even (k (side f 2)) <;> simp_all) j (by simpa using hj)
    choose! τ hτ1 hτ2 hτ3 using hother
    let O := {s : F × Fin 3 // Odd (k (side s.1 s.2))}
    let τ' : O → O := fun s => ⟨(s.1.1, τ s.1), hτ2 s.1 s.2⟩
    let ρ' : O → O := fun s => ⟨ρ s.1, by rw [hρ2]; exact s.2⟩
    have hτ : Involutive τ' := fun s => Subtype.ext (Prod.ext rfl
      (hτ3 (s.1.1, τ s.1) (hτ2 s.1 s.2) s.1.2 (hτ1 s.1 s.2).symm s.2).symm)
    have hρ : Involutive ρ' := fun s => Subtype.ext (hρρ s.1)
    obtain ⟨J, hJ⟩ := exists_set_of_involutions (τ := hτ.toPerm) (ρ := hρ.toPerm)
      (Perm.ext hτ) (Perm.ext hρ) (fun s h => hτ1 s.1 s.2 (congrArg (fun t => t.1.2) h))
      (fun s h => hρ1 s.1 (congrArg Subtype.val h))
    refine ⟨J, inferInstance, (hρ.toPerm * hτ.toPerm).subtypePerm fun s => ?_, fun i => i.1.1,
      fun i => (τ' i.1).1, fun i => ⟨rfl, hρ1 _, hρ2 _⟩, fun e => ?_⟩
    · rw [Perm.mul_apply, (hJ _).2, (hJ _).1, not_not]
    · rcases Int.even_or_odd (k e) with he | he
      · have h : {i : J | side (τ' i.1).1.1 (τ' i.1).1.2 = e} = ∅ :=
          Set.eq_empty_of_forall_notMem fun i hi => Int.not_odd_iff_even.2 he (hi ▸ (τ' i.1).2)
        rw [h, Set.ncard_empty]
        exact Int.even_iff.1 he
      · -- of the two sides of an edge of odd weight, one is the end of an arc, the other a start
        obtain ⟨s, hs, hsJ⟩ : ∃ s : O, side s.1.1 s.1.2 = e ∧ s ∉ J := by
          obtain ⟨s, rfl⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hside e]; exact two_ne_zero)
          by_cases h : (⟨s, he⟩ : O) ∈ J
          · exact ⟨ρ' ⟨s, he⟩, hρ2 s, fun h' => (hJ ⟨s, he⟩).2.1 h' h⟩
          · exact ⟨⟨s, he⟩, rfl, h⟩
        have h : {i : J | side (τ' i.1).1.1 (τ' i.1).1.2 = e} = {⟨τ' s, (hJ s).1.2 hsJ⟩} := by
          refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun i hi => Subtype.ext ?_⟩
          · rw [Set.mem_ofPred_eq, hτ s, hs]
          · rw [← hτ i.1]
            refine congrArg τ' (by_contra fun h => (hJ i.1).1.1 ?_ i.2)
            have h' : τ' i.1 = ρ' s := Subtype.ext (hρ3 s.1 _ (fun h' => h (Subtype.ext h'))
              (Eq.trans hi hs.symm))
            change τ' i.1 ∈ J
            rw [h']
            exact (hJ s).2.2 hsJ
        rw [h, Set.ncard_singleton]
        exact Int.odd_iff.1 he
  · rintro ⟨I, hI, next, enter, leave, h, hcross⟩ f
    have := Fintype.ofFinite I
    have hcard : ∀ p : I → Prop, {i | p i}.ncard = ∑ i, if p i then 1 else 0 := fun p => by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
    -- the next arc starts at the partner of the side where the arc ends
    have hnext : ∀ i, enter (next i) = ρ (leave i) := fun i => hρ3 _ _ (h i).2.1 (h i).2.2
    -- the crossings of an edge are the ends of arcs on one of its two sides
    have hends : ∀ s : F × Fin 3, {i | side (leave i).1 (leave i).2 = side s.1 s.2}.ncard =
        {i | leave i = s}.ncard + {i | enter i = s}.ncard := fun s => by
      have h1 : {i | enter i = s} = next '' {i | leave i = ρ s} := by
        ext i
        obtain ⟨i, rfl⟩ := next.surjective i
        simp only [Set.mem_ofPred_eq, next.injective.mem_set_image, hnext]
        exact ⟨fun h => by rw [← h, hρρ], fun h => by rw [h, hρρ]⟩
      rw [h1, Set.ncard_image_of_injective _ next.injective, ← Set.ncard_union_eq]
      · congr 1
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        refine ⟨fun h => or_iff_not_imp_left.2 fun h' => hρ3 _ _ h' h, ?_⟩
        rintro (h | h)
        · rw [h]
        · rw [h, hρ2]
      · exact Set.disjoint_left.2 fun i h h' => hρ1 s (h'.symm.trans h)
    have hsum : ∀ q : I → F × Fin 3, ∑ j : Fin 3, {i | q i = (f, j)}.ncard =
        {i | (q i).1 = f}.ncard := fun q => by
      simp only [hcard]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Prod.ext_iff, ite_and]
      split_ifs <;> simp
    have htotal : ∑ j : Fin 3, {i | side (leave i).1 (leave i).2 = side f j}.ncard =
        2 * {i | (leave i).1 = f}.ncard := by
      rw [Finset.sum_congr rfl fun j _ => hends (f, j), Finset.sum_add_distrib, hsum, hsum, two_mul]
      simp only [(h _).1]
    have hmod := ((hcross (side f 0)).add (hcross (side f 1))).add (hcross (side f 2))
    rw [Int.even_iff, hmod, ← Nat.cast_add, ← Nat.cast_add, ← Fin.sum_univ_three
      (fun j => {i | side (leave i).1 (leave i).2 = side f j}.ncard), htotal]
    simp

end Checks.BalancedWeights
