/-
Induction along a ribbon movie of plane diagrams.
-/
import Canon.Lemmas.Grid.Concordance.MovieIncrements

/-!
# Induction along a ribbon movie

In a movie between knot diagrams without deaths and of Euler characteristic `0` every saddle
joins two components, and there are as many births as saddles.  So a property of a level with
one distinguished component and the numbers of the births and of the saddles so far, carried by
chains, births and joins, holds at the end with both numbers equal and at most the number of
saddle steps.

## Main results

* `Diagram.PlaneMovie.ribbon_induction`: the induction.
-/

open Finset Function

namespace Diagram

namespace PlaneMovie

/-- A step that is no death does not lose more components than its Euler characteristic says,
and a step with equality has no saddle that splits. -/
private theorem le_components {X Y : PlaneLevel} (s : PlaneStep X Y)
    (hs : ∀ a, ∃ b, s.Rel a b) :
    (X.1 : ℤ) + s.euler ≤ Y.1 := by
  cases s with
  | chain h => simp [PlaneStep.euler]
  | birth j₀ x r h₀ h h₁ => simp [PlaneStep.euler]
  | death j₀ x r h₀ h h₁ =>
    obtain ⟨b, hb⟩ := hs j₀
    exact absurd hb.symm (Fin.succAbove_ne j₀ b)
  | saddle x r h₀ h h₁ =>
    simp only [PlaneStep.euler]
    rcases PlaneDiagram.IsSaddleIn.sharesBranchOff_eq_or h with ⟨e, -⟩ | ⟨e, -⟩ <;> omega

/-- **Induction along a ribbon movie.**  A property of a level, one of its components and two
numbers that is carried by chains, by births, which raise the first number, and by saddles that
join two components, the second of which is not the distinguished one and which raise the second
number, holds at the end with equal numbers, at most the number of saddle steps.  That there is no death
is said as: every component of a level goes on to the next. -/
theorem ribbon_induction (M : PlaneMovie) (hdeath : ∀ i a, ∃ b, (M.step i).Rel a b)
    (heuler : M.euler = 0) (P : (X : PlaneLevel) → Fin X.1 → ℕ → ℕ → Prop)
    (chain : ∀ {n} {D D' : PlaneDiagram n}, D.NumberedEquivalentWithin Set.univ D' →
      ∀ (r : Fin n) (b s : ℕ), P ⟨n, D⟩ r b s → P ⟨n, D'⟩ r b s)
    (birth : ∀ {n} {D : PlaneDiagram n} {D' : PlaneDiagram (n + 1)} {j₀ : Fin (n + 1)} {x ρ},
      D.IsBirthIn D' j₀ x ρ → ∀ (r : Fin n) (b s : ℕ),
      P ⟨n, D⟩ r b s → P ⟨n + 1, D'⟩ (j₀.succAbove r) (b + 1) s)
    (join : ∀ {n} {D : PlaneDiagram (n + 1)} {D' : PlaneDiagram n} {x ρ},
      D.IsSaddleIn D' x ρ ∨ D'.IsSaddleIn D x ρ →
      ∀ (π : Fin (n + 1) → Fin n), Surjective π →
      (∀ i j, D.SharesBranchOff D' x ρ i j ↔ π i = j) →
      ∀ (r p q : Fin (n + 1)) (b s : ℕ), p ≠ q → π p = π q → q ≠ r →
      P ⟨n + 1, D⟩ r b s → P ⟨n, D'⟩ (π r) b (s + 1))
    {D₀ D₁ : PlaneDiagram 1} (h0 : M.level 0 = ⟨1, D₀⟩)
    (hN : M.level (Fin.last M.length) = ⟨1, D₁⟩) (h : P ⟨1, D₀⟩ 0 0 0) :
    ∃ s ≤ Nat.card {i // (M.step i).euler = -1}, P ⟨1, D₁⟩ 0 s s := by
  classical
  let g : Fin (M.length + 1) → ℤ := fun i => (M.level i).1
  have hg0 : g 0 = 1 := congrArg Nat.cast (congrArg Sigma.fst h0)
  have hgN : g (Fin.last M.length) = 1 := congrArg Nat.cast (congrArg Sigma.fst hN)
  -- no step has room to spare
  have htight : ∀ i : Fin M.length, g i.succ = g i.castSucc + (M.step i).euler := by
    have h1 : ∀ i : Fin M.length, 0 ≤ g i.succ - g i.castSucc - (M.step i).euler := fun i => by
      have := le_components (M.step i) (hdeath i)
      simp only [g]
      omega
    have h2 : ∑ i : Fin M.length, (g i.succ - g i.castSucc - (M.step i).euler) = 0 := by
      have ha := Fin.sum_univ_succ g
      have hb := Fin.sum_univ_castSucc g
      simp only [Finset.sum_sub_distrib]
      have hc : ∑ i, (M.step i).euler = 0 := heuler
      omega
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h1 j).1 h2 i (mem_univ i)
    omega
  -- what is carried along the movie
  let Inv : Fin (M.length + 1) → Prop := fun k => ∃ r b s, P (M.level k) r b s ∧
    g k = 1 + (b : ℤ) - s ∧
      s ≤ ∑ i : Fin M.length, if i.castSucc < k then (if (M.step i).euler = -1 then 1 else 0) else 0
  suffices hall : ∀ k, Inv k by
    obtain ⟨r, b, s, hP, hn, hs⟩ := hall (Fin.last M.length)
    obtain rfl : b = s := by omega
    refine ⟨b, hs.trans_eq ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ => if_pos (Fin.castSucc_lt_last i)
    · revert r
      rw [hN]
      intro r hP
      rwa [Subsingleton.elim r 0] at hP
  intro k
  induction k using Fin.induction with
  | zero =>
    have key : ∀ X : PlaneLevel, X = ⟨1, D₀⟩ → ∃ r, P X r 0 0 := by
      rintro _ rfl
      exact ⟨0, h⟩
    obtain ⟨r, hr⟩ := key _ h0
    exact ⟨r, 0, 0, hr, by simpa using hg0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨r, b, s, hP, hn, hs⟩ := ih
    have hsum : (∑ i : Fin M.length, if i.castSucc < k.succ then (if (M.step i).euler = -1 then 1 else 0) else 0) =
        (∑ i : Fin M.length, if i.castSucc < k.castSucc then (if (M.step i).euler = -1 then 1 else 0) else 0) +
          (if (M.step k).euler = -1 then 1 else 0) := by
      rw [← Finset.sum_ite_eq_of_mem' univ k (fun i => if (M.step i).euler = -1 then 1 else 0) (mem_univ k),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
      split_ifs <;> omega
    have step : ∀ (X Y : PlaneLevel) (st : PlaneStep X Y) (r : Fin X.1), (∀ a, ∃ b, st.Rel a b) →
        (Y.1 : ℤ) = X.1 + st.euler → P X r b s →
        ∃ r' b' s', P Y r' b' s' ∧ (b' : ℤ) - s' = b - s + st.euler ∧
          s' = s + if st.euler = -1 then 1 else 0 := by
      intro X Y st r hd hY hX
      cases st with
      | chain h => exact ⟨r, b, s, chain h r b s hX, by simp [PlaneStep.euler],
          by simp [PlaneStep.euler]⟩
      | birth j₀ x ρ h₀ hb h₁ =>
        refine ⟨j₀.succAbove r, b + 1, s, chain h₁ _ _ _ (birth hb r b s (chain h₀ _ _ _ hX)),
          ?_, by simp [PlaneStep.euler]⟩
        simp only [PlaneStep.euler]
        push_cast
        ring
      | death j₀ x ρ h₀ hb h₁ =>
        obtain ⟨c, hc⟩ := hd j₀
        exact absurd hc.symm (Fin.succAbove_ne j₀ c)
      | @saddle n n' D₀ D D' D₁ x ρ h₀ hsad h₁ =>
        rcases PlaneDiagram.IsSaddleIn.sharesBranchOff_eq_or hsad with
          ⟨rfl, π, hπ, hiff⟩ | ⟨rfl, -⟩
        · obtain ⟨p, q, hpq, he⟩ := Fintype.exists_ne_map_eq_of_card_lt π (by simp)
          have hj : P ⟨n', D'⟩ (π r) b (s + 1) := by
            by_cases hq : q = r
            · exact join hsad π hπ hiff r q p b s hpq.symm he.symm (hq ▸ hpq)
                (chain h₀ _ _ _ hX)
            · exact join hsad π hπ hiff r p q b s hpq he hq (chain h₀ _ _ _ hX)
          refine ⟨π r, b, s + 1, chain h₁ _ _ _ hj, ?_, by simp [PlaneStep.euler]⟩
          simp only [PlaneStep.euler]
          push_cast
          ring
        · simp only [PlaneStep.euler] at hY
          omega
    obtain ⟨r', b', s', hP', hbs, hs'⟩ := step _ _ (M.step k) r (hdeath k) (htight k) hP
    refine ⟨r', b', s', hP', ?_, by omega⟩
    rw [htight k]
    omega

end PlaneMovie

end Diagram
