import Canon.Lemmas.BordismPresentation.StringNet.Forest.Contract
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Keys from the stops of edges

Finitely many stops on numbered intervals cut them into parts.  A leg at a stop looks back along
its interval when it is positive and forward when it is negative; its key is the part it looks
at, named by its first stop, or by the end of the interval if no stop closes it.  Taking a stop
away joins the two parts next to it and changes no other key.

## Main definitions and results

* `BordismPresentation.StringNets.stopKey`: the key of a leg.
* `BordismPresentation.StringNets.stopKey_diff_singleton`: the keys without one stop.
-/

namespace BordismPresentation.StringNets

open Set

universe u

/-- A stop: the number of an interval and a time. -/
abbrev Stop : Type :=
  ℕ × ℝ

/-- The key of a part of an interval: its first stop, or the end of the interval it contains. -/
abbrev PartKey : Type :=
  Stop ⊕ (ℕ × Bool)

/-- The stops on the interval of `p` before `p`. -/
def stopsBefore (T : Set Stop) (p : Stop) : Set ℝ :=
  {σ | σ < p.2 ∧ (p.1, σ) ∈ T}

open Classical in
/-- The key of a positive (`true`) or negative leg at a stop. -/
noncomputable def stopKey (T : Set Stop) (p : Stop) : Bool → PartKey
  | true => if (stopsBefore T p).Nonempty then .inl (p.1, sSup (stopsBefore T p))
      else .inr (p.1, true)
  | false => if ∃ σ, p.2 < σ ∧ (p.1, σ) ∈ T then .inl p else .inr (p.1, false)

variable {T T' : Set Stop} {p q : Stop}

/-- There are finitely many stops before a stop. -/
theorem stopsBefore_finite (hT : T.Finite) : (stopsBefore T p).Finite :=
  (hT.image Prod.snd).subset fun σ hσ => ⟨(p.1, σ), hσ.2, rfl⟩

/-- The last stop before a stop is one of them. -/
theorem sSup_stopsBefore_mem (hT : T.Finite) (h : (stopsBefore T p).Nonempty) :
    sSup (stopsBefore T p) ∈ stopsBefore T p :=
  h.csSup_mem (stopsBefore_finite hT)

/-- A stop before a stop is at most the last one. -/
theorem le_sSup_stopsBefore (hT : T.Finite) {σ : ℝ} (h : σ ∈ stopsBefore T p) :
    σ ≤ sSup (stopsBefore T p) :=
  le_csSup (stopsBefore_finite hT).bddAbove h

/-- More stops change no key of a leg when they lie beyond the part it looks at. -/
theorem stopKey_congr (hT : T.Finite) (hsub : T' ⊆ T) {b : Bool}
    (hb : b = true → ∀ σ ∈ stopsBefore T p, ∃ ρ ∈ stopsBefore T' p, σ ≤ ρ)
    (hf : b = false → ∀ σ, p.2 < σ → (p.1, σ) ∈ T → ∃ ρ, p.2 < ρ ∧ (p.1, ρ) ∈ T') :
    stopKey T' p b = stopKey T p b := by
  cases b
  · by_cases h : ∃ σ, p.2 < σ ∧ (p.1, σ) ∈ T
    · obtain ⟨σ, h1, h2⟩ := h
      rw [stopKey, stopKey, if_pos (hf rfl σ h1 h2), if_pos ⟨σ, h1, h2⟩]
    · rw [stopKey, stopKey, if_neg h, if_neg fun ⟨σ, h1, h2⟩ => h ⟨σ, h1, hsub h2⟩]
  · have hs : stopsBefore T' p ⊆ stopsBefore T p := fun σ hσ => ⟨hσ.1, hsub hσ.2⟩
    by_cases h : (stopsBefore T p).Nonempty
    · obtain ⟨ρ, hρ, hle⟩ := hb rfl _ (sSup_stopsBefore_mem hT h)
      rw [stopKey, stopKey, if_pos h, if_pos ⟨ρ, hρ⟩]
      have h' : (stopsBefore T' p).Nonempty := ⟨ρ, hρ⟩
      have hT' := hT.subset hsub
      rw [le_antisymm (csSup_le_csSup (stopsBefore_finite hT).bddAbove h' hs)
        (hle.trans (le_sSup_stopsBefore hT' hρ))]
    · rw [stopKey, stopKey, if_neg h, if_neg fun h' => h (h'.mono hs)]

/-- The map of keys when the stop `p` is taken away. -/
noncomputable def joinKey (T : Set Stop) (p : Stop) : PartKey → PartKey :=
  open Classical in
  if ∃ σ, p.2 < σ ∧ (p.1, σ) ∈ T then Function.update id (.inl p) (stopKey T p true)
  else if (stopsBefore T p).Nonempty then Function.update id (stopKey T p true) (.inr (p.1, false))
  else id

/-- Ends of intervals keep their keys. -/
theorem joinKey_inr (x : ℕ × Bool) : joinKey T p (.inr x) = .inr x := by
  unfold joinKey
  split_ifs with h h'
  · exact Function.update_of_ne Sum.inr_ne_inl _ _
  · simp only [stopKey, if_pos h']
    exact Function.update_of_ne Sum.inr_ne_inl _ _
  · rfl

/-- Taking away a stop that is not alone on its interval identifies its two keys and no others. -/
theorem joins_joinKey (hT : T.Finite) (hq : q ∈ T) (hq1 : q.1 = p.1) (hqp : q ≠ p)
    (s : Set PartKey) (b : Bool) :
    LetterPairing.Joins (joinKey T p) s (stopKey T p b) (stopKey T p (!b)) := by
  suffices key : stopKey T p true ≠ stopKey T p false ∧
      joinKey T p (stopKey T p true) = joinKey T p (stopKey T p false) ∧
      ∀ i j, joinKey T p i = joinKey T p j → i = j ∨
        (i = stopKey T p true ∨ i = stopKey T p false) ∧
          (j = stopKey T p true ∨ j = stopKey T p false) by
    obtain ⟨h1, h2, h3⟩ := key
    cases b
    · exact ⟨h1.symm, h2.symm, fun i _ j _ e => by rcases h3 i j e with h | h <;> tauto⟩
    · exact ⟨h1, h2, fun i _ j _ e => h3 i j e⟩
  have hne : stopKey T p true ≠ stopKey T p false := by
    simp only [stopKey]
    split_ifs with h1 h2 <;> simp
    intro e
    exact (sSup_stopsBefore_mem hT h1).1.ne (congrArg Prod.snd e)
  have upd : ∀ (A B : PartKey), A ≠ B → ∀ i j, Function.update id A B i = Function.update id A B j →
      i = j ∨ (i = A ∨ i = B) ∧ (j = A ∨ j = B) := by
    intro A B _ i j e
    simp only [Function.update_apply, id_eq] at e
    split_ifs at e with h h' <;> simp_all
  by_cases hn : ∃ σ, p.2 < σ ∧ (p.1, σ) ∈ T
  · have hB : stopKey T p false = .inl p := by simp [stopKey, hn]
    simp only [joinKey, if_pos hn, hB] at hne ⊢
    refine ⟨hne, by simp [hne], fun i j e => ?_⟩
    rcases upd _ _ hne.symm i j e with h | h <;> tauto
  · have hP : (stopsBefore T p).Nonempty := by
      refine ⟨q.2, ?_, by rw [← hq1]; exact hq⟩
      rcases lt_trichotomy q.2 p.2 with h | h | h
      · exact h
      · exact absurd (Prod.ext hq1 h) hqp
      · exact absurd ⟨q.2, h, by rw [← hq1]; exact hq⟩ hn
    have hB : stopKey T p false = .inr (p.1, false) := by simp [stopKey, hn]
    simp only [joinKey, if_neg hn, if_pos hP, hB] at hne ⊢
    refine ⟨hne, by simp [hne.symm], fun i j e => ?_⟩
    exact upd _ _ hne i j e

/-- **The keys without one stop.** -/
theorem stopKey_diff_singleton (hT : T.Finite) (hp : p ∈ T) (hq : q ∈ T) (hqp : q ≠ p) (b : Bool) :
    stopKey (T \ {p}) q b = joinKey T p (stopKey T q b) := by
  obtain ⟨e, τ⟩ := p
  obtain ⟨e', t⟩ := q
  have mem : ∀ {σ : ℝ} {i : ℕ}, (i, σ) ∈ T \ {(e, τ)} ↔ (i, σ) ∈ T ∧ ¬ (i = e ∧ σ = τ) := by
    simp
  have hjoin : ∀ σ, (e' ≠ e ∨ σ ≠ τ) → ((∃ ρ, τ < ρ ∧ (e, ρ) ∈ T) ∨ (stopsBefore T (e, τ)).Nonempty
      → e' ≠ e ∨ σ ≠ sSup (stopsBefore T (e, τ)) ∨ ∃ ρ, τ < ρ ∧ (e, ρ) ∈ T) →
      joinKey T (e, τ) (.inl (e', σ)) = .inl (e', σ) := by
    intro σ h1 h2
    unfold joinKey
    split_ifs with hn hP
    · refine Function.update_of_ne ?_ _ _
      simp only [ne_eq, Sum.inl.injEq, Prod.mk.injEq]
      tauto
    · refine Function.update_of_ne ?_ _ _
      simp only [stopKey, if_pos hP, ne_eq, Sum.inl.injEq, Prod.mk.injEq]
      rcases h2 (.inr hP) with h | h | h <;> tauto
    · rfl
  by_cases he : e' = e
  swap
  · have hset : ∀ σ, (e', σ) ∈ T \ {(e, τ)} ↔ (e', σ) ∈ T := fun σ => by simp [he]
    cases b
    · by_cases h : ∃ σ, t < σ ∧ (e', σ) ∈ T
      · rw [stopKey, stopKey, if_pos h, if_pos (by simpa only [hset] using h)]
        exact (hjoin t (.inl he) fun _ => .inl he).symm
      · rw [stopKey, stopKey, if_neg h, if_neg (by simpa only [hset] using h)]
        exact (joinKey_inr _).symm
    · have hs : stopsBefore (T \ {(e, τ)}) (e', t) = stopsBefore T (e', t) := by
        ext σ; simp [stopsBefore, he]
      by_cases h : (stopsBefore T (e', t)).Nonempty
      · rw [stopKey, stopKey, if_pos h, if_pos (by rwa [hs]), hs]
        exact (hjoin _ (.inl he) fun _ => .inl he).symm
      · rw [stopKey, stopKey, if_neg h, if_neg (by rwa [hs])]
        exact (joinKey_inr _).symm
  subst he
  have htτ : t ≠ τ := fun h => hqp (by rw [h])
  cases b
  · by_cases h : ∃ σ, t < σ ∧ (e', σ) ∈ T
    · by_cases h' : ∃ σ, t < σ ∧ (e', σ) ∈ T \ {(e', τ)}
      · simp only [stopKey, if_pos h, if_pos h']
        refine (hjoin t (.inr htτ) fun _ => ?_).symm
        obtain ⟨σ, hσ, hσT⟩ := h'
        rw [mem] at hσT
        rcases lt_trichotomy σ τ with hlt | heq | hgt
        · refine .inr (.inl fun e1 => ?_)
          have := le_sSup_stopsBefore (p := (e', τ)) hT ⟨hlt, hσT.1⟩
          linarith
        · exact absurd ⟨rfl, heq⟩ hσT.2
        · exact .inr (.inr ⟨σ, hgt, hσT.1⟩)
      · simp only [stopKey, if_pos h, if_neg h']
        have only : ∀ σ, t < σ → (e', σ) ∈ T → σ = τ := fun σ h1 h2 => by
          by_contra hc
          exact h' ⟨σ, h1, mem.2 ⟨h2, fun h => hc h.2⟩⟩
        obtain ⟨σ, hσ, hσT⟩ := h
        obtain rfl := only σ hσ hσT
        have hn : ¬ ∃ ρ, σ < ρ ∧ (e', ρ) ∈ T := fun ⟨ρ, h1, h2⟩ =>
          h1.ne' (only ρ (hσ.trans h1) h2)
        have hP : (stopsBefore T (e', σ)).Nonempty := ⟨t, hσ, hq⟩
        have hsup : sSup (stopsBefore T (e', σ)) = t := by
          refine le_antisymm (csSup_le hP fun ρ hρ => ?_) (le_sSup_stopsBefore hT ⟨hσ, hq⟩)
          exact not_lt.1 fun hlt => hρ.1.ne (only ρ hlt hρ.2)
        simp [joinKey, hn, hP, stopKey, hsup]
    · have h' : ¬ ∃ σ, t < σ ∧ (e', σ) ∈ T \ {(e', τ)} := fun ⟨σ, h1, h2⟩ => h ⟨σ, h1, h2.1⟩
      simp only [stopKey, if_neg h, if_neg h']
      exact (joinKey_inr _).symm
  · have hset : stopsBefore (T \ {(e', τ)}) (e', t) = stopsBefore T (e', t) \ {τ} := by
      ext σ; simp [stopsBefore, and_assoc]
    simp only [stopKey]
    by_cases h : (stopsBefore T (e', t)).Nonempty
    · have hs := sSup_stopsBefore_mem hT h
      by_cases hsτ : sSup (stopsBefore T (e', t)) = τ
      · have hn : ∃ ρ, τ < ρ ∧ (e', ρ) ∈ T := ⟨t, hsτ ▸ hs.1, hq⟩
        have hbefore : stopsBefore (T \ {(e', τ)}) (e', t) = stopsBefore T (e', τ) := by
          rw [hset]
          ext σ
          simp only [mem_sdiff, stopsBefore, mem_ofPred_eq, mem_singleton_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            exact ⟨lt_of_le_of_ne (hsτ ▸ le_sSup_stopsBefore hT ⟨h1, h2⟩) h3, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨h1.trans (hsτ ▸ hs.1), h2⟩, h1.ne⟩
        rw [if_pos h, hsτ, hbefore]
        simp [joinKey, hn, stopKey]
      · have hmem : sSup (stopsBefore T (e', t)) ∈ stopsBefore (T \ {(e', τ)}) (e', t) := by
          rw [hset]; exact ⟨hs, hsτ⟩
        have hne' : (stopsBefore (T \ {(e', τ)}) (e', t)).Nonempty := ⟨_, hmem⟩
        rw [if_pos h, if_pos hne']
        have hsame : sSup (stopsBefore (T \ {(e', τ)}) (e', t)) = sSup (stopsBefore T (e', t)) :=
          le_antisymm (csSup_le_csSup (stopsBefore_finite hT).bddAbove hne'
            fun σ hσ => ⟨hσ.1, hσ.2.1⟩) (le_sSup_stopsBefore (hT.subset sdiff_subset) hmem)
        rw [hsame]
        refine (hjoin _ (.inr hsτ) fun _ => ?_).symm
        by_cases hn : ∃ ρ, τ < ρ ∧ (e', ρ) ∈ T
        · exact .inr (.inr hn)
        · refine .inr (.inl fun e1 => ?_)
          have htτ' : t < τ := (not_lt.1 fun hlt => hn ⟨t, hlt, hq⟩).lt_of_ne htτ
          have := le_sSup_stopsBefore (p := (e', τ)) hT ⟨htτ', hq⟩
          have := hs.1
          linarith
    · have h' : ¬ (stopsBefore (T \ {(e', τ)}) (e', t)).Nonempty := fun h' =>
        h (h'.mono (by rw [hset]; exact sdiff_subset))
      rw [if_neg h, if_neg h']
      exact (joinKey_inr _).symm

end BordismPresentation.StringNets
