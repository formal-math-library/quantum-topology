/-
Mumford's recursion of Hodge integrals at any chosen Chern character.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Recursion
import Canon.Lemmas.TopologicalRecursion.Local.InsertionFlow

/-!
# Mumford's recursion at any insertion

The integrals `hodgeCharNumber` are defined by Mumford's formula at a largest inserted degree.
As the operators of the insertions commute, the formula holds at every inserted degree, and it
holds for unstable `(g, n)` too, both sides being zero.  So the integrals of exponentials of Chern
characters have Mumford's recursion in the degree.

## Main results

* `GromovWitten.hodgeCharNumber_cons_eq`: the recursion at any element.
* `GromovWitten.isMumfordNumbers_hodgeChar`: the numbers of exponentials of Chern characters.
-/

noncomputable section

open Finset TopologicalRecursion.Local SplitProduct

namespace GromovWitten

/-- The insertion of `ch_{2p+1}` by Mumford's formula, over given numbers `F`. -/
def insertionStep (F : ℕ → Multiset ℕ → Multiset ℕ → ℚ) (g p : ℕ) (c d : Multiset ℕ) : ℚ :=
  bernoulli (2 * p + 2) / (Nat.factorial (2 * p + 2)) *
    (F g c ((2 * p + 2) ::ₘ d) -
      (d.map fun k => F g c ((k + (2 * p + 1)) ::ₘ d.erase k)).sum +
      (1 / 2) * ∑ a ∈ range (2 * p + 1), (-1) ^ a *
        ((if 0 < g then F (g - 1) c (a ::ₘ (2 * p - a) ::ₘ d) else 0) +
        ∑ g' ∈ range (g + 1), (c.antidiagonal.map fun u =>
          (d.antidiagonal.map fun q =>
            F g' u.1 (a ::ₘ q.1) * F (g - g') u.2 ((2 * p - a) ::ₘ q.2)).sum).sum))

theorem hodgeCharStep_eq_insertionStep (F : ℕ → Multiset ℕ → Multiset ℕ → ℚ) (g : ℕ)
    (c d : Multiset ℕ) : hodgeCharStep F g c d = insertionStep F g c.sup (c.erase c.sup) d :=
  rfl

/-- An insertion vanishes on unstable `(g, n)`. -/
theorem insertionStep_eq_zero_of_unstable (g p : ℕ) (c d : Multiset ℕ)
    (h : ¬2 < 2 * g + d.card) : insertionStep hodgeCharNumber g p c d = 0 := by
  have h1 : hodgeCharNumber g c ((2 * p + 2) ::ₘ d) = 0 :=
    hodgeCharNumber_eq_zero _ _ _ (by rw [Multiset.sum_cons, Multiset.card_cons]; omega)
  have h2 : (d.map fun k => hodgeCharNumber g c ((k + (2 * p + 1)) ::ₘ d.erase k)).sum = 0 := by
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hx
    refine hodgeCharNumber_eq_zero_of_unstable _ _ _ ?_
    rwa [Multiset.card_cons, Multiset.card_erase_add_one hk]
  rw [insertionStep, h1, h2, Finset.sum_eq_zero fun a _ => ?_]
  · simp
  refine mul_eq_zero_of_right _ ?_
  rw [Finset.sum_eq_zero fun g' hg' => Multiset.sum_eq_zero fun x hx => ?_, add_zero]
  · split_ifs with hg
    · refine hodgeCharNumber_eq_zero_of_unstable _ _ _ ?_
      simp only [Multiset.card_cons]
      omega
    · rfl
  obtain ⟨u, -, rfl⟩ := Multiset.mem_map.1 hx
  refine Multiset.sum_eq_zero fun y hy => ?_
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hy
  have hc := card_add_card_of_mem_antidiagonal hq
  have := Finset.mem_range.1 hg'
  by_cases h3 : 2 < 2 * g' + (a ::ₘ q.1).card
  · rw [hodgeCharNumber_eq_zero_of_unstable (g - g') u.2 ((2 * p - a) ::ₘ q.2) (by
      simp only [Multiset.card_cons] at h3 ⊢; omega), mul_zero]
  · rw [hodgeCharNumber_eq_zero_of_unstable g' u.1 (a ::ₘ q.1) h3, zero_mul]

/-- The recursion at a largest degree, for every `(g, n)`. -/
theorem hodgeCharNumber_eq_insertionStep (g : ℕ) (c d : Multiset ℕ) (hc : c ≠ 0) :
    hodgeCharNumber g c d = insertionStep hodgeCharNumber g c.sup (c.erase c.sup) d := by
  by_cases hs : 2 < 2 * g + d.card
  · rw [hodgeCharNumber_eq g c d (fun h => hc (Multiset.card_eq_zero.1 h)) hs,
      hodgeCharStep_eq_insertionStep]
  · rw [hodgeCharNumber_eq_zero_of_unstable g c d hs,
      insertionStep_eq_zero_of_unstable g _ _ d hs]

/-- The Bernoulli factor of `ch_{2p+1}`. -/
def bernoulliFactor (p : ℕ) : ℂ :=
  (bernoulli (2 * p + 2) : ℂ) / (Nat.factorial (2 * p + 2) : ℂ)

/-- The integrals with insertions as complex numbers. -/
def chNumber (g : ℕ) (c d : Multiset ℕ) : ℂ :=
  (hodgeCharNumber g c d : ℂ)

theorem insertNumber_chNumber (g p : ℕ) (c d : Multiset ℕ) :
    insertNumber bernoulliFactor chNumber g p c d =
      (insertionStep hodgeCharNumber g p c d : ℂ) := by
  have hs : ∀ s : Multiset ℚ, ((s.sum : ℚ) : ℂ) = (s.map fun x : ℚ => (x : ℂ)).sum := fun s =>
    map_multiset_sum (Rat.castHom ℂ) s
  simp only [insertNumber, insertionStep, bernoulliFactor, chNumber, Rat.cast_mul, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_sub, Rat.cast_add, Rat.cast_sum, Rat.cast_pow, Rat.cast_neg,
    Rat.cast_one, Rat.cast_ofNat, apply_ite (fun x : ℚ => (x : ℂ)), Rat.cast_zero, hs,
    Multiset.map_map, Function.comp_def]

/-- The recursion holds at one element of every nonzero multiset of insertions. -/
theorem exists_mem_chNumber_eq (c : Multiset ℕ) (hc : c ≠ 0) :
    ∃ p ∈ c, ∀ g d, chNumber g c d = insertNumber bernoulliFactor chNumber g p (c.erase p) d :=
  ⟨c.sup, sup_mem (Nat.pos_of_ne_zero fun h => hc (Multiset.card_eq_zero.1 h)), fun g d => by
    rw [insertNumber_chNumber, ← hodgeCharNumber_eq_insertionStep g c d hc]
    rfl⟩

/-- **Mumford's recursion at any inserted degree**, for every `(g, n)`. -/
theorem hodgeCharNumber_cons_eq (g p : ℕ) (c d : Multiset ℕ) :
    hodgeCharNumber g (p ::ₘ c) d = insertionStep hodgeCharNumber g p c d := by
  have h := insertNumber_cons_eq exists_mem_chNumber_eq g p c d
  rw [insertNumber_chNumber, chNumber] at h
  exact_mod_cast h

/-- **Exponentials of Chern characters give Mumford numbers**, the Virasoro constraints of the
intersection numbers of psi classes granted. -/
theorem isMumfordNumbers_hodgeChar (w : ℕ → ℂ)
    (hvir : ∀ (g : ℕ) {n : ℕ} (K : Fin n → ℕ) (j : ℕ),
      virasoroValue (fun g' m => (psiNumber g' m : ℂ)) g K j = 0) :
    IsMumfordNumbers (flowCoeff w bernoulliFactor)
      fun g M m => taylorPart w M fun c => chNumber g c m := by
  refine isMumfordNumbers_taylorPart exists_mem_chNumber_eq (fun g c m hne => ?_)
    (fun c m hm => ?_) hvir
  · by_contra hd
    refine hne ?_
    rw [chNumber, hodgeCharNumber_eq_zero g c m (fun h => hd (by rw [oddDegree]; omega)),
      Rat.cast_zero]
  · rw [chNumber, hodgeCharNumber_eq_zero_of_unstable 0 c m (by omega), Rat.cast_zero]

end GromovWitten
