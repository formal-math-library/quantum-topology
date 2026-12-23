/-
Exchanges of two like parallels of one component.
-/
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.BirthTargets
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.Exchange

/-!
# Exchanges

The exchange of two parallels of one component with numbers of one parity acts on the homology of
the cable.  It is an involution; how exchanges compose and how they pass births is read off from
the numbers alone.

## Main definitions and results

* `FoamCat.KirbyColour.swapMap`: the exchange.
* `FoamCat.KirbyColour.swapMap_swapMap`: composites.
* `FoamCat.KirbyColour.swapMap_birthMap`: exchanges pass births.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {m m' : Fin n → ℕ} {i : Fin n} {j j' x y x' y' : ℕ}

/-- The exchange of the parallels `x` and `y` of the `i`-th component. -/
def swapParallel (m : Fin n → ℕ) (i : Fin n) (x y : ℕ) (hx : x < m i) (hy : y < m i) :
    Equiv.Perm (Parallel m) :=
  Equiv.swap ⟨i, ⟨x, hx⟩⟩ ⟨i, ⟨y, hy⟩⟩

/-- The numbers after an exchange. -/
theorem swapParallel_spec (hx : x < m i) (hy : y < m i) (b : Parallel m) :
    (swapParallel m i x y hx hy b).1 = b.1 ∧ ((swapParallel m i x y hx hy b).2 : ℕ) =
      if b.1 = i then Equiv.swap x y b.2 else b.2 := by
  have key : ∀ z (hz : z < m i), (b = ⟨i, ⟨z, hz⟩⟩ ↔ b.1 = i ∧ (b.2 : ℕ) = z) := fun z hz =>
    ⟨fun e => by subst e; exact ⟨rfl, rfl⟩, fun e => parallel_ext e.1 e.2⟩
  by_cases h1 : b = ⟨i, ⟨x, hx⟩⟩
  · subst h1
    rw [swapParallel, Equiv.swap_apply_left]
    simp
  by_cases h2 : b = ⟨i, ⟨y, hy⟩⟩
  · subst h2
    rw [swapParallel, Equiv.swap_apply_right]
    simp
  rw [swapParallel, Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨rfl, ?_⟩
  split_ifs with hb
  · rw [Equiv.swap_apply_of_ne_of_ne (fun e => h1 ((key x hx).2 ⟨hb, e⟩))
      fun e => h2 ((key y hy).2 ⟨hb, e⟩)]
  · rfl

/-- Exchanges of like parallels keep components and directions. -/
theorem isParallelPerm_swapParallel (hx : x < m i) (hy : y < m i) (hxy : x % 2 = y % 2) :
    IsParallelPerm (swapParallel m i x y hx hy) := by
  intro b
  obtain ⟨h1, h2⟩ := swapParallel_spec hx hy b
  refine ⟨h1, ?_⟩
  rw [h2]
  split_ifs with hb
  · have key : Equiv.swap x y (b.2 : ℕ) % 2 = (b.2 : ℕ) % 2 := by
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    rw [parallelSign, parallelSign, neg_one_pow_eq_pow_mod_two (n := Equiv.swap x y (b.2 : ℕ)),
      key, ← neg_one_pow_eq_pow_mod_two]
  · rfl

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {k : Type} [Field k] {A : Lasagna.Theory.{0} k 2}
  (hfac : ∀ q, A.FactorsThroughSymmetricGroups T.toSphere q)

/-- The action depends on the permutation only. -/
theorem parallelPerm_congr {π ρ : Equiv.Perm (Parallel m)} (hπ : IsParallelPerm π)
    (hρ : IsParallelPerm ρ) (h : ∀ b, π b = ρ b) (v : ⨁ d, A.space (framedCable T m) d) :
    parallelPerm T hfac hπ v = parallelPerm T hfac hρ v := by
  obtain rfl : π = ρ := Equiv.ext h
  rfl

variable (T m i) in
/-- **The exchange of two like parallels.** -/
def swapMap (x y : ℕ) (hx : x < m i) (hy : y < m i) (hxy : x % 2 = y % 2) :
    (⨁ d, A.space (framedCable T m) d) ≃ₗ[k] ⨁ d, A.space (framedCable T m) d :=
  parallelPerm T hfac (isParallelPerm_swapParallel hx hy hxy)

/-- The exchange of a parallel with itself. -/
theorem swapMap_self (hx : x < m i) (v : ⨁ d, A.space (framedCable T m) d) :
    swapMap m i T hfac x x hx hx rfl v = v :=
  (parallelPerm_congr hfac _ isParallelPerm_one (fun b => by simp [swapParallel]) v).trans
    (parallelPerm_one hfac v)

/-- **Composites of exchanges** are read off from the numbers. -/
theorem swapMap_swapMap {a b a' b' : ℕ} (hx : x < m i) (hy : y < m i) (hxy : x % 2 = y % 2)
    (hx' : x' < m i) (hy' : y' < m i) (hxy' : x' % 2 = y' % 2) (ha : a < m i) (hb : b < m i)
    (hab : a % 2 = b % 2) (ha' : a' < m i) (hb' : b' < m i) (hab' : a' % 2 = b' % 2)
    (h : ∀ l, Equiv.swap x y (Equiv.swap x' y' l) = Equiv.swap a b (Equiv.swap a' b' l))
    (v : ⨁ d, A.space (framedCable T m) d) :
    swapMap m i T hfac x y hx hy hxy (swapMap m i T hfac x' y' hx' hy' hxy' v) =
      swapMap m i T hfac a b ha hb hab (swapMap m i T hfac a' b' ha' hb' hab' v) := by
  rw [swapMap, swapMap, swapMap, swapMap, ← parallelPerm_mul, ← parallelPerm_mul]
  refine parallelPerm_congr hfac _ _ (fun c => ?_) v
  obtain ⟨e1, e2⟩ := swapParallel_spec hx hy (swapParallel m i x' y' hx' hy' c)
  obtain ⟨e3, e4⟩ := swapParallel_spec hx' hy' c
  obtain ⟨g1, g2⟩ := swapParallel_spec ha hb (swapParallel m i a' b' ha' hb' c)
  obtain ⟨g3, g4⟩ := swapParallel_spec ha' hb' c
  refine parallel_ext ((e1.trans e3).trans (g1.trans g3).symm) (e2.trans (Eq.trans ?_ g2.symm))
  rw [e4, g4, e3, g3]
  split_ifs
  exacts [h _, rfl]

/-- An exchange is an involution. -/
theorem swapMap_swapMap_self (hx : x < m i) (hy : y < m i) (hxy : x % 2 = y % 2)
    (v : ⨁ d, A.space (framedCable T m) d) :
    swapMap m i T hfac x y hx hy hxy (swapMap m i T hfac x y hx hy hxy v) = v :=
  (swapMap_swapMap hfac hx hy hxy hx hy hxy hx hx rfl hx hx rfl
    (fun l => by simp) v).trans (by rw [swapMap_self, swapMap_self])

/-- **An exchange passes a birth**, read off from the numbers. -/
theorem swapMap_birthMap (hF : A.IgnoresSweptFields T.toSphere)
    (hU : HasUniqueGeneratorShells A T) (hm : addPair m i = m') (hj : j ≤ m i) (hj' : j' ≤ m i)
    (hx : x < m' i) (hy : y < m' i) (hxy : x % 2 = y % 2)
    (hx' : x' < m i) (hy' : y' < m i) (hxy' : x' % 2 = y' % 2)
    (hpair : (Equiv.swap x y j = j' ∧ Equiv.swap x y (j + 1) = j' + 1) ∨
      (Equiv.swap x y j = j' + 1 ∧ Equiv.swap x y (j + 1) = j'))
    (hold : ∀ l < m i, Equiv.swap x y (skipPair j l) = skipPair j' (Equiv.swap x' y' l))
    (v : ⨁ d, A.space (framedCable T m) d) :
    swapMap m' i T hfac x y hx hy hxy (birthMap A T hj hm v) =
      birthMap A T hj' hm (swapMap m i T hfac x' y' hx' hy' hxy' v) := by
  subst hm
  obtain ⟨-, -, -, -, S, E, hS, hE, -⟩ := exists_birth_shell A T (m := m) (i := i) hj
  obtain ⟨-, -, -, -, S', E', hS', hE', -⟩ := exists_birth_shell A T (m := m) (i := i) hj'
  rw [← totalMap_eq_birthMap hU hS hE, ← totalMap_eq_birthMap hU hS' hE']
  have par : ∀ l, Equiv.swap x y l % 2 = l % 2 := fun l => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  have hpos : Equiv.swap x y (posNumber j) = posNumber j' ∧
      Equiv.swap x y (negNumber j) = negNumber j' := by
    have := par j
    unfold posNumber negNumber
    rcases Nat.mod_two_eq_zero_or_one j with e | e <;>
      rcases hpair with ⟨p, q⟩ | ⟨p, q⟩ <;>
      simp only [e, Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero, p, q] at this ⊢ <;> omega
  refine parallelPerm_comp_birth hfac hF hU hj hj' (isParallelPerm_swapParallel hx hy hxy)
    (isParallelPerm_swapParallel hx' hy' hxy') (fun c => ?_) hS hE hS' hE' v
  obtain ⟨h1, h2⟩ := swapParallel_spec hx hy (pairEquiv hj c)
  rcases c with a | b
  · obtain ⟨h3, h4⟩ := swapParallel_spec hx' hy' a
    refine parallel_ext (h1.trans h3.symm) (h2.trans ?_)
    show (if a.1 = i then Equiv.swap x y (newNumber i j a) else newNumber i j a) =
      newNumber i j' (swapParallel m i x' y' hx' hy' a)
    unfold newNumber
    simp only [h3, h4]
    split_ifs with ha
    · exact hold _ ((congrArg m ha) ▸ a.2.isLt)
    · rfl
  · refine parallel_ext h1 (h2.trans ?_)
    rw [if_pos (show (pairEquiv hj (.inr b)).1 = i from rfl)]
    cases b
    exacts [hpos.2, hpos.1]

end FoamCat.KirbyColour

end
