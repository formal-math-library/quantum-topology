/-
The parallels of one component as strands with cups, caps, dots and exchanges.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Interchange
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Zigzag
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.DotMotion
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.Operators
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.SwapMaps
import Canon.Lemmas.FoamCategories.Kirby.CablingRelations.Cables.BraidsModCups

/-!
# The strands of one component

With the parallels of the other components fixed, the homologies of the cables, indexed by the
number of parallels of one component, have births, deaths, dots and exchanges of like parallels.
They satisfy the relations of strands with a neck relation, for a label whose dots are those of
the strands at every target.

## Main definitions

* `FoamCat.KirbyColour.cableStrands`: the strands.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {k : Type} [Field k]
  {p₀ : ℤ × ℤ}

variable {A : Lasagna.Theory.{0} k 2} {T : Knot.Tube L} {m m' : Fin n → ℕ} {i : Fin n} {j : ℕ}
  {x : A.space Lasagna.roundUnknot p₀}

section

variable (hm : addPair m i = m') (hj : j ≤ m i) (hp : Even p₀.1)

include hm hj hp

/-- A dot on an old parallel passes a birth. -/
private theorem dot_birth (a : Parallel m) (b : Parallel m') (h1 : b.1 = a.1)
    (h2 : (b.2 : ℕ) = newNumber i j a) (v : ⨁ d, A.space (framedCable T m) d) :
    parallelDot T A b x (birthMap A T hj hm v) =
      birthMap A T hj hm (parallelDot T A a x v) := by
  subst hm
  obtain rfl : b = newParallel i j a := parallel_ext h1 h2
  exact LinearMap.congr_fun (parallelDot_comp_birthMap T A hj a hp x) v

/-- A dot on an old parallel passes a death. -/
private theorem death_dot (a : Parallel m) (b : Parallel m') (h1 : b.1 = a.1)
    (h2 : (b.2 : ℕ) = newNumber i j a) (v : ⨁ d, A.space (framedCable T m') d) :
    deathMap A T hj hm (parallelDot T A b x v) =
      parallelDot T A a x (deathMap A T hj hm v) := by
  subst hm
  obtain rfl : b = newParallel i j a := parallel_ext h1 h2
  exact (LinearMap.congr_fun (deathMap_comp_parallelDot T A hj a hp x) v).symm

/-- The dots on a newborn pair are equal. -/
private theorem dot_pair (b b' : Parallel m') (h1 : b.1 = i) (h2 : (b.2 : ℕ) = j)
    (h1' : b'.1 = i) (h2' : (b'.2 : ℕ) = j + 1) (v : ⨁ d, A.space (framedCable T m) d) :
    parallelDot T A b' x (birthMap A T hj hm v) = parallelDot T A b x (birthMap A T hj hm v) := by
  subst hm
  obtain rfl : b = pairParallel hj false := parallel_ext h1 h2
  obtain rfl : b' = pairParallel hj true := parallel_ext h1' h2'
  exact (LinearMap.congr_fun (parallelDot_pair_comp_birthMap T A hj hp x) v).symm

end

/-- The dots on neighbours add up to the dotted turnbacks. -/
private theorem dot_neck [CharZero k] {Φ : MultilinearFunctor k n}
    {d : (Fin n → ZMod 2) → ℤ × ℤ} (hU : HasUniqueGeneratorShells A T)
    (hdot : HasDottedHandles A T x) (hΦ : IsCablingFunctor A T Φ d) (hm : addPair m i = m')
    (hj : j ≤ m i) (b b' : Parallel m') (h1 : b.1 = i) (h2 : (b.2 : ℕ) = j) (h1' : b'.1 = i)
    (h2' : (b'.2 : ℕ) = j + 1) (v : ⨁ d, A.space (framedCable T m') d) :
    parallelDot T A b x v + parallelDot T A b' x v =
      parallelDot T A b x (birthMap A T hj hm (deathMap A T hj hm v)) +
        birthMap A T hj hm (deathMap A T hj hm (parallelDot T A b x v)) := by
  subst hm
  obtain rfl : b = pairParallel hj false := parallel_ext h1 h2
  obtain rfl : b' = pairParallel hj true := parallel_ext h1' h2'
  exact (LinearMap.congr_fun (hΦ.parallelDot_add_parallelDot hU hdot hj) v).trans (add_comm _ _)

variable (m₀ : Fin n → ℕ) (i : Fin n)

/-- The numbers of parallels with `N` along the `i`-th component. -/
def levelMult (N : ℕ) : Fin n → ℕ := Function.update m₀ i N

theorem levelMult_self (N : ℕ) : levelMult m₀ i N i = N := by simp [levelMult]

theorem addPair_levelMult (N : ℕ) : addPair (levelMult m₀ i N) i = levelMult m₀ i (N + 2) := by
  funext l
  rcases eq_or_ne l i with rfl | h
  · simp [levelMult, addPair]
  · simp [levelMult, addPair, h]

/-- A parallel of the `i`-th component. -/
def levelParallel {N l : ℕ} (h : l < N) : Parallel (levelMult m₀ i N) :=
  ⟨i, ⟨l, (levelMult_self m₀ i N).symm ▸ h⟩⟩

/-- The homology of the cable with `N` parallels along the `i`-th component. -/
abbrev LevelSpace (A : Lasagna.Theory.{0} k 2) (T : Knot.Tube L) (N : ℕ) : Type :=
  ⨁ d, A.space (framedCable T (levelMult m₀ i N)) d

variable (A T) (hfac : ∀ q, A.FactorsThroughSymmetricGroups T.toSphere q)

/-- The births. -/
def levelCup (N j : ℕ) : LevelSpace m₀ i A T N →ₗ[k] LevelSpace m₀ i A T (N + 2) :=
  if h : j ≤ N then birthMap A T (h.trans_eq (levelMult_self m₀ i N).symm)
    (addPair_levelMult m₀ i N) else 0

/-- The deaths. -/
def levelCap (N j : ℕ) : LevelSpace m₀ i A T (N + 2) →ₗ[k] LevelSpace m₀ i A T N :=
  if h : j ≤ N then deathMap A T (h.trans_eq (levelMult_self m₀ i N).symm)
    (addPair_levelMult m₀ i N) else 0

/-- The dots. -/
def levelDot (x : A.space Lasagna.roundUnknot p₀) (N l : ℕ) :
    LevelSpace m₀ i A T N →ₗ[k] LevelSpace m₀ i A T N :=
  if h : l < N then parallelDot T A (levelParallel m₀ i h) x else 0

/-- The exchange of two parallels of equal parity. -/
def levelSwap (N a b : ℕ) (ha : a < N) (hb : b < N) (hab : a % 2 = b % 2) :
    LevelSpace m₀ i A T N ≃ₗ[k] LevelSpace m₀ i A T N :=
  swapMap (levelMult m₀ i N) i T hfac a b (ha.trans_eq (levelMult_self m₀ i N).symm)
    (hb.trans_eq (levelMult_self m₀ i N).symm) hab

/-- The exchanges of the parallels `a` and `a + 2`. -/
def levelExchange (N a : ℕ) : LevelSpace m₀ i A T N →ₗ[k] LevelSpace m₀ i A T N :=
  if h : a + 2 < N then
    (levelSwap A T m₀ i hfac N a (a + 2) (by omega) h (by omega)).toLinearMap
  else 0

variable {A T} [CharZero k] {Φ : MultilinearFunctor k n} {d : (Fin n → ZMod 2) → ℤ × ℤ}
  (hF : A.IgnoresSweptFields T.toSphere) (hU : HasUniqueGeneratorShells A T)

variable {m₀ i}

include hF hU in
omit [CharZero k] in
/-- An exchange passes a birth between levels. -/
private theorem levelSwap_cup {N a b a' b' j j' : ℕ} (hj : j ≤ N) (hj' : j' ≤ N)
    (ha : a < N + 2) (hb : b < N + 2) (hab : a % 2 = b % 2) (ha' : a' < N) (hb' : b' < N)
    (hab' : a' % 2 = b' % 2)
    (hpair : (Equiv.swap a b j = j' ∧ Equiv.swap a b (j + 1) = j' + 1) ∨
      (Equiv.swap a b j = j' + 1 ∧ Equiv.swap a b (j + 1) = j'))
    (hold : ∀ l < N, Equiv.swap a b (skipPair j l) = skipPair j' (Equiv.swap a' b' l))
    (v : LevelSpace m₀ i A T N) :
    levelSwap A T m₀ i hfac (N + 2) a b ha hb hab (levelCup A T m₀ i N j v) =
      levelCup A T m₀ i N j' (levelSwap A T m₀ i hfac N a' b' ha' hb' hab' v) := by
  rw [levelCup, levelCup, dif_pos hj, dif_pos hj']
  exact swapMap_birthMap hfac hF hU _ _ _ _ _ hab _ _ hab' hpair
    (fun l hl => hold l (hl.trans_eq (levelMult_self m₀ i N))) v

include hF hU in
omit [CharZero k] in
/-- An exchange that takes one cup to another without moving the old parallels. -/
private theorem levelSwap_cup_eq {N a b j j' : ℕ} (hj : j ≤ N) (hj' : j' ≤ N) (hN : 0 < N)
    (ha : a < N + 2) (hb : b < N + 2) (hab : a % 2 = b % 2)
    (hpair : (Equiv.swap a b j = j' ∧ Equiv.swap a b (j + 1) = j' + 1) ∨
      (Equiv.swap a b j = j' + 1 ∧ Equiv.swap a b (j + 1) = j'))
    (hold : ∀ l < N, Equiv.swap a b (skipPair j l) = skipPair j' l)
    (v : LevelSpace m₀ i A T N) :
    levelSwap A T m₀ i hfac (N + 2) a b ha hb hab (levelCup A T m₀ i N j v) =
      levelCup A T m₀ i N j' v := by
  rw [levelSwap_cup hfac hF hU hj hj' ha hb hab hN hN rfl hpair fun l hl => by
    rw [hold l hl, Equiv.swap_self, Equiv.refl_apply]]
  rw [levelSwap, swapMap_self]

omit [CharZero k] in
/-- Composites of exchanges between levels. -/
private theorem levelSwap_levelSwap {N a b a' b' c e c' e' : ℕ} (ha : a < N) (hb : b < N)
    (hab : a % 2 = b % 2) (ha' : a' < N) (hb' : b' < N) (hab' : a' % 2 = b' % 2) (hc : c < N)
    (he : e < N) (hce : c % 2 = e % 2) (hc' : c' < N) (he' : e' < N) (hce' : c' % 2 = e' % 2)
    (h : ∀ l, Equiv.swap a b (Equiv.swap a' b' l) = Equiv.swap c e (Equiv.swap c' e' l))
    (v : LevelSpace m₀ i A T N) :
    levelSwap A T m₀ i hfac N a b ha hb hab (levelSwap A T m₀ i hfac N a' b' ha' hb' hab' v) =
      levelSwap A T m₀ i hfac N c e hc he hce
        (levelSwap A T m₀ i hfac N c' e' hc' he' hce' v) :=
  swapMap_swapMap hfac _ _ hab _ _ hab' _ _ hce _ _ hce' h v

omit [CharZero k] in
/-- Births of two pairs side by side, either first. -/
private theorem levelCup_comm {N a : ℕ} (h : a ≤ N) (v : LevelSpace m₀ i A T N) :
    levelCup A T m₀ i (N + 2) (a + 2) (levelCup A T m₀ i N a v) =
      levelCup A T m₀ i (N + 2) a (levelCup A T m₀ i N a v) := by
  rw [levelCup, levelCup, levelCup, dif_pos h, dif_pos (by omega : a + 2 ≤ N + 2),
    dif_pos (by omega : a ≤ N + 2)]
  exact LinearMap.congr_fun (birthMap_comp_comm A T (isSideBySide_of_le i le_rfl) _ _
    (by rw [levelMult_self]; omega) (by rw [levelMult_self]; omega)
    (addPair_levelMult m₀ i N) (addPair_levelMult m₀ i (N + 2)) (addPair_levelMult m₀ i N)
    (addPair_levelMult m₀ i (N + 2))) v

include hF hU in
omit [CharZero k] in
/-- An exchange takes a cup to the next one. -/
private theorem exchange_cup_step {N a : ℕ} (h : a < N) (v : LevelSpace m₀ i A T N) :
    levelExchange A T m₀ i hfac (N + 2) a (levelCup A T m₀ i N a v) =
      levelCup A T m₀ i N (a + 1) v := by
  rw [levelExchange, dif_pos (by omega)]
  exact levelSwap_cup_eq hfac hF hU h.le h (by omega) _ _ _
    (.inr ⟨Equiv.swap_apply_left _ _, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩)
    (fun l _ => by
      simp only [skipPair, Equiv.swap_apply_def]
      split_ifs <;> omega) v

include hF hU in
omit [CharZero k] in
/-- An exchange takes a cup to the one before. -/
private theorem exchange_cup_back {N a : ℕ} (h : a + 2 ≤ N) (v : LevelSpace m₀ i A T N) :
    levelExchange A T m₀ i hfac (N + 2) (a + 1) (levelCup A T m₀ i N (a + 2) v) =
      levelCup A T m₀ i N (a + 1) v := by
  rw [levelExchange, dif_pos (by omega)]
  exact levelSwap_cup_eq hfac hF hU h (by omega) (by omega) _ _ _
    (.inr ⟨Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), Equiv.swap_apply_right _ _⟩)
    (fun l _ => by
      simp only [skipPair, Equiv.swap_apply_def]
      split_ifs <;> omega) v

/-- **The parallels of one component are strands.** -/
def cableStrands (m₀ : Fin n → ℕ) (i : Fin n) (hΦ : IsCablingFunctor A T Φ d)
    (hdot : HasDottedHandles A T x) (hp : Even p₀.1) (hD : DotsAtTargets A T hfac x) :
    Strands k (LevelSpace m₀ i A T) where
  cup := levelCup A T m₀ i
  cap := levelCap A T m₀ i
  dot := levelDot A T m₀ i x
  exchange := levelExchange A T m₀ i hfac
  neck {N j} h v := by
    simp only [levelDot, levelCup, levelCap, dif_pos h, dif_pos (show j < N + 2 by omega),
      dif_pos (show j + 1 < N + 2 by omega)]
    exact dot_neck hU hdot hΦ _ _ (levelParallel m₀ i (show j < N + 2 by omega))
      (levelParallel m₀ i (show j + 1 < N + 2 by omega)) rfl rfl rfl rfl v
  dot_cup {N j} h v := by
    simp only [levelDot, levelCup, dif_pos h, dif_pos (show j < N + 2 by omega),
      dif_pos (show j + 1 < N + 2 by omega)]
    exact dot_pair _ _ hp (levelParallel m₀ i (show j < N + 2 by omega))
      (levelParallel m₀ i (show j + 1 < N + 2 by omega)) rfl rfl rfl rfl v
  dot_cup_left {N l j} h hl v := by
    simp only [levelDot, levelCup, dif_pos h, dif_pos (show l < N + 2 by omega),
      dif_pos (show l < N by omega)]
    exact dot_birth (addPair_levelMult m₀ i N) _ hp (levelParallel m₀ i (show l < N by omega))
      (levelParallel m₀ i (show l < N + 2 by omega)) rfl
      (show l = newNumber i j (levelParallel m₀ i (show l < N by omega)) by
        simp [newNumber, skipPair, levelParallel, hl]) v
  dot_cup_right {N l j} h hl v := by
    simp only [levelDot, levelCup, dif_pos hl, dif_pos (show l + 2 < N + 2 by omega),
      dif_pos (show j ≤ N by omega)]
    exact dot_birth (addPair_levelMult m₀ i N) _ hp (levelParallel m₀ i hl)
      (levelParallel m₀ i (show l + 2 < N + 2 by omega)) rfl
      (show l + 2 = newNumber i j (levelParallel m₀ i hl) by
        simp [newNumber, skipPair, levelParallel, show ¬ l < j by omega]) v
  cap_cup_left {N j} h v := by
    simp only [levelCup, levelCap, dif_pos h.le, dif_pos (show j + 1 ≤ N by omega)]
    exact LinearMap.congr_fun (deathMap_comp_birthMap_succ A T _
      ((show j + 1 ≤ N by omega).trans_eq (levelMult_self m₀ i N).symm) _) v
  cap_cup_right {N j} h v := by
    simp only [levelCup, levelCap, dif_pos h.le, dif_pos (show j + 1 ≤ N by omega)]
    exact LinearMap.congr_fun (deathMap_succ_comp_birthMap A T
      (h.le.trans_eq (levelMult_self m₀ i N).symm) _ _) v
  cap_dot_left {N l j} h hl v := by
    simp only [levelDot, levelCap, dif_pos h, dif_pos (show l < N + 2 by omega),
      dif_pos (show l < N by omega)]
    exact death_dot (addPair_levelMult m₀ i N) _ hp
      (levelParallel m₀ i (show l < N by omega)) (levelParallel m₀ i (show l < N + 2 by omega)) rfl
      (show l = newNumber i j (levelParallel m₀ i (show l < N by omega)) by
        simp [newNumber, skipPair, levelParallel, hl]) v
  exchange_exchange {N a} h v := by
    rw [levelExchange, dif_pos h]
    exact swapMap_swapMap_self hfac _ _ _ v
  dot_exchange {N a} h v := by
    simp only [levelDot, levelExchange, dif_pos h, dif_pos (show a < N by omega)]
    have e : swapParallel (levelMult m₀ i N) i a (a + 2)
        ((show a < N by omega).trans_eq (levelMult_self m₀ i N).symm)
        (h.trans_eq (levelMult_self m₀ i N).symm) (levelParallel m₀ i h) =
        levelParallel m₀ i (show a < N by omega) := Equiv.swap_apply_right _ _
    rw [← e]
    exact dot_comp_parallelPerm hfac x (fun b => parallelDot T A b x) (hD _ _ _)
      (isParallelPerm_swapParallel _ _ (show a % 2 = (a + 2) % 2 by omega))
      (levelParallel m₀ i h) v
  dot_exchange_other {N a l} h hl h1 h2 v := by
    rw [levelDot, levelExchange, dif_pos hl, dif_pos h]
    have e : swapParallel (levelMult m₀ i N) i a (a + 2)
        ((show a < N by omega).trans_eq (levelMult_self m₀ i N).symm)
        (h.trans_eq (levelMult_self m₀ i N).symm) (levelParallel m₀ i hl) =
        levelParallel m₀ i hl :=
      Equiv.swap_apply_of_ne_of_ne (fun e => h1 (congrArg (fun b => (b.2 : ℕ)) e))
        fun e => h2 (congrArg (fun b => (b.2 : ℕ)) e)
    have := dot_comp_parallelPerm hfac x (fun b => parallelDot T A b x) (hD _ _ _)
      (isParallelPerm_swapParallel
        ((show a < N by omega).trans_eq (levelMult_self m₀ i N).symm)
        (h.trans_eq (levelMult_self m₀ i N).symm) (show a % 2 = (a + 2) % 2 by omega))
      (levelParallel m₀ i hl) v
    rw [e] at this
    exact this
  exchange_cup_far {N a} h v := by
    rw [levelExchange, levelExchange, dif_pos (by omega), dif_pos h]
    exact levelSwap_cup hfac hF hU (by omega) (by omega) _ _ _ _ _ _
      (.inl ⟨Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩)
      (fun l _ => by
        simp only [skipPair, Equiv.swap_apply_def]
        split_ifs <;> omega) v
  exchange_cup_left {N a} h v := exchange_cup_step hfac hF hU h v
  exchange_cup_right {N a} h v := exchange_cup_back hfac hF hU h v
  exchange_cup_arc {N a} h v := by
    have e1 := congrArg (levelExchange A T m₀ i hfac (N + 2) (a + 1))
      (exchange_cup_back hfac hF hU h v)
    have e2 := congrArg (levelExchange A T m₀ i hfac (N + 2) a)
      (exchange_cup_step hfac hF hU (show a < N by omega) v)
    simp only [levelExchange, dif_pos (show a + 1 + 2 < N + 2 by omega),
      dif_pos (show a + 2 < N + 2 by omega), LinearEquiv.coe_coe] at e1 e2 ⊢
    rw [levelSwap, swapMap_swapMap_self] at e1 e2
    rw [e1, e2]
    exact levelSwap_levelSwap hfac (show a < N + 2 by omega) (show a + 2 < N + 2 by omega)
      (show a % 2 = (a + 2) % 2 by omega) (show a + 1 < N + 2 by omega)
      (show a + 1 + 2 < N + 2 by omega) (show (a + 1) % 2 = (a + 1 + 2) % 2 by omega)
      (show a + 1 < N + 2 by omega) (show a + 1 + 2 < N + 2 by omega)
      (show (a + 1) % 2 = (a + 1 + 2) % 2 by omega) (show a < N + 2 by omega)
      (show a + 2 < N + 2 by omega) (show a % 2 = (a + 2) % 2 by omega) (fun l => by
      simp only [Equiv.swap_apply_def]
      split_ifs <;> omega) (levelCup A T m₀ i N (a + 1) v)
  exchange_cup_nested {N a} h v := by
    rw [← levelCup_comm h]
    exact exchange_cup_back hfac hF hU (show a + 2 ≤ N + 2 by omega) _
  exchange_cup_cup {N a} h v := by
    simp only [levelExchange, dif_pos (show a + 1 + 2 < N + 2 by omega),
      dif_pos (show a + 1 + 2 < N + 2 + 2 by omega),
      dif_pos (show a + 3 + 2 < N + 2 + 2 by omega), LinearEquiv.coe_coe]
    have h3 : ∀ l < N + 2, Equiv.swap (a + 3) (a + 5) (skipPair a l) =
        skipPair a (Equiv.swap (a + 1) (a + 1 + 2) l) := fun l _ => by
      simp only [skipPair, Equiv.swap_apply_def]
      split_ifs <;> omega
    have h1 : ∀ l < N + 2, Equiv.swap (a + 1) (a + 5) (skipPair (a + 2) l) =
        skipPair (a + 2) (Equiv.swap (a + 1) (a + 1 + 2) l) := fun l _ => by
      simp only [skipPair, Equiv.swap_apply_def]
      split_ifs <;> omega
    have hb : a + 1 + 2 < N + 2 := by omega
    have hc : a + 5 < N + 2 + 2 := by omega
    have p3 : Equiv.swap (a + 3) (a + 5) a = a ∧ Equiv.swap (a + 3) (a + 5) (a + 1) = a + 1 :=
      ⟨Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩
    have p1 : Equiv.swap (a + 1) (a + 5) (a + 2) = a + 2 ∧
        Equiv.swap (a + 1) (a + 5) (a + 2 + 1) = a + 2 + 1 :=
      ⟨Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩
    rw [← levelSwap_cup hfac hF hU (show a ≤ N + 2 by omega) (show a ≤ N + 2 by omega)
        (show a + 3 < N + 2 + 2 by omega) hc (show (a + 3) % 2 = (a + 5) % 2 by omega)
        (show a + 1 < N + 2 by omega) hb (show (a + 1) % 2 = (a + 1 + 2) % 2 by omega) (.inl p3) h3,
      ← levelSwap_cup hfac hF hU (show a + 2 ≤ N + 2 by omega) (show a + 2 ≤ N + 2 by omega)
        (show a + 1 < N + 2 + 2 by omega) hc (show (a + 1) % 2 = (a + 5) % 2 by omega)
        (show a + 1 < N + 2 by omega) hb (show (a + 1) % 2 = (a + 1 + 2) % 2 by omega) (.inl p1) h1,
      levelCup_comm (show a ≤ N by omega)]
    exact levelSwap_levelSwap hfac _ _ _ _ _ _ _ _ _ _ _ _ (fun l => by
      simp only [Equiv.swap_apply_def]
      split_ifs <;> omega) _

end FoamCat.KirbyColour

end
