/-
The error at a gate whose other side is replaced by the bond across the gap.
-/
import Canon.Lemmas.FerromagneticPoint.FourRooms
import Canon.Lemmas.FerromagneticPoint.GateRecord
import Canon.Lemmas.FerromagneticPoint.RecordScales

/-!
# Balanced gates

A gap in a told column is seen from one side only.  The likelihood ratios of the two parts of the
column follow one of two opposite paths, and what they say is balanced by the bond across the gap if
this bond is wrong with the right probability.  The event that the bond and the ratios contradict
each other does not see the spins, and at a record scale it leaves the relative sign of the two
parts of the column open.

## Main definitions

* `AdditionalLemmas.RandomBond.gapBond`: the bond across a gap.
* `AdditionalLemmas.RandomBond.balancedGate`: the wrong bonds for which a gap is balanced.

## Main results

* `AdditionalLemmas.RandomBond.noiseMean_balancedGate`: the probability of a balanced gate.
* `AdditionalLemmas.RandomBond.add_cut_mem_balancedGate`: balanced gates do not see the spins.
* `AdditionalLemmas.RandomBond.le_noiseMean_balancedGate`: the error of the best guess on them.
-/

open Finset Real
open scoped Classical
open ToricCode (edgeFaces)
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

section Network

variable {V E : Type*} [Fintype E] {ends : E → V × V} {p : E → ℝ} {K U A S : Set V} {g : E}

/-- The mean of a function of one bond. -/
theorem noiseMean_apply [DecidableEq E] (p : E → ℝ) (g : E) (F : ZMod 2 → ℝ) :
    noiseMean p (fun c => F (c g)) = (1 - p g) * F 0 + p g * F 1 := by
  have h1 : ∀ c : E → ZMod 2, noise p c * F (c g) =
      ∏ e, (if c e = 0 then 1 - p e else p e) * if e = g then F (c e) else 1 := fun c => by
    rw [prod_mul_distrib, prod_ite_eq' univ g fun e => F (c e), if_pos (mem_univ g), noise]
  rw [noiseMean, sum_congr rfl fun c _ => h1 c,
    ← Fintype.prod_sum fun e (x : ZMod 2) => (if x = 0 then 1 - p e else p e) *
      if e = g then F x else 1, ← mul_prod_erase univ _ (mem_univ g),
    prod_eq_one fun e he => ?_, mul_one, sum_zmod_two]
  · simp
  · simp [sum_zmod_two, ne_of_mem_erase he]

/-- The likelihood ratio from bonds between told spins, of which only one joins spins with different
signs. -/
theorem toldRatio_of_forall_ne [Fintype V] [DecidableEq V] {T : Set E} (hT : T ⊆ inside ends K)
    (hg : g ∈ T) (hU : border ends U g = 1) (hU' : ∀ e ∈ T, e ≠ g → border ends U e = 0)
    (h : ∀ e, 0 < p e ∧ p e < 1) (c : E → ZMod 2) :
    toldRatio ends (seen p T) K U c = if c g = 0 then p g / (1 - p g) else (1 - p g) / p g := by
  obtain ⟨w, hw⟩ : ∃ w : (E → ZMod 2) → ℝ, ∀ c, w c = ∏ e ∈ univ.erase g,
    if c e = 0 then 1 - seen p T e else seen p T e := ⟨_, fun _ => rfl⟩
  have hw₀ : ∀ c, 0 < w c := fun c => hw c ▸ prod_pos fun e _ => by
    have := seen_mem h T e
    split_ifs <;> linarith
  have h1 : ∀ c : E → ZMod 2, noise (seen p T) c = (if c g = 0 then 1 - p g else p g) * w c :=
    fun c => by rw [noise, ← mul_prod_erase univ _ (mem_univ g), hw, seen, if_pos hg]
  have h2 : ∀ b : E → ZMod 2, (∀ e ∈ T, e ≠ g → b e = 0) → w (c + b) = w c := fun b hb => by
    rw [hw, hw]
    refine prod_congr rfl fun e he => ?_
    by_cases heT : e ∈ T
    · rw [Pi.add_apply, hb e heT (ne_of_mem_erase he), add_zero]
    · simp only [seen, if_neg heT]
      norm_num
  have h3 : ∀ b : E → ZMod 2, (∀ e ∈ T, e ≠ g → b e = 0) →
      toldWeight ends (seen p T) K (c + b) = (if c g + b g = 0 then 1 - p g else p g) *
        (#{σ : V → ZMod 2 | ∀ v ∈ K, σ v = 0} * w c) := fun b hb => by
    rw [toldWeight_eq_sum, sum_congr rfl fun σ hσ => ?_, sum_const, nsmul_eq_mul, mul_left_comm]
    have h4 : ∀ e ∈ T, cut ends σ e = 0 := fun e he => by
      have h5 := (mem_filter.1 hσ).2
      rw [cut_apply, h5 _ (hT he).1, h5 _ (hT he).2, add_zero]
    rw [h1, Pi.add_apply, Pi.add_apply, h4 g hg, add_zero, add_assoc, h2 (b + cut ends σ)
      fun e he hne => by rw [Pi.add_apply, hb e he hne, h4 e he, add_zero]]
  have h4 : 0 < #{σ : V → ZMod 2 | ∀ v ∈ K, σ v = 0} * w c :=
    mul_pos (Nat.cast_pos.2 (card_pos.2 ⟨0, by simp⟩)) (hw₀ c)
  have h5 := h3 0 fun _ _ _ => rfl
  have h6 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rw [add_zero, Pi.zero_apply, add_zero] at h5
  rw [toldRatio, h3 _ hU', h5, mul_div_mul_right _ _ h4.ne', hU]
  rcases h6 (c g) with h7 | h7 <;> simp [h7, CharTwo.add_self_eq_zero]

/-- The error of the best guess is large if the likelihood ratio is neither large nor small. -/
theorem inv_le_setError [Fintype V] [DecidableEq V] (h : ∀ e, 0 < p e ∧ p e < 1) {D : ℝ}
    (hD : 0 < D) {c : E → ZMod 2} (h₁ : toldRatio ends p (A ∪ S) A c ≤ D)
    (h₂ : 1 ≤ D * toldRatio ends p (A ∪ S) A c) : (2 * D)⁻¹ ≤ setError ends p A S c := by
  have h3 := toldWeight_pos (ends := ends) (K := A ∪ S) h c
  have h4 := toldWeight_pos (ends := ends) (K := A ∪ S) h (c + border ends A)
  rw [toldRatio, div_le_iff₀ h3] at h₁
  rw [toldRatio, ← mul_div_assoc, le_div_iff₀ h3, one_mul] at h₂
  rw [setError, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rcases le_total (toldWeight ends p (A ∪ S) c) (toldWeight ends p (A ∪ S) (c + border ends A)) with
    h5 | h5
  · rw [min_eq_left h5]
    nlinarith
  · rw [min_eq_right h5]
    nlinarith

end Network

/-- The bond across the gap above the face `(i, j)`. -/
def gapBond (L i j : ℕ) : ZMod L × ZMod L × Fin 2 :=
  ((i : ZMod L), ((j + 1 : ℕ) : ZMod L), 0)

/-- The wrong bonds for which the gap above the face `(i, j)` is balanced up to the scale `k`: the
likelihood ratios from the bonds to the right of the column follow the path `ψ` if the bond across
the gap is right, and the path `-ψ` if it is wrong. -/
def balancedGate (L i j : ℕ) [NeZero L] (q : ℝ) (s : ℕ → ℕ) (C : ℝ) (ψ : ℕ → ℝ) (k : ℕ) :
    Set (ZMod L × ZMod L × Fin 2 → ZMod 2) :=
  {c | IsNear C (typeSign (c (gapBond L i j)) • ψ) k (rightRatio L i j q s c)}

section Gates

variable {L L' i j k n N : ℕ} [NeZero L] {q C : ℝ} {s : ℕ → ℕ} {ψ : ℕ → ℝ}
  {c c' : ZMod L × ZMod L × Fin 2 → ZMod 2}

omit [NeZero L] in
/-- The two faces at the bond across a gap. -/
theorem edgeFaces_gapBond (L i j : ℕ) :
    edgeFaces L (gapBond L i j) =
      (((i : ZMod L), ((j + 1 : ℕ) : ZMod L)), (i : ZMod L), (j : ZMod L)) := by
  simp [gapBond, edgeFaces]

omit [NeZero L] in
/-- The bond across a gap is in every box around it. -/
theorem gapBond_mem_inside {x₁ x₂ y₁ y₂ : ℕ} (hi : i < L) (hj : j + 1 < L) (hx : x₁ ≤ i ∧ i ≤ x₂)
    (hy : y₁ ≤ j ∧ j + 1 ≤ y₂) : gapBond L i j ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂) := by
  have h1 : ((i : ℕ) : ZMod L).val = i := ZMod.val_natCast_of_lt hi
  have h2 : ((j + 1 : ℕ) : ZMod L).val = j + 1 := ZMod.val_natCast_of_lt hj
  have h3 : ((j : ℕ) : ZMod L).val = j := ZMod.val_natCast_of_lt (by omega)
  rw [inside, Set.mem_ofPred_eq, edgeFaces_gapBond, mem_box, mem_box]
  dsimp only
  omega

omit [NeZero L] in
/-- The bond across a gap is not among those to the right of the column. -/
theorem gapBond_notMem_rightDisc (hi : i < L) (m : ℕ) : gapBond L i j ∉ rightDisc L i j m :=
  fun h => h.2 <| by
    have h1 : ((i : ℕ) : ZMod L).val = i := ZMod.val_natCast_of_lt hi
    simp only [inside, Set.mem_ofPred_eq, edgeFaces_gapBond, column, h1, and_self]

/-- Balanced gates are found with the bond across the gap and the bonds near it. -/
theorem mem_balancedGate_congr (hs : Monotone s)
    (h : ∀ e ∈ insert (gapBond L i j) (rightDisc L i j (s k)), c e = c' e) :
    c ∈ balancedGate L i j q s C ψ k ↔ c' ∈ balancedGate L i j q s C ψ k := by
  have h1 : ∀ m ≤ k, rightRatio L i j q s c m = rightRatio L i j q s c' m := fun m hm =>
    dependsOn_toldRatio _ _ _ fun e he => h e (.inr (rightDisc_mono L i j (hs hm) he))
  simp only [balancedGate, Set.mem_ofPred_eq, isNear_congr h1, h _ (Set.mem_insert _ _)]

/-- A balanced gate up to a large scale is one up to a smaller scale. -/
theorem balancedGate_anti (h : k ≤ n) :
    balancedGate L i j q s C ψ n ⊆ balancedGate L i j q s C ψ k :=
  fun _ hc m hm => hc m (hm.trans h)

/-- **Balanced gates do not depend on the spins**, if the spins on either part of the column are
told up to a sign. -/
theorem add_cut_mem_balancedGate {σ : ZMod L × ZMod L → ZMod 2} {a b : ZMod 2} (hs : Monotone s)
    (hi : i < L) (hj : j + 1 < L) (hsk : 1 ≤ s k)
    (h : ∀ v ∈ box L i i (j + 1 - s k) (j + s k), σ v = if j < v.2.val then a else b) :
    c + cut (edgeFaces L) σ ∈ balancedGate L i j q s C ψ k ↔ c ∈ balancedGate L i j q s C ψ k := by
  have hi' : ((i : ℕ) : ZMod L).val = i := ZMod.val_natCast_of_lt hi
  have hj' : ((j + 1 : ℕ) : ZMod L).val = j + 1 := ZMod.val_natCast_of_lt hj
  have hj'' : ((j : ℕ) : ZMod L).val = j := ZMod.val_natCast_of_lt (by omega)
  -- a common sign of all spins does not matter
  obtain ⟨τ, hτ⟩ : ∃ τ : ZMod L × ZMod L → ZMod 2, ∀ v, τ v = σ v + b := ⟨_, fun _ => rfl⟩
  have h1 : cut (edgeFaces L) σ = cut (edgeFaces L) τ := funext fun e => by
    rw [cut_apply, cut_apply, hτ, hτ]
    linear_combination -CharTwo.add_self_eq_zero b
  have h2 : ∀ m ≤ k, ∀ v ∈ column L i, v ∈ touched (edgeFaces L) (rightDisc L i j (s m)) →
      v ∈ box L i i (j + 1 - s k) (j + s k) := fun m hm v hv hv' => by
    have h3 := hs hm
    rw [column, Set.mem_ofPred_eq] at hv
    rcases hv' with ⟨e, he, rfl | rfl⟩
    · have := he.1.1; rw [mem_box] at *; omega
    · have := he.1.2; rw [mem_box] at *; omega
  have h3 : (c + cut (edgeFaces L) σ) (gapBond L i j) = c (gapBond L i j) + (a + b) := by
    rw [Pi.add_apply, cut_apply, edgeFaces_gapBond, h _ (by rw [mem_box]; dsimp only; omega),
      h _ (by rw [mem_box]; dsimp only; omega), if_pos (by dsimp only; omega),
      if_neg (by dsimp only; omega)]
  rcases eq_or_ne a b with rfl | hab
  · have h4 : ∀ m ≤ k, rightRatio L i j q s (c + cut (edgeFaces L) σ) m =
        rightRatio L i j q s c m := fun m hm =>
      h1 ▸ toldRatio_add_cut (fun v hv hv' => by
        rw [hτ, h v (h2 m hm v hv hv'), ite_self, CharTwo.add_self_eq_zero]) c
    rw [CharTwo.add_self_eq_zero, add_zero] at h3
    simp only [balancedGate, Set.mem_ofPred_eq, isNear_congr h4, h3]
  · have h4 : ∀ a b : ZMod 2, a ≠ b → a + b = 1 := by decide
    have h5 : ∀ m ≤ k, rightRatio L i j q s (c + cut (edgeFaces L) σ) m =
        (rightRatio L i j q s c)⁻¹ m := fun m hm =>
      h1 ▸ toldRatio_add_cut_eq_inv (fun v hv hv' => by
        rw [hτ, h v (h2 m hm v hv hv')]
        split_ifs with h5
        · rw [Set.indicator_of_mem (show v ∈ above L i j from ⟨hv, h5⟩), h4 a b hab, Pi.one_apply]
        · rw [Set.indicator_of_notMem fun h6 => h5 h6.2, CharTwo.add_self_eq_zero]) c
    rw [h4 a b hab] at h3
    simp only [balancedGate, Set.mem_ofPred_eq, isNear_congr h5, h3, isNear_inv, typeSign_add_one,
      neg_smul, neg_neg]

/-- **One side of a column.** The law of the likelihood ratios does not depend on the gap. -/
theorem noiseMean_isNear_rightRatio [NeZero L'] (hq : 0 < q ∧ q < 1) (hs : Monotone s)
    (hN : s k ≤ N) (hL' : 2 * N + 3 ≤ L') (hi : i + N + 2 ≤ L) (hj : N ≤ j + 1)
    (hj' : j + N + 3 ≤ L) (φ : ℕ → ℝ) :
    noiseMean (fun _ => q) (fun c => if IsNear C φ k (rightRatio L i j q s c) then 1 else 0) =
      nearProb (noise fun _ => q) (lowerRatio L' N q s) C φ k := by
  have h0 : ∀ m, s (min m k) ≤ N := fun m => (hs (min_le_right m k)).trans hN
  have h2 := noiseMean_rightDisc hq hL' hi hj hj' h0 fun r => if IsNear C φ k r then 1 else 0
  rw [nearProb, sum_filter]
  refine .trans (congrArg _ (funext fun c => if_congr (isNear_congr fun m hm => ?_) rfl rfl))
    (h2.trans (sum_congr rfl fun c _ => ?_))
  · rw [min_eq_left hm, rightRatio]
  · rw [mul_ite, mul_one, mul_zero]
    exact if_congr (isNear_congr fun m hm => by rw [min_eq_left hm, lowerRatio]) rfl rfl

/-- **The probability of a balanced gate.** -/
theorem noiseMean_balancedGate [NeZero L'] (hq : 0 < q ∧ q < 1) (hs : Monotone s)
    (hN : s k ≤ N) (hL' : 2 * N + 3 ≤ L') (hi : i + N + 2 ≤ L) (hj : N ≤ j + 1)
    (hj' : j + N + 3 ≤ L) {P : ZMod L × ZMod L × Fin 2 → ℝ}
    (hP : ∀ e ∈ rightDisc L i j (s k), P e = q) :
    noiseMean P ((balancedGate L i j q s C ψ k).indicator 1) =
      (1 - P (gapBond L i j)) * nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ k +
        P (gapBond L i j) * nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) k := by
  obtain ⟨G, hG⟩ : ∃ G : ZMod 2 → (ZMod L × ZMod L × Fin 2 → ZMod 2) → ℝ, ∀ a c, G a c =
      if IsNear C (typeSign a • ψ) k (rightRatio L i j q s c) then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  have h1 : ∀ a, DependsOn (G a) (rightDisc L i j (s k)) := fun a c c' hc => by
    rw [hG, hG]
    exact if_congr (isNear_congr fun m hm => dependsOn_toldRatio _ _ _ fun e he =>
      hc e (rightDisc_mono L i j (hs hm) he)) rfl rfl
  have h2 : ∀ a, noiseMean P (G a) =
      nearProb (noise fun _ => q) (lowerRatio L' N q s) C (typeSign a • ψ) k := fun a => by
    rw [noiseMean_congr (h1 a) hP, ← noiseMean_isNear_rightRatio hq hs hN hL' hi hj hj']
    exact congrArg _ (funext fun c => hG a c)
  have h3 : ∀ a : ZMod 2, noiseMean P (fun c => (if c (gapBond L i j) = a then 1 else 0) * G a c) =
      (if a = 0 then 1 - P (gapBond L i j) else P (gapBond L i j)) *
        nearProb (noise fun _ => q) (lowerRatio L' N q s) C (typeSign a • ψ) k := fun a => by
    have h4 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rw [noiseMean_mul (S := {gapBond L i j}) (Set.disjoint_singleton_left.2
      (gapBond_notMem_rightDisc (by omega) _)) (fun c c' hc => by rw [hc _ rfl]) (h1 a), h2,
      noiseMean_apply P (gapBond L i j) fun x => if x = a then 1 else 0]
    rcases h4 a with rfl | rfl <;> simp
  have h4 : ∀ x y : ℝ, ∀ a : ZMod 2, (if a = 0 then 1 else 0) * x + (if a = 1 then 1 else 0) * y =
      if a = 0 then x else y := fun x y a => by
    have h5 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h5 a with rfl | rfl <;> simp
  have h5 := congrArg₂ (· + ·) (h3 0) (h3 1)
  simp only [typeSign, if_pos, if_neg one_ne_zero, one_smul, neg_one_smul] at h5
  rw [← h5, noiseMean, noiseMean, noiseMean, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← mul_add, h4, hG, hG]
  congr 1
  have h6 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h6 (c (gapBond L i j)) with h7 | h7 <;>
    simp [h7, balancedGate, Set.indicator, typeSign]

/-- The ratio of the probabilities to follow two opposite paths. -/
theorem nearProb_neg_mem {A : Type*} [Fintype A] {ω : A → ℝ} {R : A → ℕ → ℝ}
    (h : IsLikelihoodPath ω R) (C : ℝ) (ψ : ℕ → ℝ) (m : ℕ) :
    exp (ψ m - C) * nearProb ω R C ψ m ≤ nearProb ω R C (-ψ) m ∧
      nearProb ω R C (-ψ) m ≤ exp (ψ m + C) * nearProb ω R C ψ m := by
  rw [h.nearProb_neg, nearProb, mul_sum, mul_sum]
  constructor <;> refine sum_le_sum fun c hc => ?_ <;>
    have h₁ := abs_le.1 ((mem_filter.1 hc).2 m le_rfl) <;> rw [mul_comm]
  · refine mul_le_mul_of_nonneg_left ?_ (h.nonneg c)
    rw [← le_log_iff_exp_le (h.pos c m)]
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (h.nonneg c)
    rw [← log_le_iff_le_exp (h.pos c m)]
    linarith

/-- If the probability to follow both of two opposite paths decreases by at most the factor `M` from
the scale `k` to the scale `n`, then so does the probability to follow either of them. -/
theorem nearProb_le_mul {A : Type*} [Fintype A] {ω : A → ℝ} {R : A → ℕ → ℝ}
    (h : IsLikelihoodPath ω R) {M : ℝ} (hkn : k ≤ n)
    (h₀ : 0 < nearProb ω R C ψ n * nearProb ω R C (-ψ) n)
    (h₁ : nearProb ω R C ψ k * nearProb ω R C (-ψ) k ≤
      M * (nearProb ω R C ψ n * nearProb ω R C (-ψ) n)) :
    (0 < nearProb ω R C ψ n ∧ nearProb ω R C ψ n ≤ nearProb ω R C ψ k ∧
      nearProb ω R C ψ k ≤ M * nearProb ω R C ψ n) ∧
    0 < nearProb ω R C (-ψ) n ∧ nearProb ω R C (-ψ) n ≤ nearProb ω R C (-ψ) k ∧
      nearProb ω R C (-ψ) k ≤ M * nearProb ω R C (-ψ) n := by
  have h₂ : ∀ ψ i, 0 ≤ nearProb ω R C ψ i := fun ψ i => sum_nonneg fun c _ => h.nonneg c
  have h₃ : ∀ ψ, nearProb ω R C ψ n ≤ nearProb ω R C ψ k := fun ψ =>
    sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun c _ hc i hi => hc i (hi.trans hkn))
      fun c _ _ => h.nonneg c
  have h₄ : 0 < nearProb ω R C ψ n :=
    (h₂ _ _).lt_of_ne fun h => by rw [← h, zero_mul] at h₀; exact h₀.false
  have h₅ : 0 < nearProb ω R C (-ψ) n :=
    (h₂ _ _).lt_of_ne fun h => by rw [← h, mul_zero] at h₀; exact h₀.false
  refine ⟨⟨h₄, h₃ _, le_of_mul_le_mul_right (a := nearProb ω R C (-ψ) n) ?_ h₅⟩, h₅, h₃ _,
    le_of_mul_le_mul_left (a := nearProb ω R C ψ n) ?_ h₄⟩
  · nlinarith [mul_le_mul_of_nonneg_left (h₃ (-ψ)) (h₂ ψ k)]
  · nlinarith [mul_le_mul_of_nonneg_right (h₃ ψ) (h₂ (-ψ) k)]

/-- **The likelihood ratio on a balanced gate** of the scale `n` is neither large nor small, if the
bond across the gap balances the gates of the scale `k` and these are not much more likely. -/
theorem toldRatio_mem_of_mem_balancedGate [NeZero L'] (hq : 0 < q ∧ q < 1) (hs : Monotone s)
    (hs₀ : s 0 = 0) (hkn : k ≤ n) (hi : i + s n + 2 ≤ L) (hj : j + s n + 3 ≤ L) (hsn : 1 ≤ s n)
    {M : ℝ} (hM : 0 < M)
    (h₀ : 0 < nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ n *
      nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) n)
    (h₁ : nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ k *
      nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) k ≤
        M * (nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ n *
          nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) n))
    {P : ZMod L × ZMod L × Fin 2 → ℝ} (hP₀ : ∀ e, 0 < P e ∧ P e < 1)
    (hP : ∀ e ∈ rightDisc L i j (s n), P e = q)
    (hr : (1 - P (gapBond L i j)) * nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ k =
      P (gapBond L i j) * nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) k)
    (hc : c ∈ balancedGate L i j q s C ψ n) :
    toldRatio (edgeFaces L)
        (seen P (inside (edgeFaces L) (box L i (i + s n) (j + 1 - s n) (j + s n))))
        (box L i i (j + 1) (j + s n) ∪ box L i i (j + 1 - s n) j) (box L i i (j + 1) (j + s n)) c ≤
      M * exp (2 * C) ∧
    1 ≤ M * exp (2 * C) * toldRatio (edgeFaces L)
        (seen P (inside (edgeFaces L) (box L i (i + s n) (j + 1 - s n) (j + s n))))
        (box L i i (j + 1) (j + s n) ∪ box L i i (j + 1 - s n) j) (box L i i (j + 1) (j + s n))
        c := by
  have hi' : ((i : ℕ) : ZMod L).val = i := ZMod.val_natCast_of_lt (by omega)
  have hj₁ : ((j + 1 : ℕ) : ZMod L).val = j + 1 := ZMod.val_natCast_of_lt (by omega)
  have hj₂ : ((j : ℕ) : ZMod L).val = j := ZMod.val_natCast_of_lt (by omega)
  set g := gapBond L i j with hg
  set A := box L i i (j + 1) (j + s n) with hA
  set K := A ∪ box L i i (j + 1 - s n) j with hK
  have hgA : (edgeFaces L g).1 ∈ A ∧ (edgeFaces L g).2 ∉ A ∧ (edgeFaces L g).2 ∈ K := by
    rw [hg, edgeFaces_gapBond, hK, Set.mem_union, hA, mem_box, mem_box, mem_box]
    dsimp only
    omega
  set W := box L i (i + s n) (j + 1 - s n) (j + s n) with hW
  have hgW : g ∈ inside (edgeFaces L) W :=
    gapBond_mem_inside (by omega) (by omega) (by omega) (by omega)
  -- the bonds in the column
  obtain ⟨T, hT⟩ : ∃ T, T = inside (edgeFaces L) W ∩ inside (edgeFaces L) (column L i) := ⟨_, rfl⟩
  have hTK : T ⊆ inside (edgeFaces L) K := fun e he => by
    rw [hT] at he
    have h2 := he.1
    have h3 := he.2
    simp only [inside, column, hK, hA, hW, Set.mem_union, Set.mem_ofPred_eq, mem_box] at *
    omega
  have hTg : ∀ e ∈ T, e ≠ g → border (edgeFaces L) A e = 0 := fun e he hne => by_contra fun h => by
    rw [hT] at he
    have h2 := val_of_mem_inside (by omega) (by omega) he.1
    have h3 : (edgeFaces L e).1.1.val = i := he.2.1
    have h4 : (edgeFaces L e).2.1.val = i := he.2.2
    have h5 := he.1.1
    have h6 := he.1.2
    refine hne (eq_of_edgeFaces (by omega) (.inl ?_))
    simp only [border, cut_apply, Set.indicator, hA, hW, mem_box, Pi.one_apply] at h h5 h6
    rw [hg, edgeFaces_gapBond]
    split_ifs at h
    · exact absurd (CharTwo.add_self_eq_zero _) h
    · refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> refine ZMod.val_injective L ?_ <;>
        dsimp only <;> omega
    · omega
    · exact absurd (add_zero _) h
  -- the two likelihood ratios
  have h2 : toldRatio (edgeFaces L) (seen P (inside (edgeFaces L) W)) K A c =
      (if c g = 0 then P g / (1 - P g) else (1 - P g) / P g) * rightRatio L i j q s c n := by
    have h3 : ∀ v ∈ touched (edgeFaces L) (rightDisc L i j (s n)), v ∈ W := by
      rintro _ ⟨e, he, rfl | rfl⟩
      exacts [he.1.1, he.1.2]
    have h4 : inside (edgeFaces L) W = T ∪ rightDisc L i j (s n) := by
      rw [hT, rightDisc, ← hW, Set.inter_union_sdiff]
    rw [h4, toldRatio_union (Set.disjoint_left.2 fun e he he' => he'.2 (hT ▸ he).2) (fun v hv => ?_)
      hP₀, toldRatio_of_forall_ne hTK (hT ▸ ⟨hgW, ?_⟩) ?_ hTg hP₀, rightRatio,
      show seen P (rightDisc L i j (s n)) = seen (fun _ => q) (rightDisc L i j (s n)) from
        funext fun e => ite_congr rfl (hP e) fun _ => rfl]
    · congr 1
      refine toldRatio_congr (fun _ => hq) (fun v hv => ?_) (fun v hv => ?_) c
      · have := h3 v hv
        rw [hK, hA, Set.mem_union, column, Set.mem_ofPred_eq]
        rw [hW, mem_box] at this
        rw [mem_box, mem_box]
        omega
      · have := h3 v hv
        rw [hA, above, Set.mem_ofPred_eq]
        rw [hW, mem_box] at this
        rw [mem_box]
        omega
    · rw [inside, Set.mem_ofPred_eq, hg, edgeFaces_gapBond]
      exact ⟨hi', hi'⟩
    · rw [border, cut_apply, Set.indicator_of_mem hgA.1, Set.indicator_of_notMem hgA.2.1,
        Pi.one_apply, add_zero]
    · obtain ⟨e, he, rfl | rfl⟩ := hv.1
      exacts [(hTK he).1, (hTK he).2]
  -- the probabilities of the gates
  have h3 := isLikelihoodPath_lowerRatio (L := L') (n := N) hq hs hs₀
  obtain ⟨⟨x1, x2, x3⟩, y1, y2, y3⟩ := nearProb_le_mul h3 hkn h₀ h₁
  obtain ⟨z1, z2⟩ := nearProb_neg_mem h3 C ψ n
  have h4 := hP₀ g
  have h5 : 0 < rightRatio L i j q s c n :=
    div_pos (toldWeight_pos (seen_mem (fun _ => hq) _) _)
      (toldWeight_pos (seen_mem (fun _ => hq) _) _)
  have h6 := abs_le.1 (hc n le_rfl)
  rw [h2]
  clear h2 h3 h₀ h₁ hP
  generalize nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ n = x at *
  generalize nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) n = y at *
  generalize nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ k = x' at *
  generalize nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) k = y' at *
  generalize rightRatio L i j q s c n = R at *
  have hx' : 0 < x' := x1.trans_le x2
  have hy' : 0 < y' := y1.trans_le y2
  obtain ⟨u, hu⟩ : ∃ u, u = exp (ψ n) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = exp C := ⟨_, rfl⟩
  have hu₀ : 0 < u := hu ▸ exp_pos _
  have hw₀ : 0 < w := hw ▸ exp_pos _
  rw [exp_sub, ← hu, ← hw, div_mul_eq_mul_div, div_le_iff₀ hw₀] at z1
  rw [exp_add, ← hu, ← hw] at z2
  have h7 : exp (2 * C) = w * w := by rw [hw, ← exp_add, two_mul]
  have h8 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h9 : 0 < 1 - P g := by linarith [h4.2]
  rw [h7]
  rcases h8 (c g) with h8 | h8
  · have h10 : P g / (1 - P g) = x' / y' := by
      rw [div_eq_div_iff h9.ne' hy'.ne', ← hr, mul_comm]
    rw [← hg, h8, typeSign, if_pos rfl, one_smul] at h6
    have h11 : u ≤ R * w := by
      rw [hu, hw, ← exp_log h5, ← exp_add, exp_le_exp]; linarith
    have h12 : R ≤ u * w := by
      rw [hu, hw, ← exp_log h5, ← exp_add, exp_le_exp]; linarith
    rw [if_pos h8, h10, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hy', le_div_iff₀ hy',
      one_mul]
    constructor
    · calc x' * R ≤ M * x * (u * w) := mul_le_mul x3 h12 h5.le (by positivity)
        _ = M * w * (u * x) := by ring
        _ ≤ M * w * (y * w) := mul_le_mul_of_nonneg_left z1 (by positivity)
        _ = M * (w * w) * y := by ring
        _ ≤ M * (w * w) * y' := mul_le_mul_of_nonneg_left y2 (by positivity)
    · calc y' ≤ M * (u * w * x) := y3.trans (mul_le_mul_of_nonneg_left z2 hM.le)
        _ = M * w * (x * u) := by ring
        _ ≤ M * w * (x' * (R * w)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul x2 h11 hu₀.le hx'.le) (by positivity)
        _ = M * (w * w) * (x' * R) := by ring
  · have h10 : (1 - P g) / P g = y' / x' := by
      rw [div_eq_div_iff h4.1.ne' hx'.ne', hr, mul_comm]
    rw [← hg, h8, typeSign, if_neg one_ne_zero, neg_one_smul, Pi.neg_apply] at h6
    have h11 : 1 ≤ R * (u * w) := by
      rw [hu, hw, ← exp_log h5, ← exp_add, ← exp_add, one_le_exp_iff]; linarith
    have h12 : R * u ≤ w := by
      rw [hu, hw, ← exp_log h5, ← exp_add, exp_le_exp]; linarith
    rw [if_neg (h8 ▸ one_ne_zero), h10, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hx',
      le_div_iff₀ hx', one_mul]
    constructor
    · calc y' * R ≤ M * (u * w * x) * R :=
          mul_le_mul_of_nonneg_right (y3.trans (mul_le_mul_of_nonneg_left z2 hM.le)) h5.le
        _ = M * w * (x * (R * u)) := by ring
        _ ≤ M * w * (x' * w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul x2 h12 (by positivity) hx'.le) (by positivity)
        _ = M * (w * w) * x' := by ring
    · calc x' ≤ M * x * 1 := by rw [mul_one]; exact x3
        _ ≤ M * x * (R * (u * w)) := mul_le_mul_of_nonneg_left h11 (by positivity)
        _ = M * w * R * (u * x) := by ring
        _ ≤ M * w * R * (y * w) := mul_le_mul_of_nonneg_left z1 (by positivity)
        _ = M * (w * w) * R * y := by ring
        _ ≤ M * (w * w) * R * y' := mul_le_mul_of_nonneg_left y2 (by positivity)
        _ = M * (w * w) * (y' * R) := by ring

/-- **The error at a balanced gate.**  Let the bond across the gap balance the gates of the scale
`k`, and let the probability of a gate decrease by at most the factor `M` up to the scale `n`.  Then
on a balanced gate of the scale `k` the bonds between the two scales, together with the bond across
the gap, leave the relative sign of the two parts of the column open. -/
theorem le_noiseMean_balancedGate [NeZero L'] (hq : 0 < q ∧ q < 1) (hs : Monotone s)
    (hs₀ : s 0 = 0) (hkn : k ≤ n) (hsk : 1 ≤ s k) (hN : s n ≤ N) (hL' : 2 * N + 3 ≤ L')
    (hi : i + N + 2 ≤ L) (hj : N ≤ j + 1) (hj' : j + N + 3 ≤ L) {M : ℝ} (hM : 0 < M)
    (h₀ : 0 < nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ n *
      nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) n)
    (h₁ : nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ k *
      nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) k ≤
        M * (nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ n *
          nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) n))
    {P : ZMod L × ZMod L × Fin 2 → ℝ} (hP₀ : ∀ e, 0 < P e ∧ P e < 1)
    (hP : ∀ e ∈ rightDisc L i j (s n), P e = q)
    (hr : (1 - P (gapBond L i j)) * nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ k =
      P (gapBond L i j) * nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) k)
    {D : Set (ZMod L × ZMod L × Fin 2)}
    (hD : insert (gapBond L i j) (rightDisc L i j (s k)) ⊆ D)
    (hD' : D ⊆ inside (edgeFaces L) (box L i (i + s n) (j + 1 - s n) (j + s n)))
    {A S : Set (ZMod L × ZMod L)}
    (hA : box L i i (j + 1) (j + s k) ⊆ A) (hA' : A ⊆ box L i i (j + 1) (j + s n))
    (hS : box L i i (j + 1 - s k) j ⊆ S) (hS' : S ⊆ box L i i (j + 1 - s n) j) :
    (2 * M ^ 2 * exp (2 * C))⁻¹ * noiseMean P ((balancedGate L i j q s C ψ k).indicator 1) ≤
      noiseMean (seen P D) fun c => (balancedGate L i j q s C ψ k).indicator 1 c *
        setError (edgeFaces L) (seen P D) A S c := by
  have hk := hs hkn
  obtain ⟨f, hf⟩ : ∃ f : (ZMod L × ZMod L × Fin 2 → ZMod 2) → ℝ,
      f = (balancedGate L i j q s C ψ k).indicator 1 := ⟨_, rfl⟩
  have h2 : ∀ c, 0 ≤ f c := fun c => hf ▸ Set.indicator_nonneg (fun _ _ => zero_le_one) c
  have h3 : ∀ {c c'}, (c ∈ balancedGate L i j q s C ψ k ↔ c' ∈ balancedGate L i j q s C ψ k) →
      f c = f c' := fun {c c'} h => by
    simp only [hf, Set.indicator, h, Pi.one_apply]
  rw [← hf]
  refine le_trans ?_ (noiseMean_mul_setError_mono (A := box L i i (j + 1) (j + s n))
    (S := box L i i (j + 1 - s n) j) hP₀ hD' hA' hS'
    (Set.disjoint_left.2 fun v hv hv' => by rw [mem_box] at hv hv'; omega) h2
    (fun c c' hc => h3 (mem_balancedGate_congr hs fun e he => hc e (hD he)))
    fun c σ a b ha hb => h3 (add_cut_mem_balancedGate (a := a) (b := b) hs (by omega) (by omega) hsk
      fun v hv => ?_))
  · -- gates of the large scale
    have h4 : ∀ c, (balancedGate L i j q s C ψ n).indicator 1 c * (2 * (M * exp (2 * C)))⁻¹ ≤
        f c * setError (edgeFaces L)
          (seen P (inside (edgeFaces L) (box L i (i + s n) (j + 1 - s n) (j + s n))))
          (box L i i (j + 1) (j + s n)) (box L i i (j + 1 - s n) j) c := fun c => by
      by_cases hc : c ∈ balancedGate L i j q s C ψ n
      · obtain ⟨h5, h6⟩ := toldRatio_mem_of_mem_balancedGate hq hs hs₀ hkn (by omega) (by omega)
          (by omega) hM h₀ h₁ hP₀ hP hr hc
        rw [Set.indicator_of_mem hc, Pi.one_apply, one_mul, hf,
          Set.indicator_of_mem (balancedGate_anti hkn hc), Pi.one_apply, one_mul]
        exact inv_le_setError (seen_mem hP₀ _) (by positivity) h5 h6
      · rw [Set.indicator_of_notMem hc, zero_mul]
        exact mul_nonneg (h2 c) (div_nonneg (le_min (toldWeight_pos (seen_mem hP₀ _) _).le
          (toldWeight_pos (seen_mem hP₀ _) _).le) (add_pos (toldWeight_pos (seen_mem hP₀ _) _)
            (toldWeight_pos (seen_mem hP₀ _) _)).le)
    refine le_trans ?_ (noiseMean_mono (seen_mem hP₀ _) h4)
    have h5 : noiseMean (seen P (inside (edgeFaces L) (box L i (i + s n) (j + 1 - s n) (j + s n))))
        ((balancedGate L i j q s C ψ n).indicator 1) =
          noiseMean P ((balancedGate L i j q s C ψ n).indicator 1) :=
      noiseMean_congr (S := insert (gapBond L i j) (rightDisc L i j (s n))) (fun c c' hc => by
        simp only [Set.indicator, mem_balancedGate_congr (q := q) (C := C) (ψ := ψ) hs hc,
          Pi.one_apply]) fun e he => if_pos <| by
        rcases he with rfl | he
        exacts [gapBond_mem_inside (by omega) (by omega) (by omega) (by omega), he.1]
    obtain ⟨⟨x1, x2, x3⟩, y1, y2, y3⟩ :=
      nearProb_le_mul (isLikelihoodPath_lowerRatio (L := L') (n := N) hq hs hs₀) hkn h₀ h₁
    have h6 := noiseMean_balancedGate (C := C) (ψ := ψ) hq hs hN hL' hi hj hj' hP
    have h7 := noiseMean_balancedGate (C := C) (ψ := ψ) hq hs (hk.trans hN) hL' hi hj hj'
      fun e he => hP e (rightDisc_mono L i j hk he)
    have h8 := hP₀ (gapBond L i j)
    have h9 : noiseMean P f ≤ M * noiseMean P ((balancedGate L i j q s C ψ n).indicator 1) := by
      rw [hf, h6, h7, mul_add, mul_left_comm, mul_left_comm M]
      exact add_le_add (mul_le_mul_of_nonneg_left x3 (by linarith))
        (mul_le_mul_of_nonneg_left y3 h8.1.le)
    have h10 : noiseMean (seen P (inside (edgeFaces L)
        (box L i (i + s n) (j + 1 - s n) (j + s n)))) (fun c =>
        (balancedGate L i j q s C ψ n).indicator 1 c * (2 * (M * exp (2 * C)))⁻¹) =
          noiseMean P ((balancedGate L i j q s C ψ n).indicator 1) * (2 * (M * exp (2 * C)))⁻¹ := by
      rw [← h5, noiseMean, noiseMean, sum_mul]
      exact sum_congr rfl fun c _ => (mul_assoc _ _ _).symm
    rw [h10, inv_mul_le_iff₀ (by positivity)]
    refine h9.trans_eq ?_
    field_simp
  · split_ifs with h
    · exact ha v (hA (by rw [mem_box] at *; omega))
    · exact hb v (hS (by rw [mem_box] at *; omega))

/-- **The error at a balanced gate** when the bonds in a box to the right of the column are seen. -/
theorem le_noiseMean_balancedGate_box [NeZero L'] {x₂ y₁ y₂ : ℕ} {r : ℝ} (hq : 0 < q ∧ q < 1)
    (hr₀ : 0 < r ∧ r < 1) (hs : Monotone s) (hs₀ : s 0 = 0) (hkn : k ≤ n) (hsk : 1 ≤ s k)
    (hN : s n ≤ N) (hL' : 2 * N + 3 ≤ L') (hi : i + N + 2 ≤ L) (hj : N ≤ j + 1)
    (hj' : j + N + 3 ≤ L) {M : ℝ} (hM : 0 < M)
    (h₀ : 0 < nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ n *
      nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) n)
    (h₁ : nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ k *
      nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) k ≤
        M * (nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ n *
          nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) n))
    (hr : (1 - r) * nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ k =
      r * nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) k)
    (hx₂ : i + s k ≤ x₂ ∧ x₂ ≤ i + s n) (hy₁ : y₁ + s k ≤ j + 1 ∧ j + 1 ≤ y₁ + s n)
    (hy₂ : j + s k ≤ y₂ ∧ y₂ ≤ j + s n) {P : ZMod L × ZMod L × Fin 2 → ℝ}
    (hP : ∀ e, P e = if e = gapBond L i j then r else
      if e ∈ inside (edgeFaces L) (box L i x₂ y₁ y₂) then q else 1 / 2) :
    (2 * M ^ 2 * exp (2 * C))⁻¹ * noiseMean P ((balancedGate L i j q s C ψ k).indicator 1) ≤
      noiseMean P fun c => (balancedGate L i j q s C ψ k).indicator 1 c *
        setError (edgeFaces L) P (box L i i (j + 1) y₂) (box L i i y₁ j) c := by
  obtain ⟨P', hP'⟩ : ∃ P' : ZMod L × ZMod L × Fin 2 → ℝ, ∀ e, P' e =
    if e = gapBond L i j then r else q := ⟨_, fun _ => rfl⟩
  have hg : gapBond L i j ∈ inside (edgeFaces L) (box L i x₂ y₁ y₂) :=
    gapBond_mem_inside (by omega) (by omega) (by omega) (by omega)
  have h2 : P = seen P' (inside (edgeFaces L) (box L i x₂ y₁ y₂)) := funext fun e => by
    rw [hP, seen, hP']
    by_cases he : e = gapBond L i j
    · rw [if_pos he, if_pos (he ▸ hg), if_pos he]
    · rw [if_neg he, if_neg he]
  have h3 : ∀ e, e ∈ rightDisc L i j (s n) → P' e = q := fun e he => by
    rw [hP', if_neg fun h => gapBond_notMem_rightDisc (by omega) _ (h ▸ he)]
  have h4 : insert (gapBond L i j) (rightDisc L i j (s k)) ⊆
      inside (edgeFaces L) (box L i x₂ y₁ y₂) := by
    rintro e (rfl | he)
    exacts [hg, inside_mono (fun v hv => by rw [mem_box] at *; omega) he.1]
  have h5 : P' (gapBond L i j) = r := by rw [hP', if_pos rfl]
  have h6 := le_noiseMean_balancedGate (A := box L i i (j + 1) y₂) (S := box L i i y₁ j)
    (D := inside (edgeFaces L) (box L i x₂ y₁ y₂)) hq hs hs₀ hkn hsk hN hL' hi hj hj' hM h₀ h₁
    (P := P') (fun e => by rw [hP']; split_ifs; exacts [hr₀, hq]) h3 (by rw [h5, hr]) h4
    (inside_mono fun v hv => by rw [mem_box] at *; omega) (fun v hv => by rw [mem_box] at *; omega)
    (fun v hv => by rw [mem_box] at *; omega) (fun v hv => by rw [mem_box] at *; omega)
    fun v hv => by rw [mem_box] at *; omega
  have h7 : noiseMean P' ((balancedGate L i j q s C ψ k).indicator 1) =
      noiseMean P ((balancedGate L i j q s C ψ k).indicator 1) :=
    noiseMean_congr (S := insert (gapBond L i j) (rightDisc L i j (s k))) (fun c c' hc => by
      simp only [Set.indicator, mem_balancedGate_congr (q := q) (C := C) (ψ := ψ) hs hc,
        Pi.one_apply]) fun e he => by rw [h2, seen, if_pos (h4 he)]
  rwa [← h2, h7] at h6

end Gates

end AdditionalLemmas.RandomBond
