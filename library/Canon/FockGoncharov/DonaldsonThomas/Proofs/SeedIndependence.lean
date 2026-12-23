import Canon.FockGoncharov.DonaldsonThomas.Proofs.ExchangeRun
import Canon.FockGoncharov.DonaldsonThomas.Proofs.MatrixReturn

/-!
# The condition on a Donaldson–Thomas transformation does not depend on the seed

A cluster Donaldson–Thomas sequence of a seed, conjugated by a mutation, is one of the mutated
seed.  The only run to compute is that of the basic point at the mutated index.  Its coordinates
are the chamber vector of the exchanged variable, which is read off the exchange relation at
values of the coefficients tending to zero, where each variable becomes its leading monomial.

## Main statements

* `GarsideBaxter.DonaldsonThomas.isClusterDTSequence_cons`: one mutation.
* `GarsideBaxter.DonaldsonThomas.isClusterDTSequence_conj_iff`: any seed of the mutation class.
-/

open Cluster Matrix Filter Topology

namespace GarsideBaxter.DonaldsonThomas

/-- The exchanges of a longer list: one more at the end. -/
theorem exchangeRun_concat {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} (rs : List ex)
    (k : ex) : ∀ (B : Matrix ι ex ℤ) (x : ι → ℝ),
      exchangeRun B (rs ++ [k]) x =
        exchangeValues (rs.foldl (matrixMutation fun j : ex => (j : ι)) B) k
          (exchangeRun B rs x) := by
  induction rs with
  | nil => exact fun _ _ => rfl
  | cons r rs ih => exact fun B x => ih _ _

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The exchanges keep positive values positive. -/
theorem exchangeRun_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} (rs : List ex) :
    ∀ (B : Matrix ι ex ℤ) {x : ι → ℝ}, (∀ a, 0 < x a) → ∀ a, 0 < exchangeRun B rs x a := by
  induction rs with
  | nil => exact fun _ _ hx => hx
  | cons k rs ih => exact fun B x hx => ih _ (exchangeValues_pos B k hx)

omit [DecidableEq I] in
/-- The identification of the indices with the exchangeable ones. -/
theorem inlEquiv_apply (k : I) : inlEquiv k = inlIndex k := rfl

/-- As all coefficients tend to zero, a variable tends to the monomial of its chamber vector. -/
theorem tendsto_variable {B : Matrix (I ⊕ I) (principalIndices I) ℤ}
    (hB : IsScaledFullRank (fun _ => 1) B)
    (hrow : ∀ a i, B (.inr a) (inlIndex i) = if a = i then 1 else 0)
    {rs : List (principalIndices I)} {v : I ⊕ I → I ⊕ I → ℤ}
    (hv : ∀ x : I ⊕ I → ℝ, (∀ a, 0 < x a) → IsChamberVectors (exchangeRun B rs x) x B v)
    (l : I) {z : I → ℝ} (hz : ∀ a, 0 < z a) :
    Tendsto (fun t => exchangeRun B rs (Sum.elim z fun _ => t) (.inl l)) (𝓝[>] 0)
      (𝓝 (∏ a, z a ^ v (.inl l) (.inl a))) := by
  obtain ⟨θ, hθ0, hθ⟩ := exists_expansion hB
  obtain ⟨hfin, hval⟩ := hθ hv l
  set w := v (.inl l)
  have hinr : ∀ (ν : (principalIndices I : Finset (I ⊕ I)) →₀ ℕ) (c : I),
      (B *ᵥ (Nat.cast ∘ ν)) (.inr c) = (ν (inlIndex c) : ℤ) := fun ν c => by
    rw [mulVec, dotProduct, ← inlEquiv.sum_comp, Finset.sum_eq_single c]
    · simp [inlEquiv_apply, hrow]
    · intro b _ hb
      simp [inlEquiv_apply, hrow, hb.symm]
    · simp
  have hw : ∀ c, w (.inr c) = 0 := fun c => vector_inr_eq_zero hB hv (fun i => by
    obtain ⟨i, rfl⟩ := inlEquiv.surjective i
    simp only [inlEquiv_apply, hrow]
    split <;> norm_num) l
  set s := hfin.toFinset
  let term : ((principalIndices I : Finset (I ⊕ I)) →₀ ℕ) → ℝ → ℝ := fun ν t =>
    (θ w ν : ℝ) * (∏ a, z a ^ (w + B *ᵥ (Nat.cast ∘ ν)) (.inl a)) * t ^ (∑ c, ν (inlIndex c))
  have hsum : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      exchangeRun B rs (Sum.elim z fun _ => t) (.inl l) = ∑ ν ∈ s, term ν t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hval _ fun a => by rcases a with a | a <;> simp [hz, ht],
      finsum_eq_sum_of_support_subset _ (s := s) fun ν hν => by
        simp only [s, Set.Finite.coe_toFinset, Function.mem_support]
        exact fun h0 => hν (by simp [h0])]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [term, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, hw, hinr,
      zero_add, zpow_natCast, Finset.prod_pow_eq_pow_sum, mul_assoc]
  have hlim : Tendsto (fun t => ∑ ν ∈ s, term ν t) (𝓝[>] 0) (𝓝 (∑ ν ∈ s, term ν 0)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h0 : (∑ ν ∈ s, term ν 0) = ∏ a, z a ^ w (.inl a) := by
    rw [Finset.sum_eq_single (0 : (principalIndices I : Finset (I ⊕ I)) →₀ ℕ)]
    · simp [term, hθ0, mulVec, dotProduct]
    · intro ν _ hν
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hν
      obtain ⟨c, rfl⟩ := inlEquiv.surjective j
      have hpos : (∑ c, ν (inlIndex c)) ≠ 0 := fun h0 =>
        hj (by simpa [inlEquiv_apply] using Finset.sum_eq_zero_iff.1 h0 c (Finset.mem_univ c))
      simp [term, hpos]
    · exact fun h => absurd (by simp [s, hθ0]) h
  rw [← h0]
  exact hlim.congr' (hsum.mono fun t ht => ht.symm)

/-- **One mutation**: the conjugate of a cluster Donaldson–Thomas sequence is one of the mutated
seed. -/
theorem isClusterDTSequence_cons {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i) {ks : List I}
    {π : Equiv.Perm I} (h : IsClusterDTSequence ε ks π) (k : I) :
    IsClusterDTSequence (matrixMutation id ε k) (k :: ks ++ [π k]) π := by
  set ε' := matrixMutation id ε k with hε'
  have hinv : matrixMutation id ε' k = ε := matrixMutation_matrixMutation _ _ _
  set η := ks.foldl (matrixMutation id) ε with hη
  have hend : (k :: ks).foldl (matrixMutation id) ε' = η := by rw [List.foldl_cons, hinv]
  have hrun : ∀ l, tropicalXRun ε ks (Pi.single l 1) = -Pi.single (π l) 1 := fun l => by
    funext i
    obtain ⟨j, rfl⟩ := π.surjective i
    simp [h.2 l j, Pi.single_apply]
  -- the run of the basic point at `k`
  have hkey : ∀ a, tropicalXRun ε' (k :: ks) (Pi.single k 1) a + -(Pi.single (π k) 1 : I → ℤ) a =
      ∑ i, max (ε i k) 0 * -(Pi.single (π i) 1 : I → ℤ) a := by
    intro a
    obtain ⟨B, hB, hsq, hrow⟩ := exists_isScaledFullRank (foldl_matrixMutation_skew ks hε)
    have hBskew : ∀ i j, squarePart B i j = -squarePart B j i := by
      rw [hsq]
      exact foldl_matrixMutation_skew ks hε
    obtain ⟨v, hv, hch⟩ := exists_isChamberVectors_tropicalXRun inlEquiv ks B hB
      fun i j => congrFun (congrFun hsq i) j
    obtain ⟨v', hv', hch'⟩ := exists_isChamberVectors_tropicalXRun inlEquiv (k :: ks) B hB
      fun i j => congrFun (congrFun (hsq.trans hend.symm) i) j
    set rs := ks.reverse.map inlEquiv with hrs
    have hrs' : (k :: ks).reverse.map inlEquiv = rs ++ [inlEquiv k] := by simp [hrs]
    have hfold : rs.foldl (matrixMutation fun j : principalIndices I => (j : I ⊕ I)) B =
        ks.reverse.foldl mutateExtended B := by
      rw [hrs, List.foldl_map]
      rfl
    set C := ks.reverse.foldl mutateExtended B
    have hinl : ∀ i, C (.inl i) (inlIndex k) = ε i k := fun i => by
      have h1 : squarePart C = ε := by
        rw [squarePart_foldl, hsq, foldl_matrixMutation_reverse]
      exact congrFun (congrFun h1 i) k
    have hinr : ∀ c, C (.inr c) (inlIndex k) = if c = π k then -1 else 0 := fun c => by
      have h1 := congrFun (coefficientRow_run ks.reverse B hBskew c) k
      simp only [hsq] at h1
      have h2 : (fun i => B (.inr c) (inlIndex i)) = (Pi.single c 1 : I → ℤ) := by
        funext j
        simp [hrow, Pi.single_apply, eq_comm]
      have h3 := hrun (π.symm c)
      rw [Equiv.apply_symm_apply] at h3
      rw [show C (.inr c) (inlIndex k) = _ from h1, h2, ← neg_neg (Pi.single c 1 : I → ℤ), ← h3,
        tropicalXRun_neg, tropicalXRun_reverse, Pi.neg_apply, Pi.single_apply]
      rcases eq_or_ne c (π k) with rfl | hc
      · simp
      · rw [if_neg hc, if_neg fun e => hc (by rw [e, Equiv.apply_symm_apply]), neg_zero]
    let z : I → ℝ := Function.update (fun _ => 1) a 2
    have hz : ∀ b, 0 < z b := fun b => by
      rcases eq_or_ne b a with rfl | hb <;> simp [z, *]
    have hmon : ∀ w : I → ℤ, ∏ b, z b ^ w b = (2 : ℝ) ^ w a := fun w => by
      rw [Fintype.prod_eq_single a fun b hb => by simp [z, Function.update_of_ne hb]]
      simp [z]
    let X : ℝ → I ⊕ I → ℝ := fun t => Sum.elim z fun _ => t
    have hrel : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        exchangeRun B ((k :: ks).reverse.map inlEquiv) (X t) (.inl k) *
            exchangeRun B rs (X t) (.inl k) =
          ∏ i, exchangeRun B rs (X t) (.inl i) ^ (ε i k).toNat +
            (∏ i, exchangeRun B rs (X t) (.inl i) ^ (-ε i k).toNat) * t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hX : ∀ b, 0 < X t b := by rintro (b | b) <;> simp [X, hz, ht]
      have hS : exchangeRun B rs (X t) (.inl k) ≠ 0 :=
        (exchangeRun_pos rs B hX _).ne'
      have hk : ((inlEquiv k : principalIndices I) : I ⊕ I) = .inl k := rfl
      have hk' : inlEquiv k = inlIndex k := rfl
      rw [hrs', exchangeRun_concat, exchangeValues, hk, Function.update_self, div_mul_cancel₀ _ hS,
        hfold, hk', Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp only [hinl, hinr, exchangeRun_inr]
      have hp : (∏ c, X t (.inr c) ^ (if c = π k then (-1 : ℤ) else 0).toNat) = 1 :=
        Finset.prod_eq_one fun c _ => by split <;> simp
      have hm : (∏ c, X t (.inr c) ^ (-(if c = π k then (-1 : ℤ) else 0)).toNat) = t := by
        rw [Fintype.prod_eq_single (π k) fun c hc => by simp [hc]]
        simp [X]
      rw [hp, hm, mul_one]
    have hL : ∀ i, Tendsto (fun t => exchangeRun B rs (X t) (.inl i)) (𝓝[>] 0)
        (𝓝 ((2 : ℝ) ^ (-(Pi.single (π i) 1 : I → ℤ) a))) := fun i => by
      have h1 := tendsto_variable hB hrow hch i hz
      rwa [hmon, show v (.inl i) (.inl a) = -(Pi.single (π i) 1 : I → ℤ) a from
        (hv i a).trans (congrFun (hrun i) a)] at h1
    have hL' := tendsto_variable hB hrow hch' k hz
    rw [hmon, show v' (.inl k) (.inl a) = _ from hv' k a] at hL'
    have h1 := (hL'.mul (hL k))
    have h2 := (tendsto_finsetProd Finset.univ fun i _ => (hL i).pow (ε i k).toNat).add
      ((tendsto_finsetProd Finset.univ fun i _ => (hL i).pow (-ε i k).toNat).mul
        ((tendsto_id (α := ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0))))
    have h3 := tendsto_nhds_unique (h1.congr' hrel) h2
    rw [mul_zero, add_zero, ← zpow_add₀ two_ne_zero] at h3
    simp only [← zpow_natCast, ← zpow_mul] at h3
    have hexp : ∀ f : I → ℤ, ∏ i, (2 : ℝ) ^ f i = 2 ^ ∑ i, f i := fun f =>
      Finset.cons_induction (by simp) (fun i s hi ih => by
        rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ two_ne_zero, ih]) Finset.univ
    rw [hexp] at h3
    rw [zpow_right_injective₀ two_pos (by norm_num) h3]
    exact Finset.sum_congr rfl fun i _ => by rw [Int.toNat_eq_max, mul_comm]
  have hC : ∀ j, tropicalXRun ε' (k :: ks) (Pi.single k 1) (π j) =
      (if j = k then 1 else 0) - max (ε j k) 0 := fun j => by
    have h1 := hkey (π j)
    rw [Finset.sum_eq_single j (fun i _ hi => by
      simp [Pi.single_eq_of_ne (π.injective.ne hi.symm)]) (by simp)] at h1
    simp only [Pi.single_apply, π.injective.eq_iff, if_true] at h1
    linarith
  have hkk : ε k k = 0 := by
    have := hε k k
    omega
  refine isClusterDTSequence_of_tropical (fun i j => matrixMutation_apply_eq_neg _ hε k i j)
    fun l i => ?_
  rw [tropicalXRun_append, hend]
  change tropicalXMutation η (π k) (tropicalXRun ε' (k :: ks) _) (π i) = _
  rcases eq_or_ne l k with rfl | hl
  · rcases eq_or_ne i l with rfl | hi
    · simp [tropicalXMutation, hC, hkk]
    · rw [tropicalXMutation_eq η _ _ (π.injective.ne hi) (s := 1) (.inl rfl) (by simp [hC, hkk]),
        hC, hC, hη, h.1 i l]
      simp [hi, hkk]
  · have hfirst : tropicalXMutation ε' k (Pi.single l 1) = (Pi.single l 1 : I → ℤ) := by
      funext j
      rcases eq_or_ne j k with rfl | hj <;> simp [tropicalXMutation, hl.symm, *]
    rw [tropicalXRun, hfirst, hinv, hrun]
    rcases eq_or_ne i k with rfl | hi
    · simp [tropicalXMutation, hl.symm]
    · simp [tropicalXMutation, π.injective.eq_iff, hl.symm, hi, Pi.single_apply]

omit [Fintype I] in
/-- Mutations along a list and back leave a tropical point in place. -/
theorem tropicalXRun_append_reverse (ε : Matrix I I ℤ) (js : List I) (x : I → ℤ) :
    tropicalXRun ε (js ++ js.reverse) x = x := by
  rw [tropicalXRun_append, tropicalXRun_reverse]

/-- The conjugate along any sequence of mutations. -/
theorem IsClusterDTSequence.conj : ∀ (js : List I) {ε : Matrix I I ℤ},
    (∀ i j, ε i j = -ε j i) → ∀ {ks : List I} {π : Equiv.Perm I}, IsClusterDTSequence ε ks π →
      IsClusterDTSequence (js.foldl (matrixMutation id) ε) (js.reverse ++ ks ++ js.map π) π
  | [], _, _, ks, _, h => by simpa using h
  | j :: js, _, hε, ks, π, h => by
    have := IsClusterDTSequence.conj js (fun a b => matrixMutation_apply_eq_neg _ hε j a b)
      (isClusterDTSequence_cons hε h j)
    simpa using this

/-- **Independence of the seed**: a sequence satisfies the condition in a seed exactly when its
conjugate satisfies it in any seed of the mutation class. -/
theorem isClusterDTSequence_conj_iff {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i)
    (js ks : List I) (π : Equiv.Perm I) :
    IsClusterDTSequence ε ks π ↔
      IsClusterDTSequence (js.foldl (matrixMutation id) ε) (js.reverse ++ ks ++ js.map π) π := by
  refine ⟨IsClusterDTSequence.conj js hε, fun h => isClusterDTSequence_of_tropical hε fun l i => ?_⟩
  have h1 := (IsClusterDTSequence.conj js.reverse (foldl_matrixMutation_skew js hε) h).2 l i
  rw [foldl_matrixMutation_reverse, List.reverse_reverse, List.map_reverse] at h1
  rw [show js ++ (js.reverse ++ ks ++ js.map π) ++ (js.map π).reverse =
      js ++ js.reverse ++ (ks ++ (js.map π ++ (js.map π).reverse)) by simp [List.append_assoc],
    tropicalXRun_append, tropicalXRun_append_reverse, List.foldl_append,
    foldl_matrixMutation_reverse, tropicalXRun_append, tropicalXRun_append_reverse] at h1
  exact h1

end GarsideBaxter.DonaldsonThomas
