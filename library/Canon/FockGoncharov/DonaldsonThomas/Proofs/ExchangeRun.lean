import Canon.FockGoncharov.DonaldsonThomas.Proofs.SignCoherence
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Origin

/-!
# Variables and coordinates along a path with principal coefficients

Along a path of exchanges the coordinates `∏ a, x a ^ (-B a i)` follow the mutations of
coordinates and the rows of the coefficients follow the tropical mutations of the opposite matrix.
The variables at the end of a path are determined by its chamber vectors, which have no
coordinates at the coefficients when the rows of the coefficients are non-negative at the start.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exchangeRun_eq_of_vectors`: the vectors determine the variables.
* `GarsideBaxter.DonaldsonThomas.vector_inr_eq_zero`: the coordinates at the coefficients vanish.
* `GarsideBaxter.DonaldsonThomas.coordinateValues_run`: coordinates follow `xMutationRun`.
* `GarsideBaxter.DonaldsonThomas.coefficientRow_run`: coefficients follow `tropicalXRun`.
-/

open Cluster Matrix Filter Topology

namespace GarsideBaxter.DonaldsonThomas

variable {I : Type*} [Fintype I] [DecidableEq I]
  {B : Matrix (I ⊕ I) (principalIndices I) ℤ}

/-- An exchange of an extended matrix. -/
def mutateExtended (B : Matrix (I ⊕ I) (principalIndices I) ℤ) (k : I) :
    Matrix (I ⊕ I) (principalIndices I) ℤ :=
  matrixMutation (fun j : principalIndices I => (j : I ⊕ I)) B (inlIndex k)

/-- The square part after the exchanges. -/
theorem squarePart_foldl (rs : List I) :
    ∀ B : Matrix (I ⊕ I) (principalIndices I) ℤ,
      squarePart (rs.foldl mutateExtended B) = rs.foldl (matrixMutation id) (squarePart B) := by
  induction rs with
  | nil => exact fun _ => rfl
  | cons k rs ih =>
    intro B
    rw [List.foldl_cons, ih, List.foldl_cons, mutateExtended, squarePart_matrixMutation]

/-- The values at the coefficients are not exchanged. -/
theorem exchangeRun_inr (rs : List (principalIndices I)) :
    ∀ (B : Matrix (I ⊕ I) (principalIndices I) ℤ) (x : I ⊕ I → ℝ) (a : I),
      exchangeRun B rs x (.inr a) = x (.inr a) := by
  induction rs with
  | nil => exact fun _ _ _ => rfl
  | cons k rs ih =>
    intro B x a
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 k.2
    simp [exchangeRun, exchangeValues, ih, ← hi]

/-- The coordinates of the seed with the matrix `B` and the variables `x`. -/
noncomputable def coordinateValues (B : Matrix (I ⊕ I) (principalIndices I) ℤ) (x : I ⊕ I → ℝ)
    (i : I) : ℝ :=
  ∏ a, x a ^ (-B a (inlIndex i))

/-- The coordinates after one exchange are the mutated coordinates. -/
theorem coordinateValues_step (hskew : ∀ i j, squarePart B i j = -squarePart B j i) (k : I)
    {x : I ⊕ I → ℝ} (hx : ∀ a, 0 < x a) :
    coordinateValues (mutateExtended B k) (exchangeValues B (inlEquiv k) x) =
      xMutationValue (squarePart B) k (coordinateValues B x) := by
  funext i
  set y := coordinateValues B x k with hy
  have hy0 : 0 < y := Finset.prod_pos fun a _ => zpow_pos (hx a) _
  have hkk : B (.inl k) (inlIndex k) = 0 := by
    have := hskew k k
    simp only [squarePart, of_apply] at this
    omega
  have hrest : ∀ a ∈ (Finset.univ : Finset (I ⊕ I)).erase (.inl k),
      exchangeValues B (inlEquiv k) x a = x a := fun a ha =>
    Function.update_of_ne (Finset.ne_of_mem_erase ha) _ _
  by_cases hi : i = k
  · subst hi
    simp only [xMutationValue, if_true, coordinateValues, ← Finset.prod_inv_distrib, ← zpow_neg,
      neg_neg]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [mutateExtended, matrixMutation_of_eq _ B _ a (inlIndex i) (.inr rfl), neg_neg]
    rcases eq_or_ne a (.inl i) with rfl | ha
    · simp [hkk]
    · rw [hrest a (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩)]
  · have hne : inlIndex i ≠ inlIndex k := by simpa [inlIndex, Subtype.ext_iff] using hi
    set e := B (.inl k) (inlIndex i) with he
    have hP : ∀ (b : I ⊕ I → ℕ), ∏ a, x a ^ b a = ∏ a, x a ^ (b a : ℤ) := fun b =>
      Finset.prod_congr rfl fun a _ => (zpow_natCast _ _).symm
    set N := ∏ a, x a ^ ((-B a (inlIndex k)).toNat : ℤ) with hN
    have hN0 : 0 < N := Finset.prod_pos fun a _ => zpow_pos (hx a) _
    have hnum : ∏ a, x a ^ (B a (inlIndex k)).toNat + ∏ a, x a ^ (-B a (inlIndex k)).toNat =
        N * (1 + y⁻¹) := by
      rw [hP, hP, mul_add, mul_one, add_comm, hy, coordinateValues, ← Finset.prod_inv_distrib,
        ← hN, add_right_inj, hN, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← zpow_neg, neg_neg, ← zpow_add₀ (hx a).ne']
      congr 1
      omega
    have hxk : exchangeValues B (inlEquiv k) x (.inl k) = N * (1 + y⁻¹) / x (.inl k) := by
      rw [← hnum]
      exact Function.update_self ..
    have hsplit : coordinateValues (mutateExtended B k) (exchangeValues B (inlEquiv k) x) i =
        (exchangeValues B (inlEquiv k) x (.inl k)) ^ e *
          ∏ a ∈ (Finset.univ : Finset (I ⊕ I)).erase (.inl k),
            x a ^ (-mutateExtended B k a (inlIndex i)) := by
      rw [coordinateValues, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (Sum.inl k)),
        mutateExtended, matrixMutation_of_eq _ B _ (.inl k) (inlIndex i) (.inl rfl), neg_neg, he]
      exact congrArg _ (Finset.prod_congr rfl fun a ha => by rw [hrest a ha])
    have hcoef : ∀ a ∈ (Finset.univ : Finset (I ⊕ I)).erase (.inl k),
        x a ^ (-mutateExtended B k a (inlIndex i)) = x a ^ (-B a (inlIndex i)) *
          (x a ^ (-B a (inlIndex k))) ^ max e 0 *
          (x a ^ ((-B a (inlIndex k)).toNat : ℤ)) ^ (-e) := fun a ha => by
      rw [mutateExtended, matrixMutation_of_ne _ B _ a (inlIndex i)
        (Finset.ne_of_mem_erase ha) hne, ← zpow_mul, ← zpow_mul, ← zpow_add₀ (hx a).ne',
        ← zpow_add₀ (hx a).ne', show B (inlIndex k : I ⊕ I) (inlIndex i) = e from rfl,
        Int.toNat_eq_max]
      congr 1
      linear_combination (-e) * max_zero_sub_max_neg_zero (B a (inlIndex k)) +
        B a (inlIndex k) * max_zero_sub_max_neg_zero e
    have hall : ∀ (c : I ⊕ I → ℤ), ∏ a, x a ^ c a =
        x (.inl k) ^ c (.inl k) * ∏ a ∈ (Finset.univ : Finset (I ⊕ I)).erase (.inl k), x a ^ c a :=
      fun c => (Finset.mul_prod_erase _ _ (Finset.mem_univ (Sum.inl k))).symm
    have hyi : coordinateValues B x i = x (.inl k) ^ (-e) *
        ∏ a ∈ (Finset.univ : Finset (I ⊕ I)).erase (.inl k), x a ^ (-B a (inlIndex i)) := by
      rw [coordinateValues, hall, he]
    have hyk : y = ∏ a ∈ (Finset.univ : Finset (I ⊕ I)).erase (.inl k),
        x a ^ (-B a (inlIndex k)) := by
      rw [hy, coordinateValues, hall, hkk, neg_zero, zpow_zero, one_mul]
    have hNk : N = ∏ a ∈ (Finset.univ : Finset (I ⊕ I)).erase (.inl k),
        x a ^ ((-B a (inlIndex k)).toNat : ℤ) := by
      rw [hN, hall, hkk]
      simp
    rw [hsplit, Finset.prod_congr rfl hcoef, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_zpow, Finset.prod_zpow, ← hyk, ← hNk, hxk]
    have hik : squarePart B i k = -e := hskew i k
    simp only [xMutationValue, hi, if_false, hik, neg_neg, hyi, ← hy]
    rcases lt_trichotomy e 0 with h | h | h
    · rw [max_eq_right h.le, zpow_zero, Int.sign_neg, Int.sign_eq_neg_one_of_neg h, neg_neg,
        zpow_neg_one, div_zpow, mul_zpow, mul_one, zpow_neg, zpow_neg]
      field_simp
    · simp [h]
    · rw [max_eq_left h.le, Int.sign_neg, Int.sign_eq_one_of_pos h, neg_neg, zpow_one, div_zpow,
        mul_zpow, zpow_neg, zpow_neg, show 1 + y = y * (1 + y⁻¹) by field_simp; ring, mul_zpow]
      field_simp

/-- The coordinates at the end of a run of exchanges. -/
theorem coordinateValues_run (rs : List I) :
    ∀ (B : Matrix (I ⊕ I) (principalIndices I) ℤ), (∀ i j, squarePart B i j = -squarePart B j i) →
      ∀ {x : I ⊕ I → ℝ}, (∀ a, 0 < x a) →
      coordinateValues (rs.foldl mutateExtended B) (exchangeRun B (rs.map inlEquiv) x) =
        xMutationRun (squarePart B) rs (coordinateValues B x) := by
  induction rs with
  | nil => exact fun _ _ _ _ => rfl
  | cons k rs ih =>
    intro B hB x hx
    have hsq : squarePart (mutateExtended B k) = matrixMutation id (squarePart B) k :=
      squarePart_matrixMutation B k
    have h := ih (mutateExtended B k)
      (fun i j => by rw [hsq]; exact matrixMutation_apply_eq_neg _ hB k i j)
      (exchangeValues_pos B (inlEquiv k) hx)
    rw [coordinateValues_step hB k hx, hsq] at h
    exact h

/-- The row of a coefficient after a run of exchanges. -/
theorem coefficientRow_run (rs : List I) :
    ∀ (B : Matrix (I ⊕ I) (principalIndices I) ℤ), (∀ i j, squarePart B i j = -squarePart B j i) →
      ∀ a, (fun i => rs.foldl mutateExtended B (.inr a) (inlIndex i)) =
        tropicalXRun (-squarePart B) rs (fun i => B (.inr a) (inlIndex i)) := by
  induction rs with
  | nil => exact fun _ _ _ => rfl
  | cons k rs ih =>
    intro B hB a
    have hsq : squarePart (mutateExtended B k) = matrixMutation id (squarePart B) k :=
      squarePart_matrixMutation B k
    rw [List.foldl_cons, ih (mutateExtended B k)
      (fun i j => by rw [hsq]; exact matrixMutation_apply_eq_neg _ hB k i j), tropicalXRun, hsq,
      matrixMutation_opposite]
    congr 1
    funext i
    by_cases hi : i = k
    · subst hi
      simp [mutateExtended, matrixMutation_of_eq _ B _ _ (inlIndex i) (.inr rfl),
        tropicalXMutation]
    · have hne : inlIndex i ≠ inlIndex k := by simpa [inlIndex, Subtype.ext_iff] using hi
      set r := B (.inr a) (inlIndex k) with hr
      set e := B (.inl k) (inlIndex i) with he
      have hik : -squarePart B i k = e := (hB k i).symm
      obtain ⟨s, hs, hsr⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 0 ≤ s * r :=
        (le_total 0 r).elim (fun h => ⟨1, .inl rfl, by simpa using h⟩)
          fun h => ⟨-1, .inr rfl, by simpa using h⟩
      rw [tropicalXMutation_eq _ k _ hi hs hsr, Matrix.neg_apply, hik, mutateExtended,
        matrixMutation_of_ne _ B _ (.inr a) (inlIndex i) (by simp [inlIndex]) hne,
        show B (inlIndex k : I ⊕ I) (inlIndex i) = e from rfl, ← hr]
      rcases hs with rfl | rfl
      · rw [one_mul] at hsr ⊢
        rw [max_eq_left hsr, add_assoc, ← mul_add, mul_comm _ r]
        congr 2
        omega
      · rw [neg_mul, one_mul] at hsr ⊢
        rw [max_eq_right (by omega : r ≤ 0), zero_mul, add_zero, mul_comm r]

/-- The series of a vector at a general point of the positive chamber gives the variable. -/
theorem exists_expansion (hB : IsScaledFullRank (fun _ => 1) B) :
    ∃ θ : (I ⊕ I → ℤ) → ((principalIndices I : Finset (I ⊕ I)) →₀ ℕ) → ℕ,
      (∀ g, θ g 0 = 1) ∧
      ∀ {rs : List (principalIndices I)} {v : I ⊕ I → I ⊕ I → ℤ},
        (∀ x : I ⊕ I → ℝ, (∀ a, 0 < x a) → IsChamberVectors (exchangeRun B rs x) x B v) →
        ∀ l, (Function.support (θ (v (.inl l)))).Finite ∧
          ∀ x : I ⊕ I → ℝ, (∀ a, 0 < x a) → exchangeRun B rs x (.inl l) =
            ∑ᶠ ν, (θ (v (.inl l)) ν : ℝ) *
              ∏ i, x i ^ (v (.inl l) + B *ᵥ (Nat.cast ∘ ν)) i := by
  obtain ⟨𝔇, h⟩ := hB.exists_isClusterDiagram
  obtain ⟨Q, hQpos, hQ⟩ : ∃ Q, (∀ i ∈ principalIndices I, 0 < Q i) ∧ IsGenericOn 0 Q := by
    obtain ⟨Q, hQ, hg⟩ := exists_isGenericOn_nhds (0 : I ⊕ I → ℤ) (intPairing_zero_left 1)
      ((isOpen_biInter_finset (s := principalIndices I)
        (f := fun l => {Q : I ⊕ I → ℝ | 0 < Q l})
        fun l _ => isOpen_lt continuous_const (continuous_apply l)).mem_nhds
          (Set.mem_iInter₂.2 fun l _ => by simp))
    exact ⟨Q, fun l hl => Set.mem_iInter₂.1 hQ l hl, hg⟩
  have hexp : ∀ g : I ⊕ I → ℤ,
      IsMultiplierExponent (fun _ => (1 : ℕ+)) (dualBasisPoint (fun _ => 1) g) :=
    isMultiplierExponent_dualBasisPoint _
  choose θ hθ using fun (g : I ⊕ I → ℤ) ν =>
    h.exists_nat_lineSum h.skew (hexp g) ν Q (hQ.isArrivalPoint _)
  refine ⟨θ, fun g => ?_, fun {rs v} hv l => ?_⟩
  · have h0 := hθ g 0
    rw [ScatteringDiagram.lineSum_eq_one_of_zero] at h0
    exact_mod_cast h0.symm
  have ha : ∀ i ∈ principalIndices I, (0 : ℤ) ≤ (Pi.single (.inl l) 1 : I ⊕ I → ℤ) i :=
    fun i _ => by rcases eq_or_ne i (Sum.inl l) with rfl | hi <;> simp [*]
  have hsum' : ∑ i, (Pi.single (.inl l) 1 : I ⊕ I → ℤ) i • v i = v (.inl l) := by
    simp [Pi.single_apply, Finset.sum_ite_eq']
  refine ⟨?_, fun x hx => ?_⟩
  · have hfin := ((hv (fun _ => 1) fun _ => one_pos).finsum_eq_prod hB ha h hQ hQpos).1
    rw [hsum'] at hfin
    refine hfin.subset fun ν hν h0 => hν ?_
    rw [hθ] at h0
    exact_mod_cast h0
  · have h1 := ((hv x hx).finsum_eq_prod hB ha h hQ hQpos).2
    rw [hsum', show ∏ i, exchangeRun B rs x i ^ (Pi.single (.inl l) 1 : I ⊕ I → ℤ) i =
      exchangeRun B rs x (.inl l) by simp [Pi.single_apply]] at h1
    rw [← h1]
    simp [hθ]

/-- Equal vectors at the start give equal variables. -/
theorem exchangeRun_eq_of_vectors (hB : IsScaledFullRank (fun _ => 1) B)
    {rs rs' : List (principalIndices I)} {v v' : I ⊕ I → I ⊕ I → ℤ}
    (hv : ∀ x : I ⊕ I → ℝ, (∀ a, 0 < x a) → IsChamberVectors (exchangeRun B rs x) x B v)
    (hv' : ∀ x : I ⊕ I → ℝ, (∀ a, 0 < x a) → IsChamberVectors (exchangeRun B rs' x) x B v')
    {l l' : I} (h : v (.inl l) = v' (.inl l')) {x : I ⊕ I → ℝ} (hx : ∀ a, 0 < x a) :
    exchangeRun B rs x (.inl l) = exchangeRun B rs' x (.inl l') := by
  obtain ⟨θ, -, hθ⟩ := exists_expansion hB
  rw [(hθ hv l).2 x hx, (hθ hv' l').2 x hx, h]

/-- A run of exchanges at values tending to positive numbers, but for one coefficient tending to
zero, tends to such values. -/
theorem tendsto_exchangeRun (rs : List (principalIndices I)) :
    ∀ (B : Matrix (I ⊕ I) (principalIndices I) ℤ) {j : I} {X : ℝ → I ⊕ I → ℝ},
      (∀ t, X t (.inr j) = t) →
      (∀ a, a ≠ .inr j → ∃ c > 0, Tendsto (fun t => X t a) (𝓝[>] 0) (𝓝 c)) →
      ∀ a, a ≠ .inr j → ∃ c > 0, Tendsto (fun t => exchangeRun B rs (X t) a) (𝓝[>] 0) (𝓝 c) := by
  induction rs with
  | nil => exact fun _ _ _ _ h => h
  | cons k rs ih =>
    intro B j X hj hX
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 k.2
    have hne : (k : I ⊕ I) ≠ .inr j := by simp [← hi]
    refine ih _ (X := fun t => exchangeValues B k (X t))
      (fun t => by simp [exchangeValues, hj, hne.symm]) fun a ha => ?_
    rcases eq_or_ne a (k : I ⊕ I) with rfl | hak
    · have hmon : ∀ b : I ⊕ I → ℕ, ∃ c, 0 ≤ c ∧ (b (.inr j) = 0 → 0 < c) ∧
          Tendsto (fun t => ∏ i, X t i ^ b i) (𝓝[>] 0) (𝓝 c) := fun b => by
        choose c hc hlim using hX
        let c' : I ⊕ I → ℝ := fun i => if h : i = .inr j then 0 else c i h
        have hlim' : ∀ i, Tendsto (fun t => X t i) (𝓝[>] 0) (𝓝 (c' i)) := fun i => by
          by_cases h : i = .inr j
          · simp only [c', h, hj]
            exact tendsto_id.mono_left nhdsWithin_le_nhds
          · simpa [c', h] using hlim i h
        refine ⟨∏ i, c' i ^ b i, Finset.prod_nonneg fun i _ => pow_nonneg ?_ _, fun h0 => ?_,
          tendsto_finsetProd _ fun i _ => (hlim' i).pow _⟩
        · by_cases h : i = .inr j
          · simp [c', h]
          · simp [c', h, (hc i h).le]
        · refine Finset.prod_pos fun i _ => ?_
          by_cases h : i = .inr j
          · simp [h, h0]
          · simpa [c', h] using pow_pos (hc i h) (b i)
      obtain ⟨p, hp0, hp, hplim⟩ := hmon fun i => (B i k).toNat
      obtain ⟨n, hn0, hn, hnlim⟩ := hmon fun i => (-B i k).toNat
      obtain ⟨c, hc, hlim⟩ := hX k hne
      refine ⟨(p + n) / c, div_pos ?_ hc, ?_⟩
      · rcases le_total 0 (B (.inr j) k) with h | h
        · linarith [hn (by omega)]
        · linarith [hp (by omega)]
      · simp only [exchangeValues, Function.update_self]
        exact (hplim.add hnlim).div hlim hc.ne'
    · obtain ⟨c, hc, hlim⟩ := hX a ha
      exact ⟨c, hc, hlim.congr fun t => (Function.update_of_ne hak _ _).symm⟩

/-- The vectors have no coordinate at a coefficient with a non-negative row at the start. -/
theorem vector_inr_eq_zero (hB : IsScaledFullRank (fun _ => 1) B) {rs : List (principalIndices I)}
    {v : I ⊕ I → I ⊕ I → ℤ}
    (hv : ∀ x : I ⊕ I → ℝ, (∀ a, 0 < x a) → IsChamberVectors (exchangeRun B rs x) x B v) {j : I}
    (hj : ∀ i, 0 ≤ B (.inr j) i) (l : I) : v (.inl l) (.inr j) = 0 := by
  obtain ⟨θ, hθ0, hθ⟩ := exists_expansion hB
  obtain ⟨hfin, hval⟩ := hθ hv l
  set w := v (.inl l)
  let X : ℝ → I ⊕ I → ℝ := fun t => Function.update (fun _ => 1) (.inr j) t
  obtain ⟨c, hc, hlim⟩ := tendsto_exchangeRun rs B (j := j) (X := X) (fun t => by simp [X])
    (fun a ha => ⟨1, one_pos, by simp [X, Function.update_of_ne ha]⟩) (.inl l) (by simp)
  set s := hfin.toFinset
  let μ : ((principalIndices I : Finset (I ⊕ I)) →₀ ℕ) → ℕ := fun ν =>
    ((B *ᵥ (Nat.cast ∘ ν)) (.inr j)).toNat
  have hsum : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      exchangeRun B rs (X t) (.inl l) = t ^ w (.inr j) * ∑ ν ∈ s, (θ w ν : ℝ) * t ^ μ ν := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hval _ fun a => by
      rcases eq_or_ne a (.inr j) with rfl | ha <;> simp [X, *],
      finsum_eq_sum_of_support_subset _ (s := s) fun ν hν => by
        simp only [s, Set.Finite.coe_toFinset, Function.mem_support]
        exact fun h0 => hν (by simp [h0]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Fintype.prod_eq_single (Sum.inr j) fun a ha => by simp [X, Function.update_of_ne ha]]
    have hnn : 0 ≤ (B *ᵥ (Nat.cast ∘ ν)) (.inr j) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hj i) (Int.natCast_nonneg _)
    simp only [X, Function.update_self, Pi.add_apply, μ, zpow_add₀ ht.ne']
    rw [← zpow_natCast t, Int.toNat_of_nonneg hnn]
    ring
  have h0s : (0 : (principalIndices I : Finset (I ⊕ I)) →₀ ℕ) ∈ s := by simp [s, hθ0]
  set L := ∑ ν ∈ s, (θ w ν : ℝ) * (0 : ℝ) ^ μ ν
  have hL : 0 < L := Finset.sum_pos' (fun ν _ => by positivity) ⟨0, h0s, by simp [μ, hθ0]⟩
  have hlimL : Tendsto (fun t : ℝ => ∑ ν ∈ s, (θ w ν : ℝ) * t ^ μ ν) (𝓝[>] 0) (𝓝 L) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun t : ℝ => t ^ w (.inr j)) (𝓝[>] 0) (𝓝 (c / L)) := by
    refine (hlim.div hlimL hL.ne').congr' ?_
    filter_upwards [hsum, hlimL.eventually_ne hL.ne'] with t h1 h2
    rw [Pi.div_apply, h1, mul_div_assoc, div_self h2, mul_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨N, hN⟩ := Int.exists_eq_neg_ofNat hneg.le
    have hN0 : N ≠ 0 := by rintro rfl; simp [hN] at hneg
    have htop : Tendsto (fun t : ℝ => t ^ w (.inr j)) (𝓝[>] 0) atTop :=
      ((tendsto_pow_atTop hN0).comp tendsto_inv_nhdsGT_zero).congr fun t => by
        simp [hN, zpow_neg, inv_pow]
    exact not_tendsto_nhds_of_tendsto_atTop htop _ hpow
  · obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hpos.le
    have hN0 : N ≠ 0 := by rintro rfl; simp [hN] at hpos
    have hz : Tendsto (fun t : ℝ => t ^ w (.inr j)) (𝓝[>] 0) (𝓝 0) := by
      simpa [hN, zero_pow hN0] using
        ((continuous_pow N).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact (div_pos hc hL).ne (tendsto_nhds_unique hz hpow)

end GarsideBaxter.DonaldsonThomas
