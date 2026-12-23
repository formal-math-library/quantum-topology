import Canon.Lemmas.Cluster.PairAlgebra
import Canon.Lemmas.Cluster.Reordering

/-!
# The upper bound of a quantum seed

The upper bound of a quantum seed is the intersection of its based quantum torus with the based
quantum tori of its mutations at all exchangeable indices. This file proves that the upper bound
does not change under mutation (Berenstein and Zelevinsky, Theorem 5.1). The key step is their
Lemma 5.8: the new cluster variable of two successive mutations, at `i` and then at `j`, lies in
the based quantum torus of the mutation at `j` alone.
-/

namespace Cluster

namespace QuantumSeed

open Matrix

open scoped Pointwise

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex ex' : Finset ι}

/-- The upper bound of a quantum seed: the intersection of its based quantum torus with the
based quantum tori of its mutations at all exchangeable indices. -/
noncomputable def upperBound (S : QuantumSeed v F ex) : Subalgebra k F :=
  S.torus ⊓ ⨅ i : ex, (S.mutate i).torus

/-- Membership in the upper bound of a seed. -/
theorem mem_upperBound (S : QuantumSeed v F ex) {x : F} :
    x ∈ S.upperBound ↔ x ∈ S.torus ∧ ∀ i : ex, x ∈ (S.mutate i).torus := by
  rw [upperBound, Algebra.mem_inf, Algebra.mem_iInf]

/-- The upper bound of a seed lies in its based quantum torus. -/
theorem upperBound_le_torus (S : QuantumSeed v F ex) : S.upperBound ≤ S.torus :=
  inf_le_left

/-- The cluster monomials of a seed lie in its upper bound. -/
theorem M_mem_upperBound (S : QuantumSeed v F ex) {α : ι → ℤ} (hα : ∀ i ∈ ex, 0 ≤ α i) :
    S.M α ∈ S.upperBound :=
  S.mem_upperBound.mpr ⟨S.Mspan_le_torus _ (S.M_mem_Mspan (Set.mem_univ α)),
    fun i => S.Mspan_le_torus_mutate i (S.M_mem_Mspan (hα i i.2))⟩

/-- The extreme term of a monomial of the mutation at `i` with non-negative exponent `s` at
`i`: for a term `M e` of the exchange binomial at `i` whose exponent at another index `j` is
non-negative while that of the other term is positive, a monomial of the mutation with exponent
`-1` at `j` differs from a monomial of the seed, with coefficient `1`, by an element with
non-negative exponents at `j`. -/
theorem mutate_M_sub_M_mem_Mspan (S : QuantumSeed v F ex) {i : ex} {j : ι} (hij : (i : ι) ≠ j)
    (γ e e' : ι → ℤ) (s : ℕ) (hγi : γ i = s) (hγj : γ j = -1) (he : 0 ≤ e j) (he' : 1 ≤ e' j)
    (hexch : S.exch i = S.M e' + S.M e)
    (hform : S.form (Function.update γ (i : ι) 0) (S.ePlus i) =
      S.form (Function.update γ (i : ι) 0) e) :
    (S.mutate i).M γ - S.M (Function.update γ (i : ι) 0 + (s : ℤ) • e) ∈
      S.Mspan {α | 0 ≤ α j} := by
  have hij' : j ≠ i := hij.symm
  have hR : S.exch i ^ s - S.M e ^ s ∈ S.Mspan {α | 1 ≤ α j} := by
    rw [hexch]
    refine S.Mspan_mono (fun α hα => ?_) (S.add_pow_sub_pow_mem_Mspan (fun α => α j)
      (fun _ _ => rfl) 0 (x := S.M e') (y := S.M e) (S.M_mem_Mspan ?_) (S.M_mem_Mspan he) s)
    · simpa using hα
    · simpa using he'
  have h1 : S.M (Function.update γ (i : ι) 0 + (s : ℤ) • e) =
      v ^ (-(s * S.form (Function.update γ (i : ι) 0) e)) •
        (S.M (Function.update γ (i : ι) 0) * S.M e ^ s) := by
    rw [S.M_add, S.form_smul_right, ← S.M_zpow, zpow_natCast]
  have h2 : (S.mutate i).M γ - S.M (Function.update γ (i : ι) 0 + (s : ℤ) • e) =
      v ^ (-(s * S.form (Function.update γ (i : ι) 0) e)) •
        (S.M (Function.update γ (i : ι) 0) * (S.exch i ^ s - S.M e ^ s)) := by
    rw [h1, S.mutate_M, mutM, hγi, hform, zpow_natCast, ← smul_sub, ← mul_sub]
  rw [h2]
  refine Submodule.smul_mem _ _ (S.mul_mem_Mspan_of (S.M_mem_Mspan (C := {α | α j = -1}) ?_) hR
    fun α hα β hβ => ?_)
  · change Function.update γ (i : ι) 0 j = -1
    rw [Function.update_of_ne hij']
    exact hγj
  · have h3 : α j = -1 := hα
    have h4 : 1 ≤ β j := hβ
    change 0 ≤ (α + β) j
    rw [Pi.add_apply]
    omega

/-- The sum of the two monomials whose exponents are those of the exchange relation at `j`
shifted by a vector vanishing at `j` lies in the based quantum torus of the mutation at `j`: it
is a monomial times the exchange binomial. -/
theorem M_add_M_mem_torus_mutate (S : QuantumSeed v F ex) (j : ex) {δ : ι → ℤ} (hδ : δ j = 0) :
    S.M (δ + S.ePlus j) + S.M (δ + S.eMinus j) ∈ (S.mutate j).torus := by
  have h1 : S.form δ (S.ePlus j) = S.form δ (S.eMinus j) := by
    rw [S.form_skew, S.form_ePlus_eq_form_eMinus j hδ, ← S.form_skew]
  have h2 : S.M (δ + S.ePlus j) + S.M (δ + S.eMinus j) =
      v ^ (-S.form δ (S.ePlus j)) • (S.M δ * S.exch j) := by
    rw [S.M_add, S.M_add, ← h1, ← smul_add, ← mul_add]
    rfl
  rw [h2]
  refine Subalgebra.smul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ((v ^ _ : kˣ) : k)
  · exact S.Mspan_le_torus_mutate j (S.M_mem_Mspan (show (0 : ℤ) ≤ δ j from hδ.ge))
  · rw [← S.mutate_M_single j]
    exact (S.mutate j).Mspan_le_torus _ ((S.mutate j).M_mem_Mspan (Set.mem_singleton _))

/-- Berenstein and Zelevinsky's Lemma 5.8: the exchange binomial at `j` of the mutation of a
seed at another index `i` lies in the based quantum torus of the mutation of the seed at `j`.
Here the column of `j` before the mutation is that of a seed `T` with the frame of `S`, and after
it that of a seed `U` with the frame of the mutation of `S`. -/
theorem exch_mutate_mem_torus_mutate (S : QuantumSeed v F ex) {T U : QuantumSeed v F ex'}
    (hST : S.SameFrame T) {i : ex} {j : ex'} (hij' : (i : ι) ≠ j)
    (hU : (S.mutate i).SameFrame U) (hBi : U.B i j = -T.B i j)
    (hBl : ∀ l : ι, l ≠ i → U.B l j =
      T.B l j + max (S.B l i) 0 * T.B i j + S.B l i * max (-T.B i j) 0) :
    U.exch j ∈ (T.mutate j).torus := by
  have hle : S.Mspan {α | 0 ≤ α j} ≤ Subalgebra.toSubmodule (T.mutate j).torus :=
    fun x hx => T.Mspan_le_torus_mutate j ((hST.Mspan_eq _).symm ▸ hx)
  obtain ⟨D, D', hD, hD', hDD'⟩ := hST.exists_mul_B_eq i j
  rw [hU.exch_eq j]
  rcases lt_trichotomy (T.B i j) 0 with hr | hr | hr
  · have ha : 0 < S.B j i := by
      by_contra hc
      nlinarith [mul_neg_of_neg_of_pos hr hD, mul_nonneg (neg_nonneg.mpr (not_lt.mp hc)) hD'.le]
    obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -T.B i j)
    have hγi : U.ePlus j i = s := by
      simp only [ePlus, hBi, Pi.single_apply, hij', if_false, sub_zero]
      omega
    have hγ'i : U.eMinus j i = 0 := by
      simp only [eMinus, hBi, Pi.single_apply, hij', if_false, sub_zero]
      omega
    have hform : S.form (Function.update (U.ePlus j) (i : ι) 0) (S.ePlus i) =
        S.form (Function.update (U.ePlus j) (i : ι) 0) (S.eMinus i) := by
      rw [S.form_skew, S.form_ePlus_eq_form_eMinus i (Function.update_self _ _ _), ← S.form_skew]
    have hA := S.mutate_M_sub_M_mem_Mspan hij' (U.ePlus j) (S.eMinus i) (S.ePlus i) s
      hγi (U.ePlus_self j) (by
        simp only [eMinus, Pi.single_apply, hij'.symm, if_false, sub_zero]
        omega) (by
        simp only [ePlus, Pi.single_apply, hij'.symm, if_false, sub_zero]
        omega) rfl hform
    have hlat : Function.update (U.ePlus j) (i : ι) 0 + (s : ℤ) • S.eMinus i =
        (U.eMinus j - T.eMinus j) + T.ePlus j := by
      funext l
      by_cases hl : l = i
      · subst hl
        simp only [Pi.add_apply, Pi.sub_apply, Function.update_self, Pi.smul_apply, smul_eq_mul,
          S.eMinus_self, hγ'i]
        simp only [ePlus, eMinus, Pi.single_apply, hij', if_false, sub_zero]
        omega
      · have h1 := hBl l hl
        have h2 : T.B i j = -(s : ℤ) := by omega
        have h3 := max_zero_sub_max_neg_zero (U.B l j)
        have h4 := max_zero_sub_max_neg_zero (T.B l j)
        have h7 := max_zero_sub_max_neg_zero (S.B l i)
        simp only [Pi.add_apply, Pi.sub_apply, Function.update_of_ne hl, Pi.smul_apply,
          smul_eq_mul]
        simp only [ePlus, eMinus, Pi.single_apply, hl, if_false, sub_zero]
        rw [h2] at h1
        have h5 : max (-(-(s : ℤ))) 0 = s := by omega
        rw [h5] at h1
        linear_combination h3 - h4 + h1 - (s : ℤ) * h7
    have hδ : (U.eMinus j - T.eMinus j) j = 0 := by
      rw [Pi.sub_apply, U.eMinus_self j, T.eMinus_self, sub_self]
    have h6 : (S.mutate i).M (U.ePlus j) + (S.mutate i).M (U.eMinus j) =
        ((S.mutate i).M (U.ePlus j) -
        S.M (Function.update (U.ePlus j) (i : ι) 0 + (s : ℤ) • S.eMinus i)) +
        (S.M ((U.eMinus j - T.eMinus j) + T.ePlus j) +
          S.M ((U.eMinus j - T.eMinus j) + T.eMinus j)) := by
      rw [hlat, sub_add_cancel, S.mutate_M_of_eq_zero i hγ'i]
      abel
    rw [h6]
    exact Subalgebra.add_mem _ (hle hA) (hST.M_eq ▸ T.M_add_M_mem_torus_mutate j hδ)
  · have hB0 : T.B i j = 0 := hr
    have hBeq : ∀ l : ι, U.B l j = T.B l j := by
      intro l
      by_cases hl : l = i
      · subst hl
        rw [hBi, hB0, neg_zero]
      · rw [hBl l hl, hB0]
        simp
    have hP : U.ePlus j = T.ePlus j := by
      funext l
      simp only [ePlus, hBeq]
    have hM : U.eMinus j = T.eMinus j := by
      funext l
      simp only [eMinus, hBeq]
    have hPi : T.ePlus j i = 0 := by simp [ePlus, hij', hB0]
    have hMi : T.eMinus j i = 0 := by simp [eMinus, hij', hB0]
    rw [hP, hM, S.mutate_M_of_eq_zero i hPi, S.mutate_M_of_eq_zero i hMi]
    rw [← hST.exch_eq j, ← T.mutate_M_single j]
    exact (T.mutate j).Mspan_le_torus _ ((T.mutate j).M_mem_Mspan (Set.mem_singleton _))
  · have ha : S.B j i < 0 := by
      by_contra hc
      nlinarith [mul_pos hr hD, mul_nonneg (not_lt.mp hc) hD'.le]
    obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hr.le
    have hγi : U.eMinus j i = s := by
      simp only [eMinus, hBi, Pi.single_apply, hij', if_false, sub_zero]
      omega
    have hγ'i : U.ePlus j i = 0 := by
      simp only [ePlus, hBi, Pi.single_apply, hij', if_false, sub_zero]
      omega
    have hA := S.mutate_M_sub_M_mem_Mspan hij' (U.eMinus j) (S.ePlus i) (S.eMinus i) s
      hγi (U.eMinus_self j) (by
        simp only [ePlus, Pi.single_apply, hij'.symm, if_false, sub_zero]
        omega) (by
        simp only [eMinus, Pi.single_apply, hij'.symm, if_false, sub_zero]
        omega) (add_comm _ _) rfl
    have hlat : Function.update (U.eMinus j) (i : ι) 0 + (s : ℤ) • S.ePlus i =
        (U.ePlus j - T.ePlus j) + T.eMinus j := by
      funext l
      by_cases hl : l = i
      · subst hl
        simp only [Pi.add_apply, Pi.sub_apply, Function.update_self, Pi.smul_apply, smul_eq_mul,
          S.ePlus_self, hγ'i]
        simp only [ePlus, eMinus, Pi.single_apply, hij', if_false, sub_zero]
        omega
      · have h1 := hBl l hl
        have h2 : T.B i j = s := by omega
        have h3 := max_zero_sub_max_neg_zero (U.B l j)
        have h4 := max_zero_sub_max_neg_zero (T.B l j)
        simp only [Pi.add_apply, Pi.sub_apply, Function.update_of_ne hl, Pi.smul_apply,
          smul_eq_mul]
        simp only [ePlus, eMinus, Pi.single_apply, hl, if_false, sub_zero]
        rw [h2] at h1
        have h5 : max (-(s : ℤ)) 0 = 0 := by omega
        rw [h5, mul_zero, add_zero] at h1
        linarith
    have hδ : (U.ePlus j - T.ePlus j) j = 0 := by
      rw [Pi.sub_apply, U.ePlus_self j, T.ePlus_self, sub_self]
    have h6 : (S.mutate i).M (U.ePlus j) + (S.mutate i).M (U.eMinus j) =
        ((S.mutate i).M (U.eMinus j) -
        S.M (Function.update (U.eMinus j) (i : ι) 0 + (s : ℤ) • S.ePlus i)) +
        (S.M ((U.ePlus j - T.ePlus j) + T.ePlus j) +
          S.M ((U.ePlus j - T.ePlus j) + T.eMinus j)) := by
      rw [hlat, sub_add_cancel, S.mutate_M_of_eq_zero i hγ'i]
      abel
    rw [h6]
    exact Subalgebra.add_mem _ (hle hA) (hST.M_eq ▸ T.M_add_M_mem_torus_mutate j hδ)

/-- The exchange binomial at `i` of the mutation at `i` is the old cluster variable at `i`. -/
theorem exch_mutate_self (S : QuantumSeed v F ex) (i : ex) :
    (S.mutate i).exch i = S.M (Pi.single (i : ι) 1) := by
  rw [exch, S.ePlus_mutate, S.eMinus_mutate]
  exact (S.M_single_eq_mutM i).symm

/-- The algebra of a pair of indices `i` and `j` of the mutation of a seed at `i` lies in the
based quantum torus of the mutation of the seed at `j`. As in Lemma 5.8, `T` and `U` give the
column of `j` before and after the mutation at `i`. -/
theorem pairAlgebra_mutate_le_torus_mutate (S : QuantumSeed v F ex) {T U : QuantumSeed v F ex'}
    (hST : S.SameFrame T) {i : ex} {j : ex'} (hij : (i : ι) ≠ j)
    (hU : (S.mutate i).SameFrame U) (hBi : U.B i j = -T.B i j)
    (hBl : ∀ l : ι, l ≠ i → U.B l j =
      T.B l j + max (S.B l i) 0 * T.B i j + S.B l i * max (-T.B i j) 0) :
    (S.mutate i).pairAlgebra U i j ≤ (T.mutate j).torus := by
  have hle : ∀ x ∈ S.Mspan {α | 0 ≤ α j}, x ∈ (T.mutate j).torus := fun x hx =>
    T.Mspan_le_torus_mutate j ((hST.Mspan_eq _).symm ▸ hx)
  have hzero : ∀ α : ι → ℤ, α j = 0 → S.M α ∈ (T.mutate j).torus := fun α hα =>
    hle _ (S.M_mem_Mspan (show (0 : ℤ) ≤ α j from hα.ge))
  refine Algebra.adjoin_le ?_
  rintro x (⟨α, ⟨hαi, hαj⟩, rfl⟩ | hx)
  · rw [S.mutate_M_of_eq_zero i hαi]
    exact hzero α hαj
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [S.mutate_M_single i]
      refine hle _ (Submodule.add_mem _ (S.M_mem_Mspan ?_) (S.M_mem_Mspan ?_))
      · simp [ePlus, hij.symm]
      · simp [eMinus, hij.symm]
    · rw [S.exch_mutate_self i]
      exact hzero _ (by simp [hij])
    · rw [S.mutate_M_of_eq_zero i (by simp [hij])]
      exact hle _ (S.M_mem_Mspan (show (0 : ℤ) ≤ _ by simp))
    · exact S.exch_mutate_mem_torus_mutate hST hij hU hBi hBl

/-- An element of the based quantum tori of a seed `S`, of its mutation at `i`, and of the
mutation at `j` of a seed `U` with the frame of the latter lies in the based quantum torus of the
mutation at `j` of the seed `T` with the frame of `S`, if the column of `j` of `U` is the mutation
at `i` of that of `T`. This is the step by which the upper bound does not change. -/
theorem mem_torus_mutate_of_mem_torus_mutate (S : QuantumSeed v F ex) {T U : QuantumSeed v F ex'}
    (hST : S.SameFrame T) {i : ex} {j : ex'} (hij : (i : ι) ≠ j)
    (hU : (S.mutate i).SameFrame U) (hBi : U.B i j = -T.B i j)
    (hBl : ∀ l : ι, l ≠ i → U.B l j =
      T.B l j + max (S.B l i) 0 * T.B i j + S.B l i * max (-T.B i j) 0)
    {y : F} (hy : y ∈ S.torus) (hyi : y ∈ (S.mutate i).torus) (hyj : y ∈ (U.mutate j).torus) :
    y ∈ (T.mutate j).torus :=
  S.pairAlgebra_mutate_le_torus_mutate hST hij hU hBi hBl
    ((S.mutate i).mem_pairAlgebra hU hij hyi (by rwa [S.mutate_mutate]) hyj)

/-- The upper bound of the mutation of a seed lies in the upper bound of the seed. -/
theorem upperBound_mutate_le (S : QuantumSeed v F ex) (i : ex) :
    (S.mutate i).upperBound ≤ S.upperBound := by
  intro y hy
  rw [mem_upperBound] at hy ⊢
  obtain ⟨hy₁, hy₂⟩ := hy
  have hyS : y ∈ S.torus := by
    have h1 := hy₂ i
    rwa [S.mutate_mutate] at h1
  refine ⟨hyS, fun j => ?_⟩
  by_cases hij : i = j
  · subst hij
    exact hy₁
  · exact S.mem_torus_mutate_of_mem_torus_mutate (SameFrame.refl S)
      (fun h => hij (Subtype.ext h)) (SameFrame.refl _)
      (S.matrixMutation_apply_of_eq i i j (Or.inl rfl))
      (fun l hl => S.matrixMutation_apply_of_ne i l j hl (Ne.symm hij)) hyS hy₁ (hy₂ j)

/-- Berenstein and Zelevinsky's Theorem 5.1: the upper bound of a quantum seed does not change
under mutation. -/
theorem upperBound_mutate (S : QuantumSeed v F ex) (i : ex) :
    (S.mutate i).upperBound = S.upperBound := by
  refine le_antisymm (S.upperBound_mutate_le i) ?_
  have h1 := (S.mutate i).upperBound_mutate_le i
  rwa [S.mutate_mutate] at h1

/-- Seeds reached from each other by mutations have the same upper bound. -/
theorem Reachable.upperBound_eq {S S' : QuantumSeed v F ex} (h : Reachable S S') :
    S'.upperBound = S.upperBound := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨i, hi⟩ := hstep
    rw [hi.eq_mutate, upperBound_mutate, ih]

/-- The upper bound of a quantum seed is its quantum upper cluster algebra. -/
theorem upperBound_eq_upperClusterAlgebra (S : QuantumSeed v F ex) :
    S.upperBound = S.upperClusterAlgebra := by
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · rw [mem_upperClusterAlgebra_iff]
    intro S' hS'
    rw [← hS'.upperBound_eq] at hx
    exact S'.upperBound_le_torus hx
  · rw [mem_upperClusterAlgebra_iff] at hx
    exact S.mem_upperBound.mpr ⟨hx S (Reachable.refl S),
      fun i => hx _ (S.isMutation_mutate i).reachable⟩

end QuantumSeed

end Cluster
