import Canon.Bridge.Proofs.Cluster.ThetaBases.Principal
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TropicalRun

/-!
# Sign coherence of the runs of basic tropical points

The runs of the basic positive points along mutations have, in the seed where the mutations end,
the coordinates of the chamber vectors of the seed where they start, as seen from the end in the
cluster with principal coefficients.  These vectors lie on one side of every hyperplane, so at
each index the coordinates of all the runs have one sign, and the run is linear on the
non-negative points.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_sign_tropicalXRun`: sign coherence.
* `GarsideBaxter.DonaldsonThomas.tropicalXRun_eq_sum`: linearity.
-/

open Cluster Matrix

namespace GarsideBaxter.DonaldsonThomas

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The exchangeable indices of the extension by principal coefficients. -/
abbrev principalIndices (I : Type*) [Fintype I] : Finset (I ⊕ I) :=
  (Finset.univ : Finset I).map Function.Embedding.inl

/-- An index as an exchangeable index of the extension. -/
def inlIndex (k : I) : principalIndices I :=
  ⟨.inl k, Finset.mem_map_of_mem _ (Finset.mem_univ k)⟩

/-- The indices as the exchangeable indices of the extension. -/
noncomputable def inlEquiv : I ≃ principalIndices I :=
  Equiv.ofBijective inlIndex
    ⟨fun a b h => Sum.inl_injective (Subtype.ext_iff.1 h), fun j => by
      obtain ⟨a, -, ha⟩ := Finset.mem_map.1 j.2
      exact ⟨a, Subtype.ext ha⟩⟩

/-- The square part of an extended matrix. -/
def squarePart (B : Matrix (I ⊕ I) (principalIndices I) ℤ) : Matrix I I ℤ :=
  Matrix.of fun i j => B (.inl i) (inlIndex j)

/-- The square part follows the mutations. -/
theorem squarePart_matrixMutation (B : Matrix (I ⊕ I) (principalIndices I) ℤ) (k : I) :
    squarePart (matrixMutation (fun j : principalIndices I => (j : I ⊕ I)) B (inlIndex k)) =
      matrixMutation id (squarePart B) k := by
  ext i j
  simp [squarePart, matrixMutation, inlIndex, Subtype.ext_iff]

/-- The least common multiple of multipliers one. -/
theorem multiplierLcm_one (ι : Type*) [Fintype ι] : multiplierLcm (fun _ : ι => (1 : ℕ+)) = 1 :=
  Nat.dvd_one.1 (Finset.lcm_dvd fun _ _ => dvd_refl 1)

/-- Without multipliers the coordinates of the walls are the coordinates. -/
theorem scaledMatrix_one {ι : Type*} [Fintype ι] {ex : Finset ι} (B : Matrix ι ex ℤ) :
    scaledMatrix (fun _ => 1) B = B := by
  ext i j
  simp [scaledMatrix, dualBasisPoint, multiplierLcm_one]

/-- A skew-symmetric matrix is the square part of one of full rank. -/
theorem exists_isScaledFullRank {η : Matrix I I ℤ} (hη : ∀ i j, η i j = -η j i) :
    ∃ B : Matrix (I ⊕ I) (principalIndices I) ℤ,
      IsScaledFullRank (fun _ => 1) B ∧ squarePart B = η ∧
        ∀ a i, B (.inr a) (inlIndex i) = if a = i then 1 else 0 := by
  let B₀ : Matrix I (Finset.univ : Finset I) ℤ := Matrix.of fun i j => η i j
  refine ⟨principalCoefficientMatrix B₀ fun _ => 1, ?_, ?_, fun a i => ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> rw [scaledMatrix_one]
    · exact principalCoefficientMatrix_skew fun i j => hη i j
    · intro i j
      simp [multiplierLcm_one]
    · exact principalCoefficientMatrix_mulVec_injective B₀ _
  · ext i j
    rfl
  · by_cases h : a = i <;> simp [principalCoefficientMatrix, inlIndex, multiplierLcm_one, h]

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {κ : Type*} [DecidableEq κ]

/-- The exchange of the variable at `k`, at real values. -/
noncomputable def exchangeValues (B : Matrix ι ex ℤ) (k : ex) (x : ι → ℝ) :
    ι → ℝ :=
  Function.update x (k : ι) ((∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat) / x k)

/-- An exchange keeps positive values positive. -/
theorem exchangeValues_pos (B : Matrix ι ex ℤ) (k : ex) {x : ι → ℝ}
    (hx : ∀ a, 0 < x a) (a : ι) : 0 < exchangeValues B k x a := by
  rcases eq_or_ne a (k : ι) with rfl | ha
  · rw [exchangeValues, Function.update_self]
    exact div_pos (add_pos (Finset.prod_pos fun i _ => pow_pos (hx i) _)
      (Finset.prod_pos fun i _ => pow_pos (hx i) _)) (hx _)
  · rw [exchangeValues, Function.update_of_ne ha]
    exact hx a

/-- The values of the variables after the exchanges at the entries of a list. -/
noncomputable def exchangeRun : Matrix ι ex ℤ → List ex → (ι → ℝ) → ι → ℝ
  | _, [], x => x
  | B, k :: rs, x => exchangeRun
      (matrixMutation (fun j : ex => (j : ι)) B k) rs
      (exchangeValues B k x)

omit [Fintype ι] in
/-- The exchangeable block follows the mutations. -/
theorem matrixMutation_equiv (e : κ ≃ ex) (B : Matrix ι ex ℤ) (k i j : κ) :
    matrixMutation (fun j : ex => (j : ι)) B (e k) (e i) (e j) =
      matrixMutation id (Matrix.of fun i j => B (e i) (e j)) k i j := by
  simp [matrixMutation, e.injective.eq_iff]

/-- The runs of the basic points are the chamber vectors of the first seed seen from the last, in
every matrix of full rank whose exchangeable block is that of the last seed. -/
theorem exists_isChamberVectors_tropicalXRun (e : κ ≃ ex) {ε : Matrix κ κ ℤ} (ks : List κ) :
    ∀ B : Matrix ι ex ℤ, IsScaledFullRank (fun _ => 1) B →
      (∀ i j, B (e i) (e j) = ks.foldl (matrixMutation id) ε i j) →
      ∃ v : ι → ι → ℤ,
        (∀ l i, v (e l) (e i) = tropicalXRun ε ks (Pi.single l 1) i) ∧
        ∀ x : ι → ℝ, (∀ a, 0 < x a) →
          IsChamberVectors (exchangeRun B (ks.reverse.map e) x) x B v := by
  induction ks using List.reverseRecOn with
  | nil =>
    intro B _ _
    exact ⟨_, fun l i => by simp [tropicalXRun, Pi.single_apply],
      fun x _ => .refl B⟩
  | append_singleton ks k ih =>
    intro B hB hsq
    set ε' := ks.foldl (matrixMutation id) ε with hε'
    set B' := matrixMutation (fun j : ex => (j : ι)) B (e k)
    have hsq' : ∀ i j, B' (e i) (e j) = ε' i j := fun i j => by
      simp only [B']
      rw [matrixMutation_equiv, show Matrix.of (fun i j => B (e i) (e j)) =
        matrixMutation id ε' k from Matrix.ext fun a b => by
          rw [Matrix.of_apply, hsq, List.foldl_append, List.foldl_cons, List.foldl_nil],
        matrixMutation_matrixMutation]
    obtain ⟨v, hrun, hv⟩ := ih B' (hB.matrixMutation _) hsq'
    obtain ⟨f, hf, hsign⟩ := (hv _ fun _ => one_pos).exists_sign (hB.matrixMutation _) (e k)
    refine ⟨fun a => shearPoint (e k : ι) (exchangeShift B (e k) f) (v a), fun l i => ?_,
      fun x hx => ?_⟩
    · beta_reduce
      rw [tropicalXRun_append, ← hε', tropicalXRun, tropicalXRun]
      have hl : 0 ≤ -f * tropicalXRun ε ks (Pi.single l 1) k := by
        have h := hsign (e l)
        rw [hrun] at h
        linarith
      by_cases hi : i = k
      · subst hi
        simp [shearPoint, tropicalXMutation, hrun]
      · rw [tropicalXMutation_eq ε' k _ hi (s := -f) (by omega) hl, shearPoint,
          Function.update_of_ne (fun h => hi (e.injective (Subtype.ext h)))]
        have hb : ε' i k = -B (e i) (e k) := by
          rw [← hsq']
          exact matrixMutation_of_eq _ B (e k) (e i : ι) (e k) (.inr rfl)
        simp [exchangeShift, hrun, hb]
    · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
        exchangeRun]
      refine .step (e k) f hf (fun a => (hx a).ne') (exchangeValues_pos B (e k) hx (e k)).ne'
        ?_ ?_ hsign
      · rw [exchangeValues, Function.update_self]
        exact mul_div_cancel₀ _ (hx _).ne'
      · rw [show Function.update x (e k : ι) (exchangeValues B (e k) x (e k)) =
          exchangeValues B (e k) x by simp [exchangeValues]]
        exact hv _ (exchangeValues_pos B (e k) hx)

end General

/-- **Sign coherence**: at every index the runs of all basic points have one sign. -/
theorem exists_sign_tropicalXRun {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i) (ks : List I)
    (k : I) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ l, 0 ≤ s * tropicalXRun ε ks (Pi.single l 1) k := by
  obtain ⟨B, hB, hsq, -⟩ := exists_isScaledFullRank (foldl_matrixMutation_skew ks hε)
  obtain ⟨v, hrun, hv⟩ := exists_isChamberVectors_tropicalXRun inlEquiv ks B hB fun i j =>
    congrFun (congrFun hsq i) j
  obtain ⟨f, hf, hsign⟩ := (hv _ fun _ => one_pos).exists_sign hB (inlEquiv k)
  refine ⟨-f, by omega, fun l => ?_⟩
  have h := hsign (inlEquiv l)
  rw [hrun] at h
  linarith

/-- A run is linear on the non-negative points. -/
theorem tropicalXRun_eq_sum {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i) (ks : List I)
    (p : I → ℤ) (hp : 0 ≤ p) :
    tropicalXRun ε ks p = ∑ l, p l • tropicalXRun ε ks (Pi.single l 1) := by
  induction ks using List.reverseRecOn with
  | nil => simp [tropicalXRun, ← Pi.single_smul, Finset.univ_sum_single]
  | append_singleton ks k ih =>
    obtain ⟨s, hs, hsl⟩ := exists_sign_tropicalXRun hε ks k
    simp only [tropicalXRun_append, tropicalXRun]
    rw [ih, tropicalXMutation_sum _ k p hp _ hs hsl]

end GarsideBaxter.DonaldsonThomas
