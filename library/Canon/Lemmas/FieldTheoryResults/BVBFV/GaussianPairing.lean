/-
The pairing of two states by forms on configurations and degree by degree.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Existence
import Canon.Lemmas.FieldTheoryResults.BVBFV.PrincipalPart
import Canon.FieldTheoryResults.BVBFV.GaussianPairing

/-!
# The Gaussian pairing of states

The principal parts of two states are given by forms with logarithmic corners, so they have a
pairing, which does not depend on the forms.  The parts of these forms in the degrees of the fields
are principal kernels, and the signs of Wick's rule for them add up to one sign for the whole forms.
Hence the pairing is that of `FieldTheoryResults.BVBFV.IsDegreePairing`.

## Main results

* `FieldTheoryResults.BVBFV.exists_isGaussianPairing`: **two states have a pairing.**
* `FieldTheoryResults.BVBFV.IsGaussianPairing.coeff_eq`: it is computed by any forms for the principal parts.
* `FieldTheoryResults.BVBFV.IsGaussianPairing.unique`: **two functionals have at most one pairing.**
* `FieldTheoryResults.BVBFV.isGaussianPairing_iff`: **it is the pairing degree by degree.**
-/

open MeasureTheory Function
open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- **Two states have a pairing.** -/
theorem exists_isGaussianPairing [Fintype ι] (hA : IsClopen aPart)
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    {G : List (boundarySpace n N ι aPartᶜ).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN)
    (hG : G ∈ stateSpace ι aPartᶜ Empty Empty.elim oN) : ∃ z, IsGaussianPairing oN F G z := by
  choose mF κ hκ using exists_hasPrincipalForms hA hF
  choose mG κ' hκ' using exists_hasPrincipalForms hA.compl hG
  refine ⟨fun k => HahnSeries.ofSuppBddBelow (fun e : ℤ =>
    (Complex.I * (-1) ^ n) ^ k / (k.factorial : ℂ) *
      ∑ b, ∑ i, ∑ e₁ ∈ Finset.Icc (min (mF k) (mG k)) (e - k - min (mF k) (mG k)),
        ((κ k b i e₁ ×ˢ κ' k (fun a => !b a) i (e - k - e₁)).map fun x =>
          x.1.contraction oN b x.2).sum)
    ⟨2 * min (mF k) (mG k) + k, fun e he => le_of_not_gt fun hlt => he ?_⟩, fun k =>
    ⟨min (mF k) (mG k), κ k, fun b i => κ' k (fun a => !b a) i, fun b i e => ⟨fun he => ?_,
      (hκ k b i e).2.2, (hκ' k _ i e).2.2⟩, fun b i e e' x hx x' hx' => ?_, fun e => rfl⟩⟩
  · dsimp only
    rw [Finset.Icc_eq_empty (by linarith)]
    simp
  · exact ⟨(hκ k b i e).1 (lt_of_lt_of_le he (min_le_left _ _)),
      (hκ' k _ i e).1 (lt_of_lt_of_le he (min_le_right _ _))⟩
  · exact isConfigurationIntegrable_wedgeValue oN [x.2, x'.2] (List.forall_mem_cons.2
      ⟨(hκ k b i e).2.1 x hx, List.forall_mem_cons.2 ⟨(hκ' k _ i e').2.1 x' hx', by simp⟩⟩)

/-- **The pairing is computed by any forms that give the principal parts.** -/
theorem IsGaussianPairing.coeff_eq [Fintype ι] (hA : IsClopen aPart)
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    {G : List (boundarySpace n N ι aPartᶜ).Point → LaurentSeries ℂ} {z : ℕ → LaurentSeries ℂ}
    (h : IsGaussianPairing oN F G z) {m : ℤ}
    {κ κ' : (Fin k → Bool) → (Fin k → ι) → ℤ → List (PointForm n N k)}
    (hκ : ∀ b i e, (e ∈ Set.Iio m → κ b i e = [] ∧ κ' b i e = []) ∧
      HasPrincipalForms oN F b i e (κ b i e) ∧
      HasPrincipalForms oN G (fun a => !b a) i e (κ' b i e))
    (hint : ∀ b i e e', ∀ x ∈ κ b i e, ∀ x' ∈ κ' b i e',
      IsConfigurationIntegrable (emptyOrientation n) oN (x.mul x')) (e : ℤ) :
    (z k).coeff e = (Complex.I * (-1) ^ n) ^ k / (k.factorial : ℂ) *
      ∑ b, ∑ i, ∑ e₁ ∈ Finset.Icc m (e - k - m),
        ((κ b i e₁ ×ˢ κ' b i (e - k - e₁)).map fun x => x.1.contraction oN b x.2).sum := by
  obtain ⟨l, μ, μ', hμ, hint', hz⟩ := h k
  rw [hz e]
  refine congrArg _ (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_)
  have hS : ∀ e₁ e₂, ((μ b i e₁ ×ˢ μ' b i e₂).map fun x => x.1.contraction oN b x.2).sum =
      ((κ b i e₁ ×ˢ κ' b i e₂).map fun x => x.1.contraction oN b x.2).sum := fun e₁ e₂ =>
    HasPrincipalForms.sum_product_eq hA hA.compl (hμ b i e₁).2.1 (hκ b i e₁).2.1 (hμ b i e₂).2.2
      (hκ b i e₂).2.2 (fun x hx => hint' b i e₁ e₂ _ (List.mem_product.1 hx).1 _
        (List.mem_product.1 hx).2) (fun x hx => hint b i e₁ e₂ _ (List.mem_product.1 hx).1 _
        (List.mem_product.1 hx).2) fun r r' => ((wickExponent n b r r').negOnePow : ℤˣ)
  refine Finset.sum_congr_of_eq_on_inter (fun e₁ _ h => ?_) (fun e₁ _ h => ?_) fun e₁ _ _ => hS _ _
  · rw [hS]
    rcases (show e₁ < m ∨ e - k - e₁ < m by simp at h; omega) with h | h
    · simp [((hκ b i e₁).1 h).1]
    · simp [((hκ b i _).1 h).2]
  · rw [← hS]
    rcases (show e₁ < l ∨ e - k - e₁ < l by simp at h; omega) with h | h
    · simp [((hμ b i e₁).1 h).1]
    · simp [((hμ b i _).1 h).2]

/-- **Two functionals have at most one pairing.** -/
theorem IsGaussianPairing.unique [Fintype ι] (hA : IsClopen aPart)
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    {G : List (boundarySpace n N ι aPartᶜ).Point → LaurentSeries ℂ} {z z' : ℕ → LaurentSeries ℂ}
    (h : IsGaussianPairing oN F G z) (h' : IsGaussianPairing oN F G z') : z = z' := by
  funext k
  obtain ⟨m, κ, κ', hκ, hint, hz⟩ := h' k
  exact HahnSeries.ext (funext fun e => (h.coeff_eq hA hκ hint e).trans (hz e).symm)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- **The sign of Wick's rule for whole forms** and that for the degrees of the fields. -/
theorem pairingSign_mul_eq_wickExponent {D E : ℕ} (b : Fin k → Bool) (i : Fin k → ι)
    (γ : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (δ : (Fin k → N) → PowerVector n k [⋀^Fin E]→L[ℝ] ℝ) (q : Fin k → Fin (n + 1))
    (hqE : ∑ a, (q a : ℕ) = E) (hDE : D + E = k * n) :
    pairingSign n b q *
          (((formTerm γ).parameterExponent (letterKind b i) (fun a => (q a : ℕ))).negOnePow : ℤˣ) *
        (((formTerm δ).parameterExponent (letterKind (fun a => !b a) i)
          (fun a => ((q a).rev : ℕ))).negOnePow : ℤˣ) =
      (-1) ^ k * ((wickExponent n b D E).negOnePow : ℤˣ) := by
  rw [pairingSign_mul_parameterSigns b i γ δ (s := k + wickExponent n b D E) ?_ q hqE hDE,
    Int.negOnePow_add]
  · simp
  have hx : ∀ a, ((compositeDegree n (b a) 1 : ℤ) : ZMod 2) = letterParity n (b a) := fun a => by
    simpa using cast_compositeDegree (n := n) (b a) 0
  have hx' : ∀ a, ((compositeDegree n (!b a) 1 : ℤ) : ZMod 2) = letterParity n (b a) + n := by
    intro a
    rw [← letterParity_not]
    simpa using cast_compositeDegree (n := n) (!b a) 0
  have hkn : (k : ZMod 2) * n = D + E := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 2) hDE.symm
  have hX : ∑ a, letterParity n (b a) = (k : ZMod 2) + (D + E) + n * ∑ a, if b a then 1 else 0 := by
    rw [← hkn, Finset.mul_sum]
    have h : ∀ a, letterParity n (b a) = 1 + (n : ZMod 2) + n * if b a then 1 else 0 := fun a => by
      rw [letterParity]
      generalize (n : ZMod 2) = x
      cases b a <;> revert x <;> decide
    simp [h, Finset.sum_add_distrib]
  have h : ∀ k d e t s : ZMod 2,
      k + ((d + e) * (d + (k + (d + e) + t)) + e * (k + (d + e) + t) + s) =
        k + (d + e) + t + t + (d + e) * (k + (d + e) + t + e) + s + (k + (d + e) + t) * e := by
    decide
  simp only [wickExponent, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, hx, hx', hkn,
    hX, ← add_mul, Finset.filter_lt_eq_Ioi]
  exact h _ _ _ _ _

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- The signs of moving the fields past both forms cancel on the parts of the degrees of the
fields. -/
theorem neg_one_pow_mul_wedgeValue_blockPart {D E m : ℕ} (γ : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (δ : PowerVector n k [⋀^Fin E]→L[ℝ] ℝ) (q : Fin k → Fin (n + 1)) (v : Fin m → PowerVector n k) :
    (-1 : ℂ) ^ (D * ∑ a, (q a : ℕ)) * (-1) ^ (E * ∑ a, ((q a).rev : ℕ)) *
        ((wedgeValue [(⟨D, blockPart (fun r => n - (q r : ℕ)) γ⟩ : HomForm (PowerVector n k)),
          ⟨E, blockPart (fun r => (q r : ℕ)) δ⟩] v : ℝ) : ℂ) =
      ((wedgeValue [(⟨D, blockPart (fun r => n - (q r : ℕ)) γ⟩ : HomForm (PowerVector n k)),
        ⟨E, blockPart (fun r => (q r : ℕ)) δ⟩] v : ℝ) : ℂ) := by
  by_cases hD : D = ∑ a, (n - (q a : ℕ))
  swap
  · rw [blockPart_eq_zero_of_sum_ne hD, wedgeValue_eq_zero_of_mem (q := D) List.mem_cons_self]
    simp
  by_cases hE : E = ∑ a, (q a : ℕ)
  swap
  · rw [blockPart_eq_zero_of_sum_ne hE, wedgeValue_eq_zero_of_mem (q := E)
      (List.mem_cons_of_mem _ List.mem_cons_self)]
    simp
  rw [show ∑ a, ((q a).rev : ℕ) = D by simp [hD, Fin.val_rev], ← hE, mul_comm E, ← mul_pow]
  norm_num

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- **The signed sum over the degrees of the fields of the products of kernels** is the sum of the
products of the forms with the sign of Wick's rule. -/
theorem sum_pairingSign_kernelsProduct (b : Fin k → Bool) (i : Fin k → ι)
    {κ : List (PointForm n N k)} (κ' : List (PointForm n N k))
    (hκ : ∀ x ∈ κ, ∀ y, (∃ a, y a ∉ bif b a then aPart else aPartᶜ) → x.2.2 y = 0)
    (x : Fin 0 → Empty) (y : Fin k → N)
    (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) :
    ∑ q : Fin k → Fin (n + 1), pairingSign n b q *
        kernelsProduct (principalKernel aPart b i κ q)
          (principalKernel aPartᶜ (fun a => !b a) i κ' fun a => (q a).rev) x y v =
      (-1) ^ k * ∑ j : Fin κ.length, ∑ j' : Fin κ'.length, κ[(j : ℕ)].1 * κ'[(j' : ℕ)].1 *
        ((wickExponent n b κ[(j : ℕ)].2.1 κ'[(j' : ℕ)].2.1).negOnePow : ℤˣ) *
          productIntegrand (fun y => [⟨κ[(j : ℕ)].2.1, κ[(j : ℕ)].2.2 y⟩,
            ⟨κ'[(j' : ℕ)].2.1, κ'[(j' : ℕ)].2.2 y⟩]) x y v := by
  have hdeg : ∀ q : Fin k → Fin (n + 1),
      (fun r => n - ((q r).rev : ℕ)) = fun r => (q r : ℕ) := fun q => funext fun r => by
    have := (q r).isLt
    simp only [Fin.val_rev]
    omega
  simp (disch := (intro r; (try simp only [Fin.val_rev]); omega)) only
    [principalKernel, kernelsProduct_combinedKernel, hdeg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => ?_
  have h0 := hκ _ (List.getElem_mem j.2) y
  simp only [fieldCoefficient]
  generalize κ[(j : ℕ)] = f at h0 ⊢
  generalize κ'[(j' : ℕ)] = g
  obtain ⟨z, D, γ⟩ := f
  obtain ⟨z', E, δ⟩ := g
  have h1 := sum_pairingSign_wedgeValue b i γ δ (pairingSign_mul_eq_wickExponent b i γ δ) y
    fun r => (v r).2
  have h2 : (partsIndicator aPart b y : ℂ) *
        productIntegrand (fun y => [⟨D, γ y⟩, ⟨E, δ y⟩]) x y v =
      productIntegrand (fun y => [⟨D, γ y⟩, ⟨E, δ y⟩]) x y v := by
    by_cases h : ∀ a, y a ∈ bif b a then aPart else aPartᶜ
    · rw [partsIndicator_of_mem h, Complex.ofReal_one, one_mul]
    · have h3 : γ y = 0 := h0 (not_forall.1 h)
      simp only [productIntegrand, h3, wedgeValue_eq_zero_of_mem (q := D) List.mem_cons_self]
      simp
  have h4 := congrArg (fun s => (partsIndicator aPart b y : ℂ) * (z * z') * s) h1
  rw [Finset.mul_sum] at h4
  refine (Finset.sum_congr rfl fun q _ => ?_).trans (h4.trans ?_)
  · linear_combination pairingSign n b q * (partsIndicator aPart b y : ℂ) * z * z' *
      (((formTerm γ).parameterExponent (letterKind b i) fun a => (q a : ℕ)).negOnePow : ℤˣ) *
      (((formTerm δ).parameterExponent (letterKind (fun a => !b a) i)
        fun a => ((q a).rev : ℕ)).negOnePow : ℤˣ) *
      neg_one_pow_mul_wedgeValue_blockPart (γ y) (δ y) q fun r => (v r).2
  · rw [← h2]
    simp only [productIntegrand]
    ring

/-- **The pairing is the pairing degree by degree.** -/
theorem IsGaussianPairing.isDegreePairing [Fintype ι] (hA : IsClopen aPart)
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    {G : List (boundarySpace n N ι aPartᶜ).Point → LaurentSeries ℂ} {z : ℕ → LaurentSeries ℂ}
    (h : IsGaussianPairing oN F G z) : IsDegreePairing aPart oN F G z := by
  intro k
  obtain ⟨m, κ, κ', hκ, hint, hz⟩ := h k
  let K := fun b i (q : Fin k → Fin (n + 1)) e => principalKernel aPart b i (κ b i e) q
  let K' := fun b i (q : Fin k → Fin (n + 1)) e =>
    principalKernel aPartᶜ (fun a => !b a) i (κ' b i e) fun a => (q a).rev
  let S := fun b i e e' =>
    ((κ b i e ×ˢ κ' b i e').map fun x => x.1.contraction oN b x.2).sum
  have hI : ∀ b i e e', IsConfigurationIntegrable (emptyOrientation n) oN (fun x y v =>
        ∑ q, pairingSign n b q * kernelsProduct (K b i q e) (K' b i q e') x y v) ∧
      configurationIntegral (emptyOrientation n) oN (fun x y v =>
        ∑ q, pairingSign n b q * kernelsProduct (K b i q e) (K' b i q e') x y v) =
        (-1) ^ k * S b i e e' := by
    intro b i e e'
    let H : Fin (κ b i e).length → Fin (κ' b i e').length → (Fin 0 → Empty) → (Fin k → N) →
        (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun j j' x y v =>
      (κ b i e)[(j : ℕ)].1 * (κ' b i e')[(j' : ℕ)].1 *
        ((wickExponent n b (κ b i e)[(j : ℕ)].2.1 (κ' b i e')[(j' : ℕ)].2.1).negOnePow : ℤˣ) *
          productIntegrand (fun y => [⟨(κ b i e)[(j : ℕ)].2.1, (κ b i e)[(j : ℕ)].2.2 y⟩,
            ⟨(κ' b i e')[(j' : ℕ)].2.1, (κ' b i e')[(j' : ℕ)].2.2 y⟩]) x y v
    have h1 := fun j => configurationIntegral_finsetSum (oM := emptyOrientation n) (oN := oN)
      Finset.univ (H j) fun j' _ => (hint b i e e' _ (List.getElem_mem j.2) _
        (List.getElem_mem j'.2)).mul_left _
    have h2 := configurationIntegral_finsetSum (oM := emptyOrientation n) (oN := oN)
      Finset.univ (fun j x y v => ∑ j', H j j' x y v) fun j _ => (h1 j).1
    rw [show (fun x y v => ∑ q : Fin k → Fin (n + 1), pairingSign n b q *
        kernelsProduct (K b i q e) (K' b i q e') x y v) = fun x y v =>
          (-1) ^ k * ∑ j, ∑ j', H j j' x y v from funext₃ (sum_pairingSign_kernelsProduct b i _
            fun x hx => ((hκ b i e).2.1.1 x hx).2.1)]
    refine ⟨h2.1.mul_left _, (configurationIntegral_mul_left _ _ _ _).trans
      (congrArg _ (h2.2.trans ?_))⟩
    simp only [S]
    rw [sum_map_product, ← Fin.sum_univ_fun_getElem]
    refine Finset.sum_congr rfl fun j _ => (h1 j).2.trans ?_
    rw [← Fin.sum_univ_fun_getElem]
    exact Finset.sum_congr rfl fun j' _ => configurationIntegral_mul_left _ _ _ _
  refine ⟨K, K', fun b i q e => ⟨?_, ?_⟩, fun i e e' => ?_, fun e => ?_⟩
  · exact (hκ b i e).2.1.isPrincipalKernel hA q
  · exact (hκ b i e).2.2.isPrincipalKernel hA.compl fun a => (q a).rev
  · exact (configurationIntegral_finsetSum _ _ fun b _ => (hI b i e e').1).1
  · have h1 : ∀ i (e₁ : ℤ), configurationIntegral (emptyOrientation n) oN (fun x y v =>
        ∑ b, ∑ q, pairingSign n b q * kernelsProduct (K b i q e₁) (K' b i q (e - e₁ - k)) x y v) =
          (-1) ^ k * ∑ b, S b i e₁ (e - k - e₁) := fun i e₁ => by
      rw [(configurationIntegral_finsetSum _ _ fun b _ => (hI b i e₁ (e - e₁ - k)).1).2,
        Finset.mul_sum, sub_right_comm]
      exact Finset.sum_congr rfl fun b _ => (hI b i e₁ _).2
    have h2 : ∀ i, (Function.support fun e₁ : ℤ => (-1) ^ k * ∑ b, S b i e₁ (e - k - e₁)) ⊆
        Finset.Icc m (e - k - m) := fun i e₁ he => by
      by_contra hne
      refine he (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_))
      rcases (show e₁ < m ∨ e - k - e₁ < m by simp at hne; omega) with h | h
      · simp [S, ((hκ b i e₁).1 h).1]
      · simp [S, ((hκ b i _).1 h).2]
    simp only [h1]
    rw [hz e, Finset.sum_congr rfl fun i _ => finsum_eq_sum_of_support_subset _ (h2 i)]
    have h3 : (Complex.I * (-1) ^ (n + 1)) ^ k / (k.factorial : ℂ) * (-1) ^ k =
        (Complex.I * (-1) ^ n) ^ k / (k.factorial : ℂ) := by
      rw [div_mul_eq_mul_div, ← mul_pow, pow_succ]
      ring_nf
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm, ← mul_assoc, h3]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_comm)

/-- **The pairing of two states is the pairing degree by degree.** -/
theorem isGaussianPairing_iff [Fintype ι] (hA : IsClopen aPart)
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    {G : List (boundarySpace n N ι aPartᶜ).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN)
    (hG : G ∈ stateSpace ι aPartᶜ Empty Empty.elim oN) {z : ℕ → LaurentSeries ℂ} :
    IsGaussianPairing oN F G z ↔ IsDegreePairing aPart oN F G z := by
  refine ⟨fun h => h.isDegreePairing hA, fun h => ?_⟩
  obtain ⟨z', hz'⟩ := exists_isGaussianPairing hA hF hG
  rwa [PrincipalKernel.isDegreePairing_unique hA h (hz'.isDegreePairing hA)]

end FieldTheoryResults.BVBFV
