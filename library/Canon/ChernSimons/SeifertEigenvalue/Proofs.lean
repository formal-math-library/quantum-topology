/-
Proof of Mariño's eigenvalue-integral form of the U(N) invariant of a Seifert homology sphere.
-/
import Canon.ChernSimons.SeifertEigenvalue.Proofs.Contour
import Canon.ChernSimons.SeifertEigenvalue.Proofs.Splitting
import Canon.ChernSimons.SeifertEigenvalue.Statements

/-!
# The eigenvalue integral for Seifert homology spheres

The surgery formula of `U(N)` on a star of surgery chains is, with its constant, the signed sum of
the surgery sums.  That is the integral term less the residue terms on the walls, none for `U(1)`,
and the integral term becomes the eigenvalue integral on scaling the dual contour by `l / 2π`.

## Main results

* `ChernSimons.seifertTrivialContribution_eq_eigenvalueIntegral_proved`
-/

noncomputable section

open Finset MeasureTheory
open scoped Real

namespace ChernSimons

/-- The phase left by the change of contour, `s` being the sign of `H`: an eighth root of unity. -/
def eigenvaluePhase (N : ℕ) (s : ℤ) : ℂ :=
  Complex.exp (π * Complex.I * (s : ℂ) * (N : ℂ) ^ 2 / 4) *
    (-1) ^ (∑ i : Fin N, (Ioi i).card) * (contourDirection s)⁻¹ ^ (2 * N)

/-- The phase is an eighth root of unity. -/
theorem eigenvaluePhase_pow_eight (N : ℕ) (s : ℤ) :
    eigenvaluePhase N s ^ 8 = 1 := by
  have h : ∀ m : ℤ, Complex.exp (π * Complex.I * (m : ℂ) / 4) ^ 8 = 1 := fun m => by
    rw [← Complex.exp_nat_mul,
      show ((8 : ℕ) : ℂ) * (π * Complex.I * (m : ℂ) / 4) = (m : ℂ) * (2 * π * Complex.I) by
        push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  have h1 := h (s * (N : ℤ) ^ 2)
  push_cast at h1
  rw [eigenvaluePhase, mul_pow, mul_pow,
    show Complex.exp (π * Complex.I * (s : ℂ) * (N : ℂ) ^ 2 / 4)
      = Complex.exp (π * Complex.I * ((s : ℂ) * (N : ℂ) ^ 2) / 4) by congr 1; ring, h1,
    contourDirection, ← pow_mul _ (2 * N), mul_comm (2 * N) 8, pow_mul, inv_pow, h s, ← pow_mul,
    mul_comm _ 8, pow_mul]
  norm_num

-- The type takes its bound on `i - (j + 1)` from the statement, so that the two are identical.
set_option linter.auxLemma false in
-- The contour lemmas import C⋆-algebras, whose norm on `ℂ` would be another term than the
-- statement's.
attribute [local instance 2000] NormedField.toNormedCommRing in
/--
**Mariño's eigenvalue integral.**

Route: the surgery formula on a star of chains (`ChernSimons.unitaryPlumbingValue_seifertStar`, the
chains by `ChernSimons.exists_isSurgeryChain`).  The surgery link is a connected sum of Hopf links,
and its invariant, which the source finds by the formula for connected sums, is
`ChernSimons.unitaryLinkValue`.  The summed colours of a chain, the source's formula
for the operator of its `SL₂(ℤ)` matrix, are a determinant of one-variable Gauss kernels, by
Cauchy–Binet and quadratic reciprocity (`ChernSimons.chainDetValue_eq`); the centre absorbs their
residues into one period, the signature of the surgery link (`ChernSimons.signature_seifertStar`)
and the Dedekind sums (`ChernSimons.chain_framing_phase`) give the constant.  The source's formulas
of Weyl and of Freudenthal and de Vries are `SinhGaussian.det_exp_centred_eq_prod` and
`SinhGaussian.sum_centred_sq`.  The contours are moved one coordinate after another, which splits
off the residue terms (`ChernSimons.sum_seifertSurgerySum_eq_trivialContribution_sub`), and the
contour is scaled by `l / 2π` (`ChernSimons.integral_normalisedSummand_contour`).  The source moves
all contours at once and sums over the reducible connections `t`; for `H = ±1` only `t = 0` is
left. -/
theorem seifertTrivialContribution_eq_eigenvalueIntegral_proved :
    ∃ ε : ℕ → ℤ → ℂ,
      (∀ N : ℕ, 1 ≤ N → ∀ s : ℤ, (s = 1 ∨ s = -1) → IsOfFinOrder (ε N s)) ∧
      ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin n → ℕ) (q : Fin n → ℤ),
        (∀ j, 2 ≤ p j) → (Pairwise fun i j => Nat.Coprime (p i) (p j)) →
        (∀ j, IsCoprime (q j) (p j : ℤ)) → (seifertH p q = 1 ∨ seifertH p q = -1) →
        ∀ (N k : ℕ), 1 ≤ N →
          let l : ℕ := k + N
          let gs : ℂ := 2 * π * Complex.I / (l : ℂ)
          let P : ℕ := ∏ m, p m
          let H : ℤ := seifertH p q
          let ghat : ℂ := (P : ℂ) * gs / (H : ℂ)
          let ω : ℂ := Complex.exp (π * Complex.I * (H.sign : ℂ) / 4)
          let x : ℂ → (Fin n → Equiv.Perm (Fin N)) → Fin N → ℂ := fun δ w i =>
            ∑ m, (((N : ℂ) - 1) / 2 - ((w m i : ℕ) : ℂ) - (q m : ℂ) * δ) / (p m : ℂ)
          let F : ℂ → (Fin N → ℂ) → ℂ := fun δ β => ∑ w : Fin n → Equiv.Perm (Fin N),
            (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) * seifertWeightFunction k p q β (x δ w)
          let δ : ℂ := (((N + 1 + (k + 1) * P) % 2 : ℕ) : ℂ) / 2
          let K : ℂ := seifertSurgeryPrefactor N k p q * gs ^ N *
            Complex.exp (-(π * Complex.I * (H : ℂ) * (N : ℂ) * δ ^ 2) / ((l * P : ℕ) : ℂ))
          let W : Finset ℤ := Ico (min 0 (H * ((l * P : ℕ) : ℤ))) (max 0 (H * ((l * P : ℕ) : ℤ)))
          let T : ℂ := seifertTrivialContribution N k p q ω⁻¹
          (∀ u : ℝ, ((ω * (u : ℂ)) ^ 2 / ghat).im = 0 ∧ 0 ≤ ((ω * (u : ℂ)) ^ 2 / ghat).re) ∧
          (∀ u v : ℝ, 2 * Complex.sinh ((ω * (u : ℂ) - ω * (v : ℂ)) / 2) = 0 → u = v) ∧
          (∃ G : (Fin N → ℝ) → ℂ, Continuous G ∧ ∀ u : Fin N → ℝ, Function.Injective u →
            G u = seifertEigenvalueIntegrand p ghat l 0 fun i => ω * (u i : ℂ)) ∧
          Integrable (fun u : Fin N → ℝ =>
            seifertEigenvalueIntegrand p ghat l 0 fun i => ω * (u i : ℂ)) ∧
          Integrable (fun u : Fin N → ℝ => F 0 fun i => ω⁻¹ * (u i : ℂ)) ∧
          (∃ a : Fin n → List ℤ, ∀ j, IsSurgeryChain (p j) (q j) (a j)) ∧
          (∀ (a : Fin n → List ℤ) (ha : ∀ j, IsSurgeryChain (p j) (q j) (a j)),
            IsUnit (seifertStar 0 ha).linkingMatrix.det ∧
            (∃ c, ∀ v, (seifertStar 0 ha).linkingMatrix.mulVec c v ≡
              (seifertStar 0 ha).weight v [ZMOD 2]) ∧
            ∀ (hdet : (seifertStar 0 ha).linkingMatrix.det ≠ 0) c
              (hc : ∀ v, (seifertStar 0 ha).linkingMatrix.mulVec c v ≡
                (seifertStar 0 ha).weight v [ZMOD 2]),
              let Z : ℂ := (unitaryVacuumEntry N k : ℂ) * unitaryPlumbingValue N k
                (seifertStar 0 ha) (seifertStar_isAcyclic 0 ha) hdet c hc
              (Z = K * ∑ w : Fin n → Equiv.Perm (Fin N),
                  (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) * seifertSurgerySum k p q (x δ w)) ∧
              (Z = T - K * ∑ j : Fin N,
                  ∑ m ∈ (Fintype.piFinset fun _ : Fin j => W).filter fun m =>
                      ∀ i i', i ≠ i' → ¬ (l : ℤ) ∣ m i - m i',
                    rotatedContourIntegral ω⁻¹ fun u : Fin (N - (j + 1)) → ℂ =>
                      let β : Fin N → ℂ := fun i =>
                        if h : i < j then (m ⟨i, h⟩ : ℂ)
                        else if h : j < i then u ⟨i - (j + 1), Decidable.byContradiction fun a =>
                          seifertTrivialContribution_eq_eigenvalueIntegral._proof_1 N j i h a⟩ -
                            1 / 2 else 0
                      seifertResidueTerms (fun z : Fin 1 → ℂ => F δ (Function.update β j (z 0)))
                        ((W.filter fun z => ∃ i, (l : ℤ) ∣ z - m i).image
                            (fun (z : ℤ) _ => (z : ℂ)) ∪
                          (Ioi j ×ˢ Ioo 0 P).image
                            fun y _ => β y.1 + (H : ℂ) * (l : ℂ) * (y.2 : ℂ))) ∧
              (N = 1 → Z = T)) ∧
          T =
            ε N H.sign *
              (1 / ((N.factorial : ℂ) * ((Real.sqrt (P : ℝ) : ℂ)) ^ N)) *
              Complex.exp (gs * (-((N : ℂ) * ((N : ℂ) ^ 2 - 1)) * (seifertPhi p q : ℂ) / 24)) *
              rotatedContourIntegral ω fun β : Fin N → ℂ =>
                (1 / (2 * π : ℂ)) ^ N * seifertEigenvalueIntegrand p ghat l 0 β := by
  refine ⟨eigenvaluePhase, fun N _ s _ => isOfFinOrder_iff_pow_eq_one.2
    ⟨8, by norm_num, eigenvaluePhase_pow_eight N s⟩, ?_⟩
  intro n hn p q hp hcop hq hH N k hN
  obtain ⟨K', rfl⟩ : ∃ K', n = K' + 2 := ⟨n - 2, by omega⟩
  intro l gs P H ghat ω x F δ K W T
  have hl : 0 < k + N := by omega
  have hp0 : ∀ m, p m ≠ 0 := fun m => by have := hp m; omega
  have hP : 0 < P := prod_pos fun j _ => Nat.pos_of_ne_zero (hp0 j)
  have hsign : H.sign = H := by
    rcases hH with h | h <;> simp only [H, h] <;> rfl
  have hω : ω = contourDirection H := by simp only [ω, hsign, contourDirection]
  have hdual : ω⁻¹ = SurgerySplitting.dualLine H := by
    rw [hω, contourDirection, SurgerySplitting.dualLine, ← Complex.exp_neg, neg_div]
  have hsq := fun u : ℝ => contour_sq_div (l := k + N) hH hl hP (u : ℂ)
  have hδ : δ = (FurtherTheory.weightShift N k (∏ m, p m : ℕ) : ℂ) / 2 := by
    have h : FurtherTheory.weightShift N k (P : ℤ) = ((N + 1 + (k + 1) * P) % 2 : ℕ) := by
      rw [FurtherTheory.weightShift, ← Int.add_mul_emod_self_left _ 2 1]
      push_cast
      ring_nf
    rw [h, Int.cast_natCast]
  have hsplit := sum_seifertSurgerySum_eq_trivialContribution_sub rfl hN k p q hp0 hcop hq hH hδ
    (C := K) rfl
  rw [← hdual] at hsplit
  have hvalue : ∀ (a : Fin (K' + 2) → List ℤ) (ha : ∀ j, IsSurgeryChain (p j) (q j) (a j))
      (hdet : (seifertStar 0 ha).linkingMatrix.det ≠ 0) c
      (hc : ∀ v, (seifertStar 0 ha).linkingMatrix.mulVec c v ≡
        (seifertStar 0 ha).weight v [ZMOD 2]),
      (unitaryVacuumEntry N k : ℂ) *
          unitaryPlumbingValue N k (seifertStar 0 ha) (seifertStar_isAcyclic 0 ha) hdet c hc =
        K * ∑ w : Fin (K' + 2) → Equiv.Perm (Fin N), (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) *
          seifertSurgerySum k p q (x δ w) := fun a ha hdet c hc => by
    rw [unitaryPlumbingValue_seifertStar a rfl p q hp hcop hq hH k hl ha hdet c hc, mul_assoc,
      regularWeightSum_eq_sum_seifertSurgerySum k hl p q hp0, ← hδ, ← mul_assoc]
    rfl
  refine ⟨fun u => ?_, fun u v h => ?_, ?_, ?_, ?_, ?_,
    fun a ha => ⟨?_, ?_, fun hdet c hc => ⟨hvalue a ha hdet c hc, (hvalue a ha hdet c hc).trans ?_,
      fun hN1 => (hvalue a ha hdet c hc).trans ?_⟩⟩, ?_⟩
  · rw [hω, hsq u, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
  · by_contra hne
    refine RotatedContour.sinh_ne_zero (contourDirection_re_ne_zero hH) (sub_ne_zero.2 hne) ?_
    rw [hω, mul_eq_zero, ← mul_sub, ← Complex.ofReal_sub] at h
    exact h.resolve_left two_ne_zero
  · exact ⟨_, continuous_seifertEigenvalueIntegrand_contour rfl p hH hl hP, fun u _ => by rw [hω]⟩
  · rw [hω]
    exact integrable_seifertEigenvalueIntegrand_contour rfl p hH hl hP
  · obtain ⟨c, hc⟩ := FurtherTheory.SeifertSplitting.exists_fibreSum_eq (N := N) k p q hp0 0
    have h : F 0 = FurtherTheory.fibreSum k p q 0 := rfl
    simp only [h, hc, add_zero, hω, seifertSurgerySummand_eq (K := K') rfl]
    exact ((integrable_normalisedSummand_contour rfl k p hH hl hP).const_mul _).const_mul _
  · choose a ha using fun j => exists_isSurgeryChain (p := (p j : ℤ)) (q := q j)
      (hq j).symm
    exact ⟨a, ha⟩
  · exact Int.isUnit_iff.2 (sq_eq_one_iff.1 (det_linkingMatrix_seifertStar_sq a p q hp hq hH ha))
  · exact exists_characteristic_seifertStar a p q hp hq hH ha
  · exact hsplit
  · refine hsplit.trans ?_
    subst hN1
    simp [T, seifertResidueTerms, FurtherTheory.SeifertSplitting.wallPoints, rotatedContourIntegral]
  · simp only [T]
    rw [FurtherTheory.seifertTrivialContribution_eq_summand k p q hp0, hsign,
      seifertSurgeryPrefactor, eigenvaluePhase,
      rotatedContourIntegral, rotatedContourIntegral, hω]
    simp only [seifertSurgerySummand_eq (K := K') rfl]
    rw [integral_const_mul, integral_normalisedSummand_contour rfl k p hH hl hP,
      integral_const_mul, hsign]
    have hf := sumFactor_mul (K := K') rfl N (l := ((k + N : ℕ) : ℂ))
    simp only [ghat, gs, P, l, H, two_mul, pow_add]
    set J := ∫ u : Fin N → ℝ, seifertEigenvalueIntegrand p _ (k + N) 0 fun i =>
      contourDirection (seifertH p q) * (u i : ℂ)
    have : ((k + N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have : contourDirection (seifertH p q) ≠ 0 := Complex.exp_ne_zero _
    generalize (-(-2 * Complex.I) ^ K') ^ (∑ i : Fin N, (Ioi i).card) = c at hf ⊢
    generalize (Complex.I / 2) ^ ((((K' + 2 : ℕ) : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ)) = z
      at hf ⊢
    have hg : (-1) ^ (N * (N - 1) / 2) * z * c = 1 :=
      mul_left_cancel₀ (pow_ne_zero N (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        ‹(π : ℂ) ≠ 0›) Complex.I_ne_zero) ‹((k + N : ℕ) : ℂ) ≠ 0›)) (by linear_combination hf)
    simp only [← two_mul, one_div, inv_pow, div_pow, mul_pow]
    field_simp
    linear_combination J /
      ((N.factorial : ℂ) * ((Real.sqrt ((∏ m, p m : ℕ) : ℝ) : ℂ)) ^ N) * hg

end ChernSimons

end
