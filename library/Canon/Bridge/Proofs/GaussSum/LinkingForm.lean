/-
The normalised Gauss sum is determined by the presented group and its linking pairing.
-/
import Canon.Bridge.Proofs.GaussSum.UnimodularValue
import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Parity
import Canon.Other.Proofs.Lemmas.LinearAlgebra.PresentationTorsion

/-!
# Gauss sums and linking pairings

A symmetric integer matrix `A` presents the group `G = ℤ ^ ι / A ℤ ^ ι`, and on torsion classes
`x`, `y` with `A w = k y` it has the pairing `(x · w) / k` modulo one.  Two such matrices whose
groups are isomorphic, with the pairings matched on torsion, have the same normalised Gauss sums:
after a congruence to a nonsingular matrix and zeros they are stably congruent, and the number
of zeros is the rank of the group.

## Main result

* `Matrix.normalisedGaussSum_eq_of_linkingPairing`.
-/

open scoped Matrix
open Canon MurakamiOhtsukiOkada

namespace Matrix

variable {N : ℕ} [NeZero N] {ζ : ℂ}

/-- The value of the pairing of a congruent block matrix on the torsion witnesses is the pairing of
the nonsingular block. -/
theorem dotProduct_div_det_eq_dualPairing {s k : ℕ} {κ : Type*} [Fintype κ]
    {C : Matrix (Fin s) (Fin s) ℤ} {M : Matrix κ (Fin s ⊕ Fin k) ℤ}
    {M' : Matrix (Fin s ⊕ Fin k) κ ℤ} (hC : C.det ≠ 0) (hM : M' * M = 1) (x y : Fin s → ℤ) :
    (((M'ᵀ *ᵥ Sum.elim x 0) ⬝ᵥ (M *ᵥ Sum.elim (C.adjugate *ᵥ y) 0) : ℤ) : ℚ) / C.det =
      dualPairing C x y := by
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec,
    div_eq_iff (Int.cast_ne_zero.2 hC), mul_comm (dualPairing C x y) (C.det : ℚ),
    ← dualPairing_smul_right, sumElim_dotProduct_sumElim, zero_dotProduct, add_zero,
    ← dualPairing_mulVec_right hC, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]

/-- **The normalised Gauss sum is determined by the group and the linking pairing.**  Let `A` and
`A'` be symmetric integer matrices, presenting `G` and `G'` through `φ` and `φ'`, and let `Φ` be
an isomorphism of `G` with `G'` under which the pairings `(x · w) / k` on torsion classes agree
modulo one.  Then the two normalised Gauss sums are equal. -/
theorem normalisedGaussSum_eq_of_linkingPairing {ι ι' G G' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [AddCommGroup G] [AddCommGroup G']
    (h₂ : ζ ^ (2 * N) = 1) (hN : ζ ^ (N * N) = 1)
    (hp : MurakamiOhtsukiOkada.gaussSum N ζ (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0)
    (hn : MurakamiOhtsukiOkada.gaussSum N ζ (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0)
    {A : Matrix ι ι ℤ} {A' : Matrix ι' ι' ℤ} (hA : A.IsSymm) (hA' : A'.IsSymm)
    {φ : (ι → ℤ) →+ G} {φ' : (ι' → ℤ) →+ G'} (hφ : Function.Surjective φ)
    (hker : ∀ x, φ x = 0 ↔ ∃ u, A *ᵥ u = x) (hφ' : Function.Surjective φ')
    (hker' : ∀ x, φ' x = 0 ↔ ∃ u, A' *ᵥ u = x) (Φ : G ≃+ G')
    (hlk : ∀ (x v y w : ι → ℤ) (l k : ℤ) (x' y' w' : ι' → ℤ) (k' : ℤ), l ≠ 0 → k ≠ 0 → k' ≠ 0 →
      A *ᵥ v = l • x → A *ᵥ w = k • y → A' *ᵥ w' = k' • y' → φ' x' = Φ (φ x) →
      φ' y' = Φ (φ y) → ∃ z : ℤ,
        ((x ⬝ᵥ w : ℤ) : ℚ) / k - ((x' ⬝ᵥ w' : ℤ) : ℚ) / k' = z) :
    normalisedGaussSum N ζ A = normalisedGaussSum N ζ A' := by
  have hζ := ne_zero_of_pow_mul_self (N := N) hN
  obtain ⟨r, k, B, hB, hB0, hc⟩ := exists_congruent_fromBlocks_zero hA
  obtain ⟨r', k', B', hB', hB'0, hc'⟩ := exists_congruent_fromBlocks_zero hA'
  obtain ⟨hk, e, -⟩ := exists_torsion_equiv_matrixCokernel hφ hker hB0 hc
  obtain ⟨hk', e', -⟩ := exists_torsion_equiv_matrixCokernel hφ' hker' hB'0 hc'
  obtain rfl : k = k' := hk.symm.trans (Φ.toIntLinearEquiv.finrank_eq.trans hk')
  have hdet : B.det.natAbs = B'.det.natAbs := by
    rw [← natCard_matrixCokernel hB0, ← natCard_matrixCokernel hB'0]
    have htor : (Submodule.torsion ℤ G).map (Φ.toIntLinearEquiv : G →ₗ[ℤ] G') =
        Submodule.torsion ℤ G' := by
      ext g
      simp only [Submodule.mem_map, Submodule.mem_torsion_iff]
      constructor
      · rintro ⟨h, ⟨c, hc⟩, rfl⟩
        exact ⟨c, by rw [Submonoid.smul_def] at hc ⊢; rw [← map_smul, hc, map_zero]⟩
      · rintro ⟨c, hc⟩
        refine ⟨Φ.symm g, ⟨c, ?_⟩, by simp⟩
        rw [Submonoid.smul_def] at hc ⊢
        rw [← map_zsmul, hc, map_zero]
    exact Nat.card_congr ((e.toEquiv.trans
      ((Φ.toIntLinearEquiv.ofSubmodules _ _ htor).toEquiv)).trans e'.symm.toEquiv)
  -- the two presentations read in the adapted bases
  obtain ⟨T, T', hTT', hT'T, hT⟩ := hc
  obtain ⟨U, U', hUU', hU'U, hU⟩ := hc'
  have hAT : ∀ v, A *ᵥ (T *ᵥ v) = T'ᵀ *ᵥ (fromBlocks B 0 0 0 *ᵥ v) := fun v => by
    rw [← hT, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc T'ᵀ, ← Matrix.mul_assoc T'ᵀ,
      ← transpose_mul, hTT', transpose_one, Matrix.one_mul]
  have hAU : ∀ v, A' *ᵥ (U *ᵥ v) = U'ᵀ *ᵥ (fromBlocks B' 0 0 0 *ᵥ v) := fun v => by
    rw [← hU, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc U'ᵀ, ← Matrix.mul_assoc U'ᵀ,
      ← transpose_mul, hUU', transpose_one, Matrix.one_mul]
  have hUA : Uᵀ * A' =
      (fromBlocks B' 0 0 0 : Matrix (Fin r' ⊕ Fin k) (Fin r' ⊕ Fin k) ℤ) * U' := by
    rw [← hU, Matrix.mul_assoc (Uᵀ * A') U U', hUU', Matrix.mul_one]
  have hblock : ∀ {s : ℕ} (C : Matrix (Fin s) (Fin s) ℤ) (a : Fin s → ℤ) (b : Fin k → ℤ),
      fromBlocks C 0 0 (0 : Matrix (Fin k) (Fin k) ℤ) *ᵥ Sum.elim a b =
        Sum.elim (C *ᵥ a) 0 := fun C a b => by
    rw [fromBlocks_mulVec]
    ext (i | i) <;> simp
  have helim : ∀ {s : ℕ} (c : ℤ) (a : Fin s → ℤ),
      Sum.elim (c • a) (0 : Fin k → ℤ) = c • Sum.elim a 0 := fun c a => by
    ext (i | i) <;> simp
  -- the image of a torsion class of `B` is one of `B'`
  have hex : ∀ a : Fin r → ℤ, ∃ b : Fin r' → ℤ,
      φ' (U'ᵀ *ᵥ Sum.elim b 0) = Φ (φ (T'ᵀ *ᵥ Sum.elim a 0)) := by
    intro a
    obtain ⟨z, hz⟩ := hφ' (Φ (φ (T'ᵀ *ᵥ Sum.elim a 0)))
    have h0 : φ' (B.det • z) = 0 := by
      rw [map_zsmul, hz, ← map_zsmul, ← map_zsmul, (hker _).2
        ⟨T *ᵥ Sum.elim (B.adjugate *ᵥ a) 0, ?_⟩, map_zero]
      rw [hAT, hblock, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, helim, mulVec_smul]
    obtain ⟨u, hu⟩ := (hker' _).1 h0
    have h1 : fromBlocks B' 0 0 (0 : Matrix (Fin k) (Fin k) ℤ) *ᵥ (U' *ᵥ u) =
        B.det • (Uᵀ *ᵥ z) := by
      rw [← mulVec_smul, ← hu, ← hU, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_assoc, hUU', Matrix.mul_one]
    refine ⟨(Uᵀ *ᵥ z) ∘ Sum.inl, ?_⟩
    have h2 : Uᵀ *ᵥ z = Sum.elim ((Uᵀ *ᵥ z) ∘ Sum.inl) 0 := by
      refine funext fun i => ?_
      rcases i with i | i
      · rfl
      · have h3 := congrFun h1 (Sum.inr i)
        rw [← Sum.elim_comp_inl_inr (U' *ᵥ u), hblock] at h3
        exact (mul_eq_zero.1 h3.symm).resolve_left hB0
    rw [← h2, mulVec_mulVec, ← transpose_mul, hUU', transpose_one, one_mulVec, hz]
  choose b hb using hex
  have hadd : ∀ {s : ℕ} (a a' : Fin s → ℤ),
      Sum.elim (a + a') (0 : Fin k → ℤ) = Sum.elim a 0 + Sum.elim a' 0 := fun a a' => by
    ext (i | i) <;> simp
  -- an integer matrix inducing the isometry
  let P : Matrix (Fin r') (Fin r) ℤ := of fun i j => b (Pi.single j 1) i
  have hP : ∀ a, φ' (U'ᵀ *ᵥ Sum.elim (P *ᵥ a) 0) = Φ (φ (T'ᵀ *ᵥ Sum.elim a 0)) := by
    let f : (Fin r → ℤ) →+ G' :=
      { toFun := fun a => φ' (U'ᵀ *ᵥ Sum.elim (P *ᵥ a) 0)
        map_zero' := by simp
        map_add' := fun a a' => by rw [mulVec_add, hadd, mulVec_add, map_add] }
    let g : (Fin r → ℤ) →+ G' :=
      { toFun := fun a => Φ (φ (T'ᵀ *ᵥ Sum.elim a 0))
        map_zero' := by simp
        map_add' := fun a a' => by rw [hadd, mulVec_add, map_add, map_add] }
    have h : ∀ a, f a = g a := fun a => by
      rw [pi_eq_sum_univ' a]
      simp only [map_sum, map_zsmul]
      refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
      show φ' (U'ᵀ *ᵥ Sum.elim (P *ᵥ Pi.single j 1) 0) = _
      rw [mulVec_single_one]
      exact hb _
    exact h
  obtain ⟨V, W, hV, hW, hVu, hWu, hVW⟩ :=
    exists_unimodular_congruent_of_dualPairing (P := P) hB hB' hB0 hB'0 hdet (fun j => by
      have hB'j : φ (T'ᵀ *ᵥ Sum.elim (fun i => B i j) 0) = 0 := (hker _).2
        ⟨T *ᵥ Sum.elim (Pi.single j 1) 0, by rw [hAT, hblock, mulVec_single_one]; rfl⟩
      obtain ⟨u, hu⟩ := (hker' _).1 ((hP _).trans (by rw [hB'j, map_zero]))
      refine ⟨(U' *ᵥ u) ∘ Sum.inl, ?_⟩
      have h1 := congrArg (Uᵀ *ᵥ ·) hu
      simp only [mulVec_mulVec] at h1
      rw [← transpose_mul, hU'U, transpose_one, one_mulVec, hUA, ← mulVec_mulVec,
        ← Sum.elim_comp_inl_inr (U' *ᵥ u), hblock] at h1
      exact funext fun i => congrFun h1 (Sum.inl i))
    fun i j => by
      have hcol : P *ᵥ Pi.single i 1 = fun l => P l i := mulVec_single_one _ _
      have hcol' : P *ᵥ Pi.single j 1 = fun l => P l j := mulVec_single_one _ _
      obtain ⟨z, hz⟩ := hlk _ (T *ᵥ Sum.elim (B.adjugate *ᵥ Pi.single i 1) 0) _
        (T *ᵥ Sum.elim (B.adjugate *ᵥ Pi.single j 1) 0) B.det B.det _ _
        (U *ᵥ Sum.elim (B'.adjugate *ᵥ (P *ᵥ Pi.single j 1)) 0) B'.det hB0 hB0 hB'0
        (by rw [hAT, hblock, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, helim,
          mulVec_smul])
        (by rw [hAT, hblock, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, helim,
          mulVec_smul])
        (by rw [hAU, hblock, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, helim,
          mulVec_smul])
        (hP (Pi.single i 1)) (hP (Pi.single j 1))
      refine ⟨z, ?_⟩
      rw [dotProduct_div_det_eq_dualPairing hB0 hT'T,
        dotProduct_div_det_eq_dualPairing hB'0 hU'U, hcol, hcol'] at hz
      exact hz
  rw [← normalisedGaussSum_eq_of_matrixCongruent h₂ hN hA ⟨T, T', hTT', hT'T, hT⟩,
    ← normalisedGaussSum_eq_of_matrixCongruent h₂ hN hA' ⟨U, U', hUU', hU'U, hU⟩,
    normalisedGaussSum_fromBlocks hζ, normalisedGaussSum_fromBlocks hζ,
    normalisedGaussSum_eq_of_stablyCongruent h₂ hN hp hn hB hV hW hVu hWu hVW]

end Matrix
