import Canon.Lemmas.QuantumGroup.Sl2Weight.Casimir
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.TensorPowerRel
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.BlockHighestWeight
import Canon.Lemmas.ColoredJones.WeightTrace
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.Braid.Torus
import Canon.Lemmas.Braid.BlockCrossing
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The full twist on highest weight vectors

The full twist `(σ₀ ⋯ σ_{p-2}) ^ p` on `p` strands, all of them coloured by the
`(n + 1)`-dimensional representation of quantum `sl₂`, acts on the `p`-th tensor power as the
ribbon element does: it multiplies every highest weight vector of weight `l` by
`T ^ (p (n² + 2 n) - (l² + 2 l))`, in the variable `T = q^{1/4}` of `ColoredJones.braidRep`
(the parameter of the quantum group is `v = T²`).

The proof is an induction on the number of strands.  The full twist on `p + 1` strands is the
full twist on the first `p` strands followed by the last strand carried once around them.  A
highest weight vector is split into eigenvectors of the Casimir operator of the first `p` factors;
on each of them the first factor is a scalar by the induction hypothesis, and the second factor,
the product `R₂₁ R₁₂` of the universal `R`-matrices of the block and of the last site, is a
scalar by `QuantumGroup.Sl2RMatrix.mulVec_thetaLastOp_mul_thetaLast`.

## Main result

* `ColoredJones.mulVec_braidRep_torusBraid_self`: the full twist on highest weight vectors, over
  a field in which the image of `v` is not a root of unity.
-/

open LaurentPolynomial QuantumGroup QuantumGroup.Sl2RMatrix QuantumGroup.Sl2Weight SiteMatrix

noncomputable section

namespace ColoredJones

section FullTwist

open QuantumGroup.Sl2RMatrix Braid

variable {𝕜 : Type*} [Field 𝕜]

/-- A unit that is not a root of unity differs from its inverse. -/
private theorem sub_inv_ne_zero_of_generic (u : 𝕜ˣ) (hu : ∀ a : ℤ, u ^ a = 1 → a = 0) :
    (u : 𝕜) - ((u⁻¹ : 𝕜ˣ) : 𝕜) ≠ 0 := by
  intro h
  have h2 : u = u⁻¹ := Units.ext (sub_eq_zero.1 h)
  have h3 : u ^ (2 : ℤ) = 1 := by
    rw [zpow_ofNat, pow_two]
    nth_rewrite 2 [h2]
    exact mul_inv_cancel u
  exact absurd (hu 2 h3) (by norm_num)

/-- The quantum factorials of a unit that is not a root of unity do not vanish. -/
private theorem qFactorial_ne_zero_of_generic (u : 𝕜ˣ) (hu : ∀ a : ℤ, u ^ a = 1 → a = 0)
    (r : ℕ) : qFactorial u r ≠ 0 := by
  unfold qFactorial
  rw [Finset.prod_ne_zero_iff]
  intro k _ h
  have hne := sub_inv_ne_zero_of_generic u hu
  rw [Units.val_inv_eq_inv_val] at hne
  rw [qInt_eq_zero_iff u hne] at h
  have := hu _ h
  omega

omit [Field 𝕜] in
/-- Entrywise maps commute with `extend`. -/
private theorem map_extend {R S : Type*} [Zero R] [Zero S] {I : Type*} [DecidableEq I]
    {m : ℕ} (f : R → S) (hf : f 0 = 0) (Y : Matrix (Fin m → I) (Fin m → I) R) :
    (extend Y).map f = extend (Y.map f) := by
  ext b a
  simp only [Matrix.map_apply, extend_apply]
  split_ifs
  · rfl
  · exact hf

/-- The inclusion of the braid group on `k + 1` strands carries the ascending products of the
generators to ascending products. -/
private theorem inclSucc_ascProd_σNat (k j : ℕ) (hj : j ≤ k) :
    BraidGroup.inclSucc (k + 1) (Garside.ascProd (BraidGroup.σNat (k + 1)) j) =
      Garside.ascProd (BraidGroup.σNat (k + 2)) j := by
  induction j with
  | zero => simp [Garside.ascProd]
  | succ j ih =>
    rw [Garside.ascProd_succ, map_mul, ih (by omega), Garside.ascProd_succ,
      inclSucc_σNat (by omega)]

/-- The full twist on `p + 1` strands is the full twist on the first `p` strands times the
braid that carries the last strand once around the others. -/
private theorem torusBraid_succ_self (p : ℕ) :
    torusBraid (p + 1) ((p + 1 : ℕ) : ℤ) =
      BraidGroup.inclSucc p (torusBraid p (p : ℤ)) *
        (Garside.descProd (BraidGroup.σNat (p + 1)) p *
          Garside.ascProd (BraidGroup.σNat (p + 1)) p) := by
  rw [torusBraid_eq_ascProd_zpow, torusBraid_eq_ascProd_zpow, zpow_natCast, zpow_natCast]
  simp only [Nat.add_sub_cancel]
  rcases p with _ | k
  · simp [Garside.ascProd, Garside.descProd]
  · have hA := (artinFamily_σNat (k + 2)).ascProd_succ_pow_succ (k := k) (by omega)
    rw [pow_succ, hA, map_pow]
    simp only [Nat.add_sub_cancel]
    rw [inclSucc_ascProd_σNat k k le_rfl, mul_assoc]

/-- The matrix of a generator, with its entries mapped to a field. -/
private theorem map_braidRep_σNat (φ : LaurentPolynomial ℤ →+* 𝕜) (n m i : ℕ) (h : i + 1 < m) :
    (braidRep n m (BraidGroup.σNat m i)).val.map φ =
      φ (T (-(n : ℤ) ^ 2)) •
        braidingNat (Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v) n m i := by
  rw [BraidGroup.σNat_of_lt (by omega : i < m - 1), braidRep_σ]
  change ((T (-(n : ℤ) ^ 2) : LaurentPolynomial ℤ) •
    braiding v n (strand _) (strandSucc _)).map φ = _
  rw [Matrix.map_smul' _ _ _ (map_mul φ), map_braiding, braidingNat, dif_pos h]
  rfl

/-- The matrix of an ascending product of generators, with its entries mapped to a field. -/
private theorem map_braidRep_ascProd (φ : LaurentPolynomial ℤ →+* 𝕜) (n m j : ℕ)
    (hj : j + 1 ≤ m) :
    (braidRep n m (Garside.ascProd (BraidGroup.σNat m) j)).val.map φ =
      φ (T (-(n : ℤ) ^ 2)) ^ j •
        Garside.ascProd (braidingNat (Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v) n m) j := by
  induction j with
  | zero =>
    rw [Garside.ascProd_zero, map_one, Units.val_one, Garside.ascProd_zero, pow_zero, one_smul,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  | succ j ih =>
    rw [Garside.ascProd_succ, map_mul, Units.val_mul, Matrix.map_mul, ih (by omega),
      map_braidRep_σNat φ n m j (by omega), Garside.ascProd_succ, smul_mul_smul_comm,
      ← pow_succ]

/-- The matrix of a descending product of generators, with its entries mapped to a field. -/
private theorem map_braidRep_descProd (φ : LaurentPolynomial ℤ →+* 𝕜) (n m j : ℕ)
    (hj : j + 1 ≤ m) :
    (braidRep n m (Garside.descProd (BraidGroup.σNat m) j)).val.map φ =
      φ (T (-(n : ℤ) ^ 2)) ^ j •
        Garside.descProd (braidingNat (Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v) n m) j := by
  induction j with
  | zero =>
    rw [Garside.descProd_zero, map_one, Units.val_one, Garside.descProd_zero, pow_zero, one_smul,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  | succ j ih =>
    rw [Garside.descProd_succ, map_mul, Units.val_mul, Matrix.map_mul, ih (by omega),
      map_braidRep_σNat φ n m j (by omega), Garside.descProd_succ, smul_mul_smul_comm,
      ← pow_succ']

/-- The matrix of a braid, with its entries mapped to a field, commutes with the actions of
`E`, `F` and `K` for the image of `v`. -/
private theorem map_braidRep_commute (φ : LaurentPolynomial ℤ →+* 𝕜) (n m : ℕ)
    (β : BraidGroup m) :
    Commute ((braidRep n m β).val.map φ)
        (eAll (Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v) n m) ∧
      Commute ((braidRep n m β).val.map φ)
        (fAll (Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v) n m) ∧
      Commute ((braidRep n m β).val.map φ)
        (kMat (Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v) (weight n m)) := by
  obtain ⟨g, rfl⟩ := BraidGroup.mk_surjective m β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = g := Quot.exists_rep g
  have h := map_braidMatrix_commute φ n m w
  rwa [braidMatrix_succ] at h

/-- A vector of a submodule that is invariant under an endomorphism whose eigenspaces for the
values `c l` span the whole space is a sum of eigenvectors for these values in the submodule. -/
private theorem le_iSup_inf_eigenspace {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] (f : Module.End 𝕜 V) (c : ℕ → 𝕜)
    (h : ⨆ l : ℕ, f.eigenspace (c l) = ⊤) (W : Submodule 𝕜 V) (hW : ∀ x ∈ W, f x ∈ W) :
    W ≤ ⨆ l : ℕ, W ⊓ f.eigenspace (c l) := by
  have hall : ⨆ μ : 𝕜, f.eigenspace μ = ⊤ :=
    top_le_iff.1 (h ▸ iSup_le fun l => le_iSup f.eigenspace (c l))
  have hdec : W = ⨆ μ : 𝕜, W ⊓ f.eigenspace μ :=
    Submodule.eq_iSup_inf_genEigenspace (k := 1) hW hall
  calc W = ⨆ μ : 𝕜, W ⊓ f.eigenspace μ := hdec
    _ ≤ ⨆ l : ℕ, W ⊓ f.eigenspace (c l) := iSup_le fun μ => ?_
  by_cases hμ : ∃ l, c l = μ
  · obtain ⟨l, rfl⟩ := hμ
    exact le_iSup (fun l => W ⊓ f.eigenspace (c l)) l
  · have hdisj := Module.End.eigenspaces_iSupIndep f μ
    have htop : (⨆ (j : 𝕜) (_ : j ≠ μ), f.eigenspace j) = ⊤ :=
      top_le_iff.1 (h ▸ iSup_le fun l => le_iSup₂_of_le (c l) (fun hc => hμ ⟨l, hc⟩) le_rfl)
    rw [htop, disjoint_top] at hdisj
    rw [hdisj, inf_bot_eq]
    exact bot_le

/-- **The full twist is a scalar on highest weight vectors.** Over a field in which the
image of `v = T²` is not a root of unity, on a highest weight vector of weight `l` of the
`p`-th tensor power of the `(n + 1)`-dimensional representation the full twist
`(σ₀ ⋯ σ_{p-2}) ^ p` acts by `T ^ (p (n² + 2 n) - (l² + 2 l))`. -/
theorem mulVec_braidRep_torusBraid_self (φ : LaurentPolynomial ℤ →+* 𝕜)
    (hv : ∀ a : ℤ, Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v ^ a = 1 → a = 0) (n p l : ℕ)
    (x : (Fin p → Fin (n + 1)) → 𝕜)
    (hx : x ∈ hwSpace (weight n p) (eAll (Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v) n p) l) :
    ((braidRep n p (Braid.torusBraid p p)).val.map φ).mulVec x =
      φ (T ((p : ℤ) * ((n : ℤ) ^ 2 + 2 * n) - ((l : ℤ) ^ 2 + 2 * l))) • x := by
  induction p generalizing l with
  | zero =>
    rw [Nat.cast_zero, torusBraid_zero_right, map_one, Units.val_one,
      Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.one_mulVec]
    by_cases hl : l = 0
    · subst hl
      simp
    · have hx0 : x = 0 := by
        funext a
        refine (Submodule.mem_inf.1 hx).1 a ?_
        have h0 : weight n 0 a = 0 := by simp [weight]
        rw [h0]
        exact_mod_cast Ne.symm hl
      rw [hx0, smul_zero]
  | succ p ih =>
    set u : 𝕜ˣ := Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v with hu
    have hne := sub_inv_ne_zero_of_generic u hv
    have hfac := qFactorial_ne_zero_of_generic u hv
    obtain ⟨d, hd⟩ : ∃ d : 𝕜, d * ((u : 𝕜) - ((u⁻¹ : 𝕜ˣ) : 𝕜)) = 1 := ⟨_, inv_mul_cancel₀ hne⟩
    have hrep1 := isRep_eAll_fAll u n (p + 1) hd hv
    have hrep0 := isRep_eAll_fAll u n p hd hv
    have hrepE := isRep_extend u n p hd hv
    have hCext := extend_casimir u n p d
    obtain ⟨hCE, -, hCK⟩ := casimir_commute hrep0
    have h1 : Commute (extend (casimir u d (weight n p) (eAll u n p) (fAll u n p)))
        (extend (eAll u n p)) := hCE.map extendHom
    have h2 : Commute (extend (casimir u d (weight n p) (eAll u n p) (fAll u n p)))
        (extend (kSet u n (Finset.univ : Finset (Fin p)))) := hCK.map extendHom
    have hCE' : Commute (extend (casimir u d (weight n p) (eAll u n p) (fAll u n p)))
        (eAll u n (p + 1)) := by
      rw [eAll_succ_last]
      exact h1.add_right (h2.mul_right (commute_extend_single_last n p _ _))
    have hCK' : Commute (extend (casimir u d (weight n p) (eAll u n p) (fAll u n p)))
        (kMat u (weight n (p + 1))) := by
      change Commute _ (kSet u n (Finset.univ : Finset (Fin (p + 1))))
      rw [kSet_univ_succ_last]
      exact h2.mul_right (commute_extend_single_last n p _ _)
    have hWinv := mulVec_mem_hwSpace hrep1 hCE' hCK' (l : ℤ)
    have htop : ⨆ j : ℕ, Module.End.eigenspace
        (extend (casimir u d (weight n p) (eAll u n p) (fAll u n p))).mulVecLin
        (casimirValue u d (j : ℤ)) = ⊤ := by
      rw [hCext]
      exact iSup_eigenspace_casimir hrepE
    have hmem := le_iSup_inf_eigenspace _ (fun j : ℕ => casimirValue u d (j : ℤ)) htop _ hWinv hx
    have hmat : (braidRep n (p + 1) (Braid.torusBraid (p + 1) ((p + 1 : ℕ) : ℤ))).val.map φ =
        extend ((braidRep n p (Braid.torusBraid p p)).val.map φ) *
          (φ (T (-(n : ℤ) ^ 2)) ^ (2 * p) •
            (thetaLastOp u n p * cartanLast u n p * (thetaLast u n p * cartanLast u n p))) := by
      rw [torusBraid_succ_self, map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.map_mul,
        Matrix.map_mul, braidRep_inclSucc, map_extend _ (map_zero φ),
        map_braidRep_descProd φ n (p + 1) p le_rfl, map_braidRep_ascProd φ n (p + 1) p le_rfl,
        smul_mul_smul_comm, ← pow_add, ← two_mul,
        descProd_braidingNat_mul_ascProd u n hfac hne p]
    rw [hmat]
    have hupow : ∀ k : ℤ, ((u ^ k : 𝕜ˣ) : 𝕜) = φ (T (2 * k)) := fun k => by
      rw [hu, ← map_zpow, Units.coe_map, ← val_v_zpow]
      rfl
    have hcomm := map_braidRep_commute φ n p (Braid.torusBraid p p)
    refine Submodule.iSup_induction _ (motive := fun y =>
      (extend ((braidRep n p (Braid.torusBraid p p)).val.map φ) *
          (φ (T (-(n : ℤ) ^ 2)) ^ (2 * p) •
            (thetaLastOp u n p * cartanLast u n p *
              (thetaLast u n p * cartanLast u n p)))).mulVec y =
        φ (T (((p + 1 : ℕ) : ℤ) * ((n : ℤ) ^ 2 + 2 * n) - ((l : ℤ) ^ 2 + 2 * l))) • y)
      hmem ?_ ?_ ?_
    · intro j y hy
      obtain ⟨hyW, hyE⟩ := Submodule.mem_inf.1 hy
      by_cases hy0 : y = 0
      · rw [hy0, Matrix.mulVec_zero, smul_zero]
      have hyC : (extend (casimir u d (weight n p) (eAll u n p) (fAll u n p))).mulVec y =
          casimirValue u d (j : ℤ) • y := Module.End.mem_eigenspace_iff.1 hyE
      obtain ⟨c, hc, hμ⟩ :=
        exists_weight_eq_of_mulVec_extend_casimir u n hd hv p j (l : ℤ) y hyW hy0 hyC
      have hB := mulVec_thetaLastOp_mul_thetaLast u n hfac hd hv p j c y (hμ ▸ hyW) hyC
      have hext : (extend ((braidRep n p (Braid.torusBraid p p)).val.map φ)).mulVec y =
          φ (T ((p : ℤ) * ((n : ℤ) ^ 2 + 2 * n) - ((j : ℤ) ^ 2 + 2 * j))) • y := by
        have hE' : Commute (extend ((braidRep n p (Braid.torusBraid p p)).val.map φ))
            (extend (eAll u n p)) := hcomm.1.map extendHom
        have hF' : Commute (extend ((braidRep n p (Braid.torusBraid p p)).val.map φ))
            (extend (fAll u n p)) := hcomm.2.1.map extendHom
        have hK' : Commute (extend ((braidRep n p (Braid.torusBraid p p)).val.map φ))
            (extend (Matrix.diagonal fun a : Fin p → Fin (n + 1) =>
              ((u ^ weight n p a : 𝕜ˣ) : 𝕜))) := hcomm.2.2.map extendHom
        rw [extend_diagonal] at hK'
        refine mulVec_eq_smul_of_mulVec_casimir hrepE hE' hF' hK' ?_ (hCext ▸ hyC)
        intro z hz
        obtain ⟨hzW, hzE⟩ := Submodule.mem_inf.1 hz
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hzE
        funext a
        rw [← Fin.snoc_init_self a, extend_mulVec n p, Pi.smul_apply]
        have hslice : (fun a' : Fin p → Fin (n + 1) => z (Fin.snoc a' (a (Fin.last p)))) ∈
            hwSpace (weight n p) (eAll u n p) (j : ℤ) := by
          refine Submodule.mem_inf.2 ⟨fun a' ha' => hzW _ ?_, ?_⟩
          · change weight n p
              (Fin.init (Fin.snoc a' (a (Fin.last p)) : Fin (p + 1) → Fin (n + 1))) ≠ _
            rwa [Fin.init_snoc]
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          funext a'
          have h4 := congrFun hzE (Fin.snoc a' (a (Fin.last p)))
          rwa [extend_mulVec n p] at h4
        rw [ih j _ hslice]
        rfl
      rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hB, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hext, smul_smul, smul_smul, hupow, ← map_pow, ← map_mul, ← map_mul, T_pow, ← T_add,
        ← T_add]
      congr 3
      rw [hμ]
      push_cast
      ring
    · rw [Matrix.mulVec_zero, smul_zero]
    · intro y z hy hz
      rw [Matrix.mulVec_add, hy, hz, smul_add]

end FullTwist

end ColoredJones
