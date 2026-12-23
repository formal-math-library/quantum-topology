/-
The scalar of a ring around a strand, for quantum `sl₂`.
-/
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.Sl2Sums
import Canon.Lemmas.QuantumInvariant.Sl2Braiding

/-!
# A ring around a strand

On a sum of modules of quantum `sl₂` the square of the braiding, traced over the second factor with
`K_{-2ρ}` and with a weight `ψ` on the colours of this factor, is a scalar on the module of
highest weight `n` in the first factor: the sum of `ψ` times `v ^ (-(n + 1) ν)` over the weights
`ν` of all the modules.  This is the value of a ring with the colour `ψ` around a strand with the
colour `n`.
-/

namespace Disproofs

open QuantumGroup QuantumInvariant CartanDatum TensorProduct
open scoped Kronecker

variable {K : Type*} [Field K] {s : Kˣ}

section Diagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K] Matrix ι ι K}

/-- In a basis of weight vectors of a module of quantum `sl₂` the coefficient of `e_a ⊗ e_b` in the
image of `e_b ⊗ e_a` under the braiding is the value of the diagonal part on the weights. -/
theorem braiding_apply_swap (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1)
    {wt : ι → Fin 1 → ℤ}
    (hwt : ∀ a, IsWeightVector (typeA 1) s ρ (wt a) (Pi.single a 1)) (a b : ι) :
    braiding (typeA 1) s ρ ρ [0] (a, b) (b, a) =
      ((s ^ (typeA 1).scaledWeightForm (wt a) (wt b) : Kˣ) : K) := by
  have hW := iSup_weightVectors_eq_top_of_isWeightVector_single hwt
  have hsingle : ∀ x y : ι, (fun p : ι × ι => (Pi.single x (1 : K) : ι → K) p.1 *
      (Pi.single y (1 : K) : ι → K) p.2) = Pi.single (x, y) 1 := fun x y => by
    funext p
    simp only [Pi.single_apply, Prod.ext_iff]
    split_ifs <;> simp_all
  -- the divided powers of `E` have no diagonal entries
  have hE : ∀ t : ℕ, t ≠ 0 → ρ (dividedPowerB ((s ^ (typeA 1).index) ^ (typeA 1).d 0)
      (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) t) a a = 0 := by
    intro t ht
    have h1 := dividedPower_E_mulVec_mem_weightVectors (hwt a) 0 t
    have h2 := weightProj_mulVec_of_mem hq hW h1
    rw [weightProj_eq_diagonal hq hwt] at h2
    have h3 := congrFun h2 a
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_single_one, Matrix.col_apply, if_neg, zero_mul] at h3
    · exact h3.symm
    · intro h4
      have h5 := congrFun h4 0
      have h6 : (typeA 1).simpleRoot 0 0 = 2 := by decide
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h6] at h5
      omega
  obtain ⟨N, hN⟩ := exists_dividedPower_eq_zero (ρ := ρ) hq hW
  rw [braiding_of_isLongestWord isLongestWord_typeA_one, rMatrix_one_letter,
    Matrix.submatrix_apply, id_eq, Prod.swap_prod_mk, map_mul]
  have hD : Matrix.kroneckerAlgEquiv ι ι K (diagFactor (typeA 1) s ρ) =
      Matrix.diagonal fun p : ι × ι =>
        ((s ^ (typeA 1).scaledWeightForm (wt p.1) (wt p.2) : Kˣ) : K) := by
    ext p ⟨x, y⟩
    have h1 := congrFun (diagFactor_mulVec hq hW (hwt x) (hwt y)) p
    rw [hsingle, Matrix.mulVec_single_one, Matrix.col_apply] at h1
    rw [h1, Pi.smul_apply, Matrix.diagonal_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    split_ifs with h2
    · rw [h2]
    · rfl
  rw [show (∑ᶠ x : (Fin 1 → ℤ) × (Fin 1 → ℤ), ((s ^ (typeA 1).scaledWeightForm x.1 x.2 : Kˣ) : K) •
    (weightProj (typeA 1) s ρ x.1 ⊗ₜ[K] weightProj (typeA 1) s ρ x.2)) =
      diagFactor (typeA 1) s ρ from rfl, hD, Matrix.diagonal_mul,
    finsum_eq_sum_of_support_subset (s := Finset.range (N + 1)), map_sum, Matrix.sum_apply,
    Finset.sum_eq_single 0]
  · simp [dividedPower_zero, Matrix.kroneckerAlgEquiv_apply]
  · intro t _ ht
    rw [map_smul, Matrix.smul_apply, Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul,
      Matrix.kroneckerMap_apply, hE t ht, zero_mul, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos N)) h
  · intro t ht
    rw [Function.mem_support] at ht
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact ht (by rw [(hN 0 t (by omega)).1, TensorProduct.zero_tmul, smul_zero])

end Diagonal

section Weyl

variable (s) (hs4 : (s : K) ^ 4 ≠ 1) (m : ℕ)

/-- The weight of a basis vector of the sum `V_0 ⊕ … ⊕ V_(m - 1)` of modules of quantum `sl₂`. -/
def weylSumWeight (a : Σ j : Fin m, Fin ((j : ℕ) + 1)) : ℤ :=
  ((a.1 : ℕ) : ℤ) - 2 * ((a.2 : ℕ) : ℤ)

/-- `K_μ` acts diagonally on the sum `V_0 ⊕ … ⊕ V_(m - 1)`. -/
theorem weylSum_K (μ : Fin 1 →₀ ℤ) :
    weylSum s hs4 m (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
      Matrix.diagonal fun a => ((s ^ (2 * (weylSumWeight m a * μ 0)) : Kˣ) : K) := by
  rw [weylSum_apply]
  simp only [weylRep_K]
  rw [Matrix.blockDiagonal'_diagonal]
  rfl

/-- The basis vectors of the sum `V_0 ⊕ … ⊕ V_(m - 1)` are weight vectors. -/
theorem isWeightVector_single_weylSum (a : Σ j : Fin m, Fin ((j : ℕ) + 1)) :
    IsWeightVector (typeA 1) s (weylSum s hs4 m) (fun _ => weylSumWeight m a) (Pi.single a 1) := by
  intro i
  have hd : ((typeA 1).d i : ℤ) = 1 := rfl
  rw [weylSum_K, Matrix.mulVec_single_one]
  funext b
  rw [Matrix.col_apply, Matrix.diagonal_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, index_typeA_one, hd, one_mul, Subsingleton.elim i 0,
    Finsupp.single_eq_same, mul_one, zpow_mul]
  split_ifs with h
  · rw [h]
  · rfl

/-- The last basis vector of a summand of `V_0 ⊕ … ⊕ V_(m - 1)` is killed by `F`. -/
theorem weylSum_F_mulVec_last (j : Fin m) (i : Fin 1) :
    (weylSum s hs4 m (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i)).mulVec
      (Pi.single ⟨j, Fin.last _⟩ 1) = 0 := by
  rw [weylSum_apply, Matrix.mulVec_single_one]
  funext b
  obtain ⟨j', i'⟩ := b
  rw [Matrix.col_apply, Pi.zero_apply]
  by_cases hj : j' = j
  · subst hj
    rw [Matrix.blockDiagonal'_apply_eq, weylRep_F, Sl2Weyl.F_apply, if_neg]
    have := i'.isLt
    simp only [Fin.val_last]
    omega
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ hj

/-- **The scalar of a ring.**  On the sum `V_0 ⊕ … ⊕ V_(m - 1)` the partial trace of the square of
the braiding over the second factor, with `K_{-2ρ}` and a weight `ψ` on the colours of this
factor, is a scalar on each summand: on the one with highest weight `n` it is the sum of
`ψ (col u) v ^ (-(n + 1) ν)` over the basis vectors `u`, with `ν` the weight of `u`. -/
theorem partialTrace_braiding_sq (hs : ¬ IsOfFinOrder s) (ψ : (Fin 1 → ℤ) → K)
    (x y : Σ j : Fin m, Fin ((j : ℕ) + 1)) :
    ∑ z, ψ (weylSumColour m z) * ((s ^ (-2 * weylSumWeight m z) : Kˣ) : K) *
        (braiding (typeA 1) s (weylSum s hs4 m) (weylSum s hs4 m) [0] *
          braiding (typeA 1) s (weylSum s hs4 m) (weylSum s hs4 m) [0]) (x, z) (y, z) =
      (∑ u, ψ (weylSumColour m u) *
        ((s ^ (-2 * (weylSumColour m x 0 + 1) * weylSumWeight m u) : Kˣ) : K)) *
        (1 : Matrix (Σ j : Fin m, Fin ((j : ℕ) + 1)) (Σ j : Fin m, Fin ((j : ℕ) + 1)) K) x y := by
  have hlong := isLongestWord_typeA_one
  have hC := hlong.isFiniteType
  have hq := pow_index_pow_ne_one (typeA 1) s hC hs
  have hρ := isHighestWeightSum_weylSum s hs4 m hs
  set ρ := weylSum s hs4 m with hρdef
  set col := weylSumColour m with hcol
  set c := braiding (typeA 1) s ρ ρ [0] with hc
  have hwt := isWeightVector_single_weylSum s hs4 m
  obtain ⟨hexch, hdet⟩ := braiding_exchange_and_isUnit (typeA 1) s ρ hq hρ [0] hlong
  have hbr := isBraiding_braiding (typeA 1) s hq ρ col hρ [0] hlong
  -- the weight on the second factor commutes with the quantum group
  set D : Matrix (Σ j : Fin m, Fin ((j : ℕ) + 1)) (Σ j : Fin m, Fin ((j : ℕ) + 1)) K :=
    Matrix.diagonal fun a => ψ (col a) with hD
  have hDρ : ∀ u, D * ρ u = ρ u * D := fun u => by
    ext a b
    rw [hD, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hab : col a = col b
    · rw [hab, mul_comm]
    · rw [hρ.1 u a b hab, mul_zero, zero_mul]
  have hΨ : ∀ u u', (1 : Matrix _ _ K) ⊗ₖ D * (ρ u ⊗ₖ ρ u') = (ρ u ⊗ₖ ρ u') * (1 ⊗ₖ D) := by
    intro u u'
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hDρ, Matrix.one_mul, Matrix.mul_one]
  have hΨ1 : ∀ u, (1 : Matrix _ _ K) ⊗ₖ D * (ρ u ⊗ₖ 1) = (ρ u ⊗ₖ 1) * (1 ⊗ₖ D) := fun u => by
    simpa using hΨ u 1
  have hΨ2 : ∀ u, (1 : Matrix _ _ K) ⊗ₖ D * (1 ⊗ₖ ρ u) = (1 ⊗ₖ ρ u) * (1 ⊗ₖ D) := fun u => by
    simpa using hΨ 1 u
  have hcomm : ∀ T : Matrix _ _ K, c * T = T * c → 1 ⊗ₖ D * T = T * 1 ⊗ₖ D →
      c * c * 1 ⊗ₖ D * T = T * (c * c * 1 ⊗ₖ D) := by
    intro T h1 h2
    rw [mul_assoc, h2, ← mul_assoc, mul_assoc c, h1, ← mul_assoc, h1]
    simp only [mul_assoc]
  set T := twistedTrace (ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
    (-(typeA 1).twoRho))) (c * c * 1 ⊗ₖ D) with hT
  have hTρ : ∀ u, T * ρ u = ρ u * T := twistedTrace_mul_map hC
    (fun i => hcomm _ (hbr.1 i) (by rw [tensorE, mul_add, add_mul, hΨ1, hΨ]))
    (fun i => hcomm _ (hbr.2.1 i) (by rw [tensorF, mul_add, add_mul, hΨ2, hΨ]))
    (fun γ => hcomm _ (hbr.2.2.1 γ) (by rw [tensorK, hΨ]))
  have hTapp : ∀ x y, T x y = ∑ z, ψ (col z) * ((s ^ (-2 * weylSumWeight m z) : Kˣ) : K) *
      (c * c) (x, z) (y, z) := by
    intro x y
    rw [hT, twistedTrace_apply, hρdef, weylSum_K]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single z]
    · rw [Matrix.diagonal_apply_eq, mul_one_kronecker_apply, Finset.sum_eq_single z]
      · rw [hD, Matrix.diagonal_apply_eq, Finsupp.neg_apply, twoRho_typeA_one]
        have e : 2 * (weylSumWeight m z * -1) = -2 * weylSumWeight m z := by ring
        rw [e]
        ring
      · intro z' _ hz'
        rw [hD, Matrix.diagonal_apply_ne _ hz', mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro z' _ hz'
      rw [Matrix.diagonal_apply_ne _ hz', zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [← hTapp]
  -- the value on the lowest weight vector of a summand
  have hform : ∀ x y : Fin 1 → ℤ, (typeA 1).scaledWeightForm x y = x 0 * y 0 := by
    intro x y
    have hc : (typeA 1).cartan = !![2] := by decide
    have hd : ∀ i, (typeA 1).d i = 1 := fun _ => rfl
    simp [scaledWeightForm, hc, hd, Matrix.adjugate_fin_one, dotProduct, Matrix.mulVec]
  have hlow : ∀ (j : Fin m) (p : Σ j : Fin m, Fin ((j : ℕ) + 1)), T p ⟨j, Fin.last _⟩ =
      if p = ⟨j, Fin.last _⟩ then ∑ u, ψ (col u) *
        ((s ^ (-2 * (((j : ℕ) : ℤ) + 1) * weylSumWeight m u) : Kˣ) : K) else 0 := by
    intro j p
    set z : Σ j : Fin m, Fin ((j : ℕ) + 1) := ⟨j, Fin.last _⟩ with hz
    have hwz : weylSumWeight m z = -((j : ℕ) : ℤ) := by
      change ((j : ℕ) : ℤ) - 2 * ((j : ℕ) : ℤ) = _
      ring
    have hcz : ∀ u q, c q (z, u) =
        if q = (u, z) then ((s ^ (weylSumWeight m z * weylSumWeight m u) : Kˣ) : K) else 0 := by
      intro u q
      have h1 := congrFun (braiding_mulVec_of_forall_F_eq_zero (typeA 1) s hq ρ col hρ [0] hlong
        _ _ _ _ (hwt z) (hwt u) fun i => weylSum_F_mulVec_last s hs4 m j i) q
      have h2 : ∀ x y : Σ j : Fin m, Fin ((j : ℕ) + 1),
          (fun p : (Σ j : Fin m, Fin ((j : ℕ) + 1)) × Σ j : Fin m, Fin ((j : ℕ) + 1) =>
            (Pi.single x (1 : K) : _ → K) p.1 * (Pi.single y (1 : K) : _ → K) p.2) =
          Pi.single (x, y) 1 := fun x y => by
        funext p
        simp only [Pi.single_apply, Prod.ext_iff]
        split_ifs <;> simp_all
      rw [h2, h2, Matrix.mulVec_single_one, Matrix.col_apply, hform, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero] at h1
      exact h1
    by_cases hp : p = z
    · rw [if_pos hp, hp, hTapp]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h3 : (c * c) (z, u) (z, u) =
          ((s ^ (2 * (weylSumWeight m z * weylSumWeight m u)) : Kˣ) : K) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (u, z)]
        · rw [hcz, if_pos rfl, hc, braiding_apply_swap hq hwt, hform, ← Units.val_mul, ← zpow_add,
            two_mul]
        · intro q _ hq'
          rw [hcz, if_neg hq', mul_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
      rw [h3, mul_assoc, ← Units.val_mul, ← zpow_add, hwz]
      congr 3
      ring_nf
    · rw [if_neg hp]
      by_cases hpc : col p = col z
      · have h1 := congrFun (congrFun (hTρ (Uq.K K (s ^ (typeA 1).index)
          (RootDatum.rootLattice (typeA 1)) (Finsupp.single 0 1))) p) z
        rw [hρdef, weylSum_K, Matrix.mul_diagonal, Matrix.diagonal_mul, Finsupp.single_eq_same,
          mul_comm, ← sub_eq_zero, ← sub_mul, mul_eq_zero] at h1
        refine h1.resolve_left fun h2 => ?_
        have h3 := Units.ext (sub_eq_zero.1 h2)
        have h4 : weylSumWeight m p ≠ weylSumWeight m z := by
          intro h4
          apply hp
          obtain ⟨j', i⟩ := p
          obtain rfl : j' = j := (weylSumColour_eq_iff m _ _).1 hpc
          rw [hwz] at h4
          change ((j' : ℕ) : ℤ) - 2 * ((i : ℕ) : ℤ) = _ at h4
          rw [hz, Fin.ext (show (i : ℕ) = (Fin.last (j' : ℕ) : ℕ) by rw [Fin.val_last]; omega)]
        refine hs (isOfFinOrder_iff_zpow_eq_one.2
          ⟨2 * (weylSumWeight m z * 1) - 2 * (weylSumWeight m p * 1), by omega, ?_⟩)
        rw [zpow_sub, h3, mul_inv_cancel]
      · rw [hTapp]
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [Matrix.mul_apply, Finset.sum_eq_zero, mul_zero]
        intro q _
        by_contra h
        have h1 := hexch _ _ (left_ne_zero_of_mul h)
        have h2 := hexch _ _ (right_ne_zero_of_mul h)
        exact hpc (h1.1.trans h2.2)
  -- every basis vector of a summand comes from the lowest one
  obtain ⟨j, i⟩ := y
  set z : Σ j : Fin m, Fin ((j : ℕ) + 1) := ⟨j, Fin.last _⟩ with hz
  have hcolz : ∀ b, b.1 ≠ j → col b ≠ col z := fun b hb h =>
    hb ((weylSumColour_eq_iff m _ _).1 h)
  obtain ⟨u, hu⟩ := (hρ.2 z).2 (Pi.single z 1) (by simp) (fun b hb => by
    rw [Pi.single_apply, if_neg (fun h => hb (by rw [h]))]) (Pi.single ⟨j, i⟩ 1) fun b hb => by
    rw [Pi.single_apply, if_neg (fun h => hb (by
      rw [h]
      exact (weylSumColour_eq_iff m _ _).2 rfl))]
  set η : ℤ → K := fun n => ∑ u, ψ (col u) *
    ((s ^ (-2 * (n + 1) * weylSumWeight m u) : Kˣ) : K) with hη
  have h1 : T.mulVec (Pi.single z 1) = η ((j : ℕ) : ℤ) • Pi.single z 1 := by
    funext p
    rw [Matrix.mulVec_single_one, Matrix.col_apply, hlow, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
  have h2 : T.mulVec (Pi.single ⟨j, i⟩ 1) = η ((j : ℕ) : ℤ) • Pi.single ⟨j, i⟩ 1 := by
    rw [← hu, Matrix.mulVec_mulVec, hTρ, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul]
  have h3 := congrFun h2 x
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul] at h3
  rw [h3, Matrix.one_apply]
  split_ifs with h4
  · rw [h4]
    rfl
  · rw [mul_zero, mul_zero]

end Weyl

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
