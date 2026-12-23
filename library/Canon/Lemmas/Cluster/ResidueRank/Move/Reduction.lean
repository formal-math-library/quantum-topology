/-
Residue ranks of two layers as ranks of minors of Hankel matrices.
-/
import Canon.Lemmas.Cluster.ResidueRank.Move.Coinvariant
import Canon.Lemmas.Cluster.ResidueRank.Move.Hankel
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Residue ranks of two layers

For disjoint families `μ`, `ν` of block sizes and a weight that is a product of one-variable
polynomials in the variables of `ν`, the residue pairing is computed by integrating out the second
layer: its rank is the rank
of the form of the products of minors of Hankel matrices over the algebra of the first layer.

## Main results

* `Cluster.ResidueRank.rank_eq_formRank_tupleMinor`: the reduction.
-/

noncomputable section

open MvPolynomial
open scoped Matrix

namespace Cluster.ResidueRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {A : Type*} [CommRing A]

/-- The products over the blocks of minors, indexed by tuples for each block. -/
def tupleMinor {p q : ι → ℕ} (M : ∀ j, Matrix (Fin (p j)) (Fin (q j)) A) (ν : ι → ℕ) :
    Matrix (∀ j, Fin (ν j) → Fin (p j)) (∀ j, Fin (ν j) → Fin (q j)) A :=
  Matrix.of fun f g => ∏ j, ((M j).submatrix (f j) (g j)).det

variable [Algebra K A] {μ ν : ι → ℕ}

/-- The splitting of the blocks of a sum. -/
def sumSplit (μ ν : ι → ℕ) (k : ι) : Fin (μ k) ⊕ Fin (ν k) ≃ Fin ((μ + ν) k) :=
  finSumFinEquiv

/-- The signed sum of a monomial after the splitting. -/
theorem splitVars_alternation (hdisj : ∀ k, μ k = 0 ∨ ν k = 0) (u : Var (μ + ν) →₀ ℕ) :
    splitVars (sumSplit μ ν) K (alternation K (μ + ν) (monomial u 1)) =
      C (alternation K μ (monomial (Finsupp.equivFunOnFinite.symm fun v =>
        u (splitEquiv (sumSplit μ ν) (Sum.inl v))) 1)) *
      ∏ k, (Matrix.of fun r c : Fin (ν k) =>
        (X ⟨k, r⟩ : MvPolynomial (Var ν) (MvPolynomial (Var μ) K)) ^
          u (splitEquiv (sumSplit μ ν) (Sum.inr ⟨k, c⟩))).det := by
  rw [alternation_monomial, alternation_monomial, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [AlgHom.map_det, RingHom.map_det, ← Matrix.det_submatrix_equiv_self (sumSplit μ ν k),
    ← Matrix.det_fromBlocks_zero₂₁ _ 0]
  congr 1
  refine Matrix.ext fun r c => ?_
  rcases r with r | r <;> rcases c with c | c
  · simp
  · rcases hdisj k with h | h
    · exact absurd r.isLt (by simp [h])
    · exact absurd c.isLt (by simp [h])
  · rcases hdisj k with h | h
    · exact absurd c.isLt (by simp [h])
    · exact absurd r.isLt (by simp [h])
  · simp

omit [DecidableEq ι] in
/-- A monomial after the splitting. -/
theorem splitVars_monomial (u : Var (μ + ν) →₀ ℕ) :
    splitVars (sumSplit μ ν) K (monomial u 1) =
      C (monomial (Finsupp.equivFunOnFinite.symm fun v =>
        u (splitEquiv (sumSplit μ ν) (Sum.inl v))) 1) *
      ∏ k, ∏ r, (X ⟨k, r⟩ : MvPolynomial (Var ν) (MvPolynomial (Var μ) K)) ^
        u (splitEquiv (sumSplit μ ν) (Sum.inr ⟨k, r⟩)) := by
  rw [monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ fun v => pow_zero _,
    Finsupp.prod_fintype _ _ fun v => pow_zero _, C_1, one_mul, C_1, one_mul, map_prod, map_prod,
    ← Fintype.prod_equiv (splitEquiv (sumSplit μ ν)) _ _ fun v => rfl, Fintype.prod_sum_type,
    ← Finset.univ_sigma_univ, ← Finset.univ_sigma_univ, Finset.prod_sigma, Finset.prod_sigma,
    Finset.prod_sigma]
  simp

variable [CharZero K] {γ : ι → ℤ}

/-- **The reduction.** -/
theorem rank_eq_formRank_tupleMinor (hdisj : ∀ k, μ k = 0 ∨ ν k = 0)
    {w : MvPolynomial (Var (μ + ν)) K} (hw : w ∈ blockSymmetric K (μ + ν))
    (hμ : ∀ k, μ k ≠ 0 → 0 < γ k)
    (hν : ∀ k, ν k ≠ 0 → 0 < γ k) (ψ : blockSymmetric K μ →ₐ[K] A) (hψ : Function.Surjective ψ)
    (l : A →ₗ[K] K) {c : K} (hc : c ≠ 0)
    (hl : ∀ s : blockSymmetric K μ, l (ψ s) =
      c * coeffResidue γ μ 1
        (blockVandermonde K μ * blockVandermonde K μ * (s : MvPolynomial (Var μ) K)))
    (P : ι → Polynomial (blockSymmetric K μ))
    (hwP : splitVars (sumSplit μ ν) K w = ∏ v : Var ν,
      Polynomial.aeval (X v : MvPolynomial (Var ν) (MvPolynomial (Var μ) K))
        ((P v.1).map (blockSymmetric K μ).val.toRingHom))
    {m sz : ι → ℕ} (hm : ∀ j, (P j).natDegree ≤ m j) (hsz : ∀ j, ν j ≠ 0 → sz j = (γ j).toNat) :
    rank K γ (μ + ν) w = formRank l (tupleMinor
      (fun j => hankel (Polynomial.reflect (m j) ((P j).map ψ.toRingHom))
        ((m j : ℤ) - sz j + 1) (sz j) (sz j)) ν) := by
  classical
  set f := sumSplit μ ν
  set PK := fun j => (P j).map (blockSymmetric K μ).val.toRingHom with hPK
  set Q := tupleMinor
    (fun j => hankel (Polynomial.reflect (m j) ((P j).map ψ.toRingHom))
      ((m j : ℤ) - sz j + 1) (sz j) (sz j)) ν
  set V := blockVandermonde K μ
  set N : K := (Fintype.card (∀ k, Equiv.Perm (Fin (μ k))) : K)
  have hN : N ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hγ : ∀ v : Var (μ + ν), 0 < γ v.1 := fun v => by
    rcases eq_or_ne (μ v.1) 0 with h | h
    · exact hν _ fun h' => absurd v.2.isLt (by simp [h, h'])
    · exact hμ _ h
  have hγμ : ∀ v : Var μ, 0 < γ v.1 := fun v => hμ _ fun h => absurd v.2.isLt (by simp [h])
  -- the classes of the signed sums
  choose s hs hsV using fun u : Var μ →₀ ℕ => exists_eq_blockVandermonde_mul (K := K) (β := μ)
    fun e => rename_alternation e (monomial u 1)
  set σ : MvPolynomial (Var μ) K →ₗ[K] A :=
    (MvPolynomial.basisMonomials (Var μ) K).constr K fun u => ψ ⟨s u, hs u⟩
  have hσ : ∀ u, σ (monomial u 1) = ψ ⟨s u, hs u⟩ := fun u => by
    rw [show monomial u (1 : K) = MvPolynomial.basisMonomials (Var μ) K u by simp]
    exact Module.Basis.constr_basis _ _ _ _
  have hσp : ∀ p, ∃ t : blockSymmetric K μ,
      alternation K μ p = V * (t : MvPolynomial (Var μ) K) ∧ σ p = ψ t := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial u r =>
      refine ⟨r • ⟨s u, hs u⟩, ?_, ?_⟩
      · rw [show monomial u r = r • monomial u (1 : K) by simp [smul_monomial], map_smul, hsV]
        simp [V]
      · rw [show monomial u r = r • monomial u (1 : K) by simp [smul_monomial], map_smul, map_smul,
          hσ]
    | add p q hp hq =>
      obtain ⟨t, ht, ht'⟩ := hp
      obtain ⟨t', hu, hu'⟩ := hq
      exact ⟨t + t', by rw [map_add, ht, hu, ← mul_add]; rfl, by rw [map_add, map_add, ht', hu']⟩
  have hσs : Function.Surjective σ := fun z => by
    obtain ⟨t, rfl⟩ := hψ z
    obtain ⟨t', h1, h2⟩ := hσp (N⁻¹ • (V * (t : MvPolynomial (Var μ) K)))
    refine ⟨N⁻¹ • (V * (t : MvPolynomial (Var μ) K)), h2.trans (congrArg ψ (Subtype.ext ?_))⟩
    rw [map_smul, alternation_of_alternating fun e => by
        rw [map_mul, rename_blockVandermonde, t.2 e, smul_mul_assoc],
      smul_smul, inv_mul_cancel₀ hN, one_smul] at h1
    refine (mul_left_cancel₀ ?_ h1).symm
    simp [V, blockVandermonde, Finset.prod_ne_zero_iff, Matrix.det_vandermonde_ne_zero_iff,
      Function.Injective]
  -- the coordinates of a monomial
  set inlExp : (Var (μ + ν) →₀ ℕ) → (Var μ →₀ ℕ) := fun u =>
    Finsupp.equivFunOnFinite.symm fun v => u (splitEquiv f (Sum.inl v))
  set Φ : MvPolynomial (Var (μ + ν)) K →ₗ[K] ((∀ j, Fin (ν j) → Fin (sz j)) → A) :=
    (MvPolynomial.basisMonomials (Var (μ + ν)) K).constr K fun u =>
      if h : ∀ v : Var ν, u (splitEquiv f (Sum.inr v)) < sz v.1 then
        Pi.single (fun j r => ⟨u (splitEquiv f (Sum.inr ⟨j, r⟩)), h ⟨j, r⟩⟩)
          (σ (monomial (inlExp u) 1))
      else 0
  have hΦ : ∀ u, Φ (monomial u 1) =
      if h : ∀ v : Var ν, u (splitEquiv f (Sum.inr v)) < sz v.1 then
        Pi.single (fun j r => ⟨u (splitEquiv f (Sum.inr ⟨j, r⟩)), h ⟨j, r⟩⟩ :
            ∀ j, Fin (ν j) → Fin (sz j)) (σ (monomial (inlExp u) 1))
      else (0 : (∀ j, Fin (ν j) → Fin (sz j)) → A) := fun u => by
    rw [show monomial u (1 : K) = MvPolynomial.basisMonomials (Var (μ + ν)) K u by simp]
    exact Module.Basis.constr_basis _ _ _ _
  have hΦs : LinearMap.range Φ = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    rw [← Finset.univ_sum_single z]
    refine sum_mem fun t _ => ?_
    obtain ⟨p, hp⟩ := hσs (z t)
    rw [← hp]
    clear hp
    induction p using MvPolynomial.induction_on' with
    | add p q h h' => rw [map_add, Pi.single_add]; exact add_mem h h'
    | monomial u r =>
      rw [show monomial u r = r • monomial u (1 : K) by simp [smul_monomial], map_smul,
        Pi.single_smul]
      refine Submodule.smul_mem _ _ ⟨monomial (Finsupp.equivFunOnFinite.symm fun v =>
        ((splitEquiv f).symm v).elim (fun x => u x) fun x => (t x.1 x.2 : ℕ)) 1, ?_⟩
      rw [hΦ, dif_pos (by simp)]
      congr 2
      · funext j r
        ext
        rw [Fin.val_mk]
        change Sum.elim _ _ ((splitEquiv f).symm (splitEquiv f (Sum.inr ⟨j, r⟩))) = _
        rw [Equiv.symm_apply_apply, Sum.elim_inr]
      · ext x
        simp [inlExp]
  -- the pairing of two monomials
  set M : ∀ j, (Fin (ν j) → ℕ) → (Fin (ν j) → ℕ) →
      Matrix (Fin (ν j)) (Fin (ν j)) (blockSymmetric K μ) := fun j x y => Matrix.of fun r c =>
    (Polynomial.X ^ (x c + y r) * P j).coeff ((γ j - 1).toNat)
  set D : (Var ν → ℕ) → (Var ν → ℕ) → blockSymmetric K μ := fun x y =>
    ∏ j, (M j (fun r => x ⟨j, r⟩) fun r => y ⟨j, r⟩).det
  have hD : ∀ x y, ((D x y : blockSymmetric K μ) : MvPolynomial (Var μ) K) = ∏ j,
      (Matrix.of fun r c : Fin (ν j) => (Polynomial.X ^ (x ⟨j, c⟩ + y ⟨j, r⟩) *
        PK j).coeff ((γ j - 1).toNat)).det := by
    intro x y
    change (blockSymmetric K μ).val _ = _
    simp only [map_prod, AlgHom.map_det]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    ext r c : 1
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [hPK, ← Polynomial.map_X (blockSymmetric K μ).val.toRingHom, ← Polynomial.map_pow,
      ← Polynomial.map_mul, Polynomial.coeff_map]
    rfl
  have hpair : ∀ u v, coeffResidue γ (μ + ν) w
      (monomial v 1 * alternation K (μ + ν) (monomial u 1)) =
        N⁻¹ * c⁻¹ * l (σ (monomial (inlExp u) 1) *
          ψ (D (fun x => u (splitEquiv f (Sum.inr x))) fun x => v (splitEquiv f (Sum.inr x))) *
            σ (monomial (inlExp v) 1)) := by
    intro u v
    set x : Var ν → ℕ := fun x => u (splitEquiv f (Sum.inr x))
    set y : Var ν → ℕ := fun x => v (splitEquiv f (Sum.inr x))
    have hsplit : splitVars f K (w * (monomial v 1 * alternation K (μ + ν) (monomial u 1))) =
        C (monomial (inlExp v) 1 * alternation K μ (monomial (inlExp u) 1)) *
          ∏ j, (Matrix.of fun r c : Fin (ν j) => Polynomial.aeval
            (X ⟨j, r⟩ : MvPolynomial (Var ν) (MvPolynomial (Var μ) K))
              (Polynomial.X ^ (x ⟨j, c⟩ + y ⟨j, r⟩) * PK j)).det := by
      rw [map_mul, map_mul, hwP, splitVars_monomial,
        splitVars_alternation hdisj, ← Finset.univ_sigma_univ, Finset.prod_sigma, C_mul]
      have hj : ∀ j, (Matrix.of fun r c : Fin (ν j) => Polynomial.aeval
            (X ⟨j, r⟩ : MvPolynomial (Var ν) (MvPolynomial (Var μ) K))
              (Polynomial.X ^ (x ⟨j, c⟩ + y ⟨j, r⟩) * PK j)).det =
          (∏ r, Polynomial.aeval (X ⟨j, r⟩ : MvPolynomial (Var ν) (MvPolynomial (Var μ) K))
              (PK j) * X ⟨j, r⟩ ^ y ⟨j, r⟩) *
            (Matrix.of fun r c : Fin (ν j) =>
              (X ⟨j, r⟩ : MvPolynomial (Var ν) (MvPolynomial (Var μ) K)) ^ x ⟨j, c⟩).det := by
        intro j
        rw [← Matrix.det_mul_column]
        congr 1
        refine Matrix.ext fun r c => ?_
        simp only [Matrix.of_apply, map_mul, map_pow, Polynomial.aeval_X, pow_add]
        ring
      simp only [hj, Finset.prod_mul_distrib, x, y, inlExp]
      ring
    rw [coeffResidue_apply hγ, coeff_splitVars f, hsplit, coeff_C_mul, coeff_prod_det]
    have hDv : (∏ j, (Matrix.of fun r c : Fin (ν j) => (Polynomial.X ^ (x ⟨j, c⟩ + y ⟨j, r⟩) *
        PK j).coeff ((Finsupp.equivFunOnFinite.symm fun b : Var ν =>
          (Finsupp.equivFunOnFinite.symm fun v : Var (μ + ν) => (γ v.1 - 1).toNat)
            (splitEquiv f (Sum.inr b))) ⟨j, r⟩)).det) = (D x y : MvPolynomial (Var μ) K) :=
      (hD x y).symm
    rw [hDv, show (Finsupp.equivFunOnFinite.symm fun b : Var μ =>
        (Finsupp.equivFunOnFinite.symm fun v : Var (μ + ν) => (γ v.1 - 1).toNat)
          (splitEquiv f (Sum.inl b))) =
        Finsupp.equivFunOnFinite.symm fun v : Var μ => (γ v.1 - 1).toNat from rfl,
      ← one_mul (_ * _ * _), ← coeffResidue_apply hγμ, hsV, hσ, hσ, ← map_mul, ← map_mul, hl]
    set L := coeffResidue γ μ (1 : MvPolynomial (Var μ) K)
    have h1 : N * L (monomial (inlExp v) 1 * (V * s (inlExp u) *
          (D x y : MvPolynomial (Var μ) K))) =
        L (V * V * (s (inlExp u) * (D x y : MvPolynomial (Var μ) K) * s (inlExp v))) := by
      rw [← smul_eq_mul, ← map_smul, ← mul_smul_comm, ← alternation_of_alternating fun e => by
          rw [map_mul, map_mul, rename_blockVandermonde, hs _ e, (D x y).2 e, smul_mul_assoc,
            smul_mul_assoc],
        ← coeffResidue_alternation_mul γ (one_mem _), hsV]
      congr 1
      ring
    have h2 : ((⟨s (inlExp u), hs _⟩ * D x y * ⟨s (inlExp v), hs _⟩ : blockSymmetric K μ) :
        MvPolynomial (Var μ) K) = s (inlExp u) * D x y * s (inlExp v) := rfl
    rw [h2, ← h1, mul_assoc (monomial (inlExp v) 1), mul_assoc N⁻¹ c⁻¹, ← mul_assoc c⁻¹ c,
      inv_mul_cancel₀ hc, one_mul, inv_mul_cancel_left₀ hN]
  -- the minors
  have hcoef : ∀ j, ν j ≠ 0 → ∀ i i' : ℕ,
      ψ ((Polynomial.X ^ (i + i') * P j).coeff (γ j - 1).toNat) =
        intCoeff (Polynomial.reflect (m j) ((P j).map ψ.toRingHom))
          ((m j : ℤ) - sz j + 1 + i' + i) ∧
        (sz j ≤ i ∨ sz j ≤ i' → (Polynomial.X ^ (i + i') * P j).coeff (γ j - 1).toNat = 0) := by
    intro j hj i i'
    have := hν j hj
    have hs' := hsz j hj
    rw [coeff_X_pow_mul_eq_ite]
    refine ⟨?_, fun h => if_neg (by omega)⟩
    rcases le_or_gt (i + i') (γ j - 1).toNat with h | h
    · rw [if_pos h]
      rcases lt_or_ge ((m j : ℤ) - sz j + 1 + i' + i) 0 with h' | h'
      · rw [intCoeff, if_neg (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt, map_zero]
        have := hm j
        omega
      · rw [intCoeff, if_pos h', Polynomial.coeff_reflect, Polynomial.revAt_le (by omega),
          Polynomial.coeff_map, show m j - ((m j : ℤ) - sz j + 1 + i' + i).toNat =
            (γ j - 1).toNat - (i + i') by omega]
        rfl
    · rw [if_neg (by omega), map_zero, intCoeff_eq_zero (m := m j) _ (by omega)]
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun q hq => ?_
      rw [Polynomial.coeff_reflect, Polynomial.revAt_eq_self_of_lt hq]
      rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt ((hm j).trans_lt hq),
        map_zero]
  have hDQ : ∀ (x y : Var ν → ℕ) (hx : ∀ v, x v < sz v.1) (hy : ∀ v, y v < sz v.1),
      ψ (D x y) = Q (fun j r => ⟨x ⟨j, r⟩, hx _⟩) fun j r => ⟨y ⟨j, r⟩, hy _⟩ := by
    intro x y hx hy
    simp only [D, map_prod, AlgHom.map_det, Q, tupleMinor, Matrix.of_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Matrix.det_transpose (AlgHom.mapMatrix ψ _)]
    congr 1
    ext r c
    have hj : ν j ≠ 0 := fun h => absurd r.isLt (by simp [h])
    simp only [M, Matrix.transpose_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.submatrix_apply, hankel, (hcoef j hj _ _).1]
    congr 1
    ring
  have hD0 : ∀ (x y : Var ν → ℕ) (v : Var ν), sz v.1 ≤ x v ∨ sz v.1 ≤ y v → D x y = 0 := by
    intro x y v hv
    refine Finset.prod_eq_zero (Finset.mem_univ v.1) ?_
    have hj : ν v.1 ≠ 0 := fun h => absurd v.2.isLt (by simp [h])
    rcases hv with hv | hv
    · exact Matrix.det_eq_zero_of_column_eq_zero v.2 fun r =>
        (hcoef v.1 hj _ _).2 (Or.inl hv)
    · exact Matrix.det_eq_zero_of_row_eq_zero v.2 fun r =>
        (hcoef v.1 hj _ _).2 (Or.inr hv)
  -- conclusion
  set B : MvPolynomial (Var (μ + ν)) K →ₗ[K] Module.Dual K (MvPolynomial (Var (μ + ν)) K) :=
    ((LinearMap.mul K _).compr₂ (coeffResidue γ (μ + ν) w)).flip ∘ₗ alternation K (μ + ν)
  have hB : ∀ F G, B F G = coeffResidue γ (μ + ν) w (G * alternation K (μ + ν) F) := fun F G => rfl
  rw [← finrank_range_alternation_pairing γ hw
    (h := 1) (k := 1) (B := B) (by simp) (by simp) fun F G => by
      rw [hB, mul_one, one_mul]]
  have hkey : B = Φ.dualMap ∘ₗ ((N⁻¹ * c⁻¹) • formMap l Q) ∘ₗ Φ := by
    refine (MvPolynomial.basisMonomials _ K).ext fun u =>
      (MvPolynomial.basisMonomials _ K).ext fun v => ?_
    simp only [MvPolynomial.coe_basisMonomials, LinearMap.comp_apply, LinearMap.dualMap_apply,
      LinearMap.smul_apply, hB, formMap_apply, hpair, hΦ, smul_eq_mul]
    congr 1
    by_cases h : ∀ b : Var ν, u (splitEquiv f (Sum.inr b)) < sz b.1
    · by_cases h' : ∀ b : Var ν, v (splitEquiv f (Sum.inr b)) < sz b.1
      · rw [dif_pos h, dif_pos h', hDQ _ _ h h', dotProduct_single, Matrix.single_vecMul]
        rfl
      · obtain ⟨b, hb⟩ := not_forall.1 h'
        rw [dif_neg h', dotProduct_zero, hD0 (fun x => u (splitEquiv f (Sum.inr x)))
          (fun x => v (splitEquiv f (Sum.inr x))) b (Or.inr (not_lt.1 hb))]
        simp
    · obtain ⟨b, hb⟩ := not_forall.1 h
      rw [dif_neg h, Matrix.zero_vecMul, zero_dotProduct,
        hD0 (fun x => u (splitEquiv f (Sum.inr x)))
        (fun x => v (splitEquiv f (Sum.inr x))) b (Or.inl (not_lt.1 hb))]
      simp
  have hinj : Function.Injective Φ.dualMap :=
    LinearMap.dualMap_injective_of_surjective (LinearMap.range_eq_top.1 hΦs)
  rw [hkey, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ hΦs,
    LinearMap.range_smul _ _ (mul_ne_zero (inv_ne_zero hN) (inv_ne_zero hc)),
    ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, formRank]

end Cluster.ResidueRank

end
