import Canon.Lemmas.ColoredJones.BraidingInverse
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Canon.Braid.Perm

/-!
# The operator of a coloured braid word depends only on the braid

The state sum for the coloured Jones function attaches to a word in the braid generators, with
a colour on each strand, the operator `ColoredJones.tau` between tensor products of the simple
modules `V(n)` of the colours, and its quantum trace. This file proves that the operator and
the trace are the same for two words of one braid, whatever the colours of the strands.

The braiding operators of all pairs of colours at most `M + 1` are the blocks of one operator
on `W ⊗ W`, where `W = V(1) ⊕ ⋯ ⊕ V(M + 1)` is the direct sum of the simple modules: its basis
is `ColoredJones.WeylLabel M`, a colour with a label. On `W` the generators `E`, `F`, `K` act
by block diagonal matrices with the relations of `U_q(sl₂)`, so the universal `R`-matrix gives
operators on the tensor powers of `W` with the Yang–Baxter equation, and with the flip they
satisfy the braid relations. Hence the braid group acts on the tensor power of `W`
(`ColoredJones.sumBraidRep`), and the matrix entries of this action on a braid word are the
entries of `ColoredJones.tau` (`ColoredJones.sumBraidRep_apply`).

## Main definitions

* `ColoredJones.WeylLabel`: a colour between `1` and `M + 1` with a label of that colour.
* `ColoredJones.sumR`, `ColoredJones.sumBraiding`: the `R`-matrix of the direct sum of the
  simple modules on two sites, and its composition with the flip.
* `ColoredJones.pairPlus`, `ColoredJones.pairMinus`: the braiding operators of all pairs of
  colours as one matrix on pairs of coloured labels.
* `ColoredJones.sumBraidRep`: the action of the braid group on the tensor power of the direct
  sum.

## Main results

* `ColoredJones.sumBraiding_braid`: the braid relation for the direct sum.
* `ColoredJones.sum_coeff_mul_eq_pairPlus`: the entries of the `R`-matrix of the direct sum
  are the entries `ColoredJones.bPlus` of the state sum.
* `ColoredJones.colourAfter_congr`, `ColoredJones.tau_congr`, `ColoredJones.quantumTrace_congr`:
  the colours after a word, its operator and its quantum trace depend only on the braid.

Everything here is a helper for proofs and tests; no notion of the library is defined in this
file.
-/

open LaurentPolynomial QuantumGroup QuantumGroup.Sl2RMatrix SiteMatrix

namespace SiteMatrix

variable {ι I k : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

/-- A sum over the labellings that agree with `b` away from two different sites is a sum over
the two labels at these sites. -/
theorem sum_agree_two {A : Type*} [AddCommMonoid A] {i j : ι} (hij : i ≠ j) (b : ι → I)
    (h : (ι → I) → A) :
    ∑ c : ι → I, (if ∀ l, l ≠ i → l ≠ j → b l = c l then h c else 0) =
      ∑ xy : I × I, h (Function.update (Function.update b i xy.1) j xy.2) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun xy _ => Function.update (Function.update b i xy.1) j xy.2)
    ?_ ?_ ?_ ?_
  · intro xy _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun l hli hlj => ?_⟩
    rw [Function.update_of_ne hlj, Function.update_of_ne hli]
  · intro xy _ xy' _ hxy
    have h1 := congrFun hxy j
    rw [Function.update_self, Function.update_self] at h1
    have h2 := congrFun hxy i
    rw [Function.update_of_ne hij, Function.update_of_ne hij, Function.update_self,
      Function.update_self] at h2
    exact Prod.ext h2 h1
  · intro c hc
    rw [Finset.mem_filter] at hc
    refine ⟨(c i, c j), Finset.mem_univ _, ?_⟩
    funext l
    by_cases hlj : l = j
    · subst hlj
      rw [Function.update_self]
    · rw [Function.update_of_ne hlj]
      by_cases hli : l = i
      · subst hli
        rw [Function.update_self]
      · rw [Function.update_of_ne hli]
        exact hc.2 l hli hlj
  · intro xy _
    rfl

omit [Fintype I] in
/-- The operator on two sites of the identity matrix is the identity. -/
theorem pair_one [Zero k] [One k] {i j : ι} :
    pair i j (1 : Matrix (I × I) (I × I) k) = 1 := by
  ext b a
  rw [pair_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hba : b = a
  · subst hba
    simp
  · rw [if_neg hba]
    by_cases h1 : ∀ l, l ≠ i → l ≠ j → b l = a l
    · rw [if_pos h1, if_neg]
      intro h2
      apply hba
      funext l
      by_cases hli : l = i
      · rw [hli]
        exact congrArg Prod.fst h2
      · by_cases hlj : l = j
        · rw [hlj]
          exact congrArg Prod.snd h2
        · exact h1 l hli hlj
    · rw [if_neg h1]

/-- The operator on two different sites of a product of matrices is the product of the
operators. -/
theorem pair_mul [NonUnitalNonAssocSemiring k] {i j : ι} (hij : i ≠ j)
    (P Q : Matrix (I × I) (I × I) k) : pair i j (P * Q) = pair i j P * pair i j Q := by
  ext b a
  rw [Matrix.mul_apply]
  have h1 : ∀ c : ι → I, pair i j P b c * pair i j Q c a =
      if ∀ l, l ≠ i → l ≠ j → b l = c l then P (b i, b j) (c i, c j) * pair i j Q c a
      else 0 := by
    intro c
    rw [pair_apply i j P]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun c _ => h1 c, sum_agree_two hij]
  simp only [Function.update_self, Function.update_of_ne hij, pair_apply]
  by_cases hba : ∀ l, l ≠ i → l ≠ j → b l = a l
  · rw [if_pos hba, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [if_pos]
    intro l hli hlj
    rw [Function.update_of_ne hlj, Function.update_of_ne hli, hba l hli hlj]
  · rw [if_neg hba]
    refine (Finset.sum_eq_zero fun xy _ => ?_).symm
    rw [if_neg, mul_zero]
    intro h
    exact hba fun l hli hlj => by
      rw [← h l hli hlj, Function.update_of_ne hlj, Function.update_of_ne hli]

/-- Operators on two disjoint pairs of sites commute. -/
theorem pair_commute [NonUnitalNonAssocCommSemiring k] {i j l m : ι} (hij : i ≠ j)
    (hlm : l ≠ m)
    (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m)
    (P Q : Matrix (I × I) (I × I) k) : Commute (pair i j P) (pair l m Q) := by
  have key : ∀ {i j l m : ι}, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      ∀ (P Q : Matrix (I × I) (I × I) k) (b a : ι → I), (pair i j P * pair l m Q) b a =
        if ∀ x, x ≠ i → x ≠ j → x ≠ l → x ≠ m → b x = a x then
          P (b i, b j) (a i, a j) * Q (b l, b m) (a l, a m) else 0 := by
    intro i j l m hij hlm hil him hjl hjm P Q b a
    rw [Matrix.mul_apply]
    have h1 : ∀ c : ι → I, pair i j P b c * pair l m Q c a =
        if ∀ x, x ≠ i → x ≠ j → b x = c x then
          P (b i, b j) (c i, c j) * pair l m Q c a else 0 := by
      intro c
      rw [pair_apply i j P]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun c _ => h1 c, sum_agree_two hij]
    simp only [Function.update_self, Function.update_of_ne hij, pair_apply]
    rw [Finset.sum_eq_single (a i, a j)]
    · simp only [Function.update_of_ne hil.symm, Function.update_of_ne hjl.symm,
        Function.update_of_ne him.symm, Function.update_of_ne hjm.symm]
      by_cases hba : ∀ x, x ≠ i → x ≠ j → x ≠ l → x ≠ m → b x = a x
      · rw [if_pos hba, if_pos]
        intro x hxl hxm
        by_cases hxj : x = j
        · rw [hxj, Function.update_self]
        · rw [Function.update_of_ne hxj]
          by_cases hxi : x = i
          · rw [hxi, Function.update_self]
          · rw [Function.update_of_ne hxi]
            exact hba x hxi hxj hxl hxm
      · rw [if_neg hba, if_neg, mul_zero]
        intro h
        exact hba fun x hxi hxj hxl hxm => by
          rw [← h x hxl hxm, Function.update_of_ne hxj, Function.update_of_ne hxi]
    · intro xy _ hxy
      rw [if_neg, mul_zero]
      intro h
      apply hxy
      have e1 := h i hil him
      rw [Function.update_of_ne hij, Function.update_self] at e1
      have e2 := h j hjl hjm
      rw [Function.update_self] at e2
      exact Prod.ext e1 e2
    · intro h
      exact absurd (Finset.mem_univ _) h
  ext b a
  rw [key hij hlm hil him hjl hjm, key hlm hij hil.symm hjl.symm him.symm hjm.symm]
  by_cases h : ∀ x, x ≠ i → x ≠ j → x ≠ l → x ≠ m → b x = a x
  · rw [if_pos h, if_pos fun x h1 h2 h3 h4 => h x h3 h4 h1 h2, mul_comm]
  · rw [if_neg h, if_neg fun h' => h fun x h1 h2 h3 h4 => h' x h3 h4 h1 h2]

end SiteMatrix

namespace ColoredJones

section WeylSum

/-- The labels of the basis of the direct sum of the Weyl modules of highest weights
`0, …, M` of quantum `sl₂`: a highest weight `c ≤ M` and a label `x ≤ c`. -/
abbrev WeylLabel (M : ℕ) : Type := (c : Fin (M + 1)) × Fin ((c : ℕ) + 1)

/-- The weight `c - 2 x` of the basis vector with the label `x` of the Weyl module of highest
weight `c`. -/
def WeylLabel.weight {M : ℕ} (p : WeylLabel M) : ℤ :=
  ((p.1 : ℕ) : ℤ) - 2 * ((p.2 : ℕ) : ℤ)

variable {K : Type*} [Field K] (v s : Kˣ) (M : ℕ)

/-- The matrix of `E` on the direct sum of the Weyl modules of highest weights `0, …, M`. -/
def sumE : Matrix (WeylLabel M) (WeylLabel M) K :=
  Matrix.blockDiagonal' fun c : Fin (M + 1) => Sl2Weyl.E v (c : ℕ)

/-- The matrix of `F` on the direct sum of the Weyl modules of highest weights `0, …, M`. -/
def sumF : Matrix (WeylLabel M) (WeylLabel M) K :=
  Matrix.blockDiagonal' fun c : Fin (M + 1) => Sl2Weyl.F v (c : ℕ)

/-- The matrix of `K` on the direct sum of the Weyl modules of highest weights `0, …, M`. -/
def sumK : Matrix (WeylLabel M) (WeylLabel M) K :=
  Matrix.blockDiagonal' fun c : Fin (M + 1) => Sl2Weyl.K v (c : ℕ)

/-- The matrix of `K⁻¹` on the direct sum of the Weyl modules of highest weights
`0, …, M`. -/
def sumKinv : Matrix (WeylLabel M) (WeylLabel M) K :=
  Matrix.blockDiagonal' fun c : Fin (M + 1) => Sl2Weyl.Kinv v (c : ℕ)

/-- The relations of quantum `sl₂` hold on the direct sum of the Weyl modules. -/
theorem rel_sum {d : K} (hd : d * ((v : K) - ((v⁻¹ : Kˣ) : K)) = 1) :
    Rel v d (sumE v M) (sumF v M) (sumK v M) (sumKinv v M) where
  K_mul_Kinv := by
    unfold sumK sumKinv
    rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
    congr 1
    funext c
    exact (rel_weyl v (c : ℕ) hd).K_mul_Kinv
  Kinv_mul_K := by
    unfold sumK sumKinv
    rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
    congr 1
    funext c
    exact (rel_weyl v (c : ℕ) hd).Kinv_mul_K
  K_mul_E := by
    unfold sumK sumE
    rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul,
      ← Matrix.blockDiagonal'_smul]
    congr 1
    funext c
    exact (rel_weyl v (c : ℕ) hd).K_mul_E
  K_mul_F := by
    unfold sumK sumF
    rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul,
      ← Matrix.blockDiagonal'_smul]
    congr 1
    funext c
    exact (rel_weyl v (c : ℕ) hd).K_mul_F
  comm := by
    unfold sumK sumKinv sumE sumF
    rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_sub,
      ← Matrix.blockDiagonal'_sub, ← Matrix.blockDiagonal'_smul]
    congr 1
    funext c
    exact (rel_weyl v (c : ℕ) hd).comm

/-- The powers of `E` on the direct sum of the Weyl modules, block by block. -/
theorem sumE_pow (r : ℕ) :
    sumE v M ^ r =
      Matrix.blockDiagonal' fun c : Fin (M + 1) => Sl2Weyl.E (R := K) v (c : ℕ) ^ r :=
  (Matrix.blockDiagonal'_pow _ r).symm

/-- The powers of `F` on the direct sum of the Weyl modules, block by block. -/
theorem sumF_pow (r : ℕ) :
    sumF v M ^ r =
      Matrix.blockDiagonal' fun c : Fin (M + 1) => Sl2Weyl.F (R := K) v (c : ℕ) ^ r :=
  (Matrix.blockDiagonal'_pow _ r).symm

/-- `E ^ (M + 1) = 0` on the direct sum of the Weyl modules of highest weights `0, …, M`. -/
theorem sumE_pow_succ : sumE v M ^ (M + 1) = 0 := by
  rw [sumE_pow, ← Matrix.blockDiagonal'_zero]
  congr 1
  funext c
  have hc : (c : ℕ) + 1 ≤ M + 1 := c.isLt
  exact pow_eq_zero_of_le hc (Sl2Weyl.E_pow_succ v (c : ℕ))

/-- `F ^ (M + 1) = 0` on the direct sum of the Weyl modules of highest weights `0, …, M`. -/
theorem sumF_pow_succ : sumF v M ^ (M + 1) = 0 := by
  rw [sumF_pow, ← Matrix.blockDiagonal'_zero]
  congr 1
  funext c
  have hc : (c : ℕ) + 1 ≤ M + 1 := c.isLt
  exact pow_eq_zero_of_le hc (Sl2Weyl.F_pow_succ v (c : ℕ))

/-- `K` acts on a basis vector of the direct sum by `v` to the power of its weight. -/
theorem sumK_eq_diagonal :
    sumK v M = Matrix.diagonal fun p : WeylLabel M => ((v ^ p.weight : Kˣ) : K) := by
  unfold sumK Sl2Weyl.K
  rw [Matrix.blockDiagonal'_diagonal]
  rfl

/-- `K⁻¹` acts on a basis vector of the direct sum by `v` to the power of minus its weight. -/
theorem sumKinv_eq_diagonal :
    sumKinv v M = Matrix.diagonal fun p : WeylLabel M => ((v ^ (-p.weight) : Kˣ) : K) := by
  unfold sumKinv Sl2Weyl.Kinv
  rw [Matrix.blockDiagonal'_diagonal]
  congr 1
  funext p
  exact val_zpow_congr v (by unfold WeylLabel.weight; ring)

/-- A non-zero entry of `E` on the direct sum of the Weyl modules raises the weight by `2`. -/
theorem weight_of_sumE_ne_zero {p' p : WeylLabel M} (h : sumE v M p' p ≠ 0) :
    p'.weight = p.weight + 2 := by
  obtain ⟨c', y⟩ := p'
  obtain ⟨c, x⟩ := p
  by_cases hc : c' = c
  · subst hc
    rw [sumE, Matrix.blockDiagonal'_apply_eq, Sl2Weyl.E_apply] at h
    have h3 : (y : ℕ) + 1 = (x : ℕ) := by
      by_contra hne
      exact h (if_neg hne)
    unfold WeylLabel.weight
    simp only
    omega
  · rw [sumE, Matrix.blockDiagonal'_apply_ne _ _ _ hc] at h
    exact absurd rfl h

/-- A non-zero entry of `F` on the direct sum of the Weyl modules lowers the weight by `2`. -/
theorem weight_of_sumF_ne_zero {p' p : WeylLabel M} (h : sumF v M p' p ≠ 0) :
    p'.weight = p.weight - 2 := by
  obtain ⟨c', y⟩ := p'
  obtain ⟨c, x⟩ := p
  by_cases hc : c' = c
  · subst hc
    rw [sumF, Matrix.blockDiagonal'_apply_eq, Sl2Weyl.F_apply] at h
    have h3 : (y : ℕ) = (x : ℕ) + 1 := by
      by_contra hne
      exact h (if_neg hne)
    unfold WeylLabel.weight
    simp only
    omega
  · rw [sumF, Matrix.blockDiagonal'_apply_ne _ _ _ hc] at h
    exact absurd rfl h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Cartan twist on the sites `i` and `j` of a tensor power of the direct sum of the Weyl
modules: the diagonal matrix with the entry `s ^ (-(λ μ))` at a labelling whose labels at `i`
and `j` have the weights `λ` and `μ`; here `s` is a square root of `v`. -/
def sumTwist (i j : ι) : Matrix (ι → WeylLabel M) (ι → WeylLabel M) K :=
  Matrix.diagonal fun α => ((s ^ (-((α i).weight * (α j).weight)) : Kˣ) : K)

/-- The Cartan twists satisfy their relations with the generators on the sites. -/
theorem cartanRel_sum (hs : s ^ 2 = v) :
    CartanRel (fun i : ι => singleHom i) (sumE v M) (sumF v M) (sumK v M) (sumKinv v M)
      (sumTwist s M) where
  symm i j := by
    unfold sumTwist
    congr 1
    funext α
    rw [mul_comm]
  conj_E i j hij := by
    have hK : singleHom j (sumKinv v M) * sumTwist s M i j =
        Matrix.diagonal fun α : ι → WeylLabel M =>
          ((v ^ (-(α j).weight) : Kˣ) : K) *
            ((s ^ (-((α i).weight * (α j).weight)) : Kˣ) : K) := by
      rw [singleHom_apply, sumKinv_eq_diagonal, single_diagonal, sumTwist,
        Matrix.diagonal_mul_diagonal]
    rw [mul_assoc, hK]
    refine diagonal_mul_eq_mul_diagonal _ _ _ fun β α hba => ?_
    obtain ⟨h1, h2⟩ := single_ne_zero hba
    have h3 := weight_of_sumE_ne_zero v M h2
    rw [h1 j hij.symm, h3, ← hs, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  conj_F i j hij := by
    have hK : singleHom j (sumK v M) * sumTwist s M i j =
        Matrix.diagonal fun α : ι → WeylLabel M =>
          ((v ^ (α j).weight : Kˣ) : K) *
            ((s ^ (-((α i).weight * (α j).weight)) : Kˣ) : K) := by
      rw [singleHom_apply, sumK_eq_diagonal, single_diagonal, sumTwist,
        Matrix.diagonal_mul_diagonal]
    rw [mul_assoc, hK]
    refine diagonal_mul_eq_mul_diagonal _ _ _ fun β α hba => ?_
    obtain ⟨h1, h2⟩ := single_ne_zero hba
    have h3 := weight_of_sumF_ne_zero v M h2
    rw [h1 j hij.symm, h3, ← hs, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  comm_K i j l := by
    rw [singleHom_apply, sumK_eq_diagonal, single_diagonal, sumTwist]
    exact Matrix.commute_diagonal _ _
  comm_Kinv i j l := by
    rw [singleHom_apply, sumKinv_eq_diagonal, single_diagonal, sumTwist]
    exact Matrix.commute_diagonal _ _
  comm_far i j l hli hlj x := by
    refine diagonal_mul_eq_mul_diagonal _ _ _ fun β α hba => ?_
    obtain ⟨h1, -⟩ := single_ne_zero hba
    rw [h1 i (Ne.symm hli), h1 j (Ne.symm hlj)]
  comm_D i j i' j' := Matrix.commute_diagonal _ _

/-- The `R`-matrix of quantum `sl₂` on the sites `i` and `j` of a tensor power of the direct
sum of the Weyl modules of highest weights `0, …, M`. -/
noncomputable def sumR (i j : ι) : Matrix (ι → WeylLabel M) (ι → WeylLabel M) K :=
  rmat (fun i : ι => singleHom i) (sumE v M) (sumF v M) (sumTwist s M) (coeff v) M i j

/-- The Yang–Baxter equation for the `R`-matrix on three different sites of a tensor power of
the direct sum of the Weyl modules, over a field in which the quantum factorials and `v - v⁻¹`
do not vanish. -/
theorem sumR_yangBaxter (hs : s ^ 2 = v) (hfac : ∀ m, qFactorial v m ≠ 0)
    (hd : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) {i j l : ι} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    sumR v s M i j * sumR v s M i l * sumR v s M j l =
      sumR v s M j l * sumR v s M i l * sumR v s M i j :=
  yangBaxter (rel_sum v M (inv_mul_cancel₀ hd)) (fun _ _ hij x y => single_commute hij x y)
    (cartanRel_sum v s M hs) (coeff_succ v hfac hd) (coeff_mul_coeff v hfac)
    (sumE_pow_succ v M) (sumF_pow_succ v M) hij hil hjl

/-- Conjugation by a permutation of the sites, as an isomorphism of algebras. -/
theorem permConj_eq_reindex {I : Type*} [Fintype I] [DecidableEq I] (σ : Equiv.Perm ι)
    (X : Matrix (ι → I) (ι → I) K) :
    permConj σ X = Matrix.reindexAlgEquiv K K (relabel σ) X :=
  rfl

omit [DecidableEq ι] in
/-- Conjugation by a permutation of the sites moves the Cartan twist to the images of its two
sites. -/
theorem permConj_sumTwist (σ : Equiv.Perm ι) (i j : ι) :
    permConj σ (sumTwist s M i j) = sumTwist s M (σ.symm i) (σ.symm j) := by
  ext β α
  rw [permConj_apply, sumTwist, sumTwist, Matrix.diagonal_apply, Matrix.diagonal_apply]
  have hinj : β ∘ σ.symm = α ∘ σ.symm ↔ β = α :=
    ⟨fun h => funext fun l => by simpa using congrFun h (σ l), fun h => by rw [h]⟩
  by_cases h : β = α
  · rw [if_pos h, if_pos (hinj.2 h)]
    rfl
  · rw [if_neg h, if_neg fun h' => h (hinj.1 h')]

/-- Conjugation by a permutation of the sites moves the `R`-matrix to the images of its two
sites. -/
theorem permConj_sumR (σ : Equiv.Perm ι) (i j : ι) :
    permConj σ (sumR v s M i j) = sumR v s M (σ.symm i) (σ.symm j) := by
  unfold sumR rmat theta
  rw [permConj_mul, permConj_sumTwist, permConj_eq_reindex, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, map_mul, map_pow, map_pow, ← permConj_eq_reindex, ← permConj_eq_reindex,
    singleHom_apply, singleHom_apply, permConj_single, permConj_single]
  rfl

/-- The braiding on the sites `i` and `j` of a tensor power of the direct sum of the Weyl
modules: the `R`-matrix followed by the exchange of the two tensor factors. -/
noncomputable def sumBraiding (i j : ι) : Matrix (ι → WeylLabel M) (ι → WeylLabel M) K :=
  permRows (Equiv.swap i j) (sumR v s M i j)

/-- **The braid relation** for the braidings on three different sites of a tensor power of the
direct sum of the Weyl modules. -/
theorem sumBraiding_braid (hs : s ^ 2 = v) (hfac : ∀ m, qFactorial v m ≠ 0)
    (hd : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) {i j l : ι} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    sumBraiding v s M i j * sumBraiding v s M j l * sumBraiding v s M i j =
      sumBraiding v s M j l * sumBraiding v s M i j * sumBraiding v s M j l := by
  have e1 : (Equiv.swap j l).symm i = i := by
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hij hil]
  have e2 : (Equiv.swap j l).symm j = l := by rw [Equiv.symm_swap, Equiv.swap_apply_left]
  have e3 : (Equiv.swap j l).symm l = j := by rw [Equiv.symm_swap, Equiv.swap_apply_right]
  have e4 : (Equiv.swap i j).symm i = j := by rw [Equiv.symm_swap, Equiv.swap_apply_left]
  have e5 : (Equiv.swap i j).symm j = i := by rw [Equiv.symm_swap, Equiv.swap_apply_right]
  have e6 : (Equiv.swap i j).symm l = l := by
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
  have hperm : Equiv.swap i j * Equiv.swap j l * Equiv.swap i j =
      Equiv.swap j l * Equiv.swap i j * Equiv.swap j l := by
    rw [Equiv.swap_mul_swap_mul_swap hij hil, Equiv.swap_comm i j, Equiv.swap_comm j l,
      Equiv.swap_mul_swap_mul_swap hjl.symm hil.symm, Equiv.swap_comm i l]
  have a1 : sumR v s M i j * permRows (Equiv.swap j l) (sumR v s M j l) =
      permRows (Equiv.swap j l) (sumR v s M i l * sumR v s M j l) := by
    rw [mul_permRows, permConj_sumR, e1, e2]
  have a2 : sumR v s M i l * sumR v s M j l * permRows (Equiv.swap i j) (sumR v s M i j) =
      permRows (Equiv.swap i j) (sumR v s M j l * sumR v s M i l * sumR v s M i j) := by
    rw [mul_permRows, permConj_mul, permConj_sumR, permConj_sumR, e4, e5, e6]
  have b1 : sumR v s M j l * permRows (Equiv.swap i j) (sumR v s M i j) =
      permRows (Equiv.swap i j) (sumR v s M i l * sumR v s M i j) := by
    rw [mul_permRows, permConj_sumR, e5, e6]
  have b2 : sumR v s M i l * sumR v s M i j * permRows (Equiv.swap j l) (sumR v s M j l) =
      permRows (Equiv.swap j l) (sumR v s M i j * sumR v s M i l * sumR v s M j l) := by
    rw [mul_permRows, permConj_mul, permConj_sumR, permConj_sumR, e1, e2, e3]
  unfold sumBraiding
  calc permRows (Equiv.swap i j) (sumR v s M i j) * permRows (Equiv.swap j l) (sumR v s M j l) *
        permRows (Equiv.swap i j) (sumR v s M i j)
      = permRows (Equiv.swap i j * Equiv.swap j l)
          (sumR v s M i l * sumR v s M j l * permRows (Equiv.swap i j) (sumR v s M i j)) := by
        rw [permRows_mul, a1, permRows_permRows, permRows_mul]
    _ = permRows (Equiv.swap i j * Equiv.swap j l * Equiv.swap i j)
          (sumR v s M j l * sumR v s M i l * sumR v s M i j) := by
        rw [a2, permRows_permRows]
    _ = permRows (Equiv.swap j l * Equiv.swap i j * Equiv.swap j l)
          (sumR v s M i j * sumR v s M i l * sumR v s M j l) := by
        rw [hperm, sumR_yangBaxter v s M hs hfac hd hij hil hjl]
    _ = permRows (Equiv.swap j l * Equiv.swap i j)
          (sumR v s M i l * sumR v s M i j * permRows (Equiv.swap j l) (sumR v s M j l)) := by
        rw [b2, permRows_permRows]
    _ = permRows (Equiv.swap j l) (sumR v s M j l) * permRows (Equiv.swap i j) (sumR v s M i j) *
          permRows (Equiv.swap j l) (sumR v s M j l) := by
        rw [permRows_mul, b1, permRows_permRows, permRows_mul]

end WeylSum

section Entries

/-- The powers of the unit `T` of `ℤ[T;T⁻¹]`. -/
theorem val_genericUnit_zpow (a : ℤ) :
    ((genericUnit ^ a : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T a := by
  have h : ∀ n : ℕ, ((genericUnit ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      T (n : ℤ) := by
    intro n
    rw [Units.val_pow_eq_pow_val]
    change (T 1 : LaurentPolynomial ℤ) ^ n = _
    rw [T_pow]
    congr 1
    ring
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast]
    have h1 : ((genericUnit ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) *
        T (-(n : ℤ)) = 1 := by
      rw [h, ← T_add]
      simp
    exact (Units.inv_eq_of_mul_eq_one_right h1)

/-- The unit `v = T²` is the square of the unit `T`. -/
theorem genericUnit_sq : genericUnit ^ 2 = v := by
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val]
  change (T 1 : LaurentPolynomial ℤ) ^ 2 = T 2
  rw [T_pow]
  rfl

/-- The entry of the braiding operator `B₊(c₁ + 1, c₂ + 1)` from `e_a ⊗ e_b` to
`e_{b + k} ⊗ e_{a - k}`, in terms of the coefficient of the quasi-`R`-matrix and of the entries
of the divided powers of `E` and `F` on the Weyl modules of highest weights `c₁` and `c₂`. -/
theorem bPlus_succ_succ (c₁ c₂ a b x y k : ℕ) (ha : a ≤ c₁) (hk : x = b + k)
    (hy : y + k = a) :
    bPlus (c₁ + 1) (c₂ + 1) a b x y =
      dcoeff v k * (qBinomial v (c₁ - y) k * qBinomial v x k) *
        T (-(((c₁ : ℤ) - 2 * a) * ((c₂ : ℤ) - 2 * b))) := by
  unfold bPlus
  rw [if_pos ⟨by omega, by omega⟩]
  have hxk : x - b = k := by omega
  rw [hxk]
  unfold fPlus
  rw [dcoeff_v]
  have e1 : (((c₁ + 1 : ℕ) : ℤ) - 1 + (k : ℤ) - (a : ℤ)) = ((c₁ - y : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega)]
    have : (a : ℤ) = (y : ℤ) + k := by exact_mod_cast hy.symm
    push_cast
    linarith
  rw [e1, braceFactorial_natCast, ← hk]
  have e3 : (T (-((((c₁ + 1 : ℕ) : ℤ) - 1 - 2 * (a : ℤ)) *
      (((c₂ + 1 : ℕ) : ℤ) - 1 - 2 * (b : ℤ)) +
      (k : ℤ) * ((k : ℤ) - 1))) : LaurentPolynomial ℤ) =
      T (-((k : ℤ) * ((k : ℤ) - 1))) *
        T (-(((c₁ : ℤ) - 2 * a) * ((c₂ : ℤ) - 2 * b))) := by
    rw [← T_add]
    congr 1
    push_cast
    ring
  rw [e3]
  ring

variable {K : Type*} [Field K] (φ : LaurentPolynomial ℤ →+* K) (M : ℕ)

/-- The matrix of the braiding operators `B₊` between the Weyl modules of highest weights
`0, …, M`, on the tensor square of their direct sum, with coefficients mapped to `K`: the entry
in row `(c, d)` and column `(a, b)` is the coefficient of `e_c ⊗ e_d` in the image of
`e_a ⊗ e_b`, and it vanishes unless `c` lies in the module of `b` and `d` in that of `a`. -/
noncomputable def pairPlus :
    Matrix (WeylLabel M × WeylLabel M) (WeylLabel M × WeylLabel M) K :=
  Matrix.of fun cd ab =>
    if cd.1.1 = ab.2.1 ∧ cd.2.1 = ab.1.1 then
      φ (bPlus ((ab.1.1 : ℕ) + 1) ((ab.2.1 : ℕ) + 1) (ab.1.2 : ℕ) (ab.2.2 : ℕ)
        (cd.1.2 : ℕ)
        (cd.2.2 : ℕ))
    else 0

/-- The entries of the `R`-matrix of the direct sum of the Weyl modules, followed by the
exchange of the two factors, are the entries of the braiding operators `B₊`. -/
theorem sum_coeff_mul_eq_pairPlus (hfac : ∀ m, qFactorial (Units.map (φ : _ →* K) v) m ≠ 0)
    (p q p' q' : WeylLabel M) :
    (∑ m ∈ Finset.range (M + 1), coeff (Units.map (φ : _ →* K) v) m *
        ((sumE (Units.map (φ : _ →* K) v) M ^ m) q' p *
          (sumF (Units.map (φ : _ →* K) v) M ^ m) p' q)) *
      ((Units.map (φ : _ →* K) genericUnit ^ (-(p.weight * q.weight)) : Kˣ) : K) =
    pairPlus φ M (p', q') (p, q) := by
  obtain ⟨c₁, a⟩ := p
  obtain ⟨c₂, b⟩ := q
  obtain ⟨c₂', x⟩ := p'
  obtain ⟨c₁', y⟩ := q'
  unfold pairPlus
  rw [Matrix.of_apply]
  simp only
  by_cases h1 : c₁' = c₁
  · subst h1
    by_cases h2 : c₂' = c₂
    · subst h2
      rw [if_pos ⟨rfl, rfl⟩]
      have hE : ∀ m, (sumE (Units.map (φ : _ →* K) v) M ^ m) ⟨c₁', y⟩ ⟨c₁', a⟩ =
          qFactorial (Units.map (φ : _ →* K) v) m *
            (if (y : ℕ) + m = (a : ℕ) then
              qBinomial (Units.map (φ : _ →* K) v) ((c₁' : ℕ) - (y : ℕ)) m else 0) := by
        intro m
        rw [sumE_pow, Matrix.blockDiagonal'_apply_eq, Sl2Weyl.E_pow, Matrix.smul_apply,
          Sl2Weyl.EDiv_apply, smul_eq_mul]
      have hF : ∀ m, (sumF (Units.map (φ : _ →* K) v) M ^ m) ⟨c₂', x⟩ ⟨c₂', b⟩ =
          qFactorial (Units.map (φ : _ →* K) v) m *
            (if (x : ℕ) = (b : ℕ) + m then
              qBinomial (Units.map (φ : _ →* K) v) (x : ℕ) m else 0) := by
        intro m
        rw [sumF_pow, Matrix.blockDiagonal'_apply_eq, Sl2Weyl.F_pow, Matrix.smul_apply,
          Sl2Weyl.FDiv_apply, smul_eq_mul]
      simp only [hE, hF]
      have ha := a.isLt
      have hx := x.isLt
      have hc₂ := c₂'.isLt
      by_cases hcond : (b : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) + (y : ℕ) = (a : ℕ) + (b : ℕ)
      · obtain ⟨hc1, hc2⟩ := hcond
        rw [Finset.sum_eq_single ((x : ℕ) - (b : ℕ))]
        · rw [if_pos (by omega), if_pos (by omega),
            bPlus_succ_succ (c₁' : ℕ) (c₂' : ℕ) (a : ℕ) (b : ℕ) (x : ℕ) (y : ℕ)
              ((x : ℕ) - (b : ℕ)) (by omega) (by omega) (by omega),
            map_mul, map_mul, map_mul, map_dcoeff, map_qBinomial, map_qBinomial,
            ← val_genericUnit_zpow, map_val_zpow]
          have hq := hfac ((x : ℕ) - (b : ℕ))
          have hco : coeff (Units.map (φ : _ →* K) v) ((x : ℕ) - (b : ℕ)) *
              qFactorial (Units.map (φ : _ →* K) v) ((x : ℕ) - (b : ℕ)) *
              qFactorial (Units.map (φ : _ →* K) v) ((x : ℕ) - (b : ℕ)) =
              dcoeff (Units.map (φ : _ →* K) v) ((x : ℕ) - (b : ℕ)) := by
            unfold coeff dcoeff
            field_simp
          have hw : (-((WeylLabel.weight (⟨c₁', a⟩ : WeylLabel M)) *
              (WeylLabel.weight (⟨c₂', b⟩ : WeylLabel M)))) =
              -((((c₁' : ℕ) : ℤ) - 2 * ((a : ℕ) : ℤ)) *
                (((c₂' : ℕ) : ℤ) - 2 * ((b : ℕ) : ℤ))) :=
            rfl
          rw [hw, ← hco]
          ring
        · intro m _ hm
          rw [if_neg (c := (x : ℕ) = (b : ℕ) + m) (by omega)]
          ring
        · intro hm
          exact absurd (Finset.mem_range.mpr (by omega)) hm
      · have hb : bPlus ((c₁' : ℕ) + 1) ((c₂' : ℕ) + 1) (a : ℕ) (b : ℕ) (x : ℕ) (y : ℕ) =
            0 := by
          unfold bPlus
          rw [if_neg hcond]
        rw [hb, map_zero, Finset.sum_eq_zero, zero_mul]
        intro m _
        by_cases h3 : (x : ℕ) = (b : ℕ) + m
        · rw [if_neg (c := (y : ℕ) + m = (a : ℕ)) (fun h4 => hcond ⟨by omega, by omega⟩)]
          ring
        · rw [if_neg h3]
          ring
    · rw [if_neg (fun h => h2 h.1), Finset.sum_eq_zero, zero_mul]
      intro m _
      rw [sumF_pow, Matrix.blockDiagonal'_apply_ne _ _ _ h2, mul_zero, mul_zero]
  · rw [if_neg (fun h => h1 h.2), Finset.sum_eq_zero, zero_mul]
    intro m _
    rw [sumE_pow, Matrix.blockDiagonal'_apply_ne _ _ _ h1, zero_mul, mul_zero]

/-- The matrix of the inverse braiding operators `B₋` between the Weyl modules of highest
weights `0, …, M`, on the tensor square of their direct sum, with coefficients mapped to `K`,
with the same convention for rows and columns as `pairPlus`. -/
noncomputable def pairMinus :
    Matrix (WeylLabel M × WeylLabel M) (WeylLabel M × WeylLabel M) K :=
  Matrix.of fun cd ab =>
    if cd.1.1 = ab.2.1 ∧ cd.2.1 = ab.1.1 then
      φ (bMinus ((ab.1.1 : ℕ) + 1) ((ab.2.1 : ℕ) + 1) (ab.1.2 : ℕ) (ab.2.2 : ℕ)
        (cd.1.2 : ℕ)
        (cd.2.2 : ℕ))
    else 0

/-- Entries of `pairPlus`. -/
theorem pairPlus_apply (c₁ c₂ d₁ d₂ : Fin (M + 1)) (a : Fin ((c₁ : ℕ) + 1))
    (b : Fin ((c₂ : ℕ) + 1)) (x : Fin ((d₂ : ℕ) + 1)) (y : Fin ((d₁ : ℕ) + 1)) :
    pairPlus φ M (⟨d₂, x⟩, ⟨d₁, y⟩) (⟨c₁, a⟩, ⟨c₂, b⟩) =
      if d₂ = c₂ ∧ d₁ = c₁ then
        φ (bPlus ((c₁ : ℕ) + 1) ((c₂ : ℕ) + 1) (a : ℕ) (b : ℕ) (x : ℕ) (y : ℕ))
      else 0 :=
  rfl

/-- Entries of `pairMinus`. -/
theorem pairMinus_apply (c₁ c₂ d₁ d₂ : Fin (M + 1)) (a : Fin ((c₁ : ℕ) + 1))
    (b : Fin ((c₂ : ℕ) + 1)) (x : Fin ((d₂ : ℕ) + 1)) (y : Fin ((d₁ : ℕ) + 1)) :
    pairMinus φ M (⟨d₂, x⟩, ⟨d₁, y⟩) (⟨c₁, a⟩, ⟨c₂, b⟩) =
      if d₂ = c₂ ∧ d₁ = c₁ then
        φ (bMinus ((c₁ : ℕ) + 1) ((c₂ : ℕ) + 1) (a : ℕ) (b : ℕ) (x : ℕ) (y : ℕ))
      else 0 :=
  rfl

/-- The matrices of the operators `B₋` and `B₊` on the tensor square of the direct sum of the
Weyl modules are inverse to each other. -/
theorem pairMinus_mul_pairPlus : pairMinus φ M * pairPlus φ M = 1 := by
  ext ⟨⟨d₁, a''⟩, ⟨d₂, b''⟩⟩ ⟨⟨c₁, a⟩, ⟨c₂, b⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma]
  have hstep : ∀ (e₂ : Fin (M + 1)) (x : Fin ((e₂ : ℕ) + 1)),
      ∑ q' : WeylLabel M, pairMinus φ M (⟨d₁, a''⟩, ⟨d₂, b''⟩) (⟨e₂, x⟩, q') *
          pairPlus φ M (⟨e₂, x⟩, q') (⟨c₁, a⟩, ⟨c₂, b⟩) =
        ∑ y : Fin ((c₁ : ℕ) + 1),
          if d₁ = c₁ ∧ d₂ = e₂ ∧ e₂ = c₂ then
            φ (bMinus ((e₂ : ℕ) + 1) ((c₁ : ℕ) + 1) (x : ℕ) (y : ℕ) (a'' : ℕ)
                (b'' : ℕ)) *
              φ (bPlus ((c₁ : ℕ) + 1) ((c₂ : ℕ) + 1) (a : ℕ) (b : ℕ) (x : ℕ)
                (y : ℕ))
          else 0 := by
    intro e₂ x
    rw [Fintype.sum_sigma, Finset.sum_eq_single c₁]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [pairMinus_apply, pairPlus_apply]
      by_cases h : d₁ = c₁ ∧ d₂ = e₂ ∧ e₂ = c₂
      · rw [if_pos h, if_pos ⟨h.1, h.2.1⟩, if_pos ⟨h.2.2, rfl⟩]
      · rw [if_neg h]
        by_cases h2 : d₁ = c₁ ∧ d₂ = e₂
        · rw [if_pos h2, if_neg (fun h3 => h ⟨h2.1, h2.2, h3.1⟩), mul_zero]
        · rw [if_neg h2, zero_mul]
    · intro e₁ _ he₁
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [pairPlus_apply, if_neg (fun h3 => he₁ h3.2), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [hstep]
  by_cases hd : d₁ = c₁ ∧ d₂ = c₂
  · obtain ⟨rfl, rfl⟩ := hd
    rw [Finset.sum_eq_single d₂]
    · simp only [true_and, if_true]
      have h1 := sum_bPlus_mul_bMinus ((d₁ : ℕ) + 1) ((d₂ : ℕ) + 1) (a : ℕ) (b : ℕ)
        (a'' : ℕ)
        (b'' : ℕ) a.isLt b''.isLt
      have h2 : (∑ x : Fin ((d₂ : ℕ) + 1), ∑ y : Fin ((d₁ : ℕ) + 1),
          φ (bMinus ((d₂ : ℕ) + 1) ((d₁ : ℕ) + 1) (x : ℕ) (y : ℕ) (a'' : ℕ)
              (b'' : ℕ)) *
            φ (bPlus ((d₁ : ℕ) + 1) ((d₂ : ℕ) + 1) (a : ℕ) (b : ℕ) (x : ℕ)
              (y : ℕ))) =
          φ (∑ x ∈ Finset.range ((d₂ : ℕ) + 1), ∑ y ∈ Finset.range ((d₁ : ℕ) + 1),
            bPlus ((d₁ : ℕ) + 1) ((d₂ : ℕ) + 1) (a : ℕ) (b : ℕ) x y *
              bMinus ((d₂ : ℕ) + 1) ((d₁ : ℕ) + 1) x y (a'' : ℕ) (b'' : ℕ)) := by
        rw [map_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, mul_comm]
      rw [h2, h1, Matrix.one_apply]
      by_cases hab : (a : ℕ) = (a'' : ℕ) ∧ (b : ℕ) = (b'' : ℕ)
      · rw [if_pos hab, map_one, if_pos]
        rw [Fin.ext hab.1, Fin.ext hab.2]
      · rw [if_neg hab, map_zero, if_neg]
        intro h
        apply hab
        have h3 := congrArg Prod.fst h
        have h4 := congrArg Prod.snd h
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h3 h4
        exact ⟨by rw [h3], by rw [h4]⟩
    · intro e₂ _ he₂
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      rw [if_neg fun h => he₂ h.2.2]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Matrix.one_apply, if_neg, Finset.sum_eq_zero]
    · intro e₂ _
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      rw [if_neg fun h => hd ⟨h.1, h.2.1.trans h.2.2⟩]
    · intro h
      apply hd
      have h3 := congrArg (fun z => z.1.1) h
      have h4 := congrArg (fun z => z.2.1) h
      exact ⟨h3, h4⟩

/-- The matrices of the operators `B₊` and `B₋` on the tensor square of the direct sum of the
Weyl modules are inverse to each other, in the other order. -/
theorem pairPlus_mul_pairMinus : pairPlus φ M * pairMinus φ M = 1 :=
  mul_eq_one_comm.mp (pairMinus_mul_pairPlus φ M)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The braiding of the direct sum of the Weyl modules on two different sites acts by the
braiding operators `B₊` on the two tensor factors and by the identity on the others. -/
theorem sumBraiding_eq_pair (hfac : ∀ m, qFactorial (Units.map (φ : _ →* K) v) m ≠ 0)
    {i j : ι} (hij : i ≠ j) :
    sumBraiding (Units.map (φ : _ →* K) v) (Units.map (φ : _ →* K) genericUnit) M i j =
      pair i j (pairPlus φ M) := by
  ext β α
  rw [pair_apply, sumBraiding, permRows_apply, sumR, rmat, theta, sumTwist, Matrix.mul_diagonal,
    Matrix.sum_apply]
  have hterm : ∀ m : ℕ, (coeff (Units.map (φ : _ →* K) v) m •
      ((singleHom i) (sumE (Units.map (φ : _ →* K) v) M) ^ m *
        (singleHom j) (sumF (Units.map (φ : _ →* K) v) M) ^ m)) (β ∘ Equiv.swap i j) α =
      if ∀ l, l ≠ i → l ≠ j → β l = α l then
        coeff (Units.map (φ : _ →* K) v) m *
          ((sumE (Units.map (φ : _ →* K) v) M ^ m) (β j) (α i) *
            (sumF (Units.map (φ : _ →* K) v) M ^ m) (β i) (α j))
      else 0 := by
    intro m
    rw [Matrix.smul_apply, smul_eq_mul, ← map_pow, ← map_pow, singleHom_apply, singleHom_apply,
      single_mul_single_apply hij]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hiff : (∀ l, l ≠ i → l ≠ j → β (Equiv.swap i j l) = α l) ↔
        ∀ l, l ≠ i → l ≠ j → β l = α l := by
      constructor
      · intro h l hli hlj
        rw [← h l hli hlj, Equiv.swap_apply_of_ne_of_ne hli hlj]
      · intro h l hli hlj
        rw [Equiv.swap_apply_of_ne_of_ne hli hlj, h l hli hlj]
    rw [if_congr hiff rfl rfl, mul_ite, mul_zero]
  simp only [hterm]
  by_cases h : ∀ l, l ≠ i → l ≠ j → β l = α l
  · simp only [if_pos h]
    exact sum_coeff_mul_eq_pairPlus φ M hfac (α i) (α j) (β i) (β j)
  · simp only [if_neg h]
    rw [Finset.sum_const_zero, zero_mul]

/-- The quantum factorials do not vanish in a field that contains `ℤ[T;T⁻¹]`. -/
theorem qFactorial_map_v_ne_zero (hφ : Function.Injective φ) (n : ℕ) :
    qFactorial (Units.map (φ : _ →* K) v) n ≠ 0 := by
  rw [← map_qFactorial]
  exact fun h => qFactorial_v_ne_zero n (hφ (by rw [h, map_zero]))

/-- `v - v⁻¹` does not vanish in a field that contains `ℤ[T;T⁻¹]`. -/
theorem map_v_sub_inv_ne_zero (hφ : Function.Injective φ) :
    ((Units.map (φ : _ →* K) v : Kˣ) : K) - (((Units.map (φ : _ →* K) v)⁻¹ : Kˣ) : K) ≠
      0 := by
  intro h
  have h1 : φ (T 2 - T (-2)) = 0 := by
    rw [map_sub]
    exact h
  have h2 : (T 2 - T (-2) : LaurentPolynomial ℤ) = 0 := hφ (by rw [h1, map_zero])
  have h3 : (T 2 : LaurentPolynomial ℤ) = T (-2) := sub_eq_zero.mp h2
  have h4 :=
    congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 (by norm_num))) h3
  simp only [eval₂_T] at h4
  norm_num at h4

/-- The square of the image of `T` is the image of `v`. -/
theorem map_genericUnit_sq :
    Units.map (φ : _ →* K) genericUnit ^ 2 = Units.map (φ : _ →* K) v := by
  rw [← map_pow, genericUnit_sq]

variable (m : ℕ)

/-- The operator of a generator of the braid group on `m` strands on the `m`-th tensor power of
the direct sum of the Weyl modules, as a unit of the ring of matrices: the braiding operators
`B₊` on the two strands of the generator; its inverse is built from the operators `B₋`. -/
noncomputable def sumLetterUnit (x : Fin (m - 1)) :
    (Matrix (Fin m → WeylLabel M) (Fin m → WeylLabel M) K)ˣ where
  val := pair (leftStrand x) (rightStrand x) (pairPlus φ M)
  inv := pair (leftStrand x) (rightStrand x) (pairMinus φ M)
  val_inv := by
    rw [← pair_mul (leftStrand_ne_rightStrand x), pairPlus_mul_pairMinus, pair_one]
  inv_val := by
    rw [← pair_mul (leftStrand_ne_rightStrand x), pairMinus_mul_pairPlus, pair_one]

/-- The representation of the braid group on `m` strands on the `m`-th tensor power of the
direct sum of the Weyl modules of highest weights `0, …, M`, in which the strands may carry
different Weyl modules: a generator acts by the braiding operators `B₊`. -/
noncomputable def sumBraidRep (hφ : Function.Injective φ) :
    Braid.BraidGroup m →* (Matrix (Fin m → WeylLabel M) (Fin m → WeylLabel M) K)ˣ :=
  Braid.BraidGroup.lift (sumLetterUnit φ M m)
    (fun i j h => by
      have h1 : leftStrand i ≠ leftStrand j := fun hh => by
        have := congrArg Fin.val hh; simp [leftStrand] at this; omega
      have h2 : leftStrand i ≠ rightStrand j := fun hh => by
        have := congrArg Fin.val hh; simp [leftStrand, rightStrand] at this; omega
      have h3 : rightStrand i ≠ leftStrand j := fun hh => by
        have := congrArg Fin.val hh; simp [leftStrand, rightStrand] at this; omega
      have h4 : rightStrand i ≠ rightStrand j := fun hh => by
        have := congrArg Fin.val hh; simp [rightStrand] at this; omega
      refine Units.ext ?_
      exact (pair_commute (leftStrand_ne_rightStrand i) (leftStrand_ne_rightStrand j) h1 h2 h3 h4
        (pairPlus φ M) (pairPlus φ M)).eq)
    (fun i j h => by
      have h0 : rightStrand i = leftStrand j := Fin.ext (by simp [leftStrand, rightStrand, h])
      have h1 : leftStrand i ≠ rightStrand j := fun hh => by
        have := congrArg Fin.val hh; simp [leftStrand, rightStrand] at this; omega
      have hfac := qFactorial_map_v_ne_zero φ hφ
      refine Units.ext ?_
      change pair _ _ _ * pair _ _ _ * pair _ _ _ = pair _ _ _ * pair _ _ _ * pair _ _ _
      rw [← sumBraiding_eq_pair φ M hfac (leftStrand_ne_rightStrand i),
        ← sumBraiding_eq_pair φ M hfac (leftStrand_ne_rightStrand j), ← h0]
      exact sumBraiding_braid _ _ M (map_genericUnit_sq φ) hfac (map_v_sub_inv_ne_zero φ hφ)
        (leftStrand_ne_rightStrand i) h1 (h0 ▸ leftStrand_ne_rightStrand j))

variable {M m}

/-- Two labels of the direct sum of the Weyl modules with the same highest weight and the same
label in the Weyl module are equal. -/
theorem weylLabel_ext {p q : WeylLabel M} (h1 : (p.1 : ℕ) = (q.1 : ℕ))
    (h2 : (p.2 : ℕ) = (q.2 : ℕ)) : p = q := by
  obtain ⟨c, x⟩ := p
  obtain ⟨c', y⟩ := q
  obtain rfl : c = c' := Fin.ext h1
  exact congrArg _ (Fin.ext h2)

/-- The colours of a labelling of the sites by basis vectors of the direct sum of the Weyl
modules: the dimensions of the Weyl modules of the labels. -/
def weylColours (β : Fin m → WeylLabel M) : Fin m → ℕ := fun j => ((β j).1 : ℕ) + 1

/-- The label tuple of a labelling of the sites by basis vectors of the direct sum of the Weyl
modules. -/
def weylLabels (β : Fin m → WeylLabel M) : Fin m → ℕ := fun j => ((β j).2 : ℕ)

/-- The labelling of the sites by basis vectors of the direct sum of the Weyl modules with the
colours `n` and the label tuple `a`, when `1 ≤ n j ≤ M + 1` and `a j < n j`. -/
def weylLab (M : ℕ) (n a : Fin m → ℕ) : Fin m → WeylLabel M := fun j =>
  ⟨⟨min (n j - 1) M, Nat.lt_succ_of_le (min_le_right _ _)⟩,
    ⟨min (a j) (min (n j - 1) M), Nat.lt_succ_of_le (min_le_right _ _)⟩⟩

/-- The colours of `weylLab M n a` are `n`. -/
theorem weylColours_weylLab {n : Fin m → ℕ} (hn : ∀ j, 1 ≤ n j ∧ n j ≤ M + 1)
    (a : Fin m → ℕ) :
    weylColours (weylLab M n a) = n := by
  funext j
  have := hn j
  simp only [weylColours, weylLab]
  omega

/-- The label tuple of `weylLab M n a` is `a`. -/
theorem weylLabels_weylLab {n : Fin m → ℕ} (hn : ∀ j, 1 ≤ n j ∧ n j ≤ M + 1)
    {a : Fin m → ℕ}
    (ha : a ∈ states n) : weylLabels (weylLab M n a) = a := by
  funext j
  have := hn j
  have := mem_states_iff.mp ha j
  simp only [weylLabels, weylLab]
  omega

/-- The label tuple of a labelling is a state for its colours. -/
theorem weylLabels_mem_states (β : Fin m → WeylLabel M) :
    weylLabels β ∈ states (weylColours β) :=
  mem_states_iff.mpr fun j => (β j).2.isLt

/-- The colours of a labelling lie between `1` and `M + 1`. -/
theorem weylColours_bounds (β : Fin m → WeylLabel M) (j : Fin m) :
    1 ≤ weylColours β j ∧ weylColours β j ≤ M + 1 :=
  ⟨Nat.le_add_left _ _, (β j).1.isLt⟩

/-- A labelling is determined by its colours and its label tuple. -/
theorem eq_of_weylColours_eq_of_weylLabels_eq {β γ : Fin m → WeylLabel M}
    (h1 : weylColours β = weylColours γ) (h2 : weylLabels β = weylLabels γ) : β = γ := by
  funext j
  have e1 := congrFun h1 j
  have e2 := congrFun h2 j
  simp only [weylColours, weylLabels] at e1 e2
  exact weylLabel_ext (by omega) e2

/-- A sum over the labellings with the colours `N` is a sum over the states for `N`. -/
theorem sum_weylColours_eq {A : Type*} [AddCommMonoid A] {N : Fin m → ℕ}
    (hN : ∀ j, 1 ≤ N j ∧ N j ≤ M + 1) (G : (Fin m → WeylLabel M) → A) :
    ∑ γ : Fin m → WeylLabel M, (if weylColours γ = N then G γ else 0) =
      ∑ c ∈ states N, G (weylLab M N c) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun c _ => weylLab M N c) ?_ ?_ ?_ ?_
  · intro c _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, weylColours_weylLab hN c⟩
  · intro c hc c' hc' h
    rw [← weylLabels_weylLab hN hc, ← weylLabels_weylLab hN hc', h]
  · intro γ hγ
    rw [Finset.mem_filter] at hγ
    refine ⟨weylLabels γ, ?_, ?_⟩
    · rw [← hγ.2]
      exact weylLabels_mem_states γ
    · refine eq_of_weylColours_eq_of_weylLabels_eq ?_ ?_
      · rw [weylColours_weylLab hN, hγ.2]
      · refine weylLabels_weylLab hN ?_
        rw [← hγ.2]
        exact weylLabels_mem_states γ
  · intro c _
    rfl

/-- The entries of the operator of a letter on the tensor power of the direct sum of the Weyl
modules: between two labellings it is the entry of the operator of the letter of the coloured
state sum, for the colours and the label tuples of the labellings, when the letter carries the
colours of the first labelling to those of the second, and zero otherwise. -/
theorem pair_pairPlus_apply (x : Fin (m - 1)) (s : Bool) (β α : Fin m → WeylLabel M) :
    pair (leftStrand x) (rightStrand x) (if s then pairPlus φ M else pairMinus φ M) β α =
      if weylColours β = weylColours α ∘ Equiv.swap (leftStrand x) (rightStrand x) then
        φ (letterEntry (x, s) (weylColours α) (weylLabels α) (weylLabels β))
      else 0 := by
  set l := leftStrand x with hl
  set r := rightStrand x with hr
  have hlr : l ≠ r := leftStrand_ne_rightStrand x
  have hpair : (if s then pairPlus φ M else pairMinus φ M) (β l, β r) (α l, α r) =
      if (β l).1 = (α r).1 ∧ (β r).1 = (α l).1 then
        φ ((if s then bPlus else bMinus) (weylColours α l) (weylColours α r)
          (weylLabels α l) (weylLabels α r)
          (weylLabels β l) (weylLabels β r))
      else 0 := by
    cases s <;> rfl
  rw [pair_apply, hpair]
  unfold letterEntry
  rw [show crossingPlus = bPlus from rfl, show crossingMinus = bMinus from rfl]
  simp only [← hl, ← hr]
  by_cases hA : ∀ j, j ≠ l → j ≠ r → β j = α j
  · rw [if_pos hA]
    have hlab : ∀ j : Fin m, j ≠ l → j ≠ r → weylLabels β j = weylLabels α j :=
        fun j h1 h2 => by
      simp only [weylLabels]
      rw [hA j h1 h2]
    rw [if_pos hlab]
    have hiff : ((β l).1 = (α r).1 ∧ (β r).1 = (α l).1) ↔
        weylColours β = weylColours α ∘ Equiv.swap l r := by
      constructor
      · rintro ⟨h1, h2⟩
        funext j
        simp only [weylColours, Function.comp_apply]
        by_cases hjl : j = l
        · rw [hjl, Equiv.swap_apply_left, h1]
        · by_cases hjr : j = r
          · rw [hjr, Equiv.swap_apply_right, h2]
          · rw [Equiv.swap_apply_of_ne_of_ne hjl hjr, hA j hjl hjr]
      · intro h
        have e1 := congrFun h l
        have e2 := congrFun h r
        simp only [weylColours, Function.comp_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right] at e1 e2
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    rw [if_congr hiff rfl rfl]
  · rw [if_neg hA]
    by_cases hcol : weylColours β = weylColours α ∘ Equiv.swap l r
    · rw [if_pos hcol, if_neg, map_zero]
      intro hlab
      apply hA
      intro j h1 h2
      have e1 := congrFun hcol j
      simp only [weylColours, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2] at e1
      have e2 := hlab j h1 h2
      simp only [weylLabels] at e2
      exact weylLabel_ext (by omega) e2
    · rw [if_neg hcol]

/-- The colours at the end of a braid word are colours at the start. -/
theorem colourAfter_apply_exists {α : Type*} (w : List (Fin (m - 1) × Bool)) (n : Fin m → α)
    (j : Fin m) : ∃ j', colourAfter w n j = n j' := by
  induction w generalizing j with
  | nil => exact ⟨j, rfl⟩
  | cons g w ih => exact ih _

/-- **The operator of a coloured braid word as an entry of one representation of the braid
group.**  On the tensor power of the direct sum of the Weyl modules the braid of a word `w` acts
by a matrix whose entry between two labellings is the entry of the operator `τ(w)` of the
coloured state sum, for the colours and the label tuples of the labellings, when `w` carries
the colours of the first labelling to those of the second, and zero otherwise. -/
theorem sumBraidRep_apply (hφ : Function.Injective φ) (w : List (Fin (m - 1) × Bool))
    (β α : Fin m → WeylLabel M) :
    ((sumBraidRep φ M m hφ (Braid.BraidGroup.mk m (FreeGroup.mk w))).val : Matrix _ _ K) β α =
      if weylColours β = colourAfter w (weylColours α) then
        φ (tau w (weylColours α) (weylLabels α) (weylLabels β))
      else 0 := by
  induction w generalizing β with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin (m - 1) × Bool)) = 1 := rfl
    rw [h1, map_one, map_one, Units.val_one, Matrix.one_apply]
    change _ = if weylColours β = weylColours α then
      φ (if weylLabels α = weylLabels β then 1 else 0) else 0
    by_cases h : β = α
    · rw [if_pos h, h, if_pos rfl, if_pos rfl, map_one]
    · rw [if_neg h]
      by_cases h2 : weylColours β = weylColours α
      · rw [if_pos h2, if_neg, map_zero]
        exact fun h3 => h (eq_of_weylColours_eq_of_weylLabels_eq h2 h3.symm)
      · rw [if_neg h2]
  | cons g w ih =>
    have hx : FreeGroup.mk (g :: w) = FreeGroup.mk [g] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    have hg : ((sumBraidRep φ M m hφ (Braid.BraidGroup.mk m (FreeGroup.mk [g]))).val :
        Matrix _ _ K) =
        pair (leftStrand g.1) (rightStrand g.1)
          (if g.2 then pairPlus φ M else pairMinus φ M) := by
      obtain ⟨i, b⟩ := g
      cases b
      · have h1 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
        rw [h1, map_inv, map_inv, Braid.BraidGroup.mk_of, sumBraidRep, Braid.BraidGroup.lift_σ]
        rfl
      · have h1 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
        rw [h1, Braid.BraidGroup.mk_of, sumBraidRep, Braid.BraidGroup.lift_σ]
        rfl
    rw [hx, map_mul, map_mul, Units.val_mul, Matrix.mul_apply, hg]
    have hN : ∀ j, 1 ≤ colourAfter w (weylColours α) j ∧
        colourAfter w (weylColours α) j ≤ M + 1 := by
      intro j
      obtain ⟨j', hj'⟩ := colourAfter_apply_exists w (weylColours α) j
      rw [hj']
      exact weylColours_bounds α j'
    have hterm : ∀ γ : Fin m → WeylLabel M,
        pair (leftStrand g.1) (rightStrand g.1)
            (if g.2 then pairPlus φ M else pairMinus φ M) β γ *
          ((sumBraidRep φ M m hφ (Braid.BraidGroup.mk m (FreeGroup.mk w))).val : Matrix _ _ K)
            γ α =
        if weylColours γ = colourAfter w (weylColours α) then
          (if weylColours β = colourAfter w (weylColours α) ∘
              Equiv.swap (leftStrand g.1) (rightStrand g.1) then
            φ (letterEntry g (colourAfter w (weylColours α)) (weylLabels γ) (weylLabels β)) *
              φ (tau w (weylColours α) (weylLabels α) (weylLabels γ))
          else 0)
        else 0 := by
      intro γ
      rw [ih γ, pair_pairPlus_apply]
      by_cases h1 : weylColours γ = colourAfter w (weylColours α)
      · rw [if_pos h1, if_pos h1, h1, ite_mul, zero_mul]
      · rw [if_neg h1, if_neg h1, mul_zero]
    rw [Finset.sum_congr rfl fun γ _ => hterm γ, sum_weylColours_eq hN]
    change _ = if weylColours β = colourAfter w (weylColours α) ∘
        Equiv.swap (leftStrand g.1) (rightStrand g.1) then
      φ (∑ c ∈ states (colourAfter w (weylColours α)),
        tau w (weylColours α) (weylLabels α) c *
        letterEntry g (colourAfter w (weylColours α)) c (weylLabels β)) else 0
    by_cases h2 : weylColours β = colourAfter w (weylColours α) ∘
        Equiv.swap (leftStrand g.1) (rightStrand g.1)
    · simp only [if_pos h2]
      rw [map_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [weylLabels_weylLab hN hc, map_mul, mul_comm]
    · simp only [if_neg h2]
      exact Finset.sum_const_zero

end Entries

section Congr

variable {m : ℕ}

/-- The colours at the end of a braid word are the colours at the start, moved by the inverse
of the permutation of the braid of the word. -/
theorem colourAfter_eq_comp_toPerm {α : Type*} (w : List (Fin (m - 1) × Bool))
    (n : Fin m → α) :
    colourAfter w n =
      n ∘ ⇑(Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))⁻¹ := by
  induction w with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin (m - 1) × Bool)) = 1 := rfl
    rw [h1, map_one, map_one, inv_one]
    rfl
  | cons g w ih =>
    have hx : FreeGroup.mk (g :: w) = FreeGroup.mk [g] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    have hg : Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk [g])) =
        Equiv.swap (leftStrand g.1) (rightStrand g.1) := by
      obtain ⟨i, b⟩ := g
      cases b
      · have h1 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
        rw [h1, map_inv, map_inv, Braid.BraidGroup.mk_of, Braid.BraidGroup.toPerm,
          Braid.BraidGroup.lift_σ, Braid.BraidGroup.adjSwap, Equiv.swap_inv]
        rfl
      · have h1 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
        rw [h1, Braid.BraidGroup.mk_of, Braid.BraidGroup.toPerm, Braid.BraidGroup.lift_σ]
        rfl
    rw [colourAfter, ih, hx, map_mul, map_mul, hg, mul_inv_rev, Equiv.swap_inv]
    rfl

/-- **The colours at the end of a coloured braid word depend only on the braid**: two words
that represent the same element of the braid group move the colours in the same way. -/
theorem colourAfter_congr {α : Type*} {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w'))
    (n : Fin m → α) : colourAfter w n = colourAfter w' n := by
  rw [colourAfter_eq_comp_toPerm, colourAfter_eq_comp_toPerm, h]

/-- **The operator of a coloured braid word depends only on the braid, for arbitrary colours of
the strands**: two words that represent the same element of the braid group have the same
entries `τ(w)^b_a`, for label tuples `a` below the colours `n` at the start and `b` below the
colours at the end.  The operators of all the colours are blocks of one representation of the
braid group, on the tensor power of the direct sum of the Weyl modules of quantum `sl₂`, where
the braid relation is the Yang–Baxter equation. -/
theorem tau_congr {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w'))
    (n a b : Fin m → ℕ) (ha : a ∈ states n) (hb : b ∈ states (colourAfter w n)) :
    tau w n a b = tau w' n a b := by
  set M : ℕ := ∑ j, n j with hM
  have hn : ∀ j, 1 ≤ n j ∧ n j ≤ M + 1 := by
    intro j
    have h1 := mem_states_iff.mp ha j
    have h2 : n j ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hN : ∀ j, 1 ≤ colourAfter w n j ∧ colourAfter w n j ≤ M + 1 := by
    intro j
    obtain ⟨j', hj'⟩ := colourAfter_apply_exists w n j
    rw [hj']
    exact hn j'
  have hφ : Function.Injective (algebraMap (LaurentPolynomial ℤ)
      (FractionRing (LaurentPolynomial ℤ))) :=
    IsFractionRing.injective (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
  have h1 := sumBraidRep_apply (algebraMap (LaurentPolynomial ℤ)
    (FractionRing (LaurentPolynomial ℤ))) hφ w (weylLab M (colourAfter w n) b) (weylLab M n a)
  have h2 := sumBraidRep_apply (algebraMap (LaurentPolynomial ℤ)
    (FractionRing (LaurentPolynomial ℤ))) hφ w' (weylLab M (colourAfter w n) b) (weylLab M n a)
  rw [weylColours_weylLab hN, weylColours_weylLab hn, weylLabels_weylLab hN hb,
    weylLabels_weylLab hn ha,
    if_pos rfl] at h1
  rw [weylColours_weylLab hN, weylColours_weylLab hn, weylLabels_weylLab hN hb,
    weylLabels_weylLab hn ha,
    if_pos (colourAfter_congr h n), ← h] at h2
  exact hφ (h1.symm.trans h2)

/-- **The quantum trace of a coloured braid word depends only on the braid, for arbitrary
colours**: two words that represent the same element of the braid group have the same quantum
trace, when the colours come back to their places at the end of the word. -/
theorem quantumTrace_congr {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w'))
    (n : Fin m → ℕ) (hn : colourAfter w n = n) : quantumTraceB w n = quantumTraceB w' n := by
  rw [quantumTraceB_eq_sum_tau _ _ hn,
    quantumTraceB_eq_sum_tau _ _ ((colourAfter_congr h n).symm.trans hn)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [tau_congr h n a a ha (by rw [hn]; exact ha)]

end Congr

end ColoredJones
