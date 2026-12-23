import Canon.Cluster.ExchangeMatrix
import Canon.RingTheory.ClusterAlgebra.ExchangePattern
import Canon.RingTheory.ClusterAlgebra.Geometric
import Mathlib.Algebra.BigOperators.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Seeds with coefficients in a semifield

The labelled seeds `(x, y, B)` of Fomin and Zelevinsky with coefficients in a semifield `P`
(`ClusterAlgebra.CoefficientSemifield`, whose sum `+` is the auxiliary addition `⊕`), their
mutations, and what a cluster algebra is made of: the seeds reached from an initial one and their
cluster variables.

The ambient field is any field `F` that is an algebra over the group ring `ℤP`. A seed in `F`
exists only when the structure map is injective and `F` is the field of rational functions in the
cluster over the fraction field of `ℤP`; both are forced by the conditions on the cluster.

## Main definitions

* `Cluster.SemifieldSeed`: seeds.
* `Cluster.SemifieldSeed.mutate`: seed mutation.
* `Cluster.SemifieldSeed.Reachable`: a finite sequence of mutations leads from one seed to another.
* `Cluster.SemifieldSeed.clusterVariables`: the cluster variables.
* `Cluster.SemifieldSeed.laurentRing`: the Laurent polynomials in a cluster with coefficients in
  `ℤP`.
* `Cluster.SemifieldSeed.IsFiniteType`: finite type.
-/

namespace Cluster

open ClusterAlgebra

/-- The exchange term `|a| b + a |b|` of matrix mutation is even. -/
theorem two_dvd_exchangeTerm (a b : ℤ) : 2 ∣ |a| * b + a * |b| := by
  rcases abs_choice a with ha | ha <;> rcases abs_choice b with hb | hb <;> rw [ha, hb]
  · exact ⟨a * b, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨-(a * b), by ring⟩

/-- Matrix mutation keeps a square matrix skew-symmetrizable, by the same symmetrizer. -/
theorem isSkewSymmetrizable_matrixMutation {ι : Type*} [DecidableEq ι] {B : Matrix ι ι ℤ}
    (h : B.IsSkewSymmetrizable) (k : ι) : (matrixMutation id B k).IsSkewSymmetrizable := by
  obtain ⟨d, hd, hB⟩ := h
  refine ⟨d, hd, fun i j => ?_⟩
  simp only [matrixMutation, Matrix.of_apply, id_eq]
  by_cases hc : i = k ∨ j = k
  · rw [if_pos hc, if_pos hc.symm]
    linarith [hB i j]
  · rw [if_neg hc, if_neg (fun h' => hc h'.symm)]
    obtain ⟨s, hs⟩ := two_dvd_exchangeTerm (B i k) (B k j)
    obtain ⟨t, ht⟩ := two_dvd_exchangeTerm (B j k) (B k i)
    have habs : ∀ p q, d p * |B p q| = d q * |B q p| := fun p q => by
      simpa [abs_mul, abs_of_pos (hd p), abs_of_pos (hd q)] using congrArg abs (hB p q)
    have key : d i * (|B i k| * B k j + B i k * |B k j|) =
        -(d j * (|B j k| * B k i + B j k * |B k i|)) := by
      linear_combination B k j * habs i k + |B k j| * hB i k + |B k i| * hB k j
        - B k i * habs k j
    rw [hs, ht] at key
    rw [hs, ht, Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero]
    linarith [hB i j, key]

variable (P : Type*) [CoefficientSemifield P] (F : Type*) [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  (ι : Type*)

/-- A **seed** `(x, y, B)` in the field `F` with coefficients in the semifield `P`, its entries
labelled by `ι`: the **cluster** `x`, a family in `F` that is algebraically independent over the
group ring `ℤP` (equivalently over its fraction field) and generates `F` as a field together with
`ℤP`; the coefficient tuple `y` in `P`; and the **exchange matrix** `B`, a skew-symmetrizable
integer matrix. The entries of `x` are the cluster variables of the seed.

See more: fomin-zelevinsky-cluster-algebras-ii p.3
See more: fomin-zelevinsky-cluster-algebras-i p.18
See more: berenstein-zelevinsky-quantum-cluster p.4
Convention: `x` also generates `F`, whose omission from II we read as a likely misprint (Berenstein–Zelevinsky, Quantum cluster algebras, Remark 2.2); `y j` is the ratio of the exchange coefficients at `j`, which normalization makes equivalent; labels from any type; `B` skew-symmetrizable, not only sign-skew-symmetric. -/
@[ext]
structure SemifieldSeed where
  /-- The cluster. -/
  x : ι → F
  /-- The coefficient tuple. -/
  y : ι → P
  /-- The exchange matrix. -/
  B : Matrix ι ι ℤ
  /-- The cluster is algebraically independent over `ℤP`. -/
  algebraicIndependent : AlgebraicIndependent (MonoidAlgebra ℤ P) x
  /-- The cluster and `ℤP` generate `F` as a field. -/
  generates : Subfield.closure
    (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪ Set.range x) = ⊤
  /-- The exchange matrix is skew-symmetrizable. -/
  skewSymmetrizable : B.IsSkewSymmetrizable

namespace SemifieldSeed

variable {P F ι}

/-- The image in the field `F` of an element of the coefficient group `P`. -/
noncomputable def coeff : P →* F :=
  (algebraMap (MonoidAlgebra ℤ P) F).toMonoidHom.comp (MonoidAlgebra.of ℤ P)

/-- A skew-symmetrizable matrix has zero diagonal. -/
theorem B_self (S : SemifieldSeed P F ι) (k : ι) : S.B k k = 0 := by
  obtain ⟨d, hd, h⟩ := S.skewSymmetrizable
  exact (mul_eq_zero.1 (by linarith [h k k] : d k * S.B k k = 0)).resolve_left (hd k).ne'

variable [Fintype ι]

/-- The element `x'_k` that replaces `x_k` in the mutation at `k`: the right-hand side
`(y_k ∏ x_i ^ [b_ik]₊ + ∏ x_i ^ [-b_ik]₊) / (y_k ⊕ 1)` of the exchange relation, divided by
`x_k`. -/
noncomputable def exchangeVariable (S : SemifieldSeed P F ι) (k : ι) : F :=
  (coeff (S.y k) * ∏ i, S.x i ^ (S.B i k).toNat + ∏ i, S.x i ^ (-S.B i k).toNat) /
    (coeff (S.y k + 1) * S.x k)

/-- The numerator of the exchange variable is not zero. -/
theorem exchange_ne_zero (S : SemifieldSeed P F ι) (k : ι) :
    coeff (S.y k) * ∏ i, S.x i ^ (S.B i k).toNat + ∏ i, S.x i ^ (-S.B i k).toNat ≠ 0 := by
  intro h
  let p : MvPolynomial ι (MonoidAlgebra ℤ P) :=
    MvPolynomial.C (MonoidAlgebra.of ℤ P (S.y k)) *
        ∏ i, MvPolynomial.X i ^ (S.B i k).toNat + ∏ i, MvPolynomial.X i ^ (-S.B i k).toNat
  have hp : MvPolynomial.aeval S.x p = 0 := by
    simpa [p, coeff, map_prod] using h
  have hp' : p = 0 := S.algebraicIndependent (by simpa using hp)
  let ε : MvPolynomial ι (MonoidAlgebra ℤ P) →+* ℤ :=
    MvPolynomial.eval₂Hom (MonoidAlgebra.lift ℤ ℤ P (1 : P →* ℤ)).toRingHom (fun _ => 1)
  have h2 : ε p = 2 := by simp [ε, p]
  simp [hp'] at h2

/-- The exchange variable is not zero. -/
theorem exchangeVariable_ne_zero (S : SemifieldSeed P F ι) (k : ι) :
    S.exchangeVariable k ≠ 0 :=
  div_ne_zero (S.exchange_ne_zero k)
    (mul_ne_zero ((Group.isUnit _).map coeff).ne_zero (S.algebraicIndependent.ne_zero k))

/-- The old cluster variable, from the exchange variable. -/
theorem x_eq_div (S : SemifieldSeed P F ι) (k : ι) :
    S.x k = (coeff (S.y k) * ∏ i, S.x i ^ (S.B i k).toNat + ∏ i, S.x i ^ (-S.B i k).toNat) /
      (coeff (S.y k + 1) * S.exchangeVariable k) := by
  have h1 := S.exchange_ne_zero k
  have h2 : (coeff (S.y k + 1) : F) ≠ 0 := ((Group.isUnit _).map coeff).ne_zero
  have h3 := S.algebraicIndependent.ne_zero k
  rw [exchangeVariable]
  field_simp

/-- The numerator of the exchange variable lies in every subfield with the coefficients and the
cluster variables other than `x_k`. -/
theorem exchange_mem (S : SemifieldSeed P F ι) (k : ι) (K : Subfield F)
    (hc : ∀ p : P, coeff p ∈ K) (hx : ∀ i, i ≠ k → S.x i ∈ K) :
    coeff (S.y k) * ∏ i, S.x i ^ (S.B i k).toNat + ∏ i, S.x i ^ (-S.B i k).toNat ∈ K := by
  refine add_mem (mul_mem (hc _) (prod_mem fun i _ => ?_)) (prod_mem fun i _ => ?_) <;>
    rcases eq_or_ne i k with rfl | hi
  · simp [S.B_self, one_mem]
  · exact pow_mem (hx i hi) _
  · simp [S.B_self, one_mem]
  · exact pow_mem (hx i hi) _

variable [DecidableEq ι]

/-- **Seed mutation** in direction `k`: `(x, y, B) ↦ (x', y', B')`, where `B'` is the matrix
mutation of `B` at `k`; `y'_k = y_k⁻¹` and, for `j ≠ k`,
`y'_j = y_j y_k ^ [b_kj]₊ (y_k ⊕ 1) ^ (-b_kj)`; and `x'_j = x_j` for `j ≠ k`, with `x'_k` given by
the exchange relation `x_k x'_k = (y_k ∏ x_i ^ [b_ik]₊ + ∏ x_i ^ [-b_ik]₊) / (y_k ⊕ 1)`. The
triple obtained is again a seed.

See more: fomin-zelevinsky-cluster-algebras-ii p.4
See more: fomin-zelevinsky-cluster-algebras-i p.18
Convention: coefficients are given by the ratios `y j`, as in `Cluster.SemifieldSeed`; `+` on `P` is the auxiliary addition. -/
noncomputable def mutate (S : SemifieldSeed P F ι) (k : ι) : SemifieldSeed P F ι where
  x := Function.update S.x k (S.exchangeVariable k)
  y j := if j = k then (S.y k)⁻¹
    else S.y j * S.y k ^ max (S.B k j) 0 * (S.y k + 1) ^ (-S.B k j)
  B := matrixMutation id S.B k
  algebraicIndependent := by
    have hx := S.algebraicIndependent
    let K := Algebra.adjoin (MonoidAlgebra ℤ P) (S.x '' {k}ᶜ)
    have hk : Transcendental K (S.x k) := hx.transcendental_adjoin (by simp)
    have hE : ∀ z ∈ Subfield.closure (K : Set F), IsAlgebraic K z := by
      intro z hz
      induction hz using Subfield.closure_induction with
      | mem z hz => exact isAlgebraic_algebraMap (⟨z, hz⟩ : K)
      | one => exact isAlgebraic_one
      | add _ _ _ _ h1 h2 => exact h1.add h2
      | neg _ _ h1 => exact h1.neg
      | inv _ _ h1 => exact h1.inv
      | mul _ _ _ _ h1 h2 => exact h1.mul h2
    have hc : ∀ p : P, coeff p ∈ Subfield.closure (K : Set F) := fun p =>
      Subfield.subset_closure (K.algebraMap_mem _)
    have hxm : ∀ i, i ≠ k → S.x i ∈ Subfield.closure (K : Set F) := fun i hi =>
      Subfield.subset_closure (Algebra.subset_adjoin ⟨i, by simpa using hi, rfl⟩)
    have hk' : Transcendental K (S.exchangeVariable k) := by
      intro hA
      refine hk ?_
      rw [S.x_eq_div k, div_eq_mul_inv]
      exact (hE _ (S.exchange_mem k _ hc hxm)).mul ((hE _ (hc _)).mul hA).inv
    have hrest : AlgebraicIndependent (MonoidAlgebra ℤ P)
        (fun i : ({k}ᶜ : Set ι) => S.x i) := hx.comp _ Subtype.val_injective
    have hr : Set.range (fun i : ({k}ᶜ : Set ι) => S.x i) = S.x '' {k}ᶜ :=
      (Set.image_eq_range S.x _).symm
    have hopt : AlgebraicIndependent (MonoidAlgebra ℤ P) (fun o : Option ({k}ᶜ : Set ι) =>
        o.elim (S.exchangeVariable k) (fun i => S.x i)) :=
      (hrest.option_iff_transcendental _).2 (hr.symm ▸ hk')
    let e : ι → Option ({k}ᶜ : Set ι) := fun i => if h : i = k then none else some ⟨i, h⟩
    have he : Function.Injective e := by
      intro i j h
      by_cases hi : i = k <;> by_cases hj : j = k <;> simp_all [e]
      exact congrArg Subtype.val h
    have hfun : (fun o : Option ({k}ᶜ : Set ι) =>
        o.elim (S.exchangeVariable k) (fun i => S.x i)) ∘ e =
        Function.update S.x k (S.exchangeVariable k) := by
      funext i
      by_cases hi : i = k <;> simp [e, hi]
    exact hfun ▸ hopt.comp e he
  generates := by
    refine eq_top_iff.2 ?_
    rw [← S.generates, Subfield.closure_le]
    set K := Subfield.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪
      Set.range (Function.update S.x k (S.exchangeVariable k)))
    have hc : ∀ p : P, coeff p ∈ K := fun p => Subfield.subset_closure (.inl ⟨_, rfl⟩)
    have hxm : ∀ i, i ≠ k → S.x i ∈ K := fun i hi =>
      Subfield.subset_closure (.inr ⟨i, Function.update_of_ne hi _ _⟩)
    have hk : S.exchangeVariable k ∈ K :=
      Subfield.subset_closure (.inr ⟨k, Function.update_self k _ _⟩)
    rintro z (hz | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (.inl hz)
    · rcases eq_or_ne i k with rfl | hi
      · rw [SetLike.mem_coe, S.x_eq_div i]
        exact div_mem (S.exchange_mem i K hc hxm) (mul_mem (hc _) hk)
      · exact hxm i hi
  skewSymmetrizable := isSkewSymmetrizable_matrixMutation S.skewSymmetrizable k

/-- The seed `S` is **reachable** from the seed `S₀`: a finite sequence of mutations, possibly
empty, leads from `S₀` to `S`. The seeds reachable from `S₀` are the seeds of its cluster algebra.

See more: fomin-zelevinsky-cluster-algebras-ii p.4
Convention: seeds keep their labels along the sequence, so a seed stands for itself alone and not for its relabellings. -/
def Reachable (S₀ S : SemifieldSeed P F ι) : Prop :=
  Relation.ReflTransGen (fun T T' : SemifieldSeed P F ι => ∃ k, T' = T.mutate k) S₀ S

/-- The **cluster variables** of the cluster algebra with initial seed `S₀`: the elements of `F`
that occur in the cluster of some seed reachable from `S₀`.

See more: fomin-zelevinsky-cluster-algebras-ii p.4 -/
def clusterVariables (S₀ : SemifieldSeed P F ι) : Set F :=
  ⋃ S ∈ {S | Reachable S₀ S}, Set.range S.x

omit [Fintype ι] [DecidableEq ι] in
/-- The **Laurent polynomial ring** `ℤP[x₁^±1, …, xₙ^±1]` of the seed `S`: the `ℤP`-subalgebra of
`F` generated by the cluster variables of `S` and their inverses.

See more: fomin-zelevinsky-cluster-algebras-i p.9 -/
noncomputable def laurentRing (S : SemifieldSeed P F ι) : Subalgebra (MonoidAlgebra ℤ P) F :=
  Algebra.adjoin (MonoidAlgebra ℤ P) (Set.range S.x ∪ Set.range fun i => (S.x i)⁻¹)

/-- The cluster algebra with initial seed `S₀` is of **finite type**: it has only finitely many
distinct cluster variables.

See more: fst-skew-symmetric-cluster p.4
See more: fomin-zelevinsky-cluster-algebras-i p.27
Convention: the definition by cluster variables, for seeds with coefficients in any semifield; by the classification this is the same as having finitely many seeds, which some authors take as the definition. -/
def IsFiniteType (S₀ : SemifieldSeed P F ι) : Prop :=
  S₀.clusterVariables.Finite

end SemifieldSeed

end Cluster
