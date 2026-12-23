import Canon.RingTheory.LaurentSeries.FormalDistribution
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Vertex.VertexOperator
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.RingTheory.Binomial

noncomputable section

open HVertexOperator

namespace VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The `k`-th summand of the `z^j`-coefficient of `:A(z)B(z):`: `a_k b_{j-k}` for `k ≥ 0` (the
part `A(z)_+ B(z)`) and `b_{j-k} a_k` for `k < 0` (the part `B(z) A(z)_-`), with `a_k`, `b_k` the
coefficients of `z^k`; in modes, `:A_m B_n:` is `A_m B_n` for `m < 0` and `B_n A_m` for `m ≥ 0`.
See more: Frenkel, *Langlands correspondence for loop groups*, p. 49, prose.
Catalogue: rt-def-normal-ordering. -/
def normalOrderTerm (A B : VertexOperator R V) (j k : ℤ) : Module.End R V :=
  if 0 ≤ k then coeff A k * coeff B (j - k) else coeff B (j - k) * coeff A k

/-- The normally ordered product `:A(z)B(z): = A(z)_+ B(z) + B(z) A(z)_-` of two fields: its
`z^j`-coefficient applied to `v` is the sum over `k` of `normalOrderTerm A B j k v`, which has
finitely many nonzero terms, and the result is again a field. For three or more fields it is
iterated from the right, `:A(z)B(z)C(z): = normalOrder A (normalOrder B C)`.
See more: Frenkel, *Langlands correspondence for loop groups*, p. 49, prose.
Catalogue: rt-def-normal-ordering. -/
def normalOrder (A B : VertexOperator R V) : VertexOperator R V :=
  have hA : ∀ (C : VertexOperator R V) (k : ℤ) (v : V), coeff C k v ≠ 0 →
      HahnSeries.order ((HahnModule.of R).symm (C v)) ≤ k := fun C k v h =>
    not_lt.1 fun hk => h (coeff_eq_zero_of_lt_order C k v hk)
  have hfin : ∀ (j : ℤ) (v : V), (Function.support fun k => normalOrderTerm A B j k v).Finite :=
    fun j v => (Set.finite_Icc (min (HahnSeries.order ((HahnModule.of R).symm (A v))) 0)
      (max (j - HahnSeries.order ((HahnModule.of R).symm (B v))) 0)).subset fun k hk => by
        simp only [Function.mem_support, normalOrderTerm] at hk
        split_ifs at hk with h0
        · have := hA B (j - k) v fun h => hk (by rw [Module.End.mul_apply, h, map_zero])
          exact Set.mem_Icc.2 ⟨by omega, by omega⟩
        · have := hA A k v fun h => hk (by rw [Module.End.mul_apply, h, map_zero])
          exact Set.mem_Icc.2 ⟨by omega, by omega⟩
  of_coeff (fun j =>
    { toFun := fun v => ∑ᶠ k, normalOrderTerm A B j k v
      map_add' := fun v w => by
        simp only [map_add]
        exact finsum_add_distrib (hfin j v) (hfin j w)
      map_smul' := fun r v => by
        simp only [map_smul, RingHom.id_apply]
        exact (smul_finsum' r (hfin j v)).symm })
    fun v => by
      have hbdd : BddBelow (Set.Ici (HahnSeries.order ((HahnModule.of R).symm (B v))) ∪
          ⋃ k ∈ Set.Icc (HahnSeries.order ((HahnModule.of R).symm (A v))) 0,
            Set.Ici (k + HahnSeries.order ((HahnModule.of R).symm (B (coeff A k v))))) :=
        bddBelow_Ici.union ((Set.finite_Icc _ _).bddBelow_biUnion.2 fun _ _ => bddBelow_Ici)
      refine hbdd.mono fun j hj => ?_
      obtain ⟨k, hk⟩ : ∃ k, normalOrderTerm A B j k v ≠ 0 := by
        by_contra! h
        exact hj (finsum_eq_zero_of_forall_eq_zero h)
      simp only [normalOrderTerm] at hk
      split_ifs at hk with h0
      · have := hA B (j - k) v fun h => hk (by rw [Module.End.mul_apply, h, map_zero])
        exact Set.mem_union_left _ (Set.mem_Ici.2 (by omega))
      · have h1 := hA A k v fun h => hk (by rw [Module.End.mul_apply, h, map_zero])
        have h2 := hA B (j - k) (coeff A k v) hk
        exact Set.mem_union_right _
          (Set.mem_biUnion (Set.mem_Icc.2 ⟨h1, by omega⟩) (Set.mem_Ici.2 (by omega)))

/-- The operator product expansion `A(z)B(w) = ∑_{n ≥ 0} C_n(w) (z-w)^{-n-1} + :A(z)B(w):` with
finitely many singular coefficients `C_n` (a finitely supported family of fields), read in the two
domains of Frenkel's Lemma 2.3.4 (2): `A(z)B(w)` is the singular part expanded for `|z| > |w|` plus
`:A(z)B(w):`, and `B(w)A(z)` is the same singular part expanded for `|w| > |z|` plus `:A(z)B(w):`.
In coefficients the normally ordered parts cancel in the difference, and each half follows back
from it, so the pair is stated as the commutator formula: for all `k, l : ℤ`,
`a_k b_l - b_l a_k = ∑_n C(-k-1, n) (C_n)_{l+k+1+n}`, with `a_k`, `b_l` the coefficients of `z^k`,
`w^l` and `C(-k-1, n) = Ring.choose (-k-1) n`, the coefficient of `z^k w^{-n-1-k}` in the
`|z| > |w|` expansion of `(z-w)^{-n-1}` minus that in the `|w| > |z|` one (`C(-k-1, n)` for
`k < 0`, `(-1)^n C(n+k, n)` for `k ≥ 0`). For vertex operators, `C_n = Y(A_(n)B, w)`
(associativity, (2.3-1)).
See more: Frenkel, *Langlands correspondence for loop groups*, §2.3, prose (preceding and following
equation (2.3-1)).
Catalogue: rt-def-operator-product-expansion. -/
def HasOPE (A B : VertexOperator R V) (C : ℕ →₀ VertexOperator R V) : Prop :=
  ∀ k l : ℤ, coeff A k * coeff B l - coeff B l * coeff A k =
    ∑ n ∈ C.support, Ring.choose (-k - 1) n • coeff (C n) (l + k + 1 + n)

end VertexOperator

/-- A factor `∂_z^order a_index(z)` (`dual = false`) or `∂_z^order a*_index(z)` (`dual = true`)
of a normally ordered monomial in the free fields `a_α(z)`, `a*_α(z)` (`α ∈ ι`; `ι = Unit` is
the source's `sl₂` case).
See more: Frenkel, *Langlands correspondence for loop groups*, §5.5.1, p. 148, prose.
Catalogue: rt-def-wick-contraction. -/
structure FreeFieldFactor (ι : Type*) where
  /-- The index `α` of the free field. -/
  index : ι
  /-- Whether the factor is `a*_α` (`true`) or `a_α` (`false`). -/
  dual : Bool
  /-- The number of `z`-derivatives. -/
  order : ℕ
deriving DecidableEq

variable {ι : Type*}

/-- The function of the single pairing of `x(z)` with `y(w)`, from (5.5-1), (5.5-2):
`∂_z^p ∂_w^q` of `1/(z-w)` (`x = a`) or of `-1/(z-w)` (`x = a*`), i.e.
`±(-1)^p (p+q)!/(z-w)^{p+q+1}` in `K((z,w))`, with `p`, `q` the orders of `x`, `y`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.5.1, p. 148, prose.
Catalogue: rt-def-wick-contraction. -/
def FreeFieldFactor.contractionFunction (K : Type*) [Field K] (x y : FreeFieldFactor ι) :
    BivariateLaurentField K :=
  (-1) ^ x.order * (if x.dual then -1 else 1) * (x.order + y.order).factorial /
    algebraMap (MvPowerSeries (Fin 2) K) (BivariateLaurentField K)
        (MvPowerSeries.X 0 - MvPowerSeries.X 1) ^
      (x.order + y.order + 1)

/-- A multiple pairing `B` between monomials `P(z)`, `Q(w)`: a disjoint set of single pairings
`(i, j)` of the `i`-th factor of `P` with the `j`-th factor of `Q`, of the same index and of
opposite kinds (`a` with `a*`). The empty pairing is allowed.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.5.1, p. 148, prose.
Catalogue: rt-def-wick-contraction. -/
structure WickPairing (P Q : List (FreeFieldFactor ι)) where
  /-- The single pairings. -/
  pairs : Finset (Fin P.length × Fin Q.length)
  /-- Each factor of `P` is in at most one single pairing. -/
  injOn_fst : Set.InjOn Prod.fst (pairs : Set (Fin P.length × Fin Q.length))
  /-- Each factor of `Q` is in at most one single pairing. -/
  injOn_snd : Set.InjOn Prod.snd (pairs : Set (Fin P.length × Fin Q.length))
  /-- Paired factors carry the same index `α`. -/
  index_eq : ∀ p ∈ pairs, P[p.1].index = Q[p.2].index
  /-- Paired factors are of opposite kinds, `a` with `a*`. -/
  dual_ne : ∀ p ∈ pairs, P[p.1].dual ≠ Q[p.2].dual

namespace WickPairing

variable {P Q : List (FreeFieldFactor ι)}

/-- The function `f_B(z,w) ∈ K((z,w))`: the product of the functions of the single pairings.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.5.1, p. 148, prose.
Catalogue: rt-def-wick-contraction. -/
def contractionFunction (K : Type*) [Field K] (B : WickPairing P Q) : BivariateLaurentField K :=
  ∏ p ∈ B.pairs, FreeFieldFactor.contractionFunction K P[p.1] Q[p.2]

/-- `(P(z)Q(w))_B`: the normally ordered monomials in the factors of `P(z)` and of `Q(w)` not in
the pairing, each as a multiset of factors (a normally ordered product of free fields does not
depend on the order of its factors).
See more: Frenkel, *Langlands correspondence for loop groups*, §5.5.1, p. 148, prose.
Catalogue: rt-def-wick-contraction. -/
def remainder (B : WickPairing P Q) :
    Multiset (FreeFieldFactor ι) × Multiset (FreeFieldFactor ι) :=
  (↑(((List.finRange P.length).filter fun i => i ∉ B.pairs.image Prod.fst).map fun i => P[i]),
    ↑(((List.finRange Q.length).filter fun j => j ∉ B.pairs.image Prod.snd).map fun j => Q[j]))

/-- The contraction `:P(z)Q(w):_B = f_B(z,w) · :(P(z)Q(w))_B:`, as the term `f_B` times the
normally ordered monomial `(P_B(z), Q_B(w))` in the free `K((z,w))`-module on pairs of normally
ordered monomials (pairs of multisets of factors); `:P(z)Q(w):_∅ = :P(z)Q(w):`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.5.1, p. 148, prose.
Catalogue: rt-def-wick-contraction. -/
def contraction (K : Type*) [Field K] (B : WickPairing P Q) :
    (Multiset (FreeFieldFactor ι) × Multiset (FreeFieldFactor ι)) →₀ BivariateLaurentField K :=
  Finsupp.single B.remainder (B.contractionFunction K)

end WickPairing
