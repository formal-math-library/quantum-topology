import Canon.GroupTheory.Coxeter.Examples
import Canon.GroupTheory.Coxeter.Parabolic

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The rank of the standard parabolic subgroup `W_J`: the cardinality of the set
`{s_j | j ∈ J}` of its simple reflections, in `ℕ∞`.
See more: elias-williamson-soergel-calculus, §2.1, unnumbered (p. 14).
See more: lusztig-hecke-unequal-parameters, §1.19 (p. 19).
See more: lusztig-hecke-unequal-parameters, A.1 (p. 130).
See more: lusztig-hecke-unequal-parameters, §9.3 (p. 39).
Catalogue: rt-def-parabolic-subgroup. -/
noncomputable def parabolicRank (J : Set B) : ℕ∞ := ENat.card (cs.simple '' J)

/-- A subset `J ⊆ S` is finitary if the standard parabolic subgroup `W_J` it generates is finite.
See more: elias-williamson-soergel-calculus, §1.4, unnumbered (p. 6).
Catalogue: rt-def-finitary-subset-s. -/
def IsFinitary (J : Set B) : Prop := Finite (cs.parabolicSubgroup J)

/-- Lusztig's `𝒲` attached to `J ⊆ S`: the set of `w ∈ W` with `w W_J = W_J w` (`w` normalises
`W_J`) such that `w` has minimal length in its coset `w W_J`, i.e. `ℓ(w) ≤ ℓ(w u)` for all
`u ∈ W_J`.
See more: lusztig-hecke-unequal-parameters, §25.1, unnumbered (p. 122).
Catalogue: rt-def-normalizer-subgroup-finite-parabolic-subgroup. -/
def relativeNormalizer (J : Set B) : Set W :=
  {w | w ∈ Subgroup.normalizer (cs.parabolicSubgroup J : Set W) ∧
    ∀ u ∈ cs.parabolicSubgroup J, cs.length w ≤ cs.length (w * u)}

/-- Lusztig's `K` attached to an automorphism `τ` of `W` and `J ⊆ S`: the set of `τ`-orbits `k`
on `S - J` (the orbit of some `i ∉ J`: `j ∈ k` iff `τⁿ(s_i) = s_j` for some `n : ℤ`; and the
orbit lies in `S - J`: `k ⊆ Jᶜ`) such that `W_{J ∪ k}` is finite.
Regime: the source has `u ∈ A_W` and `J` `u`-stable (`u(J) = J`); there `k ⊆ Jᶜ` follows from
the orbit clause and `K` agrees with the source (`extendingOrbits_eq_of_stable`); here `τ` and
`J` are any. Outside that regime `K` keeps only the orbits of some `i ∉ J` that are disjoint
from `J` (a convention, not from the source).
See more: lusztig-hecke-unequal-parameters, §25.1, unnumbered (p. 122).
Catalogue: rt-def-index-set-k-u-orbits-extending-j-finite-parabolic. -/
def extendingOrbits (τ : MulAut W) (J : Set B) : Set (Set B) :=
  {k | (∃ i ∉ J, k = {j | ∃ n : ℤ, (τ ^ n) (cs.simple i) = cs.simple j}) ∧ k ⊆ Jᶜ ∧
    Finite (cs.parabolicSubgroup (J ∪ k))}

/-- `w ≤ x` for `w ∈ W` and a sequence `x` of simple reflections: some subsequence of `x`
expresses `w`, i.e. deleting some letters of `x` yields an expression for `w` (its product is
`w`); the kept expression need not be reduced. Not claimed: that a reduced one can be kept (the
deletion condition).
See more: elias-williamson-soergel-calculus, p. 71, unnumbered.
Catalogue: rt-not-w-x-element-expressible-subsequence-sequence. -/
def IsSubwordExpressible (w : W) (x : List B) : Prop :=
  ∃ y : List B, y.Sublist x ∧ cs.wordProd y = w

end CoxeterSystem

namespace WeylGroupA

/-- The block `A = {s_1, …, s_{a-1}}` of the simple reflections of `S_{a+n+b}`.
See more: williamson-torsion-explosion, §5, unnumbered (p. 9).
Catalogue: rt-con-decomposition-w-s-n-b-blocks-m-b-parabolic-subgroups-w-w-m-w. -/
def leftBlock (a n b : ℕ) : Set (Fin (a + n + b - 1)) := {i | (i : ℕ) + 1 < a}

/-- The block `M = {s_{a+1}, …, s_{a+n-1}}` of the simple reflections of `S_{a+n+b}`.
See more: williamson-torsion-explosion, §5, unnumbered (p. 9).
Catalogue: rt-con-decomposition-w-s-n-b-blocks-m-b-parabolic-subgroups-w-w-m-w. -/
def middleBlock (a n b : ℕ) : Set (Fin (a + n + b - 1)) := {i | a ≤ (i : ℕ) ∧ (i : ℕ) + 1 < a + n}

/-- The block `B = {s_{a+n+1}, …, s_{a+n+b-1}}` of the simple reflections of `S_{a+n+b}`.
See more: williamson-torsion-explosion, §5, unnumbered (p. 9).
Catalogue: rt-con-decomposition-w-s-n-b-blocks-m-b-parabolic-subgroups-w-w-m-w. -/
def rightBlock (a n b : ℕ) : Set (Fin (a + n + b - 1)) := {i | a + n ≤ (i : ℕ)}

/-- The embedding `S_n → S_{a+n+b}` of Coxeter groups shifting indices by `a`, `s_i ↦ s_{a+i}`,
which regards `S_n` as the standard parabolic subgroup `W_M`.

The source (§5) splits the simple reflections of `S_{a+n+b}` into three consecutive blocks of
sizes governed by `a`, `n` and `b`. It considers the corresponding standard parabolic subgroups
`W_A`, `W_M`, `W_B`, and embeds `S_n` as the middle one.

Dictionary of indices: the source's `s_i` (1-based, `1 ≤ i ≤ n - 1`) is the index
`i - 1 : Fin (n - 1)` of `WeylGroupA n`, and its image `s_{a+i}` is the index
`a + i - 1 : Fin (a + n + b - 1)`. So the index `j` goes to the index `a + j`.

The source's `S_n` is rendered as `WeylGroupA n`, the Coxeter group of type `A_{n-1}` given by
generators and relations. That this group is the symmetric group on `n` letters (the Coxeter
presentation of `S_n`) is not proved here. The source's `W_A`, `W_M`, `W_B` are the parabolic
subgroups `parabolicSubgroup` of `leftBlock`, `middleBlock`, `rightBlock`; no separate names are
introduced.

The range of this map is exactly `W_M`. Injectivity is not proved here (it needs a faithful
model of `S_n`).

See more: williamson-torsion-explosion, §5, unnumbered (p. 9).
Catalogue: rt-con-decomposition-w-s-n-b-blocks-m-b-parabolic-subgroups-w-w-m-w. -/
def middleEmbedding (a n b : ℕ) : WeylGroupA n →* WeylGroupA (a + n + b) :=
  (CoxeterMatrix.A (n - 1)).toCoxeterSystem.lift
    ⟨fun i ↦ (CoxeterMatrix.A (a + n + b - 1)).toCoxeterSystem.simple ⟨a + i, by omega⟩, by
      intro i j
      have h := (CoxeterMatrix.A (a + n + b - 1)).toCoxeterSystem.simple_mul_simple_pow
        ⟨a + i, by omega⟩ ⟨a + j, by omega⟩
      convert h using 2
      simp only [CoxeterMatrix.A, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega⟩

/-- Williamson's word `w_m u_m v_m ⋯ w_2 u_2 v_2 w_1 u_1 v_1 w_M` in the simple reflections of
`S_{a+n+b}`, built from a word `w_M` and the list `[(w_1, u_1, v_1), …, (w_m, u_m, v_m)]`.
See more: williamson-torsion-explosion, §5, unnumbered (p. 10).
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
def williamsonWord (a n b : ℕ) (wM : List (Fin (a + n + b - 1)))
    (blocks : List (List (Fin (a + n + b - 1)) × List (Fin (a + n + b - 1)) ×
      List (Fin (a + n + b - 1)))) : List (Fin (a + n + b - 1)) :=
  (blocks.reverse.map fun p ↦ p.1 ++ p.2.1 ++ p.2.2).flatten ++ wM

/-- Williamson's word `u_i`, as the list of its (1-based) subscripts, for `a_i` and the partial
sum `A = a_1 + ⋯ + a_{i-1}`: the `a_i` parentheses
`(s_a ⋯ s_{a-A-a_i+1}) ⋯ (s_a ⋯ s_{a-A-1})(s_a ⋯ s_{a-A})`, the `j`-th from the right being
`s_a s_{a-1} ⋯ s_{a-A-j+1}` (subscripts falling by `1`). So `s_a` occurs `a_i` times.
See more: williamson-torsion-explosion, §5, unnumbered (p. 9).
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
def williamsonU (a A aᵢ : ℕ) : List ℕ :=
  ((List.range aᵢ).reverse.map fun j ↦ (List.range (A + j + 1)).map fun t ↦ a - t).flatten

/-- Williamson's word `v_i`, as the list of its (1-based) subscripts, for `b_i` and the partial
sum `B = b_1 + ⋯ + b_{i-1}`: the `b_i` parentheses
`(s_{a+n} ⋯ s_{a+n+B+b_i-1}) ⋯ (s_{a+n} ⋯ s_{a+n+B+1})(s_{a+n} ⋯ s_{a+n+B})`, the `j`-th from the
right being `s_{a+n} s_{a+n+1} ⋯ s_{a+n+B+j-1}` (subscripts rising by `1`). So `s_{a+n}` occurs
`b_i` times.
See more: williamson-torsion-explosion, §5, unnumbered (p. 10).
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
def williamsonV (a n B bᵢ : ℕ) : List ℕ :=
  ((List.range bᵢ).reverse.map fun j ↦ (List.range (B + j + 1)).map fun t ↦ a + n + t).flatten

/-- The laws on the `i`-th block `(w_i, u_i, v_i)` of Williamson's word, with exponents `a_i, b_i`
and partial sums `A = a_1 + ⋯ + a_{i-1}`, `B = b_1 + ⋯ + b_{i-1}`: `a_i = 0` or `b_i = 0`; if
`b_i = 0`, `w_i` is one of the words `id, s_{a+1}, s_{a+2} s_{a+1}, …, s_{a+n-1} ⋯ s_{a+1}`
(minimal representatives of `W_M / W_{M' ∪ {s_{a+n-1}}}`); if `a_i = 0`, `w_i` is one of
`id, s_{a+n-1}, s_{a+n-2} s_{a+n-1}, …, s_{a+1} ⋯ s_{a+n-1}` (of `W_M / W_{M' ∪ {s_{a+1}}}`);
`u_i` is `williamsonU a A a_i` and `v_i` is `williamsonV a n B b_i`. Letters are compared by
their 1-based subscripts.

How it stands to the print. This is the law on ONE block only. The source first reduces to the
case where, for all `i`, either `a_i` or `b_i` is zero, lists the two families of minimal coset
representatives, and puts each `w_i` in the first (resp. second) family if `b_i = 0`
(resp. `a_i = 0`); read literally, as here, when `a_i = b_i = 0` both laws apply and `w_i`
lies in both families (for `n ≥ 3` it is then the empty word). The assembly
`w = w_m u_m v_m ⋯ w_1 u_1 v_1 w_M` is `williamsonWord`; the partial sums `A`, `B` and the laws on
`w_M` and the exponents are laid by `IsWilliamsonData`.
See more: williamson-torsion-explosion, §5, unnumbered (p. 9).
See more: williamson-torsion-explosion, §5, unnumbered (p. 10).
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
def IsWilliamsonBlock (a n b : ℕ) (p : List (Fin (a + n + b - 1)) × List (Fin (a + n + b - 1)) ×
    List (Fin (a + n + b - 1))) (aᵢ bᵢ A B : ℕ) : Prop :=
  (aᵢ = 0 ∨ bᵢ = 0) ∧
    (bᵢ = 0 → ∃ k ≤ n - 1,
      p.1.map (fun i ↦ (i : ℕ) + 1) = (List.range k).reverse.map fun t ↦ a + 1 + t) ∧
    (aᵢ = 0 → ∃ k ≤ n - 1,
      p.1.map (fun i ↦ (i : ℕ) + 1) = (List.range k).reverse.map fun t ↦ a + n - 1 - t) ∧
    p.2.1.map (fun i ↦ (i : ℕ) + 1) = williamsonU a A aᵢ ∧
    p.2.2.map (fun i ↦ (i : ℕ) + 1) = williamsonV a n B bᵢ

/-- Williamson's data for the word `w_m u_m v_m ⋯ w_1 u_1 v_1 w_M`: `w_M` is a reduced expression
of the longest element `w_M` of `W_M`; the exponents `[(a_1, b_1), …, (a_m, b_m)]`, one pair per
block, satisfy `a = Σ a_i` and `b = Σ b_i`; and the `i`-th block satisfies `IsWilliamsonBlock`
with exponents `a_i, b_i` and partial sums `a_1 + ⋯ + a_{i-1}`, `b_1 + ⋯ + b_{i-1}`.
Not asked: the source's `Σ ℓ(w_i) = a + b` and `κ ≠ 0` (§1.1).
See more: williamson-torsion-explosion, §1.1, unnumbered (p. 3).
See more: williamson-torsion-explosion, §5, unnumbered (p. 9).
See more: williamson-torsion-explosion, §5, unnumbered (p. 10).
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
def IsWilliamsonData (a n b : ℕ) (wM : List (Fin (a + n + b - 1)))
    (blocks : List (List (Fin (a + n + b - 1)) × List (Fin (a + n + b - 1)) ×
      List (Fin (a + n + b - 1)))) (exps : List (ℕ × ℕ)) : Prop :=
  (CoxeterMatrix.A (a + n + b - 1)).toCoxeterSystem.IsReduced wM ∧
    (∃ hM : Finite ((CoxeterMatrix.A (a + n + b - 1)).toCoxeterSystem.parabolicSubgroup
        (middleBlock a n b)),
      (CoxeterMatrix.A (a + n + b - 1)).toCoxeterSystem.wordProd wM =
        (CoxeterMatrix.A (a + n + b - 1)).toCoxeterSystem.parabolicLongestElement
          (middleBlock a n b) hM) ∧
    blocks.length = exps.length ∧ (exps.map Prod.fst).sum = a ∧ (exps.map Prod.snd).sum = b ∧
    ∀ (i : ℕ) (hb : i < blocks.length) (he : i < exps.length),
      IsWilliamsonBlock a n b blocks[i] exps[i].1 exps[i].2
        ((exps.take i).map Prod.fst).sum ((exps.take i).map Prod.snd).sum

end WeylGroupA
