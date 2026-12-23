/-
The categorified quantum group of `sl_m` with the scalars of Lauda, Queffelec and Rose.
-/
import Canon.Lemmas.FoamCategories.ShiftedFormalSumsLinear
import Canon.FoamCategories.LinearTwoCategory
import Canon.KacMoody.Grading
import Canon.KacMoody.ShiftedLinear
import Canon.Lemmas.FurtherTheory.FoamCategories.IdempotentCompletionLinear
import Canon.QuantumGroup.GlCartan

/-!
# Categorified quantum `sl_m` with the signs of foams

Everything is over a commutative ring `k`; the theorems on foams use `k = ℤ`.
The weights of `sl_m` are the tuples `λ : Fin (m - 1) → ℤ`; the simple coroot `i` takes `λ` to
`λ_i` and the simple root `j` is the column `j` of the Cartan matrix. Lauda, Queffelec and Rose
choose the scalars `t i (i+1) = 1`, `t i (i-1) = -1` and `1` at distant nodes.

* `FoamCat.Sl2.slScalar k m`, `FoamCat.Sl2.slQ k m`: the scalars and the matrix `Q` they give.
* `FoamCat.Sl2.slBubble k m`: signs on the weights that change by `t i j` along the root `j`.
* `FoamCat.Sl2.SlDiagrams k m`: the 2-category of all diagrams, with its grading.
* `FoamCat.Sl2.CategorifiedSl k m`: the graded additive 2-category `U_Q(sl_m)` made of it.
* `FoamCat.Sl2.UdotSl k m`: its Karoubi envelope.
-/

open CategoryTheory KacMoody QuantumGroup

noncomputable section

namespace FoamCat.Sl2

variable (k : Type) [CommRing k] (m : ℕ)

/-- The simple root `j` of `sl_m` as a weight: its pairing with the coroot `i` is `a i j`. -/
def slRoot (j : Fin (m - 1)) : Fin (m - 1) → ℤ := fun i => (glCartan m).cartan i j

/-- The simple coroot `i` of `sl_m`, the coordinate `i` of a weight. -/
def slCoroot (i : Fin (m - 1)) : (Fin (m - 1) → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ => ℤ) i

/-- The scalars `t i j`: `-1` if `i = j + 1` and `1` otherwise.

Convention: nodes are numbered from `0`; `t i i = 1`. -/
def slScalar (i j : Fin (m - 1)) : kˣ := if (i : ℕ) = j + 1 then -1 else 1

/-- The matrix `Q` of these scalars: `0` for equal nodes, `t i j * u + t j i * v` for neighbours
and the constant `t i j` for nodes further apart, `u` the dot on the strand `i`.

Convention: the right side of the double crossing relation, as a polynomial in the two dots. -/
def slQ (i j : Fin (m - 1)) : MvPolynomial (Fin 2) k :=
  if i = j then 0
  else if (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 then
    MvPolynomial.C (slScalar k m i j : k) * MvPolynomial.X 0 +
      MvPolynomial.C (slScalar k m j i : k) * MvPolynomial.X 1
  else MvPolynomial.C (slScalar k m i j : k)

/-- A lift of a weight of `sl_m` to a tuple with the differences `λ`, chosen so that adding the
simple root `j` adds `1` at `j` and subtracts `1` at `j + 1`: the tails `∑_{k ≥ p} λ_k`, lowered
by `⌊(∑_k (k + 1) λ_k) / m⌋`. -/
def slLift (lam : Fin (m - 1) → ℤ) (p : Fin m) : ℤ :=
  (∑ k : Fin (m - 1), if (p : ℕ) ≤ k then lam k else 0) -
    (∑ k : Fin (m - 1), ((k : ℕ) + 1 : ℤ) * lam k) / m

/-- The sign of a weight `λ` at a node `i`: `-1` to the power of the sum of the entries from `i`
on of the lift `slLift` of `λ`. Along the root `j` it changes by `t i j`. -/
def slBubble (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) : kˣ :=
  (-1) ^ ∑ p : Fin m, if (i : ℕ) ≤ p then slLift m lam p else 0

variable {k m}

/-- A sum against a column of the Cartan matrix has three terms. -/
theorem sum_mul_slRoot (j : Fin (m - 1)) (f : ℕ → ℤ) :
    ∑ k : Fin (m - 1), f k * slRoot m j k =
      2 * f j - (if (j : ℕ) + 1 < m - 1 then f (j + 1) else 0) -
        if 0 < (j : ℕ) then f (j - 1) else 0 := by
  have e : ∀ k : Fin (m - 1), f k * slRoot m j k =
      (if (k : ℕ) = j then 2 * f k else 0) - (if (k : ℕ) = j + 1 then f k else 0) -
        if (k : ℕ) + 1 = j then f k else 0 := fun k => by
    simp [slRoot, glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, Fin.ext_iff]
    split_ifs <;> omega
  simp only [e, Finset.sum_sub_distrib]
  congr 1
  congr 1
  · rw [Finset.sum_eq_single j (fun k _ hk => if_neg (Fin.val_ne_of_ne hk)) (by simp)]
    simp
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, h⟩ (fun k _ hk => if_neg (Fin.val_ne_of_ne hk))
        (by simp)]
      simp
    · exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, by omega⟩
        (fun k _ hk => if_neg (by simp [Fin.ext_iff] at hk; omega)) (by simp)]
      rw [if_pos (by simp; omega)]
    · exact Finset.sum_eq_zero fun k _ => if_neg (by omega)

/-- Along the root `j` the lift gains `1` at `j` and loses `1` at `j + 1`. -/
theorem slLift_add_slRoot (lam : Fin (m - 1) → ℤ) (j : Fin (m - 1)) (p : Fin m) :
    slLift m (lam + slRoot m j) p = slLift m lam p +
      ((if (p : ℕ) = j then 1 else 0) - if (p : ℕ) = j + 1 then 1 else 0) := by
  have hw : ∑ k : Fin (m - 1), ((k : ℕ) + 1 : ℤ) * slRoot m j k =
      if (j : ℕ) + 2 = m then (m : ℤ) else 0 := by
    rw [sum_mul_slRoot j fun k => (k : ℤ) + 1]
    have := j.isLt
    split_ifs <;> push_cast <;> omega
  have ht : ∑ k : Fin (m - 1), (if (p : ℕ) ≤ k then slRoot m j k else 0) =
      ((if (p : ℕ) = j then 1 else 0) - if (p : ℕ) = j + 1 then 1 else 0) +
        if (j : ℕ) + 2 = m then 1 else 0 := by
    have e : ∀ k : Fin (m - 1), (if (p : ℕ) ≤ k then slRoot m j k else 0) =
        (if (p : ℕ) ≤ k then (1 : ℤ) else 0) * slRoot m j k := fun k => by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun k _ => e k,
      sum_mul_slRoot j fun k => if (p : ℕ) ≤ k then (1 : ℤ) else 0]
    have := j.isLt
    have := p.isLt
    split_ifs <;> omega
  simp only [slLift, Pi.add_apply, mul_add, Finset.sum_add_distrib, ite_add_zero, hw, ht]
  have := j.isLt
  split_ifs with h1 h2 h2 <;>
    simp [Int.add_ediv_of_dvd_right, Int.ediv_self (show (m : ℤ) ≠ 0 by omega)] <;> ring

/-- Along the root `j` the sign at `i` changes by the scalar `t i j`. -/
theorem slBubble_add_slRoot (lam : Fin (m - 1) → ℤ) (i j : Fin (m - 1)) :
    slBubble k m (lam + slRoot m j) i = slScalar k m i j * slBubble k m lam i := by
  have hd : ∑ p : Fin m, (if (i : ℕ) ≤ p then
      ((if (p : ℕ) = j then 1 else 0) - if (p : ℕ) = j + 1 then 1 else 0) else (0 : ℤ)) =
      if (i : ℕ) = j + 1 then -1 else 0 := by
    have hj := j.isLt
    have e : ∀ p : Fin m, (if (i : ℕ) ≤ p then
        ((if (p : ℕ) = j then 1 else 0) - if (p : ℕ) = j + 1 then 1 else 0) else (0 : ℤ)) =
        (if p = ⟨j, by omega⟩ then (if (i : ℕ) ≤ j then 1 else 0) else 0) -
          if p = ⟨j + 1, by omega⟩ then (if (i : ℕ) ≤ j + 1 then 1 else 0) else 0 := fun p => by
      simp only [Fin.ext_iff]
      split_ifs <;> omega
    simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs <;> omega
  simp only [slBubble, slLift_add_slRoot, ite_add_zero, Finset.sum_add_distrib, hd, zpow_add,
    slScalar]
  split_ifs <;> simp [mul_comm]

/-- The coefficient of `u ^ (-a i j)` in `Q i j` is `t i j`. -/
theorem coeff_slQ {i j : Fin (m - 1)} (hij : i ≠ j) :
    (slQ k m i j).coeff (Finsupp.single 0 (-(glCartan m).cartan i j).toNat) =
      (slScalar k m i j : k) := by
  have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := by
    simp [Finsupp.single_eq_single_iff]
  rcases eq_or_ne (j : ℕ) (i + 1) with h | h
  · simp [slQ, hij, -eq_intCast, h, hne, glCartan, CartanDatum.typeA, CartanDatum.ofSymm,
      CartanMatrix.A, MvPolynomial.coeff_X]
  rcases eq_or_ne (i : ℕ) (j + 1) with h' | h'
  · simp [slQ, hij, -eq_intCast, h', hne, glCartan, CartanDatum.typeA, CartanDatum.ofSymm,
      CartanMatrix.A, MvPolynomial.coeff_X]
  · simp [slQ, hij, -eq_intCast, h, h', Ne.symm h, Ne.symm h', glCartan, CartanDatum.typeA,
      CartanDatum.ofSymm, CartanMatrix.A]

variable (k m)

/-- The signs `slBubble` are compatible with the matrix `slQ`. -/
instance instFactSlBubble :
    Fact (IsBubbleCompatible (slRoot m) (slCoroot m) (slQ k m) (slBubble k m)) :=
  ⟨isBubbleCompatible_of_scalars (a := (glCartan m).cartan) (fun _ _ => rfl)
    (t := slScalar k m) (fun _ _ hij => coeff_slQ hij) (fun i => by simp [slScalar])
    slBubble_add_slRoot⟩

/-- The diagrams of categorified quantum `sl_m`: the strict 2-category `KacMoody.U` of the
roots and coroots of `sl_m`, the matrix `slQ` and the signs `slBubble`, with weights
`λ : Fin (m - 1) → ℤ` as objects, words in `E_i` and `F_i` as 1-morphisms and combinations of
diagrams of every degree, modulo the relations, as 2-morphisms. -/
abbrev SlDiagrams : Type := KacMoody.U k (slRoot m) (slCoroot m) (slQ k m) (slBubble k m)

variable {k m}

/-- The entries of `slQ` are homogeneous of the degrees that the grading asks for. -/
theorem slQ_isWeightedHomogeneous (i j : Fin (m - 1)) (hij : i ≠ j) :
    MvPolynomial.IsWeightedHomogeneous ![(glCartan m).pairing i i, (glCartan m).pairing j j]
      (slQ k m i j) (-(2 * (glCartan m).pairing i j)) := by
  have hd : ∀ a, (glCartan m).pairing a a = 2 := fun a => by
    simp [CartanDatum.pairing, glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]
  rw [hd, hd, slQ, if_neg hij]
  split_ifs with h
  · have hp : -(2 * (glCartan m).pairing i j) = 2 := by
      rcases h with h | h <;>
        simp [CartanDatum.pairing, glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A,
          hij, h]
    rw [hp]
    exact (MvPolynomial.isWeightedHomogeneous_X k ![(2 : ℤ), 2] 0).C_mul _ |>.add
      ((MvPolynomial.isWeightedHomogeneous_X k ![(2 : ℤ), 2] 1).C_mul _)
  · have hp : -(2 * (glCartan m).pairing i j) = 0 := by
      simp [CartanDatum.pairing, glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A,
        Fin.ext_iff]
      omega
    rw [hp]
    exact MvPolynomial.isWeightedHomogeneous_C _ _

/-- The grading of diagrams by degree: a dot has degree `2`, a crossing of `E_i` and `E_j` degree
`-a i j`, cups and caps the degrees `1 ± λ_i`. -/
instance SlDiagrams.grading : Bicategory.Grading (SlDiagrams k m) :=
  KacMoody.U.grading k (slRoot m) (slCoroot m) (slQ k m) (slBubble k m) (glCartan m)
    (fun _ _ => rfl) (fun i => by simp [slQ]) slQ_isWeightedHomogeneous

variable (k m)

/-- The graded additive `k`-linear 2-category `U_Q(sl_m)` with the scalars of Lauda, Queffelec and
Rose, as the type of its objects bundled with the bicategory, its linear structure and the
linearity of horizontal composition. The objects are the weights of `sl_m`, the 1-morphisms the
formal finite sums of shifted words in `E_i` and `F_i`, and the 2-morphisms the matrices of
combinations of diagrams that respect the shifts, modulo the relations.

The pair `(x, t)` stands for `x{-t}` in the notation of the source, which gives a 2-morphism from
`x{a}` to `y{b}` the degree `b - a`. Accordingly a 2-morphism from `(x, t)` to `(y, t')` has degree
`t - t'` for `SlDiagrams.grading`: the dot goes from `(E_i, 0)` to `(E_i, -2)`, that is from `E_i`
to `E_i{2}`, and the cup into `F_i E_i` at the weight `λ` from `(1, 0)` to `(F_i E_i, -1 - λ_i)`.

See more: lqr-khovanov-homology-skew p.33
See more: lqr-khovanov-homology-skew p.48
See more: lqr-khovanov-homology-skew p.39
Convention: the shift index is negated, a renaming: `(x, t)` here is the source's `x{-t}`, so its degree (codomain minus domain, as on p. 34) is `t - t'`; any commutative ring `k`; `Q` of p. 48; degree-0 bubbles `c^±1`, `c = slBubble`, crossings cyclic, as p. 39's footnote allows; last letter first. -/
abbrev CategorifiedSl : Bundled.{0} (FoamCat.LinearTwoCategoryStr k) :=
  ⟨Bicategory.FormalSums (Bicategory.Shifted (SlDiagrams k m)),
    Bicategory.Shifted.instBicategoryFormalSums (SlDiagrams k m),
    Bicategory.Shifted.instPreadditiveFormalSumsHom (SlDiagrams k m),
    Bicategory.Shifted.formalSumsHomLinear k (SlDiagrams k m)
      fun r _ hx => Submodule.smul_mem _ r hx,
    Bicategory.Shifted.formalSums_bicategoryLinear (fun r _ hx => Submodule.smul_mem _ r hx)
      KacMoody.U.whiskerLeft_smul KacMoody.U.smul_whiskerRight⟩

/-- The Karoubi envelope `U̇_Q(sl_m)` of `U_Q(sl_m)`, a `k`-linear 2-category with the same
objects: a 1-morphism is a formal sum of shifted words with an idempotent 2-morphism on it, and a
2-morphism is one of `U_Q(sl_m)` that the idempotents fix. Horizontal composition is that of
`U_Q(sl_m)` on 1-morphisms and on idempotents, and scalars multiply the underlying 2-morphism. So
every idempotent splits, and the divided powers are 1-morphisms. The grading is carried by the
shifts of the summands, as in `U_Q(sl_m)`.

See more: lqr-khovanov-homology-skew p.43
Convention: any commutative ring `k`; as in `CategorifiedSl` the shift index is negated, a renaming: `(x, t)` is the source's `x{-t}`, the degree being that of the source, codomain minus domain. -/
abbrev UdotSl : Bundled.{0} (FoamCat.LinearTwoCategoryStr k) :=
  ⟨Bicategory.LocalIdempotentCompletion (CategorifiedSl k m), inferInstance, inferInstance,
    fun a b => @Bicategory.LocalIdempotentCompletion.homLinear _ _ k _ _
      (CategorifiedSl k m).str.linear a b,
    @FurtherTheory.bicategoryLinear_localIdempotentCompletion k _ (CategorifiedSl k m) _ _
      (CategorifiedSl k m).str.linear (CategorifiedSl k m).str.bicategoryLinear⟩

/-- The bicategory `U̇_Q(sl_m)`. -/
instance UdotSl.bicategory : Bicategory (UdotSl k m) := (UdotSl k m).str.bicategory

/-- The addition of 2-morphisms of `U̇_Q(sl_m)`. -/
instance UdotSl.homPreadditive (a b : UdotSl k m) : Preadditive (a ⟶ b) :=
  (UdotSl k m).str.preadditive a b

/-- The scalars on the 2-morphisms of `U̇_Q(sl_m)`. -/
instance UdotSl.homLinear (a b : UdotSl k m) : Linear k (a ⟶ b) := (UdotSl k m).str.linear a b

end FoamCat.Sl2
