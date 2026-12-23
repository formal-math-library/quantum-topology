import Canon.GroupTheory.Coxeter.Subexpression
import Canon.GroupTheory.Coxeter.AffineWeyl

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- The inversion set `Σ⁺_w = {α ∈ Σ⁺ | wα ∈ -Σ⁺} = Σ⁺ ∩ (-w⁻¹(Σ⁺))` of an element `w` of the Weyl
group: the positive roots (for the base `b`) that `w` sends to negatives of positive roots.
Not `RootPairing.Base.inversionSet b w` (`{α ∈ Σ⁺ | w⁻¹α < 0}`), which is this set for `w⁻¹`.
See more: milicic-localization-book, §3, unnumbered (p. 54, prose after the definition of
S-antidominant).
Catalogue: rt-not-inversion-set-weyl-group-element. -/
def rightInversionSet (w : P.weylGroup) : Set ι :=
  {i | b.IsPos i ∧ ∃ j, b.IsPos j ∧ w • P.root i = -P.root j}

end RootPairing.Base

namespace CoxeterSystem

variable {B : Type*}

/-- `π(x, j)`: for a fixed expression `ω = s_1 ⋯ s_m` (a rex of `x`) and `j ≥ 0`, the
subexpressions obtained by omitting `j` of the simple reflections, i.e. the 01-sequences `e` on `ω`
with exactly `j` indices `e_i = 0`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.6, unnumbered.
Catalogue: rt-not-set-subexpressions-pi. -/
def subexpressionsOmitting (ω : List B) (j : ℕ) : Finset (Fin ω.length → Bool) :=
  Finset.univ.filter fun e ↦ (Finset.univ.filter fun i ↦ e i = false).card = j

end CoxeterSystem

namespace List

variable {α : Type*} [DecidableEq α]

/-- The `i`-pairs of a sequence `l = (i_1, …, i_d)` of colours: the pairs of positions `r < s` with
`i_r = i_s` separated only by colours `≠ i_s` (`i_t ≠ i_s` for `r < t < s`); `X` is the set of all
`i`-pairs, for all colours `i` occurring in `l`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, p. 50, prose (unnumbered).
Catalogue: rt-def-i-pair-set-x-all-i-pairs. -/
def consecutiveOccurrences (l : List α) : Finset (Fin l.length × Fin l.length) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ l.get p.1 = l.get p.2 ∧
    ∀ t : Fin l.length, p.1 < t → t < p.2 → l.get t ≠ l.get p.2

/-- `m(i)` for a sequence `i = (i_1, …, i_d)`: the number of pairs `1 ≤ r < s ≤ d` with `i_r = i_s`
and `i_t ≠ i_s` for all `r < t < s`, i.e. the number of `i`-pairs.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Remark 2.7.
Catalogue: rt-def-quantity-m-counting-non-adjacent-repeats-sequence. -/
def consecutiveOccurrenceCount (l : List α) : ℕ :=
  l.consecutiveOccurrences.card

end List

namespace CoxeterMatrix

/-- The Coxeter matrix of the rank-3 Coxeter system `[n, p, q]`: simple reflections
`S = {s, r, t}` (indexed `0, 1, 2`) with `m_{sr} = n`, `m_{st} = p`, `m_{rt} = q` (`0` for `∞`).
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §2.4, unnumbered.
Catalogue: rt-not-notation-n-p-q-rank-3-coxeter-system. -/
def rankThree (n p q : ℕ) (hn : n ≠ 1) (hp : p ≠ 1) (hq : q ≠ 1) : CoxeterMatrix (Fin 3) where
  M := !![1, n, p; n, 1, q; p, q, 1]
  isSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by fin_cases i <;> rfl
  off_diagonal i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hn | exact hp | exact hq

end CoxeterMatrix

namespace Subgroup

variable (G : Type*) [Group G]

/-- The union of all finite conjugacy classes of `G` (its FC-centre), a subgroup. For an affine
Weyl group `(W, S)` it is the translation subgroup `T`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.16.
Catalogue: rt-def-translation-subgroup-affine-weyl-group. -/
def fcCenter : Subgroup G where
  carrier := {g | {h | IsConj g h}.Finite}
  one_mem' := by
    show {h : G | IsConj 1 h}.Finite
    simp only [isConj_iff, mul_one, mul_inv_cancel, exists_const, Set.ofPred_eq_eq_singleton',
      Set.finite_singleton]
  mul_mem' {a b} ha hb := by
    refine ((Set.Finite.prod ha hb).image fun x : G × G ↦ x.1 * x.2).subset ?_
    rintro h hh
    obtain ⟨c, rfl⟩ := isConj_iff.mp hh
    exact ⟨(c * a * c⁻¹, c * b * c⁻¹), ⟨isConj_iff.mpr ⟨c, rfl⟩, isConj_iff.mpr ⟨c, rfl⟩⟩,
      by group⟩
  inv_mem' {a} ha := by
    refine (Set.Finite.image (fun x : G ↦ x⁻¹) ha).subset ?_
    rintro h hh
    obtain ⟨c, rfl⟩ := isConj_iff.mp hh
    exact ⟨c * a * c⁻¹, isConj_iff.mpr ⟨c, rfl⟩, by group⟩

end Subgroup

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `S_min` for an affine Weyl group `(W, S)`: the `s ∈ S` such that the composite
`⟨S - {s}⟩ → W → W/T` is an isomorphism (it is always injective), `T` the translation subgroup
`Subgroup.fcCenter W`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.16.
Catalogue: rt-def-special-vertices-affine-coxeter-graph. -/
def specialVertices : Set B :=
  {s | Function.Bijective fun w : cs.parabolicSubgroup {s}ᶜ ↦
    (QuotientGroup.mk (w : W) : W ⧸ Subgroup.fcCenter W)}

end CoxeterSystem

namespace Representation

variable {k W V : Type*} [CommSemiring k] [Monoid W] [AddCommMonoid V] [Module k V]
  (ρ : Representation k W V)

/-- The (swapped) graph `Gr(x) = {(xλ, λ) | λ ∈ V} ⊆ V × V` of `x ∈ W` acting on `V`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 3.1.
Catalogue: rt-not-graph-gr-gr-elements-group-acting-representation. -/
def twistedGraph (x : W) : Set (V × V) :=
  {p | ∃ l, p = (ρ x l, l)}

/-- `Gr(A) = ⋃_{x ∈ A} Gr(x) ⊆ V × V` for a finite subset `A ⊆ W`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 3.1.
Catalogue: rt-not-graph-gr-gr-elements-group-acting-representation. -/
def twistedGraphUnion (A : Finset W) : Set (V × V) :=
  ⋃ x ∈ A, ρ.twistedGraph x

end Representation
