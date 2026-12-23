import Canon.KLR.Algebra
import Canon.Lemmas.KLR.Basic

/-!
# Concatenation of sequences and diagrams placed side by side

For `ν, ν' ∈ ℕ[I]` this file defines the concatenation `ij` of sequences `i ∈ Seq ν`,
`j ∈ Seq ν'`, the idempotent `1_{ν,ν'} = ∑ 1_{ij}` of `R(ν + ν')`, and the elements of
`R(ν + ν')` obtained from a generator of `R(ν)` (of `R(ν')`) by placing vertical strands to its
right (to its left). The homomorphism `R(ν) ⊗ R(ν') → R(ν + ν')` built from them is
`KLRAlgebra.juxt`.
-/

universe u v

open Finset

namespace KLRAlgebra

variable {I : Type u}

/-- The position in a sequence of content `ν + ν'` of the `a`-th strand of its first part. -/
def posLeft (ν ν' : Multiset I) (a : Fin (Multiset.card ν)) : Fin (Multiset.card (ν + ν')) :=
  ⟨a.1, by rw [Multiset.card_add]; omega⟩

/-- The position in a sequence of content `ν + ν'` of the `b`-th strand of its second part. -/
def posRight (ν ν' : Multiset I) (b : Fin (Multiset.card ν')) : Fin (Multiset.card (ν + ν')) :=
  ⟨Multiset.card ν + b.1, by rw [Multiset.card_add]; omega⟩

/-- The `a`-th pair of neighbouring strands of the first part, as a pair of neighbouring strands
of a sequence of content `ν + ν'`. -/
def crossLeft (ν ν' : Multiset I) (a : Fin (Multiset.card ν - 1)) :
    Fin (Multiset.card (ν + ν') - 1) :=
  ⟨a.1, by rw [Multiset.card_add]; omega⟩

/-- The `b`-th pair of neighbouring strands of the second part, as a pair of neighbouring
strands of a sequence of content `ν + ν'`. -/
def crossRight (ν ν' : Multiset I) (b : Fin (Multiset.card ν' - 1)) :
    Fin (Multiset.card (ν + ν') - 1) :=
  ⟨Multiset.card ν + b.1, by rw [Multiset.card_add]; omega⟩

/-- The concatenation `ij` of a sequence `i` of content `ν` and a sequence `j` of content `ν'`:
the entries of `i` followed by the entries of `j`. -/
def Seq.append {ν ν' : Multiset I} (i : Seq ν) (j : Seq ν') : Seq (ν + ν') :=
  ⟨fun c => Fin.append i.1 j.1 (Fin.cast (Multiset.card_add ν ν') c), by
    have h : (fun c : Fin (Multiset.card (ν + ν')) =>
        Fin.append i.1 j.1 (Fin.cast (Multiset.card_add ν ν') c)) =
        Fin.append i.1 j.1 ∘ (finCongr (Multiset.card_add ν ν')) := rfl
    rw [h, ← Multiset.map_map, Multiset.map_univ_val_equiv, Fin.univ_val_map,
      List.ofFn_fin_append, ← Multiset.coe_add, ← Fin.univ_val_map, ← Fin.univ_val_map, i.2, j.2]⟩

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The idempotent `1_{ν,ν'}` of `R(ν + ν')`: the sum of the `1_{ij}` over the sequences `i` of
content `ν` and `j` of content `ν'`. -/
noncomputable def splitIdem (ν ν' : Multiset I) : KLRAlgebra Q (ν + ν') :=
  ∑ i : Seq ν, ∑ j : Seq ν', idem Q (i.append j)

/-- The diagram of a generator of `R(ν)` with the vertical strands of all sequences of content
`ν'` placed to its right, an element of `R(ν + ν')`. -/
noncomputable def juxtGenFirst (ν ν' : Multiset I) : Gen ν → KLRAlgebra Q (ν + ν')
  | Sum3.in₀ i => ∑ j : Seq ν', idem Q (i.append j)
  | Sum3.in₁ (a, i) => ∑ j : Seq ν', dot Q (posLeft ν ν' a) (i.append j)
  | Sum3.in₂ (a, i) => ∑ j : Seq ν', cross Q (crossLeft ν ν' a) (i.append j)

/-- The diagram of a generator of `R(ν')` with the vertical strands of all sequences of content
`ν` placed to its left, an element of `R(ν + ν')`. -/
noncomputable def juxtGenSecond (ν ν' : Multiset I) : Gen ν' → KLRAlgebra Q (ν + ν')
  | Sum3.in₀ j => ∑ i : Seq ν, idem Q (i.append j)
  | Sum3.in₁ (b, j) => ∑ i : Seq ν, dot Q (posRight ν ν' b) (i.append j)
  | Sum3.in₂ (b, j) => ∑ i : Seq ν, cross Q (crossRight ν ν' b) (i.append j)

end KLRAlgebra
