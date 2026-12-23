/-
The relations of the sl_n foam 2-category.
-/
import Canon.FoamCategories.Foam.Generators
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The relations of `sl_n` foams

`FoamCat.foamRel k n` lists, as a relation datum for `PresentedBicategory`, the relations
between the foams built from `FoamCat.FoamGen`: the isotopies and the local relations of
Queffelec and Rose, among them those of decorations (`FoamCat.decorationRel`), the thick
nilHecke relations (`FoamCat.nilHeckeFoamRel`) and the KLR relations (`FoamCat.klrFoamRel`).
`FoamCat.bulletFoamRel k n` adds the relation used for link homology.

The foams that occur in the relations are first built from the generators: `FoamCat.facetDecor`
puts a symmetric function, written in the elementary ones, on a facet, `FoamCat.columnSchur` is
a Schur function so written and `FoamCat.boxSum` the signed sum over the partitions of a box;
`FoamCat.mergeAssoc` and `FoamCat.mergeCoassoc` are the seam crossings of merges,
`FoamCat.squareToN` and `FoamCat.squareToI` the foams between the two squares.

A member `ρ` at an object and two webs stands for `ρ = 0`. As in the source, edges and facets
with the label `0` are erased and a foam with a label outside `{0, …, n}` is zero.
-/

universe u

open PresentedBicategory

namespace FoamCat

section

variable (k : Type u) [CommRing k]

/-- The decoration of the `a`-facet between the labels `L` and `R` by the symmetric function
`P(e_1, …, e_a)`; the variable `X j` stands for `e_{j+1}`. The constants are the scalar
multiples of the undecorated facet.

Convention: a symmetric function in `a` variables is written uniquely as a polynomial in `e_1, …, e_a`; its monomials are read as dots stacked in increasing order of `j`, an order that the relations make irrelevant. -/
noncomputable def facetDecor (L : List ℕ) (a : ℕ) (R : List ℕ)
    (P : MvPolynomial (Fin a) k) : FoamCell k :=
  ∑ d ∈ P.support, P.coeff d •
    ((List.finRange a).map fun j => pieceCell k L (.dot a j) R ^ d j).prod

/-- The elementary symmetric function `e_z` in `a` variables as a polynomial in `e_1, …, e_a`:
`1` for `z = 0` and `0` outside `0 ≤ z ≤ a`. -/
noncomputable def elemSymm (a : ℕ) (z : ℤ) : MvPolynomial (Fin a) k :=
  if z = 0 then 1
  else if h : 0 < z ∧ z ≤ a then MvPolynomial.X ⟨z.toNat - 1, by omega⟩
  else 0

/-- The Schur function in `a` variables of the partition whose columns have the lengths
`c 0 ≥ c 1 ≥ …`, by the Jacobi–Trudi formula `det (e_{c_i - i + j})`.

Convention: a partition enters by its column lengths, so that the formula needs no transposition; it is zero when a column is longer than `a`. -/
noncomputable def columnSchur (a : ℕ) {r : ℕ} (c : Fin r → ℕ) : MvPolynomial (Fin a) k :=
  Matrix.det (Matrix.of fun i j : Fin r =>
    elemSymm k a ((c i : ℤ) - (i : ℕ) + (j : ℕ)))

/-- The lengths of the first `w` columns of a partition given by its rows. -/
def colLengths {r : ℕ} (α : Fin r → ℕ) (w : ℕ) : Fin w → ℕ :=
  fun j => (Finset.univ.filter fun i => (j : ℕ) < α i).card

/-- The partitions with at most `a` parts, each at most `b`, listed as `α 0 ≥ α 1 ≥ …`. -/
def boxPartitions (a b : ℕ) : Finset (Fin a → Fin (b + 1)) :=
  Finset.univ.filter fun α => ∀ i j : Fin a, i ≤ j → α j ≤ α i

/-- The sum over the partitions `α` of the box of `a` rows and `b` columns of
`(-1)^|α̂| • f (π_α) (π_α̂)`, where `π_α` is in `a` variables, `α̂` is the transpose of the
complement of `α` and `π_α̂` is in `b` variables: the lengths of the columns of `α̂` are the rows
`b - α_{a - 1 - i}` of the complement. -/
noncomputable def boxSum (a b : ℕ)
    (f : MvPolynomial (Fin a) k → MvPolynomial (Fin b) k → FoamCell k) : FoamCell k :=
  ∑ α ∈ boxPartitions a b,
    ((-1 : k) ^ (a * b - ∑ i, (α i : ℕ))) •
      f (columnSchur k a (colLengths (fun i => (α i : ℕ)) b))
        (columnSchur k b fun i : Fin a => b - (α i.rev : ℕ))

variable (L : List ℕ) (a b c e : ℕ) (R : List ℕ)

/-- The seam crossing of merges from `mergeRight` to `mergeLeft`: the mate of `assoc` along
cups below and unzips above.

Convention: the foams of p.63 are obtained from the generators by isotopy; this mate is one of the two choices, and the relations include that the other one is equal to it. -/
noncomputable def mergeAssoc : FoamCell k :=
  placed k [] L (.cup (a + b) c) R (mergeRight L a b c) *
  placed k (mergeWord L (a + b) c) L (.cup a b) (c :: R)
      (splitWord L (a + b) c ++ mergeRight L a b c) *
  placed k (mergeLeft L a b c) L (.assoc a b c) R (mergeRight L a b c) *
  placed k (mergeLeft L a b c ++ splitWord (L ++ [a]) b c) L (.unzip a (b + c)) R
      (mergeWord (L ++ [a]) b c) *
  placed k (mergeLeft L a b c) (L ++ [a]) (.unzip b c) R []

/-- The seam crossing of merges from `mergeLeft` to `mergeRight`: the mate of `coassoc` along
cups below and unzips above.

Convention: as for `mergeAssoc`, the other mate is made equal to this one by the relations. -/
noncomputable def mergeCoassoc : FoamCell k :=
  placed k [] L (.cup a (b + c)) R (mergeLeft L a b c) *
  placed k (mergeWord L a (b + c)) (L ++ [a]) (.cup b c) R
      (splitWord L a (b + c) ++ mergeLeft L a b c) *
  placed k (mergeRight L a b c) L (.coassoc a b c) R (mergeLeft L a b c) *
  placed k (mergeRight L a b c ++ splitWord L a b) L (.unzip (a + b) c) R (mergeWord L a b) *
  placed k (mergeRight L a b c) L (.unzip a b) (c :: R) []

/-- The mate of `assoc` along zips below and caps above. -/
noncomputable def mergeAssocAlt : FoamCell k :=
  placed k (mergeRight L a b c) L (.zip a b) (c :: R) [] *
  placed k (mergeRight L a b c ++ splitWord L a b) L (.zip (a + b) c) R (mergeWord L a b) *
  placed k (mergeRight L a b c) L (.assoc a b c) R (mergeLeft L a b c) *
  placed k (mergeWord L a (b + c)) (L ++ [a]) (.cap b c) R
      (splitWord L a (b + c) ++ mergeLeft L a b c) *
  placed k [] L (.cap a (b + c)) R (mergeLeft L a b c)

/-- The mate of `coassoc` along zips below and caps above. -/
noncomputable def mergeCoassocAlt : FoamCell k :=
  placed k (mergeLeft L a b c) (L ++ [a]) (.zip b c) R [] *
  placed k (mergeLeft L a b c ++ splitWord (L ++ [a]) b c) L (.zip a (b + c)) R
      (mergeWord (L ++ [a]) b c) *
  placed k (mergeLeft L a b c) L (.coassoc a b c) R (mergeRight L a b c) *
  placed k (mergeWord L (a + b) c) L (.cap a b) (c :: R)
      (splitWord L (a + b) c ++ mergeRight L a b c) *
  placed k [] L (.cap (a + b) c) R (mergeRight L a b c)

/-- On two points `c + e`, `a`: the merge followed by the split into `c`, `a + e`. -/
def squareI : List WebStep := splitWord L c (a + e) ++ mergeWord L (c + e) a

/-- On two points `c + e`, `a`: the split into `c`, `e` followed by the merge of `e` and `a`. -/
def squareN : List WebStep := mergeWord (L ++ [c]) e a ++ splitWord L c e

/-- The foam from `squareI` to `squareN` that isotopy gives from the generators.

Convention: written with a cup, a seam crossing of merges and an unzip; by the isotopy relations the other ways of writing it agree. -/
noncomputable def squareToN : FoamCell k :=
  placed k (squareI L a c e) L (.cup c e) (a :: R) [] *
  whisk k (splitWord L c (a + e)) (splitWord L c e) (mergeCoassoc k L c e a R) *
  placed k [] L (.unzip c (e + a)) R (squareN L a c e)

/-- The foam from `squareN` to `squareI` that isotopy gives from the generators.

Convention: written with a zip, a seam crossing of merges and a cap; by the isotopy relations the other ways of writing it agree. -/
noncomputable def squareToI : FoamCell k :=
  placed k [] L (.zip c (e + a)) R (squareN L a c e) *
  whisk k (splitWord L c (a + e)) (splitWord L c e) (mergeAssoc k L c e a R) *
  placed k (squareI L a c e) L (.cap c e) (a :: R) []

end

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The sequence of labels after the web `w`, starting at `s`; empty when it is out of range. -/
def stateAfter (w : List WebStep) (s : List ℕ) : List ℕ :=
  (wordAct (webAct n) w (some s)).getD []

/-- The vertex `w` moves from above the word `z` to below it by exchanges of heights; `w` stands
to the left of `z`, with the labels `L` to its left, `M` up to `z` and `R` to the right of `z`,
and `z` starts at the labels `s`. -/
noncomputable def slideLeftVertex (L : List ℕ) (w : Vertex) (M R : List ℕ) :
    List WebStep → List ℕ → FoamCell k
  | [], _ => 1
  | l :: rest, s =>
    let t := stateAfter n rest s
    let v := l.vertex t
    FreeAlgebra.ι k ([],
        (⟨L, .interchange w (M ++ t.take l.pos) v, t.drop (l.pos + v.input.length) ++ R⟩ : FoamGen),
        rest.map (WebStep.shift (L.length + w.input.length + M.length))) *
      whisk k [l.shift (L.length + w.output.length + M.length)] []
        (slideLeftVertex L w M R rest s)

/-- The vertex `w` moves from above the word `z` to below it by exchanges of heights; `w` stands
to the right of `z`, with the labels `L` to the left of `z`, `M` up to `w` and `R` to its right,
and `z` starts at the labels `s`. -/
noncomputable def slideRightVertex (L M : List ℕ) (w : Vertex) (R : List ℕ) :
    List WebStep → List ℕ → FoamCell k
  | [], _ => 1
  | l :: rest, s =>
    let t := stateAfter n rest s
    let v := l.vertex t
    FreeAlgebra.ι k ([],
        (⟨L ++ t.take l.pos, .interchangeInv v (t.drop (l.pos + v.input.length) ++ M) w, R⟩ :
          FoamGen),
        rest.map (WebStep.shift L.length)) *
      whisk k [l.shift L.length] [] (slideRightVertex L M w R rest s)

/-- Isotopy: the seam zigzags, the two exchanges of distant vertices are inverse, every
generator slides past a distant vertex on either side (in particular a decoration moves along
its facet), and the two mates of a seam crossing of splits are equal.

Convention: the source's isotopies that keep the slices left-directed, written as relations between words: cancelling critical points of seams, exchanging heights and rotating a seam crossing. -/
noncomputable def isotopyRel (o : Option (List ℕ)) (x y : List WebStep) : Set (FoamCell k) :=
  {ρ |
    (∃ L a b R, o = some (eraseZeros (L ++ [a, b] ++ R)) ∧
      x = mergeWord L a b ∧ y = mergeWord L a b ∧
      (ρ = placed k [] L (.cup a b) R (mergeWord L a b) *
            placed k (mergeWord L a b) L (.unzip a b) R [] - 1 ∨
        ρ = placed k (mergeWord L a b) L (.zip a b) R [] *
            placed k [] L (.cap a b) R (mergeWord L a b) - 1)) ∨
    (∃ L a b R, o = some (eraseZeros (L ++ [a + b] ++ R)) ∧
      x = splitWord L a b ∧ y = splitWord L a b ∧
      (ρ = placed k (splitWord L a b) L (.cup a b) R [] *
            placed k [] L (.unzip a b) R (splitWord L a b) - 1 ∨
        ρ = placed k [] L (.zip a b) R (splitWord L a b) *
            placed k (splitWord L a b) L (.cap a b) R [] - 1)) ∨
    (∃ L u M v R, let g : FoamGen := ⟨L, .interchange u M v, R⟩
      let g' : FoamGen := ⟨L, .interchangeInv u M v, R⟩
      o = g.reg ∧
        (x = g.dom ∧ y = g.dom ∧
            ρ = FreeAlgebra.ι k ([], g, []) * FreeAlgebra.ι k ([], g', []) - 1 ∨
          x = g.cod ∧ y = g.cod ∧
            ρ = FreeAlgebra.ι k ([], g', []) * FreeAlgebra.ι k ([], g, []) - 1)) ∨
    (∃ (L : List ℕ) (w : Vertex) (M : List ℕ) (π : FoamPiece) (R : List ℕ),
      o = some (L ++ w.input ++ M ++ π.source ++ R) ∧
      x = w.step L.length ::
        π.bottom.map (WebStep.shift (L.length + w.input.length + M.length)) ∧
      y = π.top.map (WebStep.shift (L.length + w.output.length + M.length)) ++
        [w.step L.length] ∧
      ρ = FreeAlgebra.ι k ([w.step L.length], (⟨L ++ w.input ++ M, π, R⟩ : FoamGen), []) *
            slideLeftVertex k n L w M R π.top π.source -
          slideLeftVertex k n L w M R π.bottom π.source *
            FreeAlgebra.ι k ([], (⟨L ++ w.output ++ M, π, R⟩ : FoamGen), [w.step L.length])) ∨
    (∃ (L : List ℕ) (π : FoamPiece) (M : List ℕ) (w : Vertex) (R : List ℕ),
      let pIn := L.length + π.source.length + M.length
      let pOut := L.length + (stateAfter n π.bottom π.source).length + M.length
      o = some (L ++ π.source ++ M ++ w.input ++ R) ∧
      x = w.step pOut :: π.bottom.map (WebStep.shift L.length) ∧
      y = π.top.map (WebStep.shift L.length) ++ [w.step pIn] ∧
      ρ = FreeAlgebra.ι k ([w.step pOut], (⟨L, π, M ++ w.input ++ R⟩ : FoamGen), []) *
            slideRightVertex k n L M w R π.top π.source -
          slideRightVertex k n L M w R π.bottom π.source *
            FreeAlgebra.ι k ([], (⟨L, π, M ++ w.output ++ R⟩ : FoamGen), [w.step pIn])) ∨
    (∃ L a b c R, o = some (eraseZeros (L ++ [a, b, c] ++ R)) ∧
      (x = mergeRight L a b c ∧ y = mergeLeft L a b c ∧
          ρ = mergeAssoc k L a b c R - mergeAssocAlt k L a b c R ∨
        x = mergeLeft L a b c ∧ y = mergeRight L a b c ∧
          ρ = mergeCoassoc k L a b c R - mergeCoassocAlt k L a b c R))}

/-- The local relations of seam crossings: the two Matveev–Piergallini relations. -/
noncomputable def seamRel (o : Option (List ℕ)) (x y : List WebStep) : Set (FoamCell k) :=
  {ρ |
    ∃ L a b c R, o = some (eraseZeros (L ++ [a, b, c] ++ R)) ∧
      (x = mergeRight L a b c ∧ y = mergeRight L a b c ∧
          ρ = mergeAssoc k L a b c R * mergeCoassoc k L a b c R - 1 ∨
        x = mergeLeft L a b c ∧ y = mergeLeft L a b c ∧
          ρ = mergeCoassoc k L a b c R * mergeAssoc k L a b c R - 1)}

/-- The two thick nilHecke relations: `nH3`, by which the identity of a digon is the sum over the
partitions `α` of the box of `(-1)^|α̂|` times the foam that closes the lower digon, decorated
by `π_α` on its front facet, and opens the upper one, decorated by `π_α̂` on its back facet, where
`α̂` is the dual of the complementary partition; and `nH2`, by which the two ways of reordering
the merges of four strands agree.

See more: queffelec-rose-athfraksl-n-foam p.71
See more: queffelec-rose-athfraksl-n-foam p.72
See more: queffelec-rose-athfraksl-n-foam p.73
Convention: no `n`: `foamRel` kills labels above `n`; left factor is bottom foam; the second digon label is in front, so `π_α` is bottom front, `π_α̂` top back; Schur functions go by columns, those of `α̂` being rows of `α`'s complement; `nH2` equates seam crossings, webs read with the source on the right. -/
noncomputable def nilHeckeFoamRel (o : Option (List ℕ)) (x y : List WebStep) :
    Set (FoamCell k) :=
  {ρ |
    (∃ L a b R, o = some (eraseZeros (L ++ [a + b] ++ R)) ∧
      x = mergeWord L a b ++ splitWord L a b ∧ y = mergeWord L a b ++ splitWord L a b ∧
      ρ = 1 - boxSum k b a fun P Q =>
        let bottomFrontDecoration :=
          whisk k (mergeWord L a b) (splitWord L a b) (facetDecor k (L ++ [a]) b R P)
        let topBackDecoration :=
          whisk k (mergeWord L a b) (splitWord L a b) (facetDecor k L a (b :: R) Q)
        bottomFrontDecoration * placed k [] L (.cap a b) R [] * placed k [] L (.cup a b) R [] *
          topBackDecoration) ∨
    (∃ L a b c d R, o = some (eraseZeros (L ++ [a, b, c, d] ++ R)) ∧
      x = mergeRight L a b (c + d) ++ mergeWord (L ++ [a, b]) c d ∧
      y = mergeLeft L (a + b) c d ++ mergeWord L a b ∧
      ρ = whisk k [] (mergeWord (L ++ [a, b]) c d) (mergeAssoc k L a b (c + d) R) *
            placed k (mergeWord L (a + b) (c + d)) L
              (.interchange (.merge a b) [] (.merge c d)) R [] *
            whisk k [] (mergeWord L a b) (mergeAssoc k L (a + b) c d R) -
          whisk k (mergeWord L a (b + c + d)) [] (mergeAssoc k (L ++ [a]) b c d R) *
            whisk k [] (mergeWord (L ++ [a]) b c) (mergeAssoc k L a (b + c) d R) *
            whisk k (mergeWord L (a + b + c) d) [] (mergeAssoc k L a b c (d :: R)))}

/-- The local relations of decorated facets, in the order of the source: `0` is dot migration,
`1` the two blister relations and `2` the thick nilHecke relations. -/
noncomputable def facetRel (o : Option (List ℕ)) (x y : List WebStep) :
    Fin 3 → Set (FoamCell k)
  | 0 => {ρ |
    ∃ L a b R, ∃ j : Fin (a + b), o = some (eraseZeros (L ++ [a + b] ++ R)) ∧
      x = splitWord L a b ∧ y = splitWord L a b ∧
      ρ = whisk k (splitWord L a b) [] (facetDecor k L (a + b) R (MvPolynomial.X j)) -
        ∑ i ∈ Finset.range ((j : ℕ) + 2),
          whisk k [] (splitWord L a b)
            (facetDecor k L a (b :: R) (elemSymm k a i) *
              facetDecor k (L ++ [a]) b R (elemSymm k b ((j : ℕ) + 1 - (i : ℤ))))}
  | 1 => {ρ |
    (∃ L b R, ∃ α : Fin (b + 1) → ℕ, Antitone α ∧
      o = some (eraseZeros (L ++ [b + 1] ++ R)) ∧ x = [] ∧ y = [] ∧
      ρ = facetDecor k L (b + 1) R (columnSchur k (b + 1) (colLengths α (α 0))) -
        placed k [] L (.cup b 1) R [] *
          whisk k (mergeWord L b 1) (splitWord L b 1)
            (facetDecor k (L ++ [b]) 1 R (MvPolynomial.X 0 ^ (b + α 0)) *
              facetDecor k L b (1 :: R) (columnSchur k b (colLengths (Fin.tail α) (α 0)))) *
          placed k [] L (.cap b 1) R []) ∨
    (∃ L a b R, ∃ (f : MvPolynomial (Fin a) k) (g : MvPolynomial (Fin b) k),
      (∃ d, f = MvPolynomial.monomial d 1) ∧ (∃ d, g = MvPolynomial.monomial d 1) ∧
      o = some (eraseZeros (L ++ [a + b] ++ R)) ∧ x = [] ∧ y = [] ∧
      ρ = placed k [] L (.cup b a) R [] *
            whisk k (mergeWord L b a) (splitWord L b a)
              (facetDecor k L b (a :: R) g * facetDecor k (L ++ [b]) a R f) *
            placed k [] L (.cap b a) R [] -
          ((-1 : k) ^ (a * b)) •
            (placed k [] L (.cup a b) R [] *
              whisk k (mergeWord L a b) (splitWord L a b)
                (facetDecor k L a (b :: R) f * facetDecor k (L ++ [a]) b R g) *
              placed k [] L (.cap a b) R []))}
  | 2 => nilHeckeFoamRel k o x y

/-- The relations of decorations: dot migration and the two blister relations. In a blister
the second label is the facet in front. The decomposition of the identity of a digon is a thick
nilHecke relation (`FoamCat.nilHeckeFoamRel`).

See more: queffelec-rose-athfraksl-n-foam p.69
See more: queffelec-rose-athfraksl-n-foam p.70
Convention: dot migration is imposed at splits (merges follow by seam isotopies), on elementary symmetric functions (they suffice, as decorations multiply); the second blister relation on monomials, its sides being linear in both decorations; front is right. -/
noncomputable def decorationRel (o : Option (List ℕ)) (x y : List WebStep) :
    Set (FoamCell k) :=
  facetRel k o x y 0 ∪ facetRel k o x y 1

/-- The right side of the relations `R2KLR`: on the web `W` from the points `b`, `a` to the
points `c`, `d`, the sum of `(-1)^|α̂|` times `π_α` on the incoming `a` and `π_α̂` on the
outgoing `c`. -/
noncomputable def squareSum (L : List ℕ) (a b c d : ℕ) (R : List ℕ) (W : List WebStep) :
    FoamCell k :=
  boxSum k a c fun P Q =>
    whisk k W [] (facetDecor k (L ++ [b]) a R P) * whisk k [] W (facetDecor k L c (d :: R) Q)

/-- The first term of the relation `R3KLR1` on the points `e + 1`, `1`; it is zero when its
label `e + 2` is above `n`. -/
noncomputable def tripleFirstA (L : List ℕ) (e : ℕ) (R : List ℕ) : FoamCell k :=
  if e + 2 ≤ n then
    whisk k (mergeWord L 1 1 ++ splitWord (L ++ [1]) 1 e) [] (squareToI k L 1 1 e R) *
      placed k (mergeWord L 1 1) L (.coassoc 1 1 e) R (mergeWord L (e + 1) 1) *
      placed k [] L (.cap 1 1) (e :: R) (splitWord L 2 e ++ mergeWord L (e + 1) 1) *
      placed k [] L (.cup 1 1) (e :: R) (splitWord L 2 e ++ mergeWord L (e + 1) 1) *
      placed k (mergeWord L 1 1) L (.assoc 1 1 e) R (mergeWord L (e + 1) 1) *
      whisk k (mergeWord L 1 1 ++ splitWord (L ++ [1]) 1 e) [] (squareToN k L 1 1 e R)
  else 0

/-- The second term of the relation `R3KLR1` on the points `e + 1`, `1`; it is zero when its
label `e - 1` is negative. -/
noncomputable def tripleSecondA (L : List ℕ) (e : ℕ) (R : List ℕ) : FoamCell k :=
  match e with
  | 0 => 0
  | f + 1 =>
    whisk k (mergeWord L 1 1) (splitWord L 1 (f + 1)) (squareToN k (L ++ [1]) 1 1 f R) *
      placed k (mergeWord L 1 1 ++ mergeWord (L ++ [1, 1]) f 1) L (.coassoc 1 1 f) (1 :: R) [] *
      placed k (mergeWord L 1 1) L (.interchangeInv (.split 1 1) [] (.merge f 1)) R
        (splitWord L 2 f) *
      placed k [] L (.cap 1 1) ((f + 1) :: R) (mergeWord (L ++ [2]) f 1 ++ splitWord L 2 f) *
      placed k [] L (.cup 1 1) ((f + 1) :: R) (mergeWord (L ++ [2]) f 1 ++ splitWord L 2 f) *
      placed k (mergeWord L 1 1) L (.interchange (.split 1 1) [] (.merge f 1)) R
        (splitWord L 2 f) *
      placed k (mergeWord L 1 1 ++ mergeWord (L ++ [1, 1]) f 1) L (.assoc 1 1 f) (1 :: R) [] *
      whisk k (mergeWord L 1 1) (splitWord L 1 (f + 1)) (squareToI k (L ++ [1]) 1 1 f R)

/-- The first term of the relation `R3KLR2` on the points `e`, `2`; it is zero when its label
`e + 2` is above `n`. -/
noncomputable def tripleFirstB (L : List ℕ) (e : ℕ) (R : List ℕ) : FoamCell k :=
  if e + 2 ≤ n then
    whisk k [] (mergeWord L e 1 ++ splitWord (L ++ [e]) 1 1) (squareToI k L 1 1 e R) *
      whisk k (splitWord L 1 (e + 1)) (splitWord (L ++ [e]) 1 1) (mergeCoassoc k L e 1 1 R) *
      placed k (splitWord L 1 (e + 1) ++ mergeWord L e 2) (L ++ [e]) (.cap 1 1) R [] *
      placed k (splitWord L 1 (e + 1) ++ mergeWord L e 2) (L ++ [e]) (.cup 1 1) R [] *
      whisk k (splitWord L 1 (e + 1)) (splitWord (L ++ [e]) 1 1) (mergeAssoc k L e 1 1 R) *
      whisk k [] (mergeWord L e 1 ++ splitWord (L ++ [e]) 1 1) (squareToN k L 1 1 e R)
  else 0

/-- The second term of the relation `R3KLR2` on the points `e`, `2`; it is zero when its label
`e - 1` is negative. -/
noncomputable def tripleSecondB (L : List ℕ) (e : ℕ) (R : List ℕ) : FoamCell k :=
  match e with
  | 0 => 0
  | f + 1 =>
    whisk k (mergeWord (L ++ [1]) (f + 1) 1) (splitWord (L ++ [f + 1]) 1 1)
        (squareToN k L 1 1 f (1 :: R)) *
      whisk k [] (splitWord L 1 f ++ splitWord (L ++ [f + 1]) 1 1)
        (mergeCoassoc k (L ++ [1]) f 1 1 R) *
      placed k (mergeWord (L ++ [1]) f 2 ++ mergeWord (L ++ [1, f]) 1 1) L
        (.interchange (.split 1 f) [] (.split 1 1)) R [] *
      placed k (mergeWord (L ++ [1]) f 2) (L ++ [1, f]) (.cap 1 1) R (splitWord L 1 f) *
      placed k (mergeWord (L ++ [1]) f 2) (L ++ [1, f]) (.cup 1 1) R (splitWord L 1 f) *
      placed k (mergeWord (L ++ [1]) f 2 ++ mergeWord (L ++ [1, f]) 1 1) L
        (.interchangeInv (.split 1 f) [] (.split 1 1)) R [] *
      whisk k [] (splitWord L 1 f ++ splitWord (L ++ [f + 1]) 1 1)
        (mergeAssoc k (L ++ [1]) f 1 1 R) *
      whisk k (mergeWord (L ++ [1]) (f + 1) 1) (splitWord (L ++ [f + 1]) 1 1)
        (squareToI k L 1 1 f (1 :: R))

/-- The KLR relations `R2KLR1`, `R2KLR2`, `R3KLR1` and `R3KLR2`.

See more: queffelec-rose-athfraksl-n-foam p.74
See more: queffelec-rose-athfraksl-n-foam p.75
See more: queffelec-rose-athfraksl-n-foam p.76
Convention: a relation is imposed on a web `x` with its labels in `{0, …, n}` only (other webs are zero); a term passing a web with a label outside is written `0`, as the source reads it; products are vertical composites and `1` is the identity of `x`. -/
noncomputable def klrFoamRel (o : Option (List ℕ)) (x y : List WebStep) : Set (FoamCell k) :=
  {ρ | wordAct (webAct n) x o ≠ none ∧ (
    (∃ L a c e R, 0 < a ∧ 0 < c ∧ o = some (eraseZeros (L ++ [c + e, a] ++ R)) ∧
      x = squareI L a c e ∧ y = squareI L a c e ∧
      ρ = squareToN k L a c e R * squareToI k L a c e R -
        squareSum k L a (c + e) c (a + e) R (squareI L a c e)) ∨
    (∃ L a b c d R, 0 < a ∧ b < c ∧ a + b = c + d ∧
      o = some (eraseZeros (L ++ [b, a] ++ R)) ∧
      x = splitWord L c d ++ mergeWord L b a ∧ y = splitWord L c d ++ mergeWord L b a ∧
      ρ = squareSum k L a b c d R (splitWord L c d ++ mergeWord L b a)) ∨
    (∃ L a c e R, 0 < a ∧ 0 < c ∧ o = some (eraseZeros (L ++ [c + e, a] ++ R)) ∧
      x = squareN L a c e ∧ y = squareN L a c e ∧
      ρ = (if a + c + e ≤ n then squareToI k L a c e R * squareToN k L a c e R else 0) -
        squareSum k L a (c + e) c (a + e) R (squareN L a c e)) ∨
    (∃ L e R, o = some (eraseZeros (L ++ [e + 1, 1] ++ R)) ∧
      x = mergeWord L 1 1 ++ splitWord (L ++ [1]) 1 e ++ mergeWord (L ++ [1]) e 1 ++
        splitWord L 1 e ∧ y = x ∧
      ρ = tripleFirstA k n L e R - tripleSecondA k L e R - 1) ∨
    (∃ L e R, o = some (eraseZeros (L ++ [e, 2] ++ R)) ∧
      x = mergeWord (L ++ [1]) e 1 ++ splitWord L 1 e ++ mergeWord L e 1 ++
        splitWord (L ++ [e]) 1 1 ∧ y = x ∧
      ρ = tripleFirstB k n L e R - tripleSecondB k L e R - 1))}

/-- The four pitchfork relations. -/
noncomputable def pitchforkRel (o : Option (List ℕ)) (x y : List WebStep) : Set (FoamCell k) :=
  {ρ |
    (∃ L a b d e R, o = some (eraseZeros (L ++ [d + e, b, a] ++ R)) ∧
      let lower := mergeWord (L ++ [d]) e (a + b) ++ mergeWord (L ++ [d, e]) b a ++ splitWord L d e
      let upper := splitWord L d (a + b + e) ++ mergeWord L (d + e + b) a ++ mergeWord L (d + e) b
      (x = lower ∧ y = upper ∧
        ρ = whisk k [] (splitWord L d e) (mergeAssoc k (L ++ [d]) e b a R) *
              whisk k (mergeWord (L ++ [d]) (e + b) a) [] (squareToI k L b d e (a :: R)) *
              whisk k [] (mergeWord L (d + e) b) (squareToI k L a d (e + b) R) -
            placed k (mergeWord (L ++ [d]) e (a + b)) L
              (.interchangeInv (.split d e) [] (.merge b a)) R [] *
              whisk k [] (mergeWord (L ++ [d + e]) b a) (squareToI k L (a + b) d e R) *
              whisk k (splitWord L d (a + b + e)) [] (mergeAssoc k L (d + e) b a R)) ∨
      (x = upper ∧ y = lower ∧
        ρ = whisk k [] (mergeWord L (d + e) b) (squareToN k L a d (e + b) R) *
              whisk k (mergeWord (L ++ [d]) (e + b) a) [] (squareToN k L b d e (a :: R)) *
              whisk k [] (splitWord L d e) (mergeCoassoc k (L ++ [d]) e b a R) -
            whisk k (splitWord L d (a + b + e)) [] (mergeCoassoc k L (d + e) b a R) *
              whisk k [] (mergeWord (L ++ [d + e]) b a) (squareToN k L (a + b) d e R) *
              placed k (mergeWord (L ++ [d]) e (a + b)) L
                (.interchange (.split d e) [] (.merge b a)) R [])) ∨
    (∃ L a b e d R, o = some (eraseZeros (L ++ [a + b + e, d] ++ R)) ∧
      let lower := mergeWord (L ++ [a, b]) e d ++ splitWord L a b ++ splitWord L (a + b) e
      let upper := splitWord (L ++ [a]) b (e + d) ++ splitWord L a (b + e + d) ++
        mergeWord L (a + b + e) d
      (x = lower ∧ y = upper ∧
        ρ = placed k (mergeWord (L ++ [a, b]) e d) L (.assoc a b e) (d :: R) [] *
              whisk k [] (splitWord L a (b + e)) (squareToI k (L ++ [a]) d b e R) *
              whisk k (splitWord (L ++ [a]) b (e + d)) [] (squareToI k L d a (b + e) R) -
            placed k [] L (.interchangeInv (.split a b) [] (.merge e d)) R
              (splitWord L (a + b) e) *
              whisk k (splitWord L a b) [] (squareToI k L d (a + b) e R) *
              placed k [] L (.assoc a b (e + d)) R (mergeWord L (a + b + e) d)) ∨
      (x = upper ∧ y = lower ∧
        ρ = whisk k (splitWord (L ++ [a]) b (e + d)) [] (squareToN k L d a (b + e) R) *
              whisk k [] (splitWord L a (b + e)) (squareToN k (L ++ [a]) d b e R) *
              placed k (mergeWord (L ++ [a, b]) e d) L (.coassoc a b e) (d :: R) [] -
            placed k [] L (.coassoc a b (e + d)) R (mergeWord L (a + b + e) d) *
              whisk k (splitWord L a b) [] (squareToN k L d (a + b) e R) *
              placed k [] L (.interchange (.split a b) [] (.merge e d)) R
                (splitWord L (a + b) e)))}

/-- The relations of the `sl_n` foam 2-category of Queffelec and Rose, as a relation datum:
isotopy, the Matveev–Piergallini relations, dot migration, the blister and nilHecke relations,
the KLR relations and the pitchfork relations; and a web through the zero object is zero.  An
object of the foam 2-category enters as `eraseObject` of it, so the local relations, written at
`eraseZeros …`, hold at every object, and a list with a `0` is never a source.

See more: queffelec-rose-athfraksl-n-foam p.59
See more: queffelec-rose-athfraksl-n-foam p.66
See more: queffelec-rose-athfraksl-n-foam p.85
Convention: `o` is a source with its zeros erased (`eraseObject`), or `none`, the zero object; only members among the foams from `x` to `y` out of `o` count; a term with a label outside `{0, …, n}` is zero; exchanging heights is the interchange law of `PresentedBicategory`, completing isotopy. -/
def foamRel (o : Option (List ℕ)) (x y : List WebStep) : Set (FoamCell k) :=
  {ρ | wordAct (webAct n) x o = none ∧ x = y ∧ ρ = 1} ∪ isotopyRel k n o x y ∪ seamRel k o x y ∪
    (decorationRel k o x y ∪ nilHeckeFoamRel k o x y) ∪ klrFoamRel k n o x y ∪
      pitchforkRel k o x y

/-- The relations of the 2-category `nFoam•` used for link homology: those of `foamRel` and
the vanishing of a `1`-facet with `n` dots.

See more: queffelec-rose-athfraksl-n-foam p.177 -/
def bulletFoamRel (o : Option (List ℕ)) (x y : List WebStep) : Set (FoamCell k) :=
  foamRel k n o x y ∪
    {ρ | ∃ L R, o = some (eraseZeros (L ++ [1] ++ R)) ∧ x = [] ∧ y = [] ∧
      ρ = pieceCell k L (.dot 1 0) R ^ n}

end FoamCat
