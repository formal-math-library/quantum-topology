import Canon.KhovanovRozansky.Crossing
import Canon.Lemmas.KhovanovRozansky.Marking
import Canon.MatrixFactorization.Complex
import Canon.MatrixFactorization.Functors
import Canon.MatrixFactorization.Restrict
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.Additive

/-!
# The complex of factorizations of a marked tangle diagram

Khovanov and Rozansky attach to a marked oriented tangle diagram `D` the tensor product `C(D)` of
the complexes of its crossings, of the factorizations of its arcs and of one copy of `A⟨1⟩` for
every closed component without crossings and without marks.  Seen over the polynomial ring in the
end points of the diagram, it is a complex of graded factorizations of the potential
`w = ∑ ± xᵢⁿ⁺¹`, the sum over the end points.

## Main definitions

* `KhovanovRozansky.boundaryPotential`: the potential `w`.
* `KhovanovRozansky.complex`: the complex `C(D)`, a cochain complex in the homotopy category of
  graded factorizations of `w`.

The parts of the construction are in the namespace `KhovanovRozansky.complex`: the sign
`complex.isPositive` of a crossing and the marks `complex.crossingMarks` next to it, the list
`complex.pieces` of tensor factors, their tensor product `complex.Piece.tensorList`, and the
complex `complex.strict` before the passage to homotopy classes of maps.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {a b : ℕ}

/-- The potential `w = ∑ ± xᵢⁿ⁺¹` of a tangle diagram with end points `ι`, the sign of the end
point `i` being `-` if `ε i` is true, that is, if the strand starts at `i` and so is directed
inward there, and `+` if the strand ends at `i` and is directed outward.  These are the signs of
the potential of a planar graph, so that an arc from the mark `j` to the mark `i` has the
potential `xᵢⁿ⁺¹ - xⱼⁿ⁺¹`. -/
noncomputable def boundaryPotential {ι : Type} [Fintype ι] (n : ℕ) (ε : ι → Bool) :
    MvPolynomial ι ℚ :=
  ∑ i, (if ε i = true then -1 else 1) * MvPolynomial.X i ^ (n + 1)

namespace complex

/-- Whether a crossing of an oriented diagram is positive in the convention of Khovanov and
Rozansky: seen with both strands pointing upwards, the strand from the lower left to the upper
right passes behind the other one, that is, the local writhe is `-1`.  This is the choice under
which the homology for `n = 2` satisfies `H₂^{i,j}(L) ≅ H^{i,-j}(L!)`, as the source says on
page 11: in the Khovanov homology `H` a right-handed crossing lives in the cohomological degrees
`0` and `1`, so for `L` it is the left-handed one that does. -/
def isPositive (D : TangleB.PD a b) (o : D.Orientation) (c : D.Crossing) : Bool :=
  !D.isOver (c, outIndex o c)

/-- A cochain complex of graded factorizations over the variables `ι`, together with its
potential. -/
abbrev Piece (ι : Type) (n : ℕ) : Type 1 :=
  Σ w : MvPolynomial ι ℚ, CochainComplex (GradedFactorization ι n w) ℤ

namespace Piece

variable {ι : Type} {n : ℕ}

/-- A graded factorization as a complex concentrated in cohomological degree `0`. -/
noncomputable def ofFactorization {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w) :
    Piece ι n :=
  ⟨w, (HomologicalComplex.single (GradedFactorization ι n w) (ComplexShape.up ℤ) 0).obj M⟩

/-- The polynomial ring, in even parity and degree `0`, as a factorization of the zero potential
placed in cohomological degree `0`: the unit for the tensor product. -/
noncomputable def unit (ι : Type) (n : ℕ) : Piece ι n :=
  ofFactorization (GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) fun _ => 0)

/-- The tensor product of two complexes of graded factorizations, with the sum of their
potentials. -/
noncomputable def tensor (P Q : Piece ι n) : Piece ι n :=
  ⟨P.1 + Q.1, tensorComplex P.2 Q.2⟩

/-- The tensor product of a list of complexes of graded factorizations, bracketed to the right;
the empty product is the unit. -/
noncomputable def tensorList : List (Piece ι n) → Piece ι n
  | [] => unit ι n
  | [P] => P
  | P :: Q :: l => P.tensor (tensorList (Q :: l))

/-- The potential of a tensor product of a list of complexes is the sum of their potentials. -/
theorem tensorList_fst : ∀ l : List (Piece ι n), (tensorList l).1 = (l.map Sigma.fst).sum
  | [] => rfl
  | [P] => by simp [tensorList]
  | P :: Q :: l => by
    have ih := tensorList_fst (Q :: l)
    simp only [tensorList, tensor, ih, List.map_cons, List.sum_cons]

end Piece

/-- The four marks `(x₁, x₂, x₃, x₄)` next to the crossing `c` of a marked oriented diagram, seen
with both strands pointing upwards: `x₁` on the upper left and `x₂` on the upper right outgoing
strand, `x₃` on the lower right and `x₄` on the lower left incoming strand. -/
def crossingMarks (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D) (c : D.Crossing) :
    m.Mark o × m.Mark o × m.Mark o × m.Mark o :=
  (m.nearMark o (Sum.inl (c, outIndex o c + 1)), m.nearMark o (Sum.inl (c, outIndex o c)),
    m.nearMark o (Sum.inl (c, outIndex o c + 3)), m.nearMark o (Sum.inl (c, outIndex o c + 2)))

/-- The complex of the crossing `c` of a marked oriented diagram: the complex of a positive or
negative crossing at the four marks `x₁`, `x₂`, `x₃`, `x₄` next to `c`. -/
noncomputable def crossingPiece (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (c : D.Crossing) : Piece (m.Mark o) n :=
  ⟨_, crossingComplexB n (isPositive D o c) (crossingMarks D o m c).1 (crossingMarks D o m c).2.1
    (crossingMarks D o m c).2.2.1 (crossingMarks D o m c).2.2.2⟩

/-- The tensor factors of the complex of a marked oriented diagram: the complexes of the
crossings, the factorization `L^i_j` for every arc from a mark `j` to a mark `i`, and one copy of
`A⟨1⟩` for every closed component without crossings and without marks. -/
noncomputable def pieces (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D) :
    List (Piece (m.Mark o) n) :=
  List.ofFn (crossingPiece n D o m) ++
    (m.arcs o).map (fun p => Piece.ofFactorization (arcFactorizationB n p.2 p.1)) ++
    m.marklessLoops.map (fun _ => Piece.ofFactorization (loopFactor (m.Mark o) n))

/-- The potential of the tensor product of all pieces of a marked oriented diagram is
`∑ ± xᵢⁿ⁺¹` over the end points of the diagram: the contributions of the other marks cancel. -/
theorem tensorList_pieces_fst (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    (Piece.tensorList (pieces n D o m)).1
      = MvPolynomial.rename (m.boundaryMark o) (boundaryPotential n ε) := by
  have key := m.sum_crossings_add_sum_arcs o
    (fun i => (MvPolynomial.X i : MvPolynomial (m.Mark o) ℚ) ^ (n + 1))
  rw [Piece.tensorList_fst]
  unfold pieces
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, List.map_ofFn,
    List.sum_ofFn, List.map_map, List.map_map]
  have h0 : (m.marklessLoops.map (Sigma.fst ∘ fun _ =>
      Piece.ofFactorization (loopFactor (m.Mark o) n))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    rfl
  rw [h0, add_zero]
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · unfold boundaryPotential
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hε p, map_mul, map_pow, MvPolynomial.rename_X]
    split_ifs <;> simp

/-- The complex `C(D)` of a marked oriented tangle diagram before the passage to homotopy classes
of maps: the tensor product of all pieces of the diagram, over the polynomial ring in all marks,
seen as a complex of graded factorizations over the polynomial ring in the end points of the
diagram only. -/
noncomputable def strict (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    CochainComplex (GradedFactorization (Fin a ⊕ Fin b) n (boundaryPotential n ε)) ℤ :=
  ((ofEqFunctor (tensorList_pieces_fst n D o m ε hε) ⋙
      restrictFunctor (m.boundaryMark o) (m.boundaryMark_injective o) n
        (boundaryPotential n ε)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (Piece.tensorList (pieces n D o m)).2

end complex

/-- The complex of factorizations `C(D)` of a marked oriented tangle diagram `D`: the tensor
product of the complex `C^p` of every crossing `p`, of the factorization `L^i_j` of every arc from
a mark `j` to a mark `i`, and of one copy of `A⟨1⟩` for every closed component without crossings
and without marks.  The tensor product is taken over the polynomial ring in all marks and then
seen over the polynomial ring in the end points of the diagram, where it is a complex of graded
factorizations of the potential `∑ ± xᵢⁿ⁺¹`; its terms are taken in the homotopy category of
graded factorizations, `hmf_w` being the full subcategory of the factorizations with
finite-dimensional cohomology, a property that every term has
(`complex.finite_cohomology_complex_X`).  The function `ε` tells at which end points the strands
start.

Figure 45, which shows the positive and the negative crossing, is lost.  Two statements of the
source decide it, `H` being Khovanov's homology with right-handed crossings in the degrees `0` and
`1`: `P₂(L)` is the Euler characteristic of `H(L)` (page 2), and `H₂^{i,j}(L) ≅ H^{i,-j}(L!)` for
the mirror image `L!` (page 11).  Both make the crossings with `C(Γ⁰) → C(Γ¹)` in the degrees `0`
and `1` the left-handed ones; with the two kinds exchanged the right sides would be those of `L!`
and of `L`.  `complex.finite_and_finrank_homology_complex_two` is the comparison as printed and
`complex.eulerChar_complex_two_hopf` the Euler characteristic.

See more: khovanov-rozansky-matrix-factorizations-i p.82
See more: khovanov-rozansky-matrix-factorizations-i p.11
See more: bar-natan-khovanov-2002 p.2
Convention: Figure 45 is lost and sources differ. The source's H₂^{i,j}(L) ≅ H^{i,-j}(L!) (p.11) and P₂ = χH (p.2), as we read them, do not hold for writhe +1, so here positive = left-handed (writhe -1), as in Morrison–Walker–Wedrich. n = 0 is allowed; loop marks follow the orientation; values lie in the hmf of all factorizations.
-/
noncomputable def complex (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (ε : Fin a ⊕ Fin b → Bool)
    (hε : ∀ p, o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)) = ε p) :
    CochainComplex (hmfAll (Fin a ⊕ Fin b) n (boundaryPotential n ε)) ℤ :=
  ((toHmfAll (Fin a ⊕ Fin b) n (boundaryPotential n ε)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (complex.strict n D o m ε hε)

end KhovanovRozansky
