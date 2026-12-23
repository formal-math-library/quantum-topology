import Canon.FoamCategories.Webster.Decategorification
import Canon.RootSystem.ReducedWord

/-!
# Webster's categorification of Reshetikhin–Turaev invariants: the statement

For a simple Lie algebra, the functors of crossings, cups and caps give every coloured framed
tangle an exact graded functor between the categories `𝒱^λ`, an invariant of isotopy, whose map
on classes is the Reshetikhin–Turaev map for the ribbon element of Snyder and Tingley. For a link
this gives a bigraded homology whose graded Euler characteristic is the invariant of the link.
-/

universe u v

open CategoryTheory MonoidalCategory

open scoped LaurentPolynomial

namespace FoamCat.Webster

open KLR QuantumGroup

/-- Webster, Theorem D, Proposition 8.1, Theorems 8.2 and 8.6, Proposition 8.3 and Theorem A.1.
Let `C` be the Cartan datum of a simple Lie algebra, normalised as such data are, `D` the
determinant of its Cartan matrix, `k` a field, `Q` parameters of the KLR algebras and `w` a
reduced word of the longest element of the Weyl group. The rows of ends carry dominant weights
and directions; their labels are the colours, or the dual weights at downward ends, and `Cat`
of the labels is `𝒱^λ`.

(1) The functor of every diagram of a tangle exists and every such functor is exact and graded.
Every tangle is drawn by a diagram, diagrams of isotopic tangles have isomorphic functors, and the
functor of a diagram isotopic to a stack of two is isomorphic to the composite of their functors.
Tangles up to isotopy are taken in the ribbon graphs over a rigid monoidal category `V` whose
objects are the colours; the relation of isotopy is the same for all such `V`.

(2) There are data `S` of the ribbon element of Snyder and Tingley and a choice `col` of the
modules of the colours, and for all such: each object of `𝒱^λ` has exactly one class in the
tensor product of the modules completed to Laurent series in `q^(-1/D)`, every element is a
class, classes add up on exact triangles, and the functor of a diagram sends an object with
class `x` to an object whose class is the image of `x` under the Reshetikhin–Turaev map.

(3) For a diagram `L` of a link, that is, between empty rows, the spaces `H^(i,j)` of the
cohomology of `Φ(L)(k)` are finite-dimensional, for each `i` almost all of them vanish and for
each `j` too, the sums `∑_i (-1)^i dim H^(i,j)` are the coefficients of `q^(-j/D)` of the
invariant of `L`, and if all colours are minuscule, almost all `H^(i,j)` vanish.

Convention: series in q^(-1/D): with the source's shift [A(i)] = q^i [A], A(i)_n = A_(n+i), classes in C↑ have exponents bounded above (p.33), so degree j counts as q^(-j/D); on invariants, which are Laurent polynomials, the rings agree.
Catalogue: qt-thm-newst-080
First proved or stated (we believe): Webster (2017), Knot invariants and higher representation theory. -/
theorem webster_categorification {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hS : C.IsSimple) (hN : C.IsNormalized) (k : Type v) [Field k]
    (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)]
    (w : List I) (hw : C.IsLongestWord w) (D : ℕ) [NeZero D] (hD : (D : ℤ) = C.index) :
    ((∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool} (T : Diagram r s),
        (∃ Φ, IsDiagramFunctor C D Q w T Φ) ∧
          ∀ Φ, IsDiagramFunctor C D Q w T Φ → IsExactGraded C Q D Φ) ∧
      ∀ (V : Type u) [Category.{u} V] [MonoidalCategory V] [RightRigidCategory V]
        (obj : (I → ℕ) → V), Function.Bijective obj →
        (∀ {n m : ℕ} (r : Fin n → (I → ℕ) × Bool) (s : Fin m → (I → ℕ) × Bool)
            (f : Tangle obj r s), ∃ T : Diagram r s, T.Draws obj f) ∧
        (∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
            (T T' : Diagram r s) Φ Φ', IsDiagramFunctor C D Q w T Φ →
            IsDiagramFunctor C D Q w T' Φ' → T.Isotopic obj T' → Nonempty (Φ ≅ Φ')) ∧
        ∀ {n m p : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
          {t : Fin p → (I → ℕ) × Bool} (T : Diagram r s) (T' : Diagram s t) (U : Diagram r t)
          Φ Φ' Ψ, IsDiagramFunctor C D Q w T Φ → IsDiagramFunctor C D Q w T' Φ' →
          IsDiagramFunctor C D Q w U Ψ → U.Isotopic obj (T.append T') →
          Nonempty (Ψ ≅ Φ ⋙ Φ')) ∧
    (∃ S : STData C hS.1 hN w, Nonempty (Colouring C hS.1 hN S.q w)) ∧
    ∀ (S : STData C hS.1 hN w) (col : Colouring C hS.1 hN S.q w),
      ((∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool),
          (∀ X : Cat C Q D (labels C w r), ∃! x, IsClass Q D col X x) ∧
          (∀ x : Completion col r, ∃ X, IsClass Q D col X x) ∧
          ∀ (X Y Z : Cat C Q D (labels C w r)) (a : X ⟶ Y) (b : Y ⟶ Z)
            (c : Z ⟶ (shiftAll C Q D (labels C w r) 0 1).obj X) x y z,
            IsExactTriangle C Q D a b c → IsClass Q D col X x → IsClass Q D col Y y →
            IsClass Q D col Z z → y = x + z) ∧
        ∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool} (T : Diagram r s)
          Φ, IsDiagramFunctor C D Q w T Φ → ∀ X x, IsClass Q D col X x →
          IsClass Q D col (Φ.obj X) (rtMap col T x)) ∧
      ∀ {r s : Fin 0 → (I → ℕ) × Bool} (L : Diagram r s) Φ (hΦ : IsDiagramFunctor C D Q w L Φ),
        let H (i j : ℤ) := linkHomology C w Q D L hΦ i j
        (∀ i j, Module.Finite k (H i j)) ∧
        (∀ i, {j | ¬Subsingleton (H i j)}.Finite) ∧ (∀ j, {i | ¬Subsingleton (H i j)}.Finite) ∧
        (∀ j, ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (H i j) : ℤ) =
          QSeries.coeff (linkInvariant col L) j) ∧
        (L.IsColouredBy {μ | col.IsMinuscule μ} →
          {p : ℤ × ℤ | ¬Subsingleton (H p.1 p.2)}.Finite) := sorry

end FoamCat.Webster
