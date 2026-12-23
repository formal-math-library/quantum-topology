/-
The statements about Khovanov's arc algebras and tangle complexes.
-/
import Canon.AlgebraicTopology.CohomologyRing
import Canon.Khovanov.ArcAlgebra.CircleTheory
import Canon.Khovanov.ArcAlgebra.Composition
import Canon.Khovanov.ArcAlgebra.Link
import Canon.Khovanov.ArcAlgebra.SpringerFibre
import Canon.Khovanov.KhovanovComplex
import Canon.Khovanov.KhovanovHomology
import Canon.Khovanov.LinkCohomology
import Canon.Tangle.Isotopy
import Canon.Tangle.Presents
import Canon.Tangle.Stacking
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.RingTheory.NonUnitalSubring.Basic

/-!
# Khovanov's functor-valued invariant of tangles: statements

* `KhovanovArc.tangleComplex_invariant`: diagrams of isotopic tangles have homotopy equivalent
  complexes.
* `KhovanovArc.tangleComplex_stack`: stacking of diagrams is the tensor product over the middle
  arc algebra.
* `KhovanovArc.tangleComplex_link`: for a link diagram the complex is Khovanov's complex.
* `KhovanovArc.centre_equiv_cohomology`: the centre of `Hⁿ` is the cohomology ring of the
  `(n, n)` Springer fibre.
-/

open CategoryTheory TangleB RightGradedModuleCat

namespace KhovanovArc

/-- **Diagram independence of the bimodule complex** (Khovanov, Theorem 2): if the oriented codes
`(D₁, o₁)` and `(D₂, o₂)` present isotopic oriented tangles with `2 n` bottom and `2 m` top end
points, then `F(D₁)` and `F(D₂)` are homotopy equivalent as complexes of graded
`Hᵐ`-`Hⁿ`-bimodules.

Catalogue: qt-thm-w-diagram-independence-of-khovanov-s-bimodule-comp

First proved or stated (we believe): Khovanov (2002), A functor-valued invariant of tangles.
See more: khovanov-functor-valued-tangles p.34
Convention: two diagrams of one tangle are codes read off two isotopic representatives in generic position; maps and homotopies in the category of graded bimodules preserve the degree. -/
theorem tangleComplex_invariant {m n a c : ℕ} (T₁ T₂ : TangleB a c) (hT : T₁.IsotopicB T₂)
    (D₁ D₂ : PD (2 * n) (2 * m)) (o₁ : D₁.Orientation) (o₂ : D₂.Orientation)
    (h₁ : D₁.Presents o₁ T₁) (h₂ : D₂.Presents o₂ T₂) :
    Nonempty (HomotopyEquiv (tangleComplex D₁ o₁) (tangleComplex D₂ o₂)) := sorry

/-- **Composition of tangles is the tensor product over the arc algebra** (Khovanov,
Proposition 13): for oriented codes `D₂` and `D₁` whose orientations agree in the middle,
`F(D₂) ⊗ F(D₁)` over `Hᵐ` is isomorphic to `F(D₂ D₁)` by the canonical isomorphism, the one that
is on every summand the contraction `ψ` with its sign (`KhovanovArc.IsContraction`);
consequently the complex of a composite of tangles is homotopy equivalent to
the tensor product of the complexes of the two tangles.

Catalogue: qt-thm-w-khovanov-s-tangle-complex-turns-composition-of-t

First proved or stated (we believe): Khovanov (2002), A functor-valued invariant of tangles.
See more: khovanov-functor-valued-tangles p.35
Convention: `canonical` is read as agreeing with the contraction on every summand, as in the source's proof. -/
theorem tangleComplex_stack {k m n : ℕ} :
    (∀ (D₂ : PD (2 * m) (2 * k)) (D₁ : PD (2 * n) (2 * m)) (o₂ : D₂.Orientation)
        (o₁ : D₁.Orientation)
        (h : ∀ j : Fin (2 * m),
          o₂.out (Sum.inr (α := Fin D₂.numCrossings × ZMod 4) (Sum.inl j)) =
            !o₁.out (Sum.inr (α := Fin D₁.numCrossings × ZMod 4) (Sum.inr j))),
      ∃ e : GradedBimodule.tensorComplex (tangleComplex D₂ o₂) (tangleComplex D₁ o₁) ≅
          tangleComplex (D₂.stack D₁) (o₂.stack o₁ h), IsContraction h e.hom) ∧
    ∀ {a₂ c₂ a₁ c₁ a c : ℕ} (T₂ T₂' : TangleB a₂ c₂) (T₁ T₁' : TangleB a₁ c₁)
      (T T' : TangleB a c), IsStacking T₂ T₁ T → T₂.IsotopicB T₂' → T₁.IsotopicB T₁' →
      T.IsotopicB T' →
      ∀ (D₂ : PD (2 * m) (2 * k)) (D₁ : PD (2 * n) (2 * m)) (D : PD (2 * n) (2 * k))
        (o₂ : D₂.Orientation) (o₁ : D₁.Orientation) (o : D.Orientation),
        D₂.Presents o₂ T₂' → D₁.Presents o₁ T₁' → D.Presents o T' →
        Nonempty (HomotopyEquiv (tangleComplex D o)
          (GradedBimodule.tensorComplex (tangleComplex D₂ o₂) (tangleComplex D₁ o₁))) := sorry

/-- **The complex of a link diagram is the Khovanov complex**: `H⁰` is the ring of integers, all in
degree zero; an oriented link diagram viewed as a tangle diagram without end points has in each
resolution the graded group that the theory `F` of the graded algebra `A` gives to the circles;
its complex is bounded, in every internal degree it is isomorphic to the Khovanov complex, and so
its cohomology is the Khovanov homology of the diagram and of each link with this diagram.

Catalogue: qt-thm-w-khovanov-s-tangle-complex-of-a-link-diagram-is-t

First proved or stated (we believe): Khovanov (2002), A functor-valued invariant of tangles.
See more: khovanov-functor-valued-tangles p.4
Convention: `A`, `F` and the bimodules of the resolutions are graded as in the tangle paper, `deg 1 = -1`; the grading of link homology, `deg 1 = 1` and `deg X = -1`, is its negative, so `KhovanovArc.linkTangleComplex` in degree `j` is the part of internal degree `-j`. -/
theorem tangleComplex_link :
    (Nonempty (ArcAlgebra 0 ≃+* ℤ) ∧ ∀ x : ArcAlgebra 0, x ∈ ArcAlgebra.grading 0 0) ∧
    ∀ (D : Diagram.PD) (o : D.Orientation),
      (∀ (s : Fin (linkTangle D).numCrossings → Bool) (a c : Matching 0),
        ∃ e : (resolutionBimodule (linkTangle D) s).carrier ≃+
            (FurtherTheory.CircleTheory.space (Circle (linkTangle D) s a c)).carrier,
          ∀ (z : ℤ) (x : (resolutionBimodule (linkTangle D) s).carrier),
            x ∈ (resolutionBimodule (linkTangle D) s).deg z ↔
              e x ∈ (FurtherTheory.CircleTheory.space (Circle (linkTangle D) s a c)).part z) ∧
      (∃ N : ℕ, ∀ i : ℤ, (N : ℤ) < |i| →
        Limits.IsZero ((tangleComplex (linkTangle D) (linkTangleOrientation o)).X i)) ∧
      ∀ j : ℤ, Nonempty (linkTangleComplex D o j ≅ KhovanovB.khovanovComplex D o j) ∧
        ∀ i : ℤ, Nonempty ((linkTangleComplex D o j).homology i ≃+
            KhovanovB.khovanovHomology D o i j) ∧
          ∀ {l : ℕ} (K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
              (EuclideanSpace ℝ (Fin 3)) l), D.IsDiagramOf o K →
            Nonempty ((linkTangleComplex D o j).homology i ≃+ K.khovanovCohomology i j) := sorry

/-- **The centre of the arc algebra** (Khovanov): for every `n` the centre of `Hⁿ` is isomorphic
as a graded ring to the integral cohomology ring of the `(n, n)` Springer fibre: the central
elements of degree `k` correspond exactly to the classes concentrated in cohomological degree `k`.

Catalogue: qt-thm-w-centre-of-khovanov-s-arc-algebra-h-n-equals-coho

First proved or stated (we believe): Khovanov (2004), Crossingless matchings and the cohomology of (n,n) Springer varieties.
See more: khovanov-crossingless-matchings-cohomology p.1
Convention: the Springer fibre is that of the standard nilpotent operator with two Jordan blocks of size `n`; cohomology is singular with the cup product. -/
theorem centre_equiv_cohomology (n : ℕ) :
    ∃ e : Subring.center (ArcAlgebra n) ≃+*
        AlgebraicTopology.singularCohomologyRing ℤ
          (Khovanov.SpringerFibre (Khovanov.twoBlockNilpotent n)),
      ∀ (k : ℤ) (x : Subring.center (ArcAlgebra n)),
        (x : ArcAlgebra n) ∈ ArcAlgebra.grading n k ↔
          ∀ i : ℕ, (i : ℤ) ≠ k →
            DirectSum.component ℤ ℕ (fun i => AlgebraicTopology.singularCohomologyB ℤ
              (Khovanov.SpringerFibre (Khovanov.twoBlockNilpotent n)) ℤ i) i (e x) = 0 := sorry

end KhovanovArc
