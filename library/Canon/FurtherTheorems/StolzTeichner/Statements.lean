/-
Concordance classes of field theories of dimension 0|1 as groups, and their products.
-/
import Canon.FurtherTheorems.DeRhamCup
import Canon.FurtherTheorems.StolzTeichner
import Canon.FurtherTheorems.StolzTeichner.TopologicalTheory

/-!
# The groups of concordance classes of `0|1`-dimensional field theories

The theorem of Hohnhold, Kreck, Stolz and Teichner that the concordance classes of field theories of
dimension `0|1` over a manifold form groups, which are its de Rham cohomology in some degrees, and
that the tensor product of theories is the cup product.
-/

open DirectSum Supermanifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u uE uH

namespace FurtherTheorems.StolzTeichner

/-- **Concordance classes of field theories are de Rham cohomology, with sums and products.**  Let
`X` be a smooth manifold.  For every integer `n` the concordance classes of `0|1`-dimensional
Euclidean field theories of degree `n` over `X` form an abelian group under the sum of theories, and
this group is isomorphic to the de Rham cohomology of `X` in the even degrees, if `n` is even, or in
the odd degrees, if `n` is odd.  The classes of topological field theories of degree `n` form a
group that is isomorphic to the cohomology in degree `n`, which is zero if `n` is negative.  The
isomorphisms for the different `n` can be chosen so that the tensor product of theories corresponds
to the cup product.

Catalogue: qt-thm-w-part-stolz-teichner-conjecture-1 -/
theorem exists_addCommGroup_addEquiv_cup
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (X : Type u) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    [SecondCountableTopology X] :
    (∃ _ : ∀ n : ℤ, AddCommGroup
        (Quot (EuclideanFieldTheory.IsConcordant (n := n) (I := I) (X := X))),
      (∀ (n : ℤ) (Φ Ψ : EuclideanFieldTheory n I X),
        (Quot.mk _ Φ + Quot.mk _ Ψ : Quot (EuclideanFieldTheory.IsConcordant (n := n))) =
          Quot.mk _ (sum Φ Ψ)) ∧
      ∃ e : ∀ n : ℤ, Quot (EuclideanFieldTheory.IsConcordant (n := n) (I := I) (X := X)) ≃+
          ⨁ q : {q : ℕ // Even ((q : ℤ) - n)}, Manifold.deRhamCohomology I X q,
        ∀ (m n : ℤ) (Φ : EuclideanFieldTheory m I X) (Ψ : EuclideanFieldTheory n I X),
          e (m + n) (Quot.mk _ (tensorProduct Φ Ψ)) =
            DeRhamCup.cup I X (fun p q hp hq => by
              push_cast; rw [add_sub_add_comm]; exact hp.add hq)
              (e m (Quot.mk _ Φ)) (e n (Quot.mk _ Ψ))) ∧
    ∃ _ : ∀ n : ℤ, AddCommGroup (Quot (TopologicalTheory.IsConcordant (n := n) (I := I) (X := X))),
      (∀ (n : ℤ) (Φ Ψ : TopologicalTheory n I X), ∃ Θ : TopologicalTheory n I X,
        Θ.toEuclideanFieldTheory = sum Φ.toEuclideanFieldTheory Ψ.toEuclideanFieldTheory ∧
          (Quot.mk _ Φ + Quot.mk _ Ψ : Quot (TopologicalTheory.IsConcordant (n := n))) =
            Quot.mk _ Θ) ∧
      ∃ e : ∀ n : ℤ, Quot (TopologicalTheory.IsConcordant (n := n) (I := I) (X := X)) ≃+
          ⨁ q : {q : ℕ // (q : ℤ) = n}, Manifold.deRhamCohomology I X q,
        ∀ (m n : ℤ) (Φ : TopologicalTheory m I X) (Ψ : TopologicalTheory n I X),
          ∃ Θ : TopologicalTheory (m + n) I X,
            Θ.toEuclideanFieldTheory =
              tensorProduct Φ.toEuclideanFieldTheory Ψ.toEuclideanFieldTheory ∧
            e (m + n) (Quot.mk _ Θ) = DeRhamCup.cup I X (fun p q hp hq => by push_cast; rw [hp, hq])
              (e m (Quot.mk _ Φ)) (e n (Quot.mk _ Ψ)) :=
  sorry

end FurtherTheorems.StolzTeichner
