import Canon.DerivedGeometry.AlmostFiniteType
import Canon.DerivedGeometry.DG.AlgebraVertex
import Canon.Lemmas.DerivedGeometry.DGExamples.OddClosedGenerator
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteGroups
import Canon.Lemmas.DerivedGeometry.ProperPushforward.AlmostFiniteTypeModels
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.ManyClosedGenerators

/-!
# Checks of animated algebras almost of finite type

* A discrete animated algebra is almost of finite type exactly when its algebra is of finite type:
  polynomials in one variable are, polynomials in infinitely many are not.
* The animated algebra of a closed odd generator is almost of finite type and not discrete.
* The condition on the homotopy group of each positive degree is needed.
* The condition is invariant under equivalences, and for dg algebras it is the usual one on the
  homology.
-/

namespace DerivedGeometry.AlmostFiniteTypeSanity

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

open animatedAlgebras DiscreteValues

variable {k : Type u} [CommRing k]

/-- The discrete animated algebra of an algebra, as a vertex. -/
abbrev discreteVertex (A : CommAlgCat.{u} k) : (animatedAlgebras k) _⦋0⦌ :=
  discreteSimplex (m := op ⦋0⦌) (ComposableArrows.mk₀ A)

/-- The algebra of components of a discrete animated algebra is its algebra. -/
def componentsEquiv (A : CommAlgCat.{u} k) :
    (piZeroChain (discreteVertex A)).obj (0 : Fin 1) ≃ₐ[k] A :=
  CommAlgCat.algEquivOfIso
    ((componentsAlgebraIso (m := op ⦋0⦌) (ComposableArrows.mk₀ A)).app (0 : Fin 1))

/-- A discrete animated algebra is almost of finite type exactly when its algebra is of finite
type. -/
theorem isAlmostFiniteType_discreteVertex (A : CommAlgCat.{u} k) :
    IsAlmostFiniteType (discreteVertex A) ↔ Algebra.FiniteType k A := by
  refine ⟨fun h => h.1.equiv (componentsEquiv A), fun h => ⟨h.equiv (componentsEquiv A).symm, ?_⟩⟩
  intro n
  cases n with
  | zero =>
    exact Module.Finite.equiv
      (zeroGroupEquiv (m := op ⦋0⦌) (ComposableArrows.mk₀ A) (0 : Fin 1)).symm
  | succ n =>
    have := subsingleton_homotopyGroup n (m := op ⦋0⦌) (ComposableArrows.mk₀ A) (0 : Fin 1)
    exact Module.Finite.of_finite

/-- Polynomials in one variable, as a discrete animated algebra, are almost of finite type. -/
theorem isAlmostFiniteType_polynomial :
    IsAlmostFiniteType (discreteVertex (CommAlgCat.of k (Polynomial k))) :=
  (isAlmostFiniteType_discreteVertex _).2 (inferInstanceAs (Algebra.FiniteType k (Polynomial k)))

/-- Polynomials in infinitely many variables over a non-zero ring are not. -/
theorem not_isAlmostFiniteType_mvPolynomial [Nontrivial k] :
    ¬IsAlmostFiniteType (discreteVertex (CommAlgCat.of k (MvPolynomial (ULift.{u} ℕ) k))) :=
  fun h => by
    classical
    have hfg : AddMonoid.FG (ULift.{u} ℕ →₀ ℕ) :=
      AddMonoidAlgebra.finiteType_iff_fg.1 ((isAlmostFiniteType_discreteVertex _).1 h)
    obtain ⟨S, hS⟩ := AddMonoid.fg_def.1 hfg
    obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (S.biUnion Finsupp.support)
    have hle : AddSubmonoid.closure (S : Set (ULift.{u} ℕ →₀ ℕ)) ≤
        AddMonoidHom.mker (Finsupp.applyAddHom i) :=
      AddSubmonoid.closure_le.2 fun f hf => Finsupp.notMem_support_iff.1 fun hfi =>
        hi (Finset.mem_biUnion.2 ⟨f, hf, hfi⟩)
    rw [hS] at hle
    simpa using hle (AddSubmonoid.mem_top (Finsupp.single i 1))

/-- A closed generator of degree one gives an animated algebra almost of finite type. -/
theorem isAlmostFiniteType_closedOdd : IsAlmostFiniteType DGExamples.closedOddVertex :=
  ⟨DGExamples.finiteType_piZero_closedOdd, DGExamples.finite_homotopyGroup_closedOdd⟩

/-- Its homotopy group of degree one is not zero, so it is no discrete example. -/
theorem not_subsingleton_homotopyGroup_closedOdd :
    ¬Subsingleton (homotopyGroup 1 DGExamples.closedOddVertex (0 : Fin 1)) :=
  not_subsingleton_iff_nontrivial.2 DGExamples.nontrivial_homotopyGroup_one

/-- For every `n > 0` there is an animated algebra that is not almost of finite type, although its
`π₀` is of finite type and its homotopy groups of degree less than `n` are finitely generated. -/
theorem exists_not_isAlmostFiniteType {n : ℕ} (hn : 0 < n) :
    ∃ A : (animatedAlgebras ℚ) _⦋0⦌, ¬IsAlmostFiniteType A ∧
      Algebra.FiniteType ℚ ((piZeroChain A).obj (0 : Fin 1)) ∧
        ∀ j < n, Module.Finite ((piZeroChain A).obj (0 : Fin 1)) (homotopyGroup j A (0 : Fin 1)) :=
  let ⟨A, h, h', h''⟩ := FurtherNotions.DerivedAlgebras.exists_not_finite_homotopyGroup hn
  ⟨A, fun hA => h'' (hA.2 n), h, h'⟩

/-- Of two equivalent animated algebras, both or none are almost of finite type. -/
theorem isAlmostFiniteType_iff_of_isInvertibleEdge {A B : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    {e : SSet.Edge A B} (he : IsInvertibleEdge e) : IsAlmostFiniteType A ↔ IsAlmostFiniteType B :=
  animatedAlgebras.isAlmostFiniteType_iff_of_isInvertibleEdge e he

/-- In characteristic zero, the case of the source: the animated algebra of a semifree dg algebra is
almost of finite type exactly when the homology of degree zero is an algebra of finite type and the
homology of every degree is finitely generated over it. -/
theorem isAlmostFiniteType_toAnimated_iff [Algebra ℚ k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    IsAlmostFiniteType ((toAnimated k).app (op ⦋0⦌) (algebraVertex R)) ↔
      Algebra.FiniteType k R.1.zeroHomology ∧
        ∀ n : ℤ, (DGModule.self R.1.obj).HasFiniteHomology n :=
  DerivedGeometry.isAlmostFiniteType_toAnimated_iff (algebraVertex R)

end

end DerivedGeometry.AlmostFiniteTypeSanity
