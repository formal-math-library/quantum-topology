import Canon.Export.Manifold.EulerActionFree.Statements
import Canon.Lemmas.EulerStructure.Quotient
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The free action of first homology on Euler structures: proof

The Hurewicz isomorphism in degree one and the uniqueness of the class joining two Euler
structures.
-/

universe u

open CategoryTheory

namespace Export

/-- Let `X` be a path-connected finite CW complex: its abelianised fundamental group is its first
homology, which acts freely on the Euler structures.

Route: the older proof identifies the class through spiders and the Hurewicz map; here
`Hurewicz.hurewiczAddEquiv` gives the isomorphism, and freeness is
`Topology.CWComplex.EulerStructure.eq_zero_of_vadd_eq`, that is
`Topology.CWComplex.EulerStructure.existsUnique_vadd_eq`, of the library. -/
theorem eulerStructure_vadd_left_injective_proved {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] [Topology.CWComplex (Set.univ : Set X)]
    [Topology.CWComplex.Finite (Set.univ : Set X)] (x : X) :
    Nonempty (Additive (Abelianization (FundamentalGroup X x)) ≃+
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) ∧
    ∀ e : Topology.CWComplex.EulerStructure X,
      Function.Injective (fun h : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ)
        1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) => h +ᵥ e) ∧
      ∀ h : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)), h +ᵥ e = e → h = 0 :=
  ⟨⟨Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ))
      (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) x⟩, fun e =>
    ⟨fun _ h' hh =>
      (Topology.CWComplex.EulerStructure.existsUnique_vadd_eq e (h' +ᵥ e)).unique hh rfl,
    fun _ hh => Topology.CWComplex.EulerStructure.eq_zero_of_vadd_eq hh⟩⟩

end Export
