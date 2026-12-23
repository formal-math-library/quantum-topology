/-
The Floer complex at a vertex as a complex of modules over polynomials.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.VertexComplex
import Canon.Lemmas.FloerAnalysis.Naturality.ModuleComplex

/-!
# The Floer complex at a vertex is a complex of modules over `F₂[U]`

At a vertex the differential squares to zero and commutes with the variable `U`.  So the chains form
a complex of modules over `F₂[U]`, and the notions of the system of Floer complexes are those of
complexes of modules: homotopic maps, homotopy inverses and the homology.

## Main definitions

* `FloerAnalysis.FloerVertex.moduleComplex`: the complex at a vertex.

## Main results

* `FloerAnalysis.FloerVertex.areHomotopic_iff`
* `FloerAnalysis.FloerVertex.isHomotopyInverse_iff`
* `FloerAnalysis.FloerVertex.exists_floerGroup_iso`
-/

open CategoryTheory HeegaardFloer Polynomial FloerTheory.GenericPaths

open scoped Manifold

noncomputable section

namespace FloerAnalysis.FloerVertex

variable {X X' : BasedThreeManifold} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {s' : Manifold.VectorFieldClass (𝓡 3) X'.carrier}

/-- The Floer complex at a vertex, as a complex of modules over `F₂[U]` without a grading. -/
abbrev moduleComplex (n : FloerVertex X f s) :
    HomologicalComplex (ModuleCat.{0} (ZMod 2)[X]) (ComplexShape.refl Unit) :=
  FloerAnalysis.moduleComplex n.chainU n.chainDifferential (commute_chainU_chainDifferential n)
    (chainDifferential_mul_self n)

/-- **Maps of Floer complexes are homotopic** exactly if they are homotopic as maps of complexes of
modules over `F₂[U]`. -/
theorem areHomotopic_iff (n : FloerVertex X f s) (n' : FloerVertex X' f s')
    (φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains) :
    n.AreHomotopic n' φ ψ ↔ ∃ F G : n.moduleComplex ⟶ n'.moduleComplex,
      (∀ m, (F.f ()).hom (Module.AEval'.of n.chainU m) = Module.AEval'.of n'.chainU (φ m)) ∧
      (∀ m, (G.f ()).hom (Module.AEval'.of n.chainU m) = Module.AEval'.of n'.chainU (ψ m)) ∧
      Nonempty (Homotopy F G) :=
  areEquivariantlyHomotopic_iff _ _ _ _ φ ψ

/-- **Homotopy inverses of maps of Floer complexes** are those of maps of complexes of modules over
`F₂[U]`. -/
theorem isHomotopyInverse_iff (n : FloerVertex X f s) (n' : FloerVertex X' f s')
    (φ : n.Chains →ₗ[ZMod 2] n'.Chains) (ψ : n'.Chains →ₗ[ZMod 2] n.Chains) :
    n.IsHomotopyInverse n' φ ψ ↔ ∃ e : HomotopyEquiv n.moduleComplex n'.moduleComplex,
      (∀ m, (e.hom.f ()).hom (Module.AEval'.of n.chainU m) = Module.AEval'.of n'.chainU (φ m)) ∧
      ∀ m, (e.inv.f ()).hom (Module.AEval'.of n'.chainU m) = Module.AEval'.of n.chainU (ψ m) :=
  isEquivariantHomotopyInverse_iff _ _ _ _ φ ψ

/-- **The Floer group at a vertex is the homology of the Floer complex**, a complex of modules over
`F₂[U]`, the class of a cycle going to the class of the cycle. -/
theorem exists_floerGroup_iso (n : FloerVertex X f s) :
    ∃ e : n.floerGroup ≅ n.moduleComplex.homology (),
      ∀ (m : n.Chains) (hm : n.chainDifferential m = 0) (z : n.moduleComplex.cycles ()),
        (n.moduleComplex.iCycles ()).hom z = Module.AEval'.of n.chainU m →
          e.hom.hom (PolynomialHomology.cycleClass (commute_chainU_chainDifferential n) m hm) =
            (n.moduleComplex.homologyπ ()).hom z :=
  exists_polynomialHomology_iso_moduleComplex _ _

end FloerAnalysis.FloerVertex
