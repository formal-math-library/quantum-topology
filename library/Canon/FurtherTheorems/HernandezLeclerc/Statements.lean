/-
The cluster variables of Hernandez and Leclerc and the simple modules of `C_1`: statements.
-/
import Canon.FurtherTheorems.HernandezLeclerc
import Canon.RootSystem.SimplyLaced
import Mathlib.GroupTheory.OrderOfElement

/-!
# Cluster variables and simple modules of the category `C_1`

Let `C` be the Cartan datum of a simple Lie algebra of type `A`, `D` or `E`, with a bipartition of
its diagram, and let `q` be no root of unity.  The statements are about the isomorphism `ι` of the
cluster algebra `𝒜` of Hernandez and Leclerc onto the Grothendieck ring of `C_1`.

* `FurtherTheorems.HernandezLeclerc.isRealSimple_of_isSimpleModule`: every simple object of `C_1` is
  real, and its class is the image of a cluster monomial.
* `FurtherTheorems.HernandezLeclerc.rootVariable_eq_rootModule`: `ι` takes the cluster variable
  `x[β]` to the class of the simple module `S(β)`.
-/

open Cluster SkewSymmetrizableSeed QuantumGroup QuantumGroup.QuantumAffine

namespace FurtherTheorems.HernandezLeclerc

variable {n : ℕ} (C : CartanDatum (Fin n)) (q : ℂˣ) (I₀ : Finset (Fin n))

/-- **Every simple object of `C_1` is real** (Hernandez and Leclerc in types `A` and `D₄`,
Nakajima in general).  For a simple Lie algebra of type `A`, `D` or `E` there is exactly one
isomorphism `ι` of the cluster algebra `𝒜` onto the Grothendieck ring of `C_1` that takes the
cluster variables `x[±α_i]` to the classes of the fundamental modules `S(±α_i)`.  It takes the
cluster variable `x[β]` to the class of `S(β)` for every almost positive root `β`, and the frozen
variable `f_i` to the class of the Kirillov–Reshetikhin module `F_i` for every vertex `i`.  Through
`ι` the category `C_1` is a monoidal categorification of `𝒜`.  Moreover the class of every simple
object `V` of `C_1` is the image of a cluster monomial, and `V ⊗ V` is simple.

Catalogue: qt-thm-w-part-hernandez-leclerc-cluster-1 -/
theorem isRealSimple_of_isSimpleModule (hADE : C.IsADE) (hsimple : C.IsIndecomposable)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q) :
    (∃! Φ, IsFundamentalIso C q I₀ Φ) ∧
    ∀ Φ, IsFundamentalIso C q I₀ Φ →
      (∀ β ∈ almostPositiveRoots C, (∃ z, IsRootVariable C.cartan I₀ β z) ∧
        (∃ V, IsRootModule C q I₀ β V) ∧
        ∀ (a : clusterSubring (initialSeed C.cartan I₀)) (V : TypeOneModule C q),
          IsRootVariable C.cartan I₀ β a → IsRootModule C q I₀ β V → Φ a = RepGroup.of C q V) ∧
      (∀ i, (∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i)) ∧
        ∀ (a : clusterSubring (initialSeed C.cartan I₀)) (V : TypeOneModule C q),
          (a : FractionRing _) = (initialSeed C.cartan I₀).1 (Fin.natAdd n i) →
            IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) →
              Φ a = RepGroup.of C q V) ∧
      IsMonoidalCategorification C q (IsInCategoryC C q (bipartiteHeight I₀) 1)
        (initialSeed C.cartan I₀) Φ ∧
      ∀ V : TypeOneModule C q, IsInCategoryC C q (bipartiteHeight I₀) 1 V →
        IsSimpleModule (QuantumAffine C q) V →
          (∃ a : clusterSubring (initialSeed C.cartan I₀),
            (a : FractionRing _) ∈ clusterMonomials (initialSeed C.cartan I₀) ∧
              Φ a = RepGroup.of C q V) ∧
          IsRealSimple C q V :=
  sorry

/-- **Cluster variables are the classes of the modules `S(β)`** (Hernandez and Leclerc in types
`A` and `D`, Nakajima in general).  Let a simple Lie algebra of type `A`, `D` or `E` be given.  For
every almost positive root `β` the cluster algebra `𝒜` has exactly one cluster variable `x[β]` with
denominator vector `β`, and every cluster variable is one of these or one of the frozen variables
`f_i`.  There is exactly one isomorphism `ι` of `𝒜` onto the Grothendieck ring of `C_1` that takes
`x[±α_i]` to the class of `S(±α_i)`.  It takes `x[β]` to the class of the simple module `S(β)` of
`C_1` for every almost positive root `β`, and `f_i` to the class of the Kirillov–Reshetikhin module
`F_i` of highest monomial `Y_{i,q^ξ_i} Y_{i,q^(ξ_i+2)}` for every vertex `i`.  Through `ι` the
category `C_1` is a monoidal categorification of `𝒜`.  All simple objects of `C_1` are real, and
their classes are images of cluster monomials.

Catalogue: qt-thm-w-part-hernandez-leclerc-cluster-2 -/
theorem rootVariable_eq_rootModule (hADE : C.IsADE) (hsimple : C.IsIndecomposable)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q) :
    (∀ β ∈ almostPositiveRoots C, ∃! z, IsRootVariable C.cartan I₀ β z) ∧
    (∀ z ∈ clusterVariables (initialSeed C.cartan I₀),
      (∃ β ∈ almostPositiveRoots C, IsRootVariable C.cartan I₀ β z) ∨
        ∃ i, z = (initialSeed C.cartan I₀).1 (Fin.natAdd n i)) ∧
    (∃! Φ, IsFundamentalIso C q I₀ Φ) ∧
    ∀ Φ, IsFundamentalIso C q I₀ Φ →
      (∀ β ∈ almostPositiveRoots C, (∃ V, IsRootModule C q I₀ β V) ∧
        ∀ (a : clusterSubring (initialSeed C.cartan I₀)) (V : TypeOneModule C q),
          IsRootVariable C.cartan I₀ β a → IsRootModule C q I₀ β V →
            IsInCategoryC C q (bipartiteHeight I₀) 1 V ∧ Φ a = RepGroup.of C q V) ∧
      (∀ i, (∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i)) ∧
        ∀ (a : clusterSubring (initialSeed C.cartan I₀)) (V : TypeOneModule C q),
          (a : FractionRing _) = (initialSeed C.cartan I₀).1 (Fin.natAdd n i) →
            IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) →
              Φ a = RepGroup.of C q V) ∧
      IsMonoidalCategorification C q (IsInCategoryC C q (bipartiteHeight I₀) 1)
        (initialSeed C.cartan I₀) Φ ∧
      ∀ V : TypeOneModule C q, IsInCategoryC C q (bipartiteHeight I₀) 1 V →
        IsSimpleModule (QuantumAffine C q) V →
          (∃ a : clusterSubring (initialSeed C.cartan I₀),
            (a : FractionRing _) ∈ clusterMonomials (initialSeed C.cartan I₀) ∧
              Φ a = RepGroup.of C q V) ∧
          IsRealSimple C q V :=
  sorry

end FurtherTheorems.HernandezLeclerc
