/-
The unparametrised moduli spaces of holomorphic disks as topological spaces.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.CompactOpen

/-!
# The space of unparametrised holomorphic disks

The holomorphic disks in a class of Whitney disks carry the topology of uniform convergence on
the closed disk, and the unparametrised ones the quotient topology under the translations of the
strip.  This is the space that is compared with a compact manifold in the compactness and gluing
theorems of Heegaard Floer homology.

## Main definition

* `FloerAnalysis.UnparametrizedModuliSpace I J Tα Tβ x y φ`: the space `M_J(φ) / ℝ`, whose
  points are the elements of `HeegaardFloer.unparametrizedModuli I J Tα Tβ x y φ`.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p)
  (Tα Tβ : Set X) (x y : X) (φ : WhitneyClass Tα Tβ x y)

/-- The *space `M̂(φ) = M_J(φ) / ℝ` of unparametrised holomorphic disks* in the class `φ`: its
points are the orbits of the holomorphic disks in `φ` under the translations of the strip, the
elements of `HeegaardFloer.unparametrizedModuli`, and it carries the quotient topology of the
space `M_J(φ)`, which as a subspace of the continuous maps of the closed disk has the compact-open
topology, that of uniform convergence.  So a set of orbits is open exactly when the disks on them
form an open subset of `M_J(φ)`.  In genus two, where the first page takes a class modulo
spliced spheres, its orbit space is the disjoint union of the spaces here over the homotopy
classes in it.

See more: ozsvath-szabo-holomorphic-disks p.20 ; ozsvath-szabo-holomorphic-disks p.32 ; entries p.10266
Convention: `φ` is a plain homotopy class in any genus (entries page; in genus two sources differ, a class mod spliced spheres gives a disjoint union of these); `M(φ)` is compact-open; `X` is any manifold, `Tα`, `Tβ` any subsets; empty unless `J` is a smooth path of almost complex structures. -/
noncomputable def UnparametrizedModuliSpace : TopCat :=
  @TopCat.of ↥(unparametrizedModuli I J Tα Tβ x y φ)
    (TopologicalSpace.coinduced
      (fun u : ↥(moduliSpace I J Tα Tβ x y φ) =>
        ⟨{v | IsTranslate (u : C(Metric.closedBall (0 : ℂ) 1, X)) v}, u, u.2, rfl⟩)
      inferInstance)

/-- The map that sends a holomorphic disk to the orbit of its translates. -/
noncomputable def UnparametrizedModuliSpace.mk (u : ↥(moduliSpace I J Tα Tβ x y φ)) :
    UnparametrizedModuliSpace I J Tα Tβ x y φ :=
  ⟨{v | IsTranslate (u : C(Metric.closedBall (0 : ℂ) 1, X)) v}, u, u.2, rfl⟩

end FloerAnalysis
