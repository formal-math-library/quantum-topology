import Canon.AlgebraicGeometry.CharacterVariety.OutAction
import Canon.Surface.ClosedOriented
import Canon.Surface.HyperellipticHomeomorph
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The hyperelliptic mapping class in genus two

In genus two a hyperelliptic mapping class exists, fixes the `SU(2)` character variety and is not
trivial.
-/

open scoped Manifold ContDiff

universe u

namespace Export

/-- Let `Sg` be a closed connected oriented surface of genus two.  Its mapping class group of
orientation-preserving homeomorphisms up to isotopy contains the class of a hyperelliptic
involution, and every such class is different from `1` and fixes the `SU(2)` character variety:
for every homeomorphism `f` in the class, every base point `x` and every path `p` from `f x` to
`x`, each homomorphism `ρ` of the fundamental group at `x` to `SU(2)` is conjugate to its
composite with `f_*` followed by the change of base point along `p`.

Catalogue: qt-thm-w-export-exists-and-forall-ishyperellipticinvolution-two
Convention: a hyperelliptic involution has order two and six fixed points, which makes the quotient a sphere. -/
theorem hyperelliptic_genusTwo {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (Sg : Surface.ClosedOriented S 2) :
    (∃ τ : Surface.homeoGroup Sg.orientation (∅ : Set S),
      Surface.IsHyperellipticHomeomorph Sg.orientation 2 τ) ∧
      ∀ ι : Surface.HomeoMod Sg.orientation (∅ : Set S),
        (∃ τ : Surface.homeoGroup Sg.orientation (∅ : Set S),
          Surface.IsHyperellipticHomeomorph Sg.orientation 2 τ ∧
            (QuotientGroup.mk τ : Surface.HomeoMod Sg.orientation (∅ : Set S)) = ι) →
        ι ≠ 1 ∧
          ∀ f : Surface.homeoGroup Sg.orientation (∅ : Set S),
            (QuotientGroup.mk f : Surface.HomeoMod Sg.orientation (∅ : Set S)) = ι →
            ∀ (x : S) (p : Path ((f : S ≃ₜ S) x) x)
              (ρ : FundamentalGroup S x →* Matrix.specialUnitaryGroup (Fin 2) ℂ),
              CharacterVariety.HomConj.mk (ρ.comp
                  ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
                    (FundamentalGroup.map ((f : S ≃ₜ S) : C(S, S)) x))) =
                CharacterVariety.HomConj.mk ρ :=
  sorry

end Export
