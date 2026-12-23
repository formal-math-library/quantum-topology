import Canon.AlgebraicGeometry.EtaleCohomology.LefschetzPencil
import Canon.AlgebraicGeometry.Perverse.Equidistribution.Hadamard
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.Instances.Matrix

universe u v

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.LefschetzPencil

variable {X T D B : Scheme.{u}} (f : X ⟶ T) (ι : D ⟶ X) (p : T ⟶ B)
  [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (ι ≫ f)]
  [LocallyOfFinitePresentation (ι ≫ f ≫ p)]

/-- The exceptional points of a pencil `f : 𝔖 → Δ*` with divisor `ι : D' → 𝔖` over the base
`p : Δ* → B`: the points of `𝔖` that are (a) critical points of `f` (outside the smooth locus of
`f`), (b) images of critical points of `f` on `D'` (outside the smooth locus of `f ∘ ι`), or
(c) images of singular points of `D'` (outside the smooth locus of `D' → B`).
See more: Deligne, *La conjecture de Weil. II*, §3.1.1, formula/picture (3.1.1.2), p. 198.
Catalogue: rt-def-exceptional-fibre-lefschetz-pencil. -/
def exceptionalPoints : Set X :=
  (f.smoothLocus : Set X)ᶜ ∪ ι '' ((ι ≫ f).smoothLocus : Set D)ᶜ ∪
    ι '' ((ι ≫ f ≫ p).smoothLocus : Set D)ᶜ

/-- The exceptional values `t ∈ Δ*`: those whose fibre `S_t = f⁻¹(t)` contains an exceptional
point.
See more: Deligne, *La conjecture de Weil. II*, §3.1.1, formula/picture (3.1.1.2), p. 198.
Catalogue: rt-def-exceptional-fibre-lefschetz-pencil. -/
def exceptionalValues : Set T :=
  f '' exceptionalPoints f ι p

/-- The exceptional fibre `S_t = f⁻¹(t)`, as a scheme (Mathlib's `Scheme.Hom.fiber`), over an
exceptional value `t`.
See more: Deligne, *La conjecture de Weil. II*, §3.1.1, formula/picture (3.1.1.2), p. 198.
Catalogue: rt-def-exceptional-fibre-lefschetz-pencil. -/
def exceptionalFibre (t : exceptionalValues f ι p) : Scheme.{u} :=
  f.fiber t.1

end AlgebraicGeometry.LefschetzPencil

namespace EquidistributionDatum

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Condition (C) of (2.1.10) (with (D), `Γ ≅ ℤ`, built into the datum): for every continuous
irreducible representation `ρ` of `G`, unitary in a basis `b`, `s ↦ L(ρ ω_s) =
∏_v det(1 - N_v^{-s} ρ(x_v))⁻¹` (`Re s > 1`) has a meromorphic continuation `F` to `Re s ≥ 1`
whose only poles there are simple poles at the `s` with `ρ ω_s ≅ ω₁`, i.e. `ρ(g) = q^{(s-1) deg g}`
for all `g`, and which does not vanish on `Re s = 1`.
See more: Deligne, *La conjecture de Weil. II*, (2.1.10), conditions (C), (D), p. 191.
Catalogue: rt-def-conditions-equidistribution-x-v. -/
def ConditionC (D : EquidistributionDatum.{u, v} G) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V), ρ.IsIrreducible →
    (∀ g, LinearMap.toMatrix b b (ρ g) ∈ Matrix.unitaryGroup (Fin (Module.finrank ℂ V)) ℂ) →
    Continuous (fun g => LinearMap.toMatrix b b (ρ g)) →
    ∃ F : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => (LinearMap.det
        (1 - ((D.absNorm v : ℂ) ^ (-s)) • ρ (Quotient.out (D.x v))))⁻¹) (F s)) ∧
      MeromorphicOn F {s | 1 ≤ s.re} ∧
      ∀ s : ℂ, 1 ≤ s.re →
        ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F s ∧
        (meromorphicOrderAt F s < 0 ↔
          ∀ g, ρ g = ((D.q : ℂ) ^ ((s - 1) * ((Multiplicative.toAdd (D.deg g) : ℤ) : ℂ))) • 1) ∧
        (s.re = 1 → meromorphicOrderAt F s ≤ 0)

end EquidistributionDatum
