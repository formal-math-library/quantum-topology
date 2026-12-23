/-
The function `ψ_σ` of Blanchet, Costantino, Geer and Patureau-Mirand on surgery presentations.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.RelativePath
import Canon.EulerStructure.Charge
import Canon.EulerStructure.Opposite
import Canon.FundamentalGroup.FreeLoop
import Canon.Knot.IntFramed
import Canon.Lemmas.SingularHomology.Basic
import Canon.Manifold.FundamentalCycle

/-!
# The quadratic correction function `ψ_σ` on surgery presentations

Let `M` be a closed oriented 3-manifold with a complex spin structure `σ`, here a smooth Euler
structure.  Deloup and Massuyeau attach to `σ` a quadratic function `φ_σ` on `H₂(M; ℚ/ℤ)`, which
extends to `H₂(M; ℂ/ℤ)`.  Blanchet, Costantino, Geer and Patureau-Mirand put, for a class `ω` of
`H¹(M; ℂ/2ℤ)`,

`ψ_σ(ω) = φ_{σ̄}((1/2) D ω)`,

with `σ̄` the conjugate structure, `D` the Poincaré duality map and `1/2` the map of homology
induced by `ℂ/2ℤ → ℂ/ℤ`, `z ↦ z / 2`.  This file holds `D` and `1/2`, and what surgery
presentations give for `φ` and `ψ`.  The functions themselves, for which `M` may be disconnected,
are `ComparisonTheorems.QuadraticLinking.IsLinkingValue` and `CGP.IsQuadraticLinkingValue`.

If `M` is obtained by surgery on a framed link with linking matrix `B`, then `B` is the
intersection form of the 4-manifold `W` of the surgery, a complex spin structure of `W` has a Chern
vector `c` with `c j ≡ B j j` modulo `2`, and a class `x` of `H₂(M; ℂ/ℤ)` has as coordinates in
`H₂(W; ℂ/ℤ)` its intersection numbers `β j` with the meridians, the values on them of the class
that is dual to `x`.  In these terms `φ_σ(x) = -(1/2) (βᵀ B β - cᵀ β)`.  All presentations give one
value, and for a connected `M` there is one:
`ComparisonTheorems.QuadraticLinking.isSurgeryCorrection_iff_isQuadraticLinkingValue`.

## Main definitions

* `CGP.IsSurgeryCorrection o σ ω ψ`: the surgery presentations give `ψ_σ(ω) = ψ`.

Its parts, in the namespace `CGP.IsQuadraticLinkingValue`:

* `discriminantFunction B c β`: the number `-(1/2) (βᵀ B β - cᵀ β)`.
* `half`, `halfHomology M`: the division by two `ℂ/2ℤ → ℂ/ℤ` and the map that it induces on the
  second homology.
* `capChainWith a μ`, `IsPoincareDual o u y`: the cap product of a 1-cochain with values in an
  abelian group `A` with a 3-chain, and the relation `y = D u` between `H¹(M; A)` and
  `H₂(M; A)`.
* `IsPresentation o σ u Tb φ β c`, `IsLinkingFunctionValue o σ x q`: a surgery presentation of
  `σ` with lifts of the values of `u` on the meridians, and the relation that all presentations
  give `φ_σ(x) = q`.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory Metric Opposite Simplicial

noncomputable section

namespace CGP

namespace IsQuadraticLinkingValue

/-- The discriminant quadratic function, with the sign of the boundary of a 4-manifold: for the
matrix `B` of an intersection form, a characteristic vector `c` and the coordinates `β` of a
class, the number `-(1/2) (∑_{j,i} β_j B_{ji} β_i - ∑_j c_j β_j)`. -/
def discriminantFunction {ι : Type*} [Fintype ι] (B : Matrix ι ι ℤ) (c : ι → ℤ) (β : ι → ℂ) :
    ℂ :=
  -(1 / 2) * (∑ j, ∑ i, β j * (B j i : ℂ) * β i - ∑ j, (c j : ℂ) * β j)

/-- The division by two `ℂ/2ℤ → ℂ/ℤ`, the class of `z` going to the class of `z / 2`. -/
def half : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) →+ ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulRight (1 / 2 : ℂ))
    (AddSubgroup.zmultiples_le_of_mem (by simp))

/-- The second singular homology `H₂(M; A)` with coefficients in the abelian group `A`. -/
abbrev SecondHomology (M : Type u) [TopologicalSpace M] (A : Type) [AddCommGroup A] :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{u} A))).obj
    (TopCat.of M)

/-- The map `H₂(M; ℂ/2ℤ) → H₂(M; ℂ/ℤ)` induced by the division by two of the coefficients. -/
def halfHomology (M : Type u) [TopologicalSpace M] :
    SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) →ₗ[ℤ]
      SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :=
  (((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).map
    (ModuleCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
      (half.comp AddEquiv.ulift.toAddMonoidHom)).toIntLinearMap)).app (TopCat.of M)).hom

variable {M : Type u} [TopologicalSpace M]

/-- The cap product `a ∩ μ` of a 1-cochain `a` with values in an abelian group `A` and an
integral 3-chain `μ`, a 2-chain with coefficients in `A`: a simplex `s` of coefficient `n` in `μ`
gives its front 2-face with the coefficient `n` times the value of `a` on its back 1-face. -/
def capChainWith {A : Type} [AddCommGroup A] (a : singularCochain M A 1) (μ : singularChain M 3) :
    (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌ →₀ ULift.{u} A :=
  μ.sum fun s n => Finsupp.single ((TopCat.toSSet.obj (TopCat.of M)).map (frontFace 2 3).op s)
    (ULift.up (n • a ((TopCat.toSSet.obj (TopCat.of M)).map (backFace 1 3).op s)))

section Duality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I 1 M]

/-- Poincaré duality `D : H¹(M; A) → H₂(M; A)` of the oriented 3-manifold `(M, o)`, the cap
product with the fundamental class, as a relation: there are a fundamental cycle `μ`, a cocycle
`a` of the class `u` and a cycle of the class `y` whose chain is `a ∩ μ`. -/
def IsPoincareDual {A : Type} [AddCommGroup A] (o : Manifold.Orientation I M)
    (u : singularCohomologyB ℤ M A 1) (y : SecondHomology M A) : Prop :=
  ∃ (μ : singularChain M 3) (a : singularCocyclesB ℤ M A 1)
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} A))).obj (TopCat.of M)).cycles 2),
    Manifold.IsFundamentalCycle o μ ∧ Submodule.Quotient.mk a = u ∧
      sigmaConstLinearEquivFinsupp _ _
          (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} A))).obj (TopCat.of M)).iCycles 2).hom z) =
        capChainWith (a : singularCochain M A 1) μ ∧
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} A))).obj (TopCat.of M)).homologyπ 2).hom z = y

end Duality

/-- The linking matrix of a link of the 3-sphere framed by the parallels of a tube: linking
numbers of distinct components, and on the diagonal those of the components with their
parallels. -/
abbrev framedLinkingMatrix {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (Tb : Knot.Tube L) :
    Matrix (Fin n) (Fin n) ℤ :=
  L.linkingMatrix fun j => (Tb.corePair j).sphereLinkingNumber 0 1

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The surgery on the tube `Tb` through `φ` presents `(M, o, σ)` with the Chern vector `c` and
the coordinates `β` for the class `u` of `H¹(M; ℂ/ℤ)`:

* `σ` is presented by the charge `k` with `k j - 1 = -c j + ∑ i, B j i`, for the linking matrix
  `B`, and `c` is characteristic, `c j ≡ B j j` modulo `2`;
* the complex number `β j` lifts the value of `u` on the meridian of the `j`-th component, the
  image under `φ` of the curve that turns once counterclockwise around the component in the
  tube; the tube preserves orientation, which is part of `Manifold3.IsSurgeryMap`, so that this
  meridian has linking number `1` with the component. -/
def IsPresentation (o : Manifold.Orientation (𝓡 3) M) (σ : SmoothEulerStructure (𝓡 3) M)
    (u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1) {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (Tb : Knot.Tube L)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (β : Fin n → ℂ) (c : Fin n → ℤ) : Prop :=
  Manifold3.IsChargeStructure o Tb φ
      (fun j => 1 - c j + ∑ i, framedLinkingMatrix Tb j i) σ ∧
    (∀ j, Even (c j - framedLinkingMatrix Tb j j)) ∧
    ∀ (j : Fin n) (μ : C(Circle, M)), (∀ z : Circle, μ z = φ (Tb j (0, (z : ℂ)))) →
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))
        (FundamentalGroup.circleLoop μ) u =
          ((β j : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))

/-- The surgery presentations of `σ` give the value `q` of `ℂ/ℤ` for the quadratic linking function
`φ_σ(x)` of Deloup and Massuyeau: there is a presentation of `σ` with a class `u`, `D u = x`, and
in every one the discriminant function has the value `q`. -/
def IsLinkingFunctionValue (o : Manifold.Orientation (𝓡 3) M)
    (σ : SmoothEulerStructure (𝓡 3) M)
    (x : SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)))
    (q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) : Prop :=
  (∃ (u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1) (n : ℕ)
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (Tb : Knot.Tube L)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (β : Fin n → ℂ) (c : Fin n → ℤ),
      IsPoincareDual o u x ∧ IsPresentation o σ u Tb φ β c) ∧
    ∀ (u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1) (n : ℕ)
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (Tb : Knot.Tube L)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (β : Fin n → ℂ) (c : Fin n → ℤ),
      IsPoincareDual o u x → IsPresentation o σ u Tb φ β c →
        q = ((discriminantFunction (framedLinkingMatrix Tb) c β : ℂ) :
          ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))

end IsQuadraticLinkingValue

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The surgery presentations of the closed connected oriented 3-manifold `(M, o)` give the value
`ψ` of `ℂ/ℤ` for the quadratic correction function `ψ_σ(ω) = φ_{σ̄}((1/2) D ω)` of Blanchet,
Costantino, Geer and Patureau-Mirand, for a complex spin structure `σ`, given as a smooth Euler
structure, and a class `ω` of `H¹(M; ℂ/2ℤ)`.  Here `σ̄` is the conjugate of `σ`, `D` is Poincaré
duality (`IsPoincareDual` of the namespace `CGP.IsQuadraticLinkingValue`), `1/2` is the map of
homology induced by the division by two of the coefficients (`halfHomology`), and `φ` is read off
the presentations (`IsLinkingFunctionValue`).  When `-s` is a Chern vector of `σ̄` in a presentation
and `α` lifts the values of `ω` on the meridians, the value is that of formula (27) of the source,
`-(1/8) αᵀ B α - (1/4) αᵀ s`.  At most one `ψ` is the value.  For a closed connected `M` there is
one, and it is `ψ_σ(ω)`:
`ComparisonTheorems.QuadraticLinking.isSurgeryCorrection_iff_isQuadraticLinkingValue`.
For the conjugate to be defined `M` is Hausdorff and σ-compact, as a closed manifold is.

See more: bcgp-non-semisimple-tqft p.53
Convention: `M` is connected, as surgery on a link in the 3-sphere gives a connected manifold; spin^c structures are Euler structures, with k_j-1 = -c_j+∑_i B_ji; the value -(1/2)(x·Bx - c·x) is common to all surgery presentations; a relation replaces the function. -/
def IsSurgeryCorrection (o : Manifold.Orientation (𝓡 3) M)
    (σ : SmoothEulerStructure (𝓡 3) M)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) : Prop :=
  haveI := Manifold.metrizableSpace (𝓡 3) M
  ∃ y : IsQuadraticLinkingValue.SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
    IsQuadraticLinkingValue.IsPoincareDual o w y ∧
      IsQuadraticLinkingValue.IsLinkingFunctionValue o σ.conj
        (IsQuadraticLinkingValue.halfHomology M y) ψ

end CGP
