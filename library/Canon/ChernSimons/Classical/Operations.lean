/-
Reversal, products and traces of Chern–Simons lines, and the differential character of a
classifying map.
-/
import Canon.ChernSimons.Classical.Action
import Canon.ChernSimons.Classical.Field
import Canon.ChernSimons.Classical.Line
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Geometry.Manifold.DifferentialCharacter
import Canon.Lemmas.FurtherTheory.ChernSimons.CharacteristicCocycle
import Canon.Lemmas.Supplements.ChernSimons.CutBoundary
import Mathlib.Analysis.Complex.Basic

/-!
# Operations on Chern–Simons lines

The maps between Chern–Simons lines behind the axioms of a classical field theory, in the model
of sections of classifying maps and fundamental cycles.

## Main definitions

* `ChernSimons.IsActionOf`: the action of a field.
* `ChernSimons.IsIsometry`, `ChernSimons.IsUnitVector`, `ChernSimons.IsPushforwardOf`:
  isometries, unit vectors and the maps of isomorphisms of fields.
* `ChernSimons.IsReversal`: the map `conj L_Q(Y) → L_Q(-Y)`, read backwards.
* `ChernSimons.IsUnionProduct`: the product of the lines of a disjoint union.
* `Supplements.ChernSimons.cutBoundary`, `ChernSimons.IsGluingTrace`: the parts of the boundary
  of a cut manifold, and the trace of a cut.
* `ChernSimons.pullbackCharacter`: the differential character of a connection, the class of its
  characteristic differential cocycle.
* `ChernSimons.IsHolonomy`, `ChernSimons.IsSectionAction`: the values on closed manifolds, by the
  character and by the Chern–Simons form of a section.
-/

open Bundle MulOpposite
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Supplements.ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

open _root_.ChernSimons in
/-- The bundle over the boundary `∂X^cut = ∂X ⊔ Y ⊔ -Y` of a cut manifold is `∂P ⊔ Q ⊔ Q`, by the
bundle maps of the three parts. -/
def cutBoundary {W : ThreeManifoldField I G} {S : SurfaceField I G} (C : W.Cut S) :
    W.boundary.bundle.E ⊕ (S.bundle.E ⊕ S.reverse.bundle.E) ≃ C.cut.boundary.bundle.E :=
  Equiv.ofBijective (Sum.elim C.old.map (Sum.elim C.plus.map C.minus.map)) (bijective_cutMap C)

end Supplements.ChernSimons

namespace ChernSimons

open UniversalData Supplements.ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- A vector of the boundary line is the exponentiated action `e^{2πi S_X(P, A)}` of a field on
a three-manifold.

See more: freed-quinn-finite-gauge-group p.7
See more: freed-classical-chern-simons p.18 -/
abbrev IsActionOf (W : ThreeManifoldField I G) (s :
    D.line W.boundary.surface.orientation W.boundary.connection) : Prop :=
  D.IsExponentiatedAction W.orientation W.contMDiff_incl W.restriction W.connection
    W.isBoundary W.mem_connectionMaps W.proj_restriction s

/-- A section has unit norm.

See more: freed-quinn-finite-gauge-group p.6 -/
def IsUnitVector {S : SurfaceField I G} (s : D.line S.surface.orientation S.connection) : Prop :=
  ∀ F y, ‖s.1 F y‖ = 1

/-- A map of lines is an isometry: a bijection, linear or conjugate-linear, that takes sections of
unit norm to sections of unit norm; on a line this is to keep the norm.

See more: freed-quinn-finite-gauge-group p.7
Convention: `σ` is the identity for the maps `ψ_*` and complex conjugation for the reversal, whose source is `conj L` read backwards. -/
def IsIsometry {S' S : SurfaceField I G} {σ : ℂ →+* ℂ}
    (Ψ : D.line S'.surface.orientation S'.connection →ₛₗ[σ] D.line S.surface.orientation
        S.connection) : Prop :=
  (σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ) ∧ Function.Bijective Ψ ∧
    ∀ s, IsUnitVector D s → IsUnitVector D (Ψ s)

/-- The map of lines `ψ_* : L(S') → L(S)` of (1.9) for an isomorphism `ψ : S' → S` of fields,
from the line of the source of `ψ` to the line of its target.

See more: freed-quinn-finite-gauge-group p.7
Convention: `ψ_*` runs in the direction of `ψ`; the map `ψ^*` of Freed's (2.21), from the line of the target to that of the source, is its inverse. -/
abbrev IsPushforwardOf {S' S : SurfaceField I G} (h : S'.Iso S)
    (Ψ : D.line S'.surface.orientation S'.connection →ₗ[ℂ]
        D.line S.surface.orientation S.connection) : Prop :=
  D.IsPushforward h.map h.base Ψ

/-- The conjugate-linear map `Φ : L(-Y) → L(Y)` is the orientation reversal: it takes a section
`s` to `(F, y) ↦ conj (s(F, -y))`.

See more: freed-quinn-finite-gauge-group p.7
See more: freed-classical-chern-simons p.18
Convention: an isometry `L(-Y) ≅ conj L(Y)` is a conjugate-linear isometry `L(-Y) → L(Y)`. -/
def IsReversal (S : SurfaceField I G) (Φ :
    D.line S.reverse.surface.orientation S.reverse.connection →ₛₗ[starRingEnd ℂ] D.line
        S.surface.orientation S.connection) :
    Prop :=
  ∀ (s : D.line S.reverse.surface.orientation S.reverse.connection) (F :
      PrincipalBundle.connectionMaps D.connection S.connection)
    (y : Manifold.SmoothFundamentalCycle S.surface.orientation 2)
    (y' : Manifold.SmoothFundamentalCycle S.reverse.surface.orientation 2),
    y'.chain = -y.chain → (Φ s).1 F y = conj (s.1 F y')

/-- The bilinear map `μ` is the product of the lines of a disjoint union `Q = Q₁ ⊔ Q₂`, the map
`L(Q₁) ⊗ L(Q₂) → L(Q₁ ⊔ Q₂)` of (1.13): the value of `μ s₁ s₂` at `(F, y₁ + y₂)` is
`s₁(F|Y₁, y₁) s₂(F|Y₂, y₂)`.

See more: freed-quinn-finite-gauge-group p.7
See more: freed-classical-chern-simons p.18
Convention: a map on the tensor product is a bilinear map, named here by its values; that there is exactly one and that it is a natural isometry onto the line of the union is the additivity law, no part of the definition. -/
def IsUnionProduct {S₁ S₂ S : SurfaceField I G} (h₁ : SurfaceField.Hom S₁ S)
    (h₂ : SurfaceField.Hom S₂ S)
    (μ : D.line S₁.surface.orientation S₁.connection →ₗ[ℂ]
        D.line S₂.surface.orientation S₂.connection →ₗ[ℂ]
            D.line S.surface.orientation S.connection) : Prop :=
  SurfaceField.IsUnion h₁ h₂ ∧
  ∀ (s₁ : D.line S₁.surface.orientation S₁.connection) (s₂ :
      D.line S₂.surface.orientation S₂.connection)
    (F : PrincipalBundle.connectionMaps D.connection S.connection)
    (F₁ : PrincipalBundle.connectionMaps D.connection S₁.connection)
    (F₂ : PrincipalBundle.connectionMaps D.connection S₂.connection)
    (y : Manifold.SmoothFundamentalCycle S.surface.orientation 2)
    (y₁ : Manifold.SmoothFundamentalCycle S₁.surface.orientation 2)
    (y₂ : Manifold.SmoothFundamentalCycle S₂.surface.orientation 2),
    F₁.1 = F.1 ∘ h₁.map → F₂.1 = F.1 ∘ h₂.map →
    y.chain = Manifold.pushChain h₁.contMDiff_base 2 y₁.chain +
        Manifold.pushChain h₂.contMDiff_base 2 y₂.chain →
      (μ s₁ s₂).1 F y = s₁.1 F₁ y₁ * s₂.1 F₂ y₂

/-- The linear map `Tr` is the trace `L_{∂P^cut} ≅ L_{∂P} ⊗ L_Q ⊗ conj L_Q → L_{∂P}` of a cut: it
takes `a ⊗ b ⊗ conj c`, the section whose value at the classifying map `F₀ ⊔ F₁ ⊔ F₂` of
`∂P^cut = ∂P ⊔ Q ⊔ Q` and the cycle `y₀ + y₁ - y₂` of `∂X^cut = ∂X ⊔ Y ⊔ -Y` is
`a(F₀, y₀) b(F₁, y₁) conj (c(F₂, y₂))`, to `⟨b, c⟩ a`, where `⟨b, c⟩ = b(F, y) conj (c(F, y))`.

See more: freed-quinn-finite-gauge-group p.7
See more: freed-classical-chern-simons p.18
Convention: the isometry of (1.16) is named by the values of `a ⊗ b ⊗ conj c`, with `c` in `L_Q`; that it exists and that a cut has exactly one trace are theorems, no part of the definition. -/
def IsGluingTrace {W : ThreeManifoldField I G} {S : SurfaceField I G} (C : W.Cut S)
    (Tr : D.line C.cut.boundary.surface.orientation C.cut.boundary.connection →ₗ[ℂ]
        D.line W.boundary.surface.orientation W.boundary.connection) : Prop :=
  ∀ (a : D.line W.boundary.surface.orientation W.boundary.connection) (b c :
      D.line S.surface.orientation S.connection) (s :
          D.line C.cut.boundary.surface.orientation C.cut.boundary.connection),
    (∀ (F : PrincipalBundle.connectionMaps D.connection C.cut.boundary.connection)
      (F₀ : PrincipalBundle.connectionMaps D.connection W.boundary.connection)
      (F₁ F₂ : PrincipalBundle.connectionMaps D.connection S.connection)
      (y : Manifold.SmoothFundamentalCycle C.cut.boundary.surface.orientation 2)
      (y₀ : Manifold.SmoothFundamentalCycle W.boundary.surface.orientation 2)
      (y₁ y₂ : Manifold.SmoothFundamentalCycle S.surface.orientation 2),
      F.1 = Sum.elim F₀.1 (Sum.elim F₁.1 F₂.1) ∘ (cutBoundary C).symm →
      y.chain = Manifold.pushChain C.old.contMDiff_base 2 y₀.chain +
          Manifold.pushChain C.plus.contMDiff_base 2 y₁.chain -
          Manifold.pushChain C.minus.contMDiff_base 2 y₂.chain →
        s.1 F y = a.1 F₀ y₀ * b.1 F₁ y₁ * conj (c.1 F₂ y₂)) →
    ∀ (F₀ : PrincipalBundle.connectionMaps D.connection W.boundary.connection)
      (y₀ : Manifold.SmoothFundamentalCycle W.boundary.surface.orientation 2)
      (F : PrincipalBundle.connectionMaps D.connection S.connection)
      (y : Manifold.SmoothFundamentalCycle S.surface.orientation 2),
      (Tr s).1 F₀ y₀ = b.1 F y * conj (c.1 F y) * a.1 F₀ y₀

variable {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X] {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X}
  [ChartedSpace HP P.E] [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} {hA : P.IsConnection I IP hP A}

/-- The differential character `χ` on `X` of the level and a connection `A` on `P → X`: the class
of a characteristic differential cocycle `x = (f^*c, f^*h + η, w(Ω))` of `A`, with `f` the map of
bases of a classifying map. Its value on a three-cycle is that of the cochain `f^*h + η`, modulo the
integers, so on a boundary `∂B` it is the integral over `B` of the Chern–Weil form `w(Ω)` of `A`.

See more: freed-quinn-finite-gauge-group p.6
See more: freed-classical-chern-simons p.29
See more: hopkins-singer-quadratic-functions p.28
Convention: pullback along the connection means along the map of bases of a classifying map, with the transgression term `η` from the pulled back universal connection to `A`; if the map pulls the universal connection back exactly, no transgression term between two connections enters. -/
def pullbackCharacter (x : FurtherTheory.CharacteristicCocycle D hA) :
    Manifold.differentialCharacters IX X 3 :=
  ⟨(QuotientAddGroup.mk' _).comp (x.cochain.comp
      ((Manifold.smoothSingularChainComplex IX X).iCycles 3).hom.toAddMonoidHom),
    AddSubgroup.subset_closure ⟨x.curvature, x.isSmoothForm_curvature, fun C => by
      show ((x.cochain (((Manifold.smoothSingularChainComplex IX X).iCycles 3).hom
        (((Manifold.smoothSingularChainComplex IX X).toCycles 4 3).hom C)) : ℝ) :
          AddCircle (1 : ℝ)) = _
      erw [Manifold.smoothSingularChainComplex.iCycles_toCycles IX X 3 C]
      show ((x.cochain (Manifold.chainBoundary 3 C) : ℝ) : AddCircle (1 : ℝ)) = _
      rw [x.cochain_boundary, AddCircle.coe_sub,
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨_, zsmul_one _⟩, sub_zero]⟩⟩

/-- The number `z` of modulus one is the exponentiated action `exp (2πi S_X(P, A))` of a field
`W = (P, A)` on a closed manifold `X`, the holonomy over `X` of the differential character obtained
by pulling the one of the level back along `A`: `exp (2πi χ([X]))` for every classifying map of
`A`, with `χ` the pullback along it, evaluated on every fundamental cycle of `X`.

See more: freed-quinn-finite-gauge-group p.6
See more: freed-classical-chern-simons p.29
See more: freed-quinn-finite-gauge-group p.5
Convention: the holonomy of a character over a closed oriented manifold is its value on a fundamental cycle; it is defined for closed `W` only, where the action is a number, the boundary line being `ℂ`; for finite `G` it is (1.2), with `α` the universal cochain mod `ℤ`; maps and cycles exist and give one value. -/
def IsHolonomy (W : ThreeManifoldField I G) (z : Circle) : Prop :=
  (𝓡∂ 3).boundary W.carrier = ∅ ∧
  ∀ (F : PrincipalBundle.connectionMaps D.connection W.connection) (f : W.carrier → D.B)
    (hf : ContMDiff (𝓡∂ 3) D.IB ∞ f) (hfF : ∀ p, f (W.bundle.proj p) = D.bundle.proj (F.1 p))
    (x : Manifold.SmoothFundamentalCycle W.orientation 3)
    (c : ((Manifold.smoothSingularChainComplex (𝓡∂ 3) W.carrier).cycles 3 : ModuleCat.{0} ℤ)),
    ((Manifold.smoothSingularChainComplex (𝓡∂ 3) W.carrier).iCycles 3).hom c = x.chain →
      z = AddCircle.toCircle
        ((pullbackCharacter D (.ofClassifyingMap D W.isConnection F hf hfF)).1 c)

/-- The manifold `X` of the field `W = (P, A)` is closed, its bundle has a section, and the number
`z` is `exp (2πi S_X(p, A))` for every section `p`, with `S_X(p, A) = ∫_X p^*α(A)` over a
fundamental cycle and `α` the Chern–Simons form at the level: the closed action (2.2), (2.6).

See more: freed-classical-chern-simons p.14
Convention: the form `⟨·,·⟩` is the one of the level `λ`; the action is defined by sections, so on a bundle without a section, which does not occur for the simply connected groups of the source, no number qualifies. -/
def IsSectionAction (W : ThreeManifoldField I G) (z : Circle) : Prop :=
  (𝓡∂ 3).boundary W.carrier = ∅ ∧
  (∃ σ : W.carrier → W.bundle.E, ContMDiff (𝓡∂ 3) W.IP ∞ σ ∧ ∀ p, W.bundle.proj (σ p) = p) ∧
  Nonempty (Manifold.SmoothFundamentalCycle W.orientation 3) ∧
  ∀ σ : W.carrier → W.bundle.E, ContMDiff (𝓡∂ 3) W.IP ∞ σ → (∀ p, W.bundle.proj (σ p) = p) →
    ∀ x : Manifold.SmoothFundamentalCycle W.orientation 3,
      z = AddCircle.toCircle ((Manifold.chainIntegral (𝓡∂ 3) (Manifold.pullback (𝓡∂ 3) W.IP σ
        (PrincipalBundle.chernSimonsForm I W.IP W.bundle D.form
          ⟨W.connection, W.isConnection⟩)) x.chain : ℝ) : AddCircle (1 : ℝ))

end ChernSimons
