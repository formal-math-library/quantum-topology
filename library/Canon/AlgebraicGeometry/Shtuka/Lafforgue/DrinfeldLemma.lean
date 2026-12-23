import Canon.AlgebraicGeometry.FundamentalGroup.DrinfeldLemma
import Canon.AlgebraicGeometry.Perfectoid.VSheaf.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.Rep.Basic

universe u v w

open CategoryTheory Limits MonoidalCategory

namespace FunctionField

/-- The coefficient field `E`: a finite extension of `ℚ_ℓ` containing a square root of `q`
(its ring of integers `O_E` is `integralClosure ℤ_[ℓ] E` under the further binders
`[Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]`).
See more: lafforgue-v-chtoucas, §0.12, item 6), p. 39.
Catalogue: nt-not-coefficient-field-e. -/
class IsCoefficientField (ℓ q : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [Algebra ℚ_[ℓ] E] :
    Prop where
  finiteDimensional : FiniteDimensional ℚ_[ℓ] E
  exists_sq_eq : ∃ s : E, s ^ 2 = q

end FunctionField

namespace Submodule

/-- A lattice in a p-adic vector space `V`: a compact open `R`-submodule, `R` the ring of
integers of the base field.
See more: clay-harmonic-analysis-trace-formula, §2.1, footnote 2, p. 524.
Catalogue: nt-def-lattice-p-adic-vector-space. -/
def IsCompactOpen {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [TopologicalSpace V] (M : Submodule R V) : Prop :=
  IsCompact (M : Set V) ∧ IsOpen (M : Set V)

end Submodule

namespace CategoryTheory.Functor

/-- The stalk `(lim_μ F_μ)_x̄` of an inductive system `F : J ⥤ C` of `A`-constructible sheaves,
for the stalk functor `fib` at `x̄` with its `π_1(x̄, x)`-action: the colimit of the stalks
`(F_μ)_x̄` as an `A`-module with an action of `G = π_1(x̄, x)`.
See more: lafforgue-v-chtoucas, §0.12, item 11), p. 40.
Catalogue: nt-not-conventions-for-a-constructible-sheaves-and-stalks-of-induct. -/
noncomputable def indStalk {A G : Type*} [CommRing A] [Monoid G] {C : Type*} [Category C]
    (fib : C ⥤ Rep.{w} A G) {J : Type w} [SmallCategory J] [IsFiltered J] (F : J ⥤ C) :
    Rep.{w} A G :=
  colimit (F ⋙ fib)

end CategoryTheory.Functor

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] (P : PerfdData.{u, v, w} C)

/-- The point v-sheaf `∗`, taking every `S` to a single point (`∗ = Spd F_q` on `Perf_{F_q}`).
See more: fargues-scholze-geometrization, p. 56, prose.
Catalogue: nt-not-the-point-v-sheaf. -/
def point : Sheaf P.vTopology (Type v) :=
  ⟨(Functor.const Cᵒᵖ).obj PUnit, Presheaf.isSheaf_of_isTerminal _ Types.isTerminalPUnit⟩

end AlgebraicGeometry.Perfectoid.PerfdData

namespace FunctionField

variable {Fq : Type*} [Field Fq] [Fintype Fq] {p : ℕ} {F L I : Type*} [Field F] [Algebra Fq F]
  [Field L] [Algebra Fq L] [ExpChar L p] [PerfectRing L p] {ι : I → F →ₐ[Fq] L}
  {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]

/-- A submodule `M ⊆ F_{η̄^I}`, the stalk of a sheaf on `η^I` with partial Frobenius, viewed as
the representation `ρ` of `FWeil(η^I, η̄^I)`, is stable by the partial Frobenius morphisms: each
`ρ ε` restricts to an automorphism of `M`.
See more: lafforgue-v-chtoucas, Remarque 8.17, p. 114.
Catalogue: nt-def-submodule-stable-under-the-partial-frobenius-morphisms. -/
def IsPartialFrobeniusStable (ρ : Representation A (partialFrobeniusWeilGroup Fq p ι) V)
    (M : Submodule A V) : Prop :=
  ∀ ε, M.map (ρ ε) = M

variable [Algebra.Transcendental Fq F]

/-- The geometric description of the `FWeil`-action on `M̃ ⊆ V` at `η^I`: a representation `σ`
of `P = π_1(U, η)^I` on `E|_{η^I}` (an object of `C(U, I, O_E)`) and an injection
`ι_1 : E|_{η^I} ↪ V` with image `M̃` through which `ε` acts as `σ (q (8.3)(ε))`.
See more: lafforgue-v-chtoucas, Remarque 8.28, p. 120.
Catalogue: nt-con-geometric-description-of-the-i-action-on-m-via-a-lisse-sheaf. -/
structure LisseDescription (ρ : Representation A (partialFrobeniusWeilGroup Fq p ι) V)
    (M : Submodule A V) {P E : Type*} [Group P] [AddCommGroup E] [Module A E]
    (σ : Representation A P E)
    (q : ((i : I) → Field.weilGroup Fq (ι i).fieldRange
      (algebraicClosure (ι i).fieldRange L)) →* P) where
  /-- The injection `ι_1|_{η^I} : E|_{η^I} → V`. -/
  toLinearMap : E →ₗ[A] V
  injective : Function.Injective toLinearMap
  range_eq : LinearMap.range toLinearMap = M
  map_apply (ε : partialFrobeniusWeilGroup Fq p ι) (x : E) : ρ ε (toLinearMap x) =
    toLinearMap (σ (q (partialFrobeniusWeilGroup.restrictToWeilGroup Fq p ι ε)) x)

end FunctionField

namespace AlgebraicGeometry.Chtouca

/-- The trace morphism `π_{I,W}^{F,E} : lim_µ H_{N,I,W}^{0,≤µ} → W_E`, functorial in `W`, with
`π_{I,1} h = ∫_{Bun_G(F_q)/Ξ} f h = Σ_x f(x) h(x) vol(x)` read through the fibre functor `ev`,
`eH : ev(H_1) ≅ C_c(Bun_G(F_q)/Ξ, E)` and `eW : ev(1_E) ≅ E`.
See more: lafforgue-v-chtoucas, equation (15.1), p. 174.
Catalogue: nt-con-trace-morphism-i-w-f-e-from-the-limit-cohomology-sheaf-to-w. -/
structure TraceMorphism {E LG : Type u} [Field E] [Group LG] {C : Type*} [Category C]
    (H W : FDRep E LG ⥤ C) (ev : C ⥤ ModuleCat.{u} E) {B : Type u} (f vol : B → E)
    (eH : ev.obj (H.obj (𝟙_ (FDRep E LG))) ≅ ModuleCat.of E (B →₀ E))
    (eW : ev.obj (W.obj (𝟙_ (FDRep E LG))) ≅ ModuleCat.of E E) where
  /-- The morphisms `π_{I,W}`, natural in `W`. -/
  trace : H ⟶ W
  unit_eq : eH.inv ≫ ev.map (trace.app (𝟙_ _)) ≫ eW.hom =
    ModuleCat.ofHom (Finsupp.linearCombination E (f * vol))

end AlgebraicGeometry.Chtouca
