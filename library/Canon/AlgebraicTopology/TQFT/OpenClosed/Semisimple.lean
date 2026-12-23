import Canon.AlgebraicTopology.TQFT.Spin
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.LinearAlgebra.Trace

open CategoryTheory Module

noncomputable section

universe u v w

namespace FrobeniusAlgebra

variable {K C : Type*} [Field K] [CommRing C] [Algebra K C]

/-- The fusion rules `N_{μν}^λ` of `C` in a basis `φ_μ`: `φ_μ φ_ν = Σ_λ N_{μν}^λ φ_λ`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (4.7).
Catalogue: qt-def-fusion-rules-3. -/
def fusionRules {ι : Type*} (b : Basis ι K C) (μ ν l : ι) : K := b.repr (b μ * b ν) l

/-- The boundary state `B_a ∈ C` of a boundary condition with trace `θ_a` on `O_aa` and
closed-to-open map `ι_a`: the element with `θ_C(B_a φ) = θ_a(ι_a φ)` for all `φ` (the disc with one
bulk insertion capped by a disc carrying `B_a`), which exists and is unique as `θ_C` is
non-degenerate.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (4.1)-(4.2).
See more: Lazaroiu, On the structure of open-closed topological field theory in two dimensions,
§4.7, p. 22-23, prose (figure 14).
Catalogue: qt-def-boundary-state. -/
def boundaryState [FiniteDimensional K C] (θ : C →ₗ[K] K)
    (hθ : ((LinearMap.mul K C).compr₂ θ).Nondegenerate) {O : Type*} [AddCommGroup O] [Module K O]
    (θa : O →ₗ[K] K) (ιa : C →ₗ[K] O) : C :=
  (LinearMap.BilinForm.toDual _ hθ).symm (θa ∘ₗ ιa)

/-- The operator `χ^g ∏_a B_a^{h_a}` adding `g` handles and `h_a` holes with boundary condition `a`
to a closed amplitude (`χ` the Euler element of `(C, θ)`, `B_a` the boundary states).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §4, unnumbered formula,
p. 34.
Catalogue: qt-con-operator-adding-handles-and-labelled-boundary-holes. -/
def handleHoleOperator [Module.Finite K C] (θ : C →ₗ[K] K)
    (hθ : ((LinearMap.mul K C).compr₂ θ).Nondegenerate) {L : Type*} (B : L → C) (g : ℕ)
    (h : L →₀ ℕ) : C :=
  (LinearMap.mul K C).eulerElement θ LinearMap.id hθ ^ g * h.prod fun a k => B a ^ k

/-- The partition function `Z(Σ) = θ(χ^g B^h)` of the genus `g` surface with `h` holes, all with the
boundary condition of boundary state `B`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §4.1, unnumbered formula,
p. 36.
Catalogue: qt-con-partition-function-of-a-surface-with-handles-and-boundary-ho. -/
def partitionFunction [Module.Finite K C] (θ : C →ₗ[K] K)
    (hθ : ((LinearMap.mul K C).compr₂ θ).Nondegenerate) (B : C) (g h : ℕ) : K :=
  θ ((LinearMap.mul K C).eulerElement θ LinearMap.id hθ ^ g * B ^ h)

end FrobeniusAlgebra

/-- The space-time `X = Spec C` of a commutative `ℂ`-algebra: its set of characters `C →ₐ[ℂ] ℂ`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §4, unnumbered, p.33.
Catalogue: qt-con-space-time-spec-c-and-the-vector-bundle-interpretation-of-th. -/
abbrev SpaceTime (C : Type u) [CommRing C] [Algebra ℂ C] : Type u := C →ₐ[ℂ] ℂ

namespace SpaceTime

variable {C : Type u} [CommRing C] [Algebra ℂ C]

/-- The basic idempotent `ε_x` of `x ∈ Spec C`: the idempotent with `x(ε_x) = 1` and `y(ε_x) = 0`
for `y ≠ x` (unique when `C` is finite-dimensional; unspecified if there is none).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, eq. (3.3), §3.1, p. 24.
Catalogue: qt-def-dilaton-field-of-a-semisimple-commutative-frobenius-algebra. -/
def basicIdempotent (x : SpaceTime C) : C :=
  Classical.epsilon fun e : C => IsIdempotentElem e ∧ x e = 1 ∧ ∀ y : SpaceTime C, y ≠ x → y e = 0

/-- The dilaton field `θ_x = θ_C(ε_x)` on the space-time of `(C, θ_C)`.
The source (p. 24) describes it through the trace; here it is `θ` applied to
`basicIdempotent x`. Here `C` is any commutative
`ℂ`-algebra and `θ` any linear form: the value may be `0`, and where `x` has no basic idempotent
it is `θ` of an unspecified element.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, eq. (3.3), §3.1, p. 24.
Catalogue: qt-def-dilaton-field-of-a-semisimple-commutative-frobenius-algebra. -/
def dilaton (θ : C →ₗ[ℂ] ℂ) (x : SpaceTime C) : ℂ := θ (basicIdempotent x)

/-- A choice of square roots `√θ_x` of the dilaton field, part of the data of the boundary category.
The source (p. 26) chooses such square roots for its non-zero `θ_x` (p. 24).
No field asks `root x ≠ 0`, and `dilaton θ x` may be `0` here: where the
chosen root vanishes, `openToOpen`, `openToClosed` and `cardyState`, which divide by it, give `0`
at `x` by `0⁻¹ = 0` and carry no meaning of the source there.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, eqs. (3.5)-(3.7),
pp. 25-26.
Catalogue: qt-con-explicit-vector-bundle-description-of-the-open-algebra-and-i. -/
structure SqrtDilaton (θ : C →ₗ[ℂ] ℂ) where
  /-- The chosen root `√θ_x`. -/
  root : SpaceTime C → ℂ
  /-- The chosen root squares to the dilaton: `(√θ_x)² = θ_x`. -/
  sq_root : ∀ x, root x ^ 2 = dilaton θ x

/-- A vector bundle on the finite space-time: a finite-dimensional space `W_x` over each point;
these are the boundary conditions of the semisimple theory (morphisms: the product category).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §4, unnumbered, p.33.
Catalogue: qt-con-space-time-spec-c-and-the-vector-bundle-interpretation-of-th. -/
abbrev Bundle (C : Type u) [CommRing C] [Algebra ℂ C] : Type (max u (v + 1)) :=
  SpaceTime C → FGModuleCat.{v} ℂ

/-- The open algebra `O_WW = ⊕_x End(W_x)` of a bundle `W`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, eqs. (3.5)-(3.7),
pp. 25-26.
Catalogue: qt-con-explicit-vector-bundle-description-of-the-open-algebra-and-i. -/
abbrev openAlgebra (W : Bundle.{u, v} C) : Type (max u v) := ∀ x, Module.End ℂ (W x)

/-- The closed-to-open map `ι_W : C → O_WW`, `φ ↦ ⊕_x x(φ) id_{W_x}` (so `ι_W(ε_x) = P_x`).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, eqs. (3.5)-(3.7),
pp. 25-26.
Catalogue: qt-con-explicit-vector-bundle-description-of-the-open-algebra-and-i. -/
def closedToOpen (W : Bundle.{u, v} C) : C →ₗ[ℂ] openAlgebra W :=
  LinearMap.pi fun x => Algebra.linearMap ℂ (Module.End ℂ (W x)) ∘ₗ (x : C →ₗ[ℂ] ℂ)

/-- The open-to-open map `π_{W'}^W(ψ) = ⊕_x (1/√θ_x) Tr(ψ_x) id_{W'_x}`.
Printed (p. 26, the third line of (3.7)) with the factor `1/√θ_x`, for the source's non-zero
`θ_x` (p. 24). Nothing here asks `s.root x ≠ 0`: where the chosen root vanishes the component at
`x` is `0`, by `0⁻¹ = 0`, and carries no meaning of the source.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, eqs. (3.5)-(3.7),
pp. 25-26.
Catalogue: qt-con-explicit-vector-bundle-description-of-the-open-algebra-and-i. -/
def openToOpen {θ : C →ₗ[ℂ] ℂ} (s : SqrtDilaton θ) (W W' : Bundle.{u, v} C) :
    openAlgebra W →ₗ[ℂ] openAlgebra W' :=
  LinearMap.pi fun x => (s.root x)⁻¹ •
    LinearMap.smulRight (LinearMap.trace ℂ (W x) ∘ₗ LinearMap.proj x) (1 : Module.End ℂ (W' x))

variable [Fintype (SpaceTime C)]

/-- The trace `θ_W(ψ) = Σ_x √θ_x Tr(ψ_x)` on the open algebra of a bundle `W`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, eqs. (3.5)-(3.7),
pp. 25-26.
Catalogue: qt-con-explicit-vector-bundle-description-of-the-open-algebra-and-i. -/
def openTrace {θ : C →ₗ[ℂ] ℂ} (s : SqrtDilaton θ) (W : Bundle.{u, v} C) : openAlgebra W →ₗ[ℂ] ℂ :=
  ∑ x, s.root x • (LinearMap.trace ℂ (W x) ∘ₗ LinearMap.proj x)

/-- The open-to-closed map `ι^W(ψ) = Σ_x Tr(ψ_x) ε_x / √θ_x`.
Printed (p. 26, the second line of (3.7)) with `ε_x/√θ_x`, for the source's non-zero `θ_x`
(p. 24). Nothing here asks `s.root x ≠ 0`: where the chosen root vanishes the summand at `x` is
`0`, by `0⁻¹ = 0`, and carries no meaning of the source.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, eqs. (3.5)-(3.7),
pp. 25-26.
Catalogue: qt-con-explicit-vector-bundle-description-of-the-open-algebra-and-i. -/
def openToClosed {θ : C →ₗ[ℂ] ℂ} (s : SqrtDilaton θ) (W : Bundle.{u, v} C) :
    openAlgebra W →ₗ[ℂ] C :=
  ∑ x, (s.root x)⁻¹ •
    LinearMap.smulRight (LinearMap.trace ℂ (W x) ∘ₗ LinearMap.proj x) (basicIdempotent x)

/-- The Cardy boundary state `B_W = Σ_x (dim W_x) ε_x / √θ_x` of a bundle `W`.
The source gives this formula on p. 34. The body divides by `s.root x`: where the chosen root
vanishes (only where `θ_x = 0`, outside the source's case) the term at `x` is `0`, by `a / 0 = 0`,
and carries no meaning of the source.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (4.5), p. 34.
Catalogue: qt-con-cardy-boundary-state-formula. -/
def cardyState {θ : C →ₗ[ℂ] ℂ} (s : SqrtDilaton θ) (W : Bundle.{u, v} C) : C :=
  ∑ x, ((finrank ℂ (W x) : ℂ) / s.root x) • basicIdempotent x

/-- The dilaton-twisted product `(B₁, B₂) ↦ S B₁ B₂` of boundary states, `S = Σ_x √θ_x ε_x`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (4.6), p. 35.
Catalogue: qt-con-dilaton-twisted-multiplication-on-boundary-states. -/
def dilatonTwistedMul {θ : C →ₗ[ℂ] ℂ} (s : SqrtDilaton θ) (b₁ b₂ : C) : C :=
  (∑ x, s.root x • basicIdempotent x) * b₁ * b₂

open Classical in
/-- The simple boundary condition `a_x` supported at `x`: the skyscraper line bundle, `ℂ` at `x`
and `0` elsewhere.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, eq. (3.9), p. 27.
Catalogue: qt-con-simple-boundary-condition-supported-at-a-single-point-of-spa. -/
def skyscraper (x : SpaceTime C) : Bundle.{u, 0} C :=
  fun y => FGModuleCat.of ℂ (Fin (if y = x then 1 else 0) → ℂ)

end SpaceTime

namespace CategoryTheory.Pi

universe w₀ v₁ v₂ u₁ u₂

variable {I : Type w₀} {D : I → Type u₁} [∀ i, Category.{v₁} (D i)]

/-- The product of preadditive categories is preadditive, with morphisms added pointwise (the
category of sections of a bundle of `ℂ`-linear categories over a discrete space-time).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §3.2, p. 27-28, prose.
Catalogue: qt-def-b-field. -/
instance preadditive [∀ i, Preadditive (D i)] : Preadditive (∀ i, D i) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f f' g := funext fun i => Preadditive.add_comp _ _ _ (f i) (f' i) (g i)
  comp_add _ _ _ f g g' := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (g' i)

/-- The product of `R`-linear categories is `R`-linear, with scalars acting pointwise.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §3.2, p. 27-28, prose.
Catalogue: qt-def-b-field. -/
instance linear (R : Type*) [Semiring R] [∀ i, Preadditive (D i)] [∀ i, Linear R (D i)] :
    Linear R (∀ i, D i) where
  homModule X Y := inferInstanceAs (Module R (∀ i, X i ⟶ Y i))
  smul_comp _ _ _ r f g := funext fun i => Linear.smul_comp _ _ _ r (f i) (g i)
  comp_smul _ _ _ f r g := funext fun i => Linear.comp_smul _ _ _ (f i) r (g i)

variable {E : I → Type u₂} [∀ i, Category.{v₂} (E i)]

/-- A product of `R`-linear functors is `R`-linear (so a family of `ℂ`-linear trivialisations of
the fibres of a `BField` is a `ℂ`-linear trivialisation of its sections).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §3.2, p. 27-28, prose.
Catalogue: qt-def-b-field. -/
instance linear_functor_pi (R : Type*) [Semiring R] [∀ i, Preadditive (D i)]
    [∀ i, Linear R (D i)] [∀ i, Preadditive (E i)] [∀ i, Linear R (E i)] (F : ∀ i, D i ⥤ E i)
    [∀ i, (F i).Linear R] : (Functor.pi F).Linear R where
  map_smul f r := funext fun i => Functor.Linear.map_smul (F := F i) (f i) r

end CategoryTheory.Pi

/-- A B-field on a discrete space-time `X`: a bundle of `ℂ`-linear categories over `X` whose fibres
are each `ℂ`-linearly equivalent to finite-dimensional vector spaces, with no chosen equivalence
(the ambiguity is the group of complex lines under `⊗`); boundary conditions are its sections.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §3.2, p. 27-28, prose.
Catalogue: qt-def-b-field. -/
structure BField (X : Type u) where
  /-- The fibre category over `x`. -/
  fibre : X → Type (w + 1)
  /-- The category structure of the fibre over `x`. -/
  [category : ∀ x, Category.{w} (fibre x)]
  /-- The additive structure on the morphisms of the fibre over `x`. -/
  [preadditive : ∀ x, Preadditive (fibre x)]
  /-- The `ℂ`-linear structure on the morphisms of the fibre over `x`. -/
  [linear : ∀ x, Linear ℂ (fibre x)]
  /-- Each fibre is `ℂ`-linearly equivalent to `FDVect = FGModuleCat ℂ` (no equivalence chosen). -/
  locallyTrivial : ∀ x, ∃ e : fibre x ≌ FGModuleCat.{w} ℂ, e.functor.Linear ℂ

attribute [instance] BField.category BField.preadditive BField.linear

end
