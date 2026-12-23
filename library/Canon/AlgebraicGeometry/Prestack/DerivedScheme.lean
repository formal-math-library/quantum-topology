import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.RingTheory.GradedAlgebra.Basic

universe w v' u' v u

open CategoryTheory Limits Opposite

/-- A connective commutative differential graded algebra over `k`: a `k`-algebra
`A = ⨁_{n ≥ 0} Aₙ` (homological grading) with a `k`-linear differential `d : Aₙ₊₁ → Aₙ`,
`d(A₀) = 0`, `d² = 0`, satisfying the Leibniz rule `d(ab) = (da)b + (-1)^m a(db)` for `a ∈ Aₘ`,
graded commutative `ab = (-1)^{mn} ba` for `a ∈ Aₘ`, `b ∈ Aₙ`, with `a² = 0` for `a` of odd degree.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.1, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, 1.1.1.
Catalogue: ht-def-connective-commutative-differential-graded-algebra. -/
structure ConnectiveCommDGAlgebra (k : Type u) [CommRing k] where
  /-- The underlying algebra `A`. -/
  carrier : Type v
  /-- The ring structure of `A`. -/
  [ring : Ring carrier]
  /-- The `k`-algebra structure of `A`. -/
  [algebra : Algebra k carrier]
  /-- The homological grading: `grading n` is `Aₙ`. -/
  grading : ℕ → Submodule k carrier
  /-- `A` is the internal direct sum of the `Aₙ`, and `Aₘ Aₙ ⊆ Aₘ₊ₙ`. -/
  [gradedAlgebra : GradedAlgebra grading]
  /-- The differential. -/
  d : carrier →ₗ[k] carrier
  /-- The differential lowers the degree by one. -/
  d_mem : ∀ (n : ℕ) (a : carrier), a ∈ grading (n + 1) → d a ∈ grading n
  /-- The differential vanishes in degree zero (connectivity). -/
  d_eq_zero_of_mem_zero : ∀ a ∈ grading 0, d a = 0
  /-- `d ∘ d = 0`. -/
  d_d : ∀ a, d (d a) = 0
  /-- The Koszul-signed Leibniz rule. -/
  d_mul : ∀ (m : ℕ) (a b : carrier), a ∈ grading m →
    d (a * b) = d a * b + (-1 : k) ^ m • (a * d b)
  /-- Graded commutativity with the Koszul sign. -/
  mul_comm_of_mem : ∀ (m n : ℕ) (a b : carrier), a ∈ grading m → b ∈ grading n →
    a * b = (-1 : k) ^ (m * n) • (b * a)
  /-- Elements of odd degree square to zero (strict graded commutativity). -/
  mul_self_of_odd : ∀ (n : ℕ) (a : carrier), a ∈ grading n → Odd n → a * a = 0

attribute [instance] ConnectiveCommDGAlgebra.ring ConnectiveCommDGAlgebra.algebra
  ConnectiveCommDGAlgebra.gradedAlgebra

namespace AlgebraicGeometry.Prestack

variable {C : Type u} [Category.{v} C]

/-- A `Type`-valued prestack `Y` on a test category `C` of affines is a (separated) scheme if
(1) it satisfies `J`-descent; (2) its diagonal is affine schematic, with base changes in `Cl`
(closed embeddings); (3) it has a Zariski atlas: maps `fᵢ : Sᵢ → Y` from affines, affine schematic
with base changes in `O` (open embeddings), such that every `y ∈ Y(T)` lifts to some `Sᵢ` on a
`K`-covering sieve of `T`. This is GR's definition over a parametric site with 0-truncated
prestacks; the derived notion (derived affines, derived fibre products) is not realised here.
Auxiliary: the printed notion, over derived prestacks, is `ComplementaryLemmas.DerivedScheme.IsScheme`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.6, unnumbered
(auxiliary; the printed notion is `ComplementaryLemmas.DerivedScheme.IsScheme`).
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers, §3.3, unnumbered
(auxiliary; BFN prints no diagonal clause).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, §3.1.1, unnumbered
(auxiliary; the printed notion is `ComplementaryLemmas.DerivedScheme.IsScheme`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, §0.3.3, unnumbered
(auxiliary; the printed notion is `ComplementaryLemmas.DerivedScheme.IsScheme`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, §3.1.1
(auxiliary; the printed notion is `ComplementaryLemmas.DerivedScheme.IsScheme`).
Catalogue: ht-def-derived-scheme. -/
structure IsScheme (J K : GrothendieckTopology C) (O Cl : MorphismProperty C)
    (Y : Cᵒᵖ ⥤ Type v) : Prop where
  /-- (1) Descent for `J`. -/
  isSheaf : Presieve.IsSheaf J Y
  /-- (2) The diagonal is affine schematic with base changes in `Cl`. -/
  diag_mem : Cl.presheaf (diag Y)
  /-- (3) A Zariski atlas. -/
  atlas : ∃ (ι : Type v) (S : ι → C) (f : ∀ i, yoneda.obj (S i) ⟶ Y), (∀ i, O.presheaf (f i)) ∧
    ∀ ⦃T : C⦄ (y : Y.obj (op T)), ∃ R ∈ K T, ∀ ⦃T' : C⦄ (g : T' ⟶ T), R g →
      ∃ (i : ι) (s : T' ⟶ S i), (f i).app (op T') s = Y.map g.op y

/-- A prestack is a scheme (`IsScheme`) admitting a finite Zariski atlas by affines in the class
`aft`, a parameter. This is a parametric helper, not GR's `Sch^aft`, whose objects are the derived
prestacks with `DerivedGeometry.Prestack.IsSchemeAlmostFiniteType`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2, unnumbered
(auxiliary; the printed notion is `DerivedGeometry.Prestack.IsSchemeAlmostFiniteType`).
Catalogue: ht-not-schemes-almost-of-finite-type-notation. -/
structure IsSchemeAft (J K : GrothendieckTopology C) (O Cl : MorphismProperty C)
    (aft : ObjectProperty C) (Y : Cᵒᵖ ⥤ Type v) : Prop where
  /-- `Y` is a scheme. -/
  isScheme : IsScheme J K O Cl Y
  /-- A finite Zariski atlas by affines almost of finite type. -/
  finiteAtlas : ∃ (ι : Type v) (_ : Finite ι) (S : ι → C) (f : ∀ i, yoneda.obj (S i) ⟶ Y),
    (∀ i, aft (S i)) ∧ (∀ i, O.presheaf (f i)) ∧
    ∀ ⦃T : C⦄ (y : Y.obj (op T)), ∃ R ∈ K T, ∀ ⦃T' : C⦄ (g : T' ⟶ T), R g →
      ∃ (i : ι) (s : T' ⟶ S i), (f i).app (op T') s = Y.map g.op y

/-- The full subcategory of prestacks on `IsSchemeAft`. Like `IsScheme`, it is taken over a
parametric site with 0-truncated prestacks (the class `aft` is a parameter); it is a parametric
helper, not GR's `Sch^aft`, whose objects are the derived prestacks with
`DerivedGeometry.Prestack.IsSchemeAlmostFiniteType`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2, unnumbered
(auxiliary; the printed notion is `DerivedGeometry.Prestack.IsSchemeAlmostFiniteType`).
Catalogue: ht-not-schemes-almost-of-finite-type-notation. -/
abbrev SchemeAft (J K : GrothendieckTopology C) (O Cl : MorphismProperty C)
    (aft : ObjectProperty C) : Type (max u (v + 1)) :=
  ObjectProperty.FullSubcategory (IsSchemeAft J K O Cl aft)

end AlgebraicGeometry.Prestack

namespace CategoryTheory.Pseudofunctor

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})
  (Y : Cᵒᵖ ⥤ Type w)

/-- An object of `F(Y) = lim_{(S, y : S → Y)} F(S)`, the pseudo-limit of `F` over the affines
over the prestack `Y`: an object `M(S, y)` of `F(S)` for every `y ∈ Y(S)`, and for any two maps
`f₁ : T → S₁`, `f₂ : T → S₂` with `f₁^* y₁ = f₂^* y₂` a map `f₁^* M(S₁, y₁) → f₂^* M(S₂, y₂)`,
compatible with pullback, the identity on equal maps, and transitive. This is the
(2,1)-categorical truncation of GR's ∞-categorical limit, for any pseudofunctor `F` on any `C`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.2, unnumbered.
Catalogue: ht-def-sheaves-on-a-prestack-as-a-limit. -/
structure PresheafLimit where
  /-- The object over `y ∈ Y(S)`. -/
  obj (S : C) (y : Y.obj (op S)) : F.obj (.mk (op S))
  /-- The comparison maps. -/
  hom ⦃T S₁ S₂ : C⦄ (f₁ : T ⟶ S₁) (f₂ : T ⟶ S₂) ⦃y₁ y₂⦄ (h : Y.map f₁.op y₁ = Y.map f₂.op y₂) :
    (F.map f₁.op.toLoc).toFunctor.obj (obj S₁ y₁) ⟶ (F.map f₂.op.toLoc).toFunctor.obj (obj S₂ y₂)
  /-- The comparison maps are compatible with pullback. -/
  pullHom_hom ⦃T' T S₁ S₂ : C⦄ (g : T' ⟶ T) (f₁ : T ⟶ S₁) (f₂ : T ⟶ S₂) (gf₁ : T' ⟶ S₁)
    (gf₂ : T' ⟶ S₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) ⦃y₁ y₂⦄
    (h : Y.map f₁.op y₁ = Y.map f₂.op y₂) (h' : Y.map gf₁.op y₁ = Y.map gf₂.op y₂) :
    pullHom (hom f₁ f₂ h) g gf₁ gf₂ hgf₁ hgf₂ = hom gf₁ gf₂ h'
  /-- The comparison map of a pair of equal maps is the identity. -/
  hom_self ⦃T S : C⦄ (f : T ⟶ S) (y : Y.obj (op S)) :
    hom f f (rfl : Y.map f.op y = Y.map f.op y) = 𝟙 _
  /-- The comparison maps compose. -/
  hom_comp ⦃T S₁ S₂ S₃ : C⦄ (f₁ : T ⟶ S₁) (f₂ : T ⟶ S₂) (f₃ : T ⟶ S₃) ⦃y₁ y₂ y₃⦄
    (h₁₂ : Y.map f₁.op y₁ = Y.map f₂.op y₂) (h₂₃ : Y.map f₂.op y₂ = Y.map f₃.op y₃) :
    hom f₁ f₂ h₁₂ ≫ hom f₂ f₃ h₂₃ = hom f₁ f₃ (h₁₂.trans h₂₃)

namespace PresheafLimit

variable {F Y}

/-- A morphism in `F(Y) = lim_{S → Y} F(S)`: maps `M(S, y) → M'(S, y)` commuting with the
comparison maps.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.2, unnumbered.
Catalogue: ht-def-sheaves-on-a-prestack-as-a-limit. -/
@[ext]
structure Hom (D₁ D₂ : F.PresheafLimit Y) where
  /-- The components. -/
  hom (S : C) (y : Y.obj (op S)) : D₁.obj S y ⟶ D₂.obj S y
  /-- Compatibility with the comparison maps. -/
  comm ⦃T S₁ S₂ : C⦄ (f₁ : T ⟶ S₁) (f₂ : T ⟶ S₂) ⦃y₁ y₂⦄ (h : Y.map f₁.op y₁ = Y.map f₂.op y₂) :
    (F.map f₁.op.toLoc).toFunctor.map (hom S₁ y₁) ≫ D₂.hom f₁ f₂ h =
      D₁.hom f₁ f₂ h ≫ (F.map f₂.op.toLoc).toFunctor.map (hom S₂ y₂) := by cat_disch

attribute [reassoc (attr := local simp)] Hom.comm

/-- The category `Shv(Y) = lim_{S → Y} Shv(S)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.2, unnumbered.
Catalogue: ht-def-sheaves-on-a-prestack-as-a-limit. -/
instance : Category (F.PresheafLimit Y) where
  Hom := Hom
  id _ := { hom _ _ := 𝟙 _ }
  comp φ ψ := { hom S y := φ.hom S y ≫ ψ.hom S y }

end PresheafLimit

end CategoryTheory.Pseudofunctor
