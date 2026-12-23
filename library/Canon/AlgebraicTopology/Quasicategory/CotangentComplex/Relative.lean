import Canon.AlgebraicTopology.Quasicategory.TangentBundle
/-!
# The relative cotangent complex

Relative cofiber sequences in the tangent bundle of an infinity-category, the relative cotangent
complex that they give for a morphism, and the squares of infinity-categories whose mates are
coCartesian.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace SSet

/-- The vertex `(i, j)` of the square `Δ¹ × Δ¹`.
See more: Lurie, Higher Algebra, Definition 7.3.3.1, unnumbered sub-definition.
Catalogue: ht-def-relative-cofiber-sequence-in-the-tangent-bundle. -/
abbrev squareVertex (i j : Fin 2) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

/-- A square `s : Δ¹ × Δ¹ ⟶ X` is a *pushout square*: its triangles
`(0,0) ⟶ (0,1) ⟶ (1,1)` and `(0,0) ⟶ (1,0) ⟶ (1,1)` form a `SSet.IsPushoutSquare`.
See more: Lurie, Higher Algebra, Definition 7.3.3.10.
Catalogue: ht-def-cocartesian-natural-transformation. -/
def IsPushoutSquareMap {X : SSet.{u}} (s : Δ[1] ⊗ Δ[1] ⟶ X) : Prop :=
  ∃ (x'' x y'' y : X _⦋0⦌) (f'' : Edge x'' y'') (g : Edge y'' y) (g'' : Edge x'' x)
    (f : Edge x y) (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
    τ₁.simplex = squareTriangle s 1 ∧ τ₂.simplex = squareTriangle s 0 ∧ IsPushoutSquare τ₁ τ₂

/-- A *relative cofiber sequence* for `p : T ⟶ C`: a square `σ` (`X ⟶ Y` over `0 ⟶ Z`) such that
`p ∘ σ` factors through the projection onto the first factor (the vertical edges become
degenerate in `C`), the corner `0 = σ(0, 1)` is a zero object of the fiber `T ×_C {p(0)}`, and
`σ` is a pushout square in `T`.
See more: Lurie, Higher Algebra, Definition 7.3.3.1, unnumbered sub-definition.
See more: Lurie, Higher Algebra, Definition 7.3.3.1.
Catalogue: ht-def-relative-cofiber-sequence-in-the-tangent-bundle. -/
def IsRelativeCofiberSequence {T C : SSet.{u}} (p : T ⟶ C) (σ : Δ[1] ⊗ Δ[1] ⟶ T) : Prop :=
  (∃ f : Δ[1] ⟶ C, σ ≫ p = fst Δ[1] Δ[1] ≫ f) ∧
  (∃ z : (fiber p (p.app _ (σ.app _ (squareVertex 0 1)))) _⦋0⦌,
    (pullback.fst p (const (X := Δ[0]) (p.app _ (σ.app _ (squareVertex 0 1))))).app _ z =
      σ.app _ (squareVertex 0 1) ∧ IsZeroVertex _ z) ∧
  IsPushoutSquareMap σ

/-- The ∞-category `E` of relative cofiber sequences: the part of the squares in `T` over the edges
of `C` (realised inside `Fun(Δ¹ × Δ¹, T)`, `pr₁^*` being a monomorphism) spanned by the relative
cofiber sequences.
See more: Lurie, Higher Algebra, Definition 7.3.3.1.
Catalogue: ht-def-relative-cotangent-complex. -/
def relativeCofiberSequences {T C : SSet.{u}} (p : T ⟶ C) :
    ((ihom (Δ[1] ⊗ Δ[1])).obj T).Subcomplex :=
  fullSubcomplex _ (fun σ => IsRelativeCofiberSequence p (homOfVertex σ)) ⊓
    (Subcomplex.range ((pre (fst Δ[1] Δ[1])).app C)).preimage ((ihom (Δ[1] ⊗ Δ[1])).map p)

/-- The restriction `ψ : E ⟶ Fun(Δ¹, T)` to the upper half `X ⟶ Y` (`t ↦ (t, 0)`) of the square.
See more: Lurie, Higher Algebra, Definition 7.3.3.1.
Catalogue: ht-def-relative-cotangent-complex. -/
def relativeCofiberSequencesRestrict {T C : SSet.{u}} (p : T ⟶ C) :
    (relativeCofiberSequences p : SSet.{u}) ⟶ (ihom Δ[1]).obj T :=
  (relativeCofiberSequences p).ι ≫
    (pre (lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)))).app T

/-- The *relative cotangent complex* data of a tangent bundle `τ : T_C ⟶ Fun(Δ¹, C)`, with
`p = τ ≫ ev₁`: the absolute cotangent complex functor `L : C ⟶ T_C`, a left adjoint of
`G = τ ≫ ev₀` in `SSet.QCat` (HA 7.3.2.14, carried as data), and a section `s` of the restriction
`ψ : E ⟶ Fun(Δ¹, T_C)` (a trivial Kan fibration, HTT 4.3.2.15).
See more: Lurie, Higher Algebra, Definition 7.3.3.1.
Catalogue: ht-def-relative-cotangent-complex. -/
structure RelativeCotangentComplex (C T : QCat.{u}) (τ : T.obj ⟶ (ihom Δ[1]).obj C.obj) where
  /-- `τ` is a tangent bundle of `C`. -/
  isTangentBundle : IsTangentBundle.{w} C.obj τ
  /-- The absolute cotangent complex functor `L : C ⟶ T_C`. -/
  cotangent : C ⟶ T
  /-- `L` is left adjoint to `G : T_C ⟶ Fun(Δ¹, C) ⟶ Fun({0}, C) ≃ C`. -/
  adj : Bicategory.Adjunction cotangent
    (ObjectProperty.homMk (τ ≫ evalAt C.obj (stdSimplex.obj₀Equiv.symm 0)) : T ⟶ C)
  /-- A section `s` of `ψ`. -/
  sec : (ihom Δ[1]).obj T.obj ⟶
    (relativeCofiberSequences (τ ≫ evalAt C.obj (stdSimplex.obj₀Equiv.symm 1)) : SSet.{u})
  sec_comp : sec ≫ relativeCofiberSequencesRestrict _ = 𝟙 _

/-- The *relative cotangent complex functor* `Fun(Δ¹, C) ⟶ T_C`, `(f : A ⟶ B) ↦ L_{B/A}`: the
composite `Fun(Δ¹, C) --L--> Fun(Δ¹, T_C) --s--> E --s₀--> T_C`, `s₀` the evaluation at `(1, 1)`.
See more: Lurie, Higher Algebra, Definition 7.3.3.1.
Catalogue: ht-def-relative-cotangent-complex. -/
def RelativeCotangentComplex.functor {C T : QCat.{u}} {τ : T.obj ⟶ (ihom Δ[1]).obj C.obj}
    (R : RelativeCotangentComplex.{w} C T τ) : (ihom Δ[1]).obj C.obj ⟶ T.obj :=
  (ihom Δ[1]).map R.cotangent.hom ≫ R.sec ≫ (relativeCofiberSequences _).ι ≫
    evalAt T.obj (squareVertex 1 1)

/-- A natural transformation `α : F ⟶ F'` of functors `C ⟶ D`, given as a homotopy
`α : C × Δ¹ ⟶ D`, is *coCartesian* if for every edge `e : c ⟶ c'` of `C` the square
`F(c) ⟶ F(c')`, `F'(c) ⟶ F'(c')` (vertical edges `α_c`, `α_{c'}`) is a pushout square in `D`.
See more: Lurie, Higher Algebra, Definition 7.3.3.10.
Catalogue: ht-def-cocartesian-natural-transformation. -/
def IsCocartesianNatTrans {C D : SSet.{u}} (α : C ⊗ Δ[1] ⟶ D) : Prop :=
  ∀ e : Δ[1] ⟶ C, IsPushoutSquareMap (e ▷ Δ[1] ≫ α)

/-- A square of ∞-categories `H : D ⟶ C`, `H' : D' ⟶ C'`, `G : D ⟶ D'`, `G' : C ⟶ C'`, commuting
up to the invertible 2-cell `ε : G ≫ H' ≅ H ≫ G'` of `SSet.QCat`, is *rectilinear* if `G` and `G'`
have left adjoints `F` and `F'` and the mate `F' ∘ H' ⟶ H ∘ F` of `ε` is represented by a
coCartesian natural transformation.
See more: Lurie, Higher Algebra, Definition 7.3.3.12.
Catalogue: ht-def-rectilinear-commutative-square-of-categories. -/
def IsRectilinearSquare {D C D' C' : QCat.{u}} (H : D ⟶ C) (H' : D' ⟶ C') (G : D ⟶ D')
    (G' : C ⟶ C') (ε : G ≫ H' ≅ H ≫ G') : Prop :=
  ∃ (F : D' ⟶ D) (F' : C' ⟶ C) (adj : Bicategory.Adjunction F G)
    (adj' : Bicategory.Adjunction F' G') (μ : D'.obj ⊗ Δ[1] ⟶ C.obj),
    IsHomotopyClassOf ((Bicategory.mateEquiv adj adj').symm ε.hom) μ ∧ IsCocartesianNatTrans μ

end SSet
