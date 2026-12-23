import Canon.AlgebraicGeometry.Stack.BunG.HiggsBundle
import Canon.AlgebraicGeometry.Stack.BunG.Higgs.Cameral
import Canon.ClassicalLanglands.DiagonalNeighbourhood

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj

namespace AlgebraicGeometry

/-- The affine line `𝔸¹_X → X`, the scheme of scalars `𝒪` over `X`.
See more: ben-zvi-nadler-betti, §1.1, unnumbered.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
def affineLineOver (X : Scheme.{u}) : Over X := Over.mk (𝔸(PUnit.{u + 1}; X) ↘ X)

end AlgebraicGeometry

namespace ComplementaryLemmas

open AlgebraicGeometry

/-- The maps from a scheme `T` over `X` to the affine line are the functions on `T`.
See more: ben-zvi-nadler-betti, §1.1, unnumbered.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
def functionEquiv {X : Scheme.{u}} (T : Over X) : (T ⟶ affineLineOver X) ≃ Γ(T.left, ⊤) where
  toFun f := f.left.appTop (AffineSpace.coord X PUnit.unit)
  invFun s := Over.homMk (AffineSpace.homOfVector T.hom fun _ => s)
    (AffineSpace.homOfVector_over _ _)
  left_inv f := by
    ext1
    apply AffineSpace.hom_ext
    · exact Eq.trans (AffineSpace.homOfVector_over _ _) (Over.w f).symm
    · rintro ⟨⟩
      exact AffineSpace.homOfVector_appTop_coord ..
  right_inv s := by
    exact AffineSpace.homOfVector_appTop_coord ..

end ComplementaryLemmas

namespace AlgebraicGeometry

/-- The multiplicative monoid scheme of `𝔸¹_X` (its units are `𝔾_m`): it represents
`T ↦ Γ(T, 𝒪_T)` with the multiplication of functions.
See more: ben-zvi-nadler-betti, §1.1, unnumbered.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
instance affineLineOver.monObj (X : Scheme.{u}) : MonObj (affineLineOver X) :=
  MonObj.ofRepresentableBy _
    { obj T := MonCat.of Γ(T.unop.left, ⊤)
      map g := MonCat.ofHom g.unop.left.appTop.hom.toMonoidHom
      map_id _ := MonCat.hom_ext (MonoidHom.ext fun _ => rfl)
      map_comp _ _ := MonCat.hom_ext (MonoidHom.ext fun _ => rfl) }
    { homEquiv := ComplementaryLemmas.functionEquiv _
      homEquiv_comp _ _ := rfl }

/-- The additive group scheme `(𝔸¹_X, +) = 𝔾_a × X`, written multiplicatively: it represents
`T ↦ Γ(T, 𝒪_T)` with the addition of functions. Not an instance (the multiplicative notation of
`𝔸¹_X` is its monoid of functions, `affineLineOver.monObj`); it feeds `affineLineOver.addGrpObj`.
See more: ben-zvi-nadler-betti, §1.1, unnumbered.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
@[instance_reducible]
def affineLineOver.multiplicativeCommGrpObj (X : Scheme.{u}) : CommGrpObj (affineLineOver X) :=
  CommGrpObj.ofRepresentableBy _
    { obj T := CommGrpCat.of (Multiplicative Γ(T.unop.left, ⊤))
      map g := CommGrpCat.ofHom
        (AddMonoidHom.toMultiplicative g.unop.left.appTop.hom.toAddMonoidHom)
      map_id _ := CommGrpCat.hom_ext (MonoidHom.ext fun _ => rfl)
      map_comp _ _ := CommGrpCat.hom_ext (MonoidHom.ext fun _ => rfl) }
    { homEquiv := (ComplementaryLemmas.functionEquiv _).trans Multiplicative.ofAdd
      homEquiv_comp _ _ := rfl }

/-- The additive group scheme structure of `𝔸¹_X` (`𝔾_a × X`, addition of functions), so that
scalars `λ + μ` are formed.
See more: ben-zvi-nadler-betti, §1.1, unnumbered.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
instance affineLineOver.addGrpObj (X : Scheme.{u}) : AddGrpObj (affineLineOver X) :=
  let G := affineLineOver.multiplicativeCommGrpObj X
  { zero := G.one
    add := G.mul
    zero_add := G.one_mul
    add_zero := G.mul_one
    add_assoc := G.mul_assoc
    neg := G.inv
    left_neg := G.left_inv
    right_neg := G.right_inv }

/-- The additive group scheme `𝔸¹_X` is commutative.
See more: ben-zvi-nadler-betti, §1.1, unnumbered.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
instance affineLineOver.isCommAddMonObj (X : Scheme.{u}) : IsCommAddMonObj (affineLineOver X) :=
  ⟨(affineLineOver.multiplicativeCommGrpObj X).mul_comm⟩

end AlgebraicGeometry

namespace ComplementaryLemmas

open AlgebraicGeometry

variable {X S : Scheme.{u}} (p : X ⟶ S)

/-- The pairs `(x, y)` of infinitesimally near points of `X` over `S`: the first neighbourhood of
the diagonal, as a scheme over `X` by `(x, y) ↦ x`. Its functions are `𝒪_X ⊕ Ω_{X/S}`, and a
function `f` on `X` has the differential `f(y) - f(x)`.
See more: ben-zvi-nadler-betti, §1.1, unnumbered.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
abbrev nearPoints : Over X := Over.mk (Scheme.diagonalNeighbourhood.fst p 1)

/-- The `1`-forms on `T → X` with values in the Lie algebra of a group scheme `𝒢` over `X`, that is
the sections over `T` of `Lie(𝒢) ⊗ Ω_{X/S}`: the maps `x : T ×_X {(x, y) near} → 𝒢` over `X` with
value `1` at the pairs `(x, x)`. With the dual numbers in place of the near points this is the
Lie algebra of `𝒢`.
See more: ben-zvi-nadler-betti, §1.1, unnumbered.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
def lieForms (𝒢 : Over X) [GrpObj 𝒢] (T : Over X) : Subgroup (T ⊗ nearPoints p ⟶ 𝒢) where
  carrier := {x | ∀ e : T ⟶ nearPoints p,
    e.left ≫ Scheme.diagonalNeighbourhood.snd p 1 = T.hom → lift (𝟙 T) e ≫ x = 1}
  one_mem' _ _ := MonObj.comp_one _
  mul_mem' {x y} hx hy e he := by rw [MonObj.comp_mul, hx e he, hy e he, mul_one]
  inv_mem' {x} hx e he := by rw [GrpObj.comp_inv, hx e he, inv_one]

/-- The map `m` moves a point `y` near `x` to the point `x + λ(y - x)` near `x`, for a function `λ`
on `T`: `f(m(t, y)) - f(x) = λ(t) (f(y) - f(x))` for every local function `f` on `X`. So it
multiplies the differential of `f` by `λ`.
See more: ben-zvi-nadler-betti, §1.1, unnumbered.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
def IsScaling {T : Over X} (l : Γ(T.left, ⊤)) (m : T ⊗ nearPoints p ⟶ nearPoints p) : Prop :=
  let x : (T ⊗ nearPoints p).left ⟶ X := (T ⊗ nearPoints p).hom
  let y : (T ⊗ nearPoints p).left ⟶ X :=
    (snd T (nearPoints p)).left ≫ Scheme.diagonalNeighbourhood.snd p 1
  let z : (T ⊗ nearPoints p).left ⟶ X := m.left ≫ Scheme.diagonalNeighbourhood.snd p 1
  ∀ (U : X.Opens) (V : (T ⊗ nearPoints p).left.Opens) (hx : V ≤ x ⁻¹ᵁ U) (hy : V ≤ y ⁻¹ᵁ U)
    (hz : V ≤ z ⁻¹ᵁ U) (f : Γ(X, U)), z.appLE U V hz f - x.appLE U V hx f =
      (fst T (nearPoints p)).left.appLE ⊤ V le_top l * (y.appLE U V hy f - x.appLE U V hx f)

end ComplementaryLemmas

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢]

/-- The coefficient scheme `A = Lie(𝒢) ⊗ Ω_{X/S}` of Higgs fields for a group scheme `𝒢` over `X`:
a scheme `A → X` whose points are the `1`-forms with values in the Lie algebra of `𝒢`
(`ComplementaryLemmas.lieForms`), with their addition (the product of `𝒢`), the adjoint action of `𝒢`
(conjugation) and the scalar action of the multiplicative monoid of `𝔸¹_X`. The action of `𝒢` is
additive and the scalar action distributes over `+`, is additive in the scalar
(`(λ + μ)θ = λθ + μθ`, with the additive group `affineLineOver.addGrpObj` of `𝔸¹_X`) and commutes
with the action of `𝒢`. Nothing is asked of `p : X ⟶ S` and `𝒢`: the source has a smooth projective
curve `X` and a reductive group, for which `A` exists and is a vector bundle on `X`.
See more: ben-zvi-nadler-betti, §1.1, unnumbered.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
structure HiggsCoefficient where
  /-- The total space `A` of `Lie(𝒢) ⊗ Ω_{X/S}`. -/
  tot : Over X
  [addGrpObj : AddGrpObj tot]
  [isCommAddMonObj : IsCommAddMonObj tot]
  /-- The adjoint action `𝒢 ×_X A → A`. -/
  [modObj : ModObj 𝒢 tot]
  /-- The scalar action `𝔸¹_X ×_X A → A`, `(λ, θ) ↦ λθ` (on `𝔾_m`, the Hitchin action). -/
  [scalarAction : ModObj (affineLineOver X) tot]
  smul_add : 𝒢 ◁ σ[tot] ≫ ModObj.smul (M := 𝒢) (X := tot) =
    lift (𝒢 ◁ fst tot tot ≫ ModObj.smul (M := 𝒢) (X := tot))
      (𝒢 ◁ snd tot tot ≫ ModObj.smul (M := 𝒢) (X := tot)) ≫ σ[tot]
  smul_zero : 𝒢 ◁ ζ[tot] ≫ ModObj.smul (M := 𝒢) (X := tot) = toUnit _ ≫ ζ[tot]
  scalar_smul_add : affineLineOver X ◁ σ[tot] ≫ ModObj.smul (M := affineLineOver X) (X := tot) =
    lift (affineLineOver X ◁ fst tot tot ≫ ModObj.smul (M := affineLineOver X) (X := tot))
      (affineLineOver X ◁ snd tot tot ≫ ModObj.smul (M := affineLineOver X) (X := tot)) ≫
        σ[tot]
  scalar_smul_comm : 𝒢 ◁ ModObj.smul (M := affineLineOver X) (X := tot) ≫
      ModObj.smul (M := 𝒢) (X := tot) =
    lift (snd 𝒢 _ ≫ fst (affineLineOver X) tot)
      (lift (fst 𝒢 _) (snd 𝒢 _ ≫ snd (affineLineOver X) tot) ≫
        ModObj.smul (M := 𝒢) (X := tot)) ≫ ModObj.smul (M := affineLineOver X) (X := tot)
  /-- Linearity in the scalar: `(λ + μ)θ = λθ + μθ` (so `0 · θ = 0`). -/
  add_smul : σ[affineLineOver X] ▷ tot ≫ ModObj.smul (M := affineLineOver X) (X := tot) =
    lift (lift (fst _ tot ≫ fst (affineLineOver X) (affineLineOver X)) (snd _ tot) ≫
        ModObj.smul (M := affineLineOver X) (X := tot))
      (lift (fst _ tot ≫ snd (affineLineOver X) (affineLineOver X)) (snd _ tot) ≫
        ModObj.smul (M := affineLineOver X) (X := tot)) ≫ σ[tot]
  /-- The points of `A` over `T → X` are the `1`-forms on `T` with values in `Lie(𝒢)`. -/
  form (T : Over X) : (T ⟶ tot) ≃ ComplementaryLemmas.lieForms p 𝒢 T
  form_comp {T T' : Over X} (h : T' ⟶ T) (θ : T ⟶ tot) :
    (form T' (h ≫ θ)).1 = h ▷ ComplementaryLemmas.nearPoints p ≫ (form T θ).1
  form_add {T : Over X} (θ θ' : T ⟶ tot) : form T (θ + θ') = form T θ * form T θ'
  /-- The action of `𝒢` is the adjoint action. -/
  form_smul {T : Over X} (g : T ⟶ 𝒢) (θ : T ⟶ tot) :
    (form T (lift g θ ≫ ModObj.smul (M := 𝒢) (X := tot))).1 =
      (fst T _ ≫ g) * (form T θ).1 * (fst T _ ≫ g)⁻¹
  /-- The scalar `λ` multiplies the form by `λ`. -/
  form_scalar {T : Over X} (l : T ⟶ affineLineOver X) (θ : T ⟶ tot)
    (m : T ⊗ ComplementaryLemmas.nearPoints p ⟶ ComplementaryLemmas.nearPoints p)
    (hm : ComplementaryLemmas.IsScaling p (ComplementaryLemmas.functionEquiv T l) m) :
    (form T (lift l θ ≫ ModObj.smul (M := affineLineOver X) (X := tot))).1 =
      lift (fst T _) m ≫ (form T θ).1

attribute [instance] HiggsCoefficient.addGrpObj HiggsCoefficient.isCommAddMonObj
  HiggsCoefficient.modObj HiggsCoefficient.scalarAction

variable {𝒢} in
/-- The moduli stack `Higgs_𝒢` of `𝒢`-Higgs bundles over `Sch/S`: a point over `T → S` is a point
`(T, P)` of `Bun_𝒢` (a `𝒢`-torsor `P` on `X ×_S T`) with a Higgs field `θ ∈ H⁰(ad P ⊗ Ω)`, a
`𝒢`-equivariant morphism `θ : P → A` over `X` to the coefficient scheme `A = Lie(𝒢) ⊗ Ω_{X/S}`; a
morphism is a morphism of `Bun_𝒢` carrying `θ` to `θ`. This is the stack of pairs
`Bun.WithEquivariantSection p 𝒢 A` (with its category structure and its functor to `Bun_𝒢`).
See more: ben-zvi-nadler-betti, §1.1, unnumbered.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
abbrev HiggsStack (A : HiggsCoefficient p 𝒢) : Type _ := Bun.WithEquivariantSection p 𝒢 A.tot

end AlgebraicGeometry
