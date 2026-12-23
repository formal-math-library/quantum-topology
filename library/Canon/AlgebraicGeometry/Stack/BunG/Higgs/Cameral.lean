import Canon.AlgebraicGeometry.Stack.BunG.VectorBundle
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Sites.Sheaf

noncomputable section

universe u w

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] (𝒱 : Over X) [ModObj 𝒢 𝒱]

/-- A point of the stack of pairs `(F, η)` over `T → S`: a `𝒢`-torsor `F` on `X ×_S T` and a
section `η` of `F ×^𝒢 𝒱` (for `𝒱 = tot(V ⊗ ω_X)`, of `V_F ⊗ ω_X`), as an equivariant map `F → 𝒱`.
See more: beilinson-drinfeld-hitchin, p. 52, prose.
Catalogue: rt-def-stack-m-c. -/
structure Bun.WithEquivariantSection where
  /-- The point `(T, F)` of `Bun_𝒢`. -/
  toBun : Bun p 𝒢
  /-- The section `η`, as a `𝒢`-equivariant map `F → 𝒱` over `X`. -/
  sec : toBun.torsor.tot ⟶ 𝒱
  [isModHom : IsModHom 𝒢 sec]

attribute [instance] Bun.WithEquivariantSection.isModHom

variable {p 𝒢 𝒱}

/-- The stack of pairs: a morphism `(F, η) → (F', η')` is a morphism `φ` of `Bun_𝒢` with
`η' ∘ φ = η`.
See more: beilinson-drinfeld-hitchin, p. 52, prose.
Catalogue: rt-def-stack-m-c. -/
instance : Category (Bun.WithEquivariantSection p 𝒢 𝒱) where
  Hom a b := {f : a.toBun ⟶ b.toBun // Bun.Hom.tot f ≫ b.sec = a.sec}
  id a := ⟨𝟙 a.toBun, Category.id_comp a.sec⟩
  comp {a b c} f g := ⟨f.1 ≫ g.1, by
    rw [show Bun.Hom.tot (f.1 ≫ g.1) = Bun.Hom.tot f.1 ≫ Bun.Hom.tot g.1 from rfl,
      Category.assoc, g.2, f.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The structure functor `(F, η) ↦ F` of the stack of pairs to `Bun_𝒢` (and through `Bun_𝒢`,
to `Sch/S`).
See more: beilinson-drinfeld-hitchin, p. 52, prose.
Catalogue: rt-def-stack-m-c. -/
def Bun.WithEquivariantSection.forget : Bun.WithEquivariantSection p 𝒢 𝒱 ⥤ Bun p 𝒢 where
  obj a := a.toBun
  map f := Subtype.val f

/-- The projection `X ×_S T → T` of a point `(T, F)` of `Bun_𝒢`.
See more: beilinson-drinfeld-hitchin, p. 52, prose.
Catalogue: rt-def-stack-m-c. -/
abbrev Bun.baseProj (a : Bun p 𝒢) : ((Over.pullback p).obj a.base).left ⟶ a.base.left :=
  pullback.fst a.base.hom p

/-- `η(x) ∉ D` for every point `x` of `X ×_S T`: no point of `F` is sent into `D`.
See more: beilinson-drinfeld-hitchin, p. 52, prose.
Catalogue: rt-def-stack-m-c. -/
def Bun.WithEquivariantSection.AvoidsEverywhere (a : Bun.WithEquivariantSection p 𝒢 𝒱)
    (D : Set 𝒱.left) : Prop :=
  ∀ f : a.toBun.torsor.tot.left, a.sec.left f ∉ D

/-- `η(x) ∉ D` for generic `x`, fibrewise: on every fibre `X_t` of `X ×_S T → T`, the points `x`
with `η(x) ∉ D` (the images of the points `f` of `F` with `η(f) ∉ D`) are dense.
See more: beilinson-drinfeld-hitchin, p. 52, prose.
Catalogue: rt-def-stack-m-c. -/
def Bun.WithEquivariantSection.AvoidsGenerically (a : Bun.WithEquivariantSection p 𝒢 𝒱)
    (D : Set 𝒱.left) : Prop :=
  ∀ t : a.toBun.base.left, a.toBun.baseProj ⁻¹' {t} ⊆
    closure (a.toBun.torsor.proj.left '' {f : a.toBun.torsor.tot.left | a.sec.left f ∉ D} ∩
      a.toBun.baseProj ⁻¹' {t})

variable (p 𝒢 𝒱)

/-- The stack `M_C` (`𝒢 = X × L`, `𝒱 = tot(V ⊗ ω_X)`): pairs `(F, η)`, `F` an `L`-bundle and
`η ∈ H⁰(X, V_F ⊗ ω_X)` with `η(x) ∉ D₁` for all `x` and `η(x) ∉ D₂` for generic `x`.
See more: beilinson-drinfeld-hitchin, p. 52, prose.
Catalogue: rt-def-stack-m-c. -/
abbrev StackMC (D₁ D₂ : Set 𝒱.left) :=
  ObjectProperty.FullSubcategory fun a : Bun.WithEquivariantSection p 𝒢 𝒱 =>
    a.AvoidsEverywhere D₁ ∧ a.AvoidsGenerically D₂

/-- The stack `Y_C` (`𝒢 = X × P`, `𝒱 = tot(𝔤₂ ⊗ ω_X)`, `gen = tot(𝔤₂^gen ⊗ ω_X)` the open locus
of generic elements): pairs `(F, η)` with `η(x)` generic for almost all `x`.
See more: beilinson-drinfeld-hitchin, p. 51, prose.
Catalogue: rt-def-stack-y-c-degree-strata-y-c-u. -/
abbrev StackYC (gen : Set 𝒱.left) :=
  ObjectProperty.FullSubcategory fun a : Bun.WithEquivariantSection p 𝒢 𝒱 =>
    a.AvoidsGenerically genᶜ

end AlgebraicGeometry

namespace CategoryTheory

variable {C : Type*} [Category C] (J : GrothendieckTopology C)

/-- A short exact sequence `0 → BZ → H → P → 0` of commutative group stacks on `(C, J)`, `H` in
Deligne's model `[K₋₁ →d K₀]`: `band : Z → K₋₁` is a kernel of `d` (so `BZ → H` is injective and
`Z` is the automorphism sheaf of `H`) and `pr : K₀ → P` a cokernel of `d` in sheaves (`P` is the
coarse moduli space, `pr` the projection). For `H = Higgs_{0,C̃}`: `Z = Z(G)`, `P = P_C̃`.
See more: donagi-pantev-langlands-hitchin, §4.7.2, unnumbered (formula (21)).
Catalogue: rt-con-short-exact-sequence-gerbe-higgs-0-c. -/
structure GroupStackExtension (Z P : Sheaf J AddCommGrpCat.{w}) where
  /-- `K₋₁`. -/
  obj₁ : Sheaf J AddCommGrpCat.{w}
  /-- `K₀`. -/
  obj₀ : Sheaf J AddCommGrpCat.{w}
  /-- The differential `d : K₋₁ → K₀`. -/
  d : obj₁ ⟶ obj₀
  /-- `BZ → H`. -/
  band : Z ⟶ obj₁
  /-- The projection `pr : H → P`. -/
  pr : obj₀ ⟶ P
  band_d : band ≫ d = 0
  d_pr : d ≫ pr = 0
  isKernel : IsLimit (KernelFork.ofι band band_d)
  isCokernel : IsColimit (CokernelCofork.ofπ pr d_pr)

end CategoryTheory
