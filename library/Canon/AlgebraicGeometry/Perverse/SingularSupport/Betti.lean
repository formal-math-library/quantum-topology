import Canon.AlgebraicGeometry.Perverse.SingularSupport
import Canon.AlgebraicGeometry.Perverse.SingularSupport.Analytic
import Canon.AlgebraicGeometry.Perverse.SpaceDiagram
import Canon.AlgebraicGeometry.Stack.Artin.ComplexPoints
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

universe w w' v u

noncomputable section

open AlgebraicGeometry ComplementaryLemmas CategoryTheory Opposite

namespace AlgebraicGeometry

namespace MicrolocalSheafTheory

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

/-- The conormal `T*_Z X ⊆ T*X` of `i : Z ⟶ X`: the cotangent vectors of `X` at the points of `Z`
that are killed by the codifferential `Z ×_X T*X → T*Z`.
See more: agkrrv-restricted-variation, §G.7.3, unnumbered (via §F.6.3).
Catalogue: rt-def-conical-lagrangian-subset-cotangent-space-algebraic-stack. -/
def conormal {Z : Over (Spec (.of k))} (i : Z ⟶ X) : Set (CotangentVector X) :=
  CotangentVectorAlong.vector (f := i) ''
    (CotangentVectorAlong.pullback ⁻¹' CotangentVector.zeroSection Z)

/-- `Λ ⊆ T*X` is conical Lagrangian: `Λ` is conical and is a union `⋃ⱼ closure(T*_{Zⱼ} X)` of
closures of conormals of smooth locally closed subschemes `Zⱼ ⊆ X` (immersions). The union is
locally finite: every point of `X` has a neighbourhood that meets only finitely many of the `Zⱼ`,
so it is finite if `X` is of finite type. `Λ = ∅` is allowed (the empty union).
See more: ben-zvi-sakellaridis-venkatesh-relative, §B.4.3, unnumbered.
See more: agkrrv-restricted-variation, §G.2.1, §G.2.3.
Catalogue: rt-def-betti-sheaves-singular-support-shv-b. -/
def IsConicalLagrangian (Λ : Set (CotangentVector X)) : Prop :=
  IsConical Λ ∧ ∃ (ι : Type u) (Z : ι → Over (Spec (.of k))) (i : ∀ j, Z j ⟶ X),
    LocallyFinite (fun j => Set.range (i j).left) ∧
      (∀ j, IsImmersion (i j).left ∧ Smooth (Z j).hom) ∧ Λ = ⋃ j, closure (conormal (i j))

/-- The pullback `f°N = df*(Y₁ ×_{Y₂} N) ⊆ T*Y₁` of `N ⊆ T*Y₂` along `f : Y₁ ⟶ Y₂` (the subset
`N_S ⊆ T*S` induced along a smooth `S → Y`).
See more: agkrrv-restricted-variation, §G.7.3, unnumbered (via §F.6.3).
Catalogue: rt-def-conical-lagrangian-subset-cotangent-space-algebraic-stack. -/
def codiffImage {Y₁ Y₂ : Over (Spec (.of k))} (f : Y₁ ⟶ Y₂) (N : Set (CotangentVector Y₂)) :
    Set (CotangentVector Y₁) :=
  CotangentVectorAlong.pullback '' (CotangentVectorAlong.vector (f := f) ⁻¹' N)

/-- A conical Lagrangian subset `N ⊆ T*[U/R]` of an algebraic stack presented by `R ⇉ U`, recorded
by its pullback `N_U ⊆ T*U` to the atlas: `N_U` is conical Lagrangian in `T*U`, and it descends to
`T*[U/R]`, i.e. its pullbacks along source and target agree in `T*R`. The source asks that `N_S` is
Lagrangian for every affine `S` smooth over the stack; the atlas `U` need not be quasi-compact, and
over each of its affine open subsets `N_U` is a finite union of closures of conormals.
See more: agkrrv-restricted-variation, §G.7.3, unnumbered.
Catalogue: rt-def-conical-lagrangian-subset-cotangent-space-algebraic-stack. -/
def IsConicalLagrangianStack (𝒳 : ArtinStack (Spec (.of k)))
    (N : Set (CotangentVector (ArtinStack.atlas 𝒳))) : Prop :=
  IsConicalLagrangian N ∧
    codiffImage (ArtinStack.source 𝒳) N = codiffImage (ArtinStack.target 𝒳) N

end MicrolocalSheafTheory

end AlgebraicGeometry

namespace AlgebraicGeometry.BettiSheafTheory

variable (e : Type) [Field e]

/-- `SHV^B_Λ(X) ⊆ Shv^all(X)`, the Betti sheaves with singular support in a conical Lagrangian
`Λ ⊆ T*X`: the full subcategory of the `F` with `SingSupp(F) ⊆ Λ`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §B.4.3, unnumbered.
See more: agkrrv-restricted-variation, §G.2.1, §G.2.3.
Catalogue: rt-def-betti-sheaves-singular-support-shv-b. -/
def withSingSupp {X : Over (Spec (.of ℂ))} [HasDerivedCategory.{w}
      (TopCat.Sheaf (ModuleCat.{0} e) (TopCat.of (Scheme.ComplexPoints (R := ℂ) X.left X.hom)))]
    (Λ : {Λ : Set (CotangentVector X) // MicrolocalSheafTheory.IsConicalLagrangian Λ}) :
    ObjectProperty (Scheme.AllSheaves.{w} e X.left X.hom) :=
  fun F => AllSheaves.singSupp F ⊆ Λ.1

variable (𝒳 : ArtinStack (Spec (.of ℂ)))
  [HasDerivedCategory.{w} (DiagramSheaf (ComplexStackPoint.nerveSpace 𝒳) e)]

/-- The complexes of sheaves of `e`-vector spaces on the simplicial space `U(ℂ) ⇇ R(ℂ) ⇚ ⋯` of
chains of composable arrows whose cohomology sheaves are cartesian, i.e. sheaves on `U(ℂ)` with
gluing isomorphisms along `R(ℂ)` that satisfy the cocycle condition. -/
def hasCartesianCohomology :
    ObjectProperty (DerivedCategory (DiagramSheaf (ComplexStackPoint.nerveSpace 𝒳) e)) := fun F =>
  ∀ n : ℤ, ((DerivedCategory.homologyFunctor _ n).obj F).IsCartesian

/-- `Shv^all(Y)` for an algebraic stack `Y = [U/R]` over `ℂ`: complexes of sheaves of `e`-vector
spaces on the simplicial space `U(ℂ) ⇇ R(ℂ) ⇚ ⋯` with cartesian cohomology sheaves. In the source
`Shv^all(Y)` is the limit of the `Shv^all(S)` over the smooth affine `S → Y`.
See more: agkrrv-restricted-variation, §G.7.3, formula (G.16).
Catalogue: rt-def-betti-sheaves-prescribed-singular-support-algebraic-stack. -/
abbrev StackSheaves : Type _ :=
  (hasCartesianCohomology.{w} e 𝒳).FullSubcategory

namespace StackSheaves

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {e 𝒳} [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{0} e)
  (TopCat.of (Scheme.ComplexPoints (R := ℂ) (ArtinStack.atlas 𝒳).left (ArtinStack.atlas 𝒳).hom)))]

/-- The pullback `Shv^all(Y) ⥤ Shv^all(U)` to the atlas. -/
def toAtlas : StackSheaves.{w} e 𝒳 ⥤
    Scheme.AllSheaves.{w'} e (ArtinStack.atlas 𝒳).left (ArtinStack.atlas 𝒳).hom :=
  ObjectProperty.ι _ ⋙ (DiagramSheaf.restrict _ e (op (.mk 0)) ⋙
    TopCat.Sheaf.pullback (ModuleCat.{0} e) (ComplexStackPoint.atlasToNerve 𝒳)).mapDerivedCategory

/-- `Shv^all_N(Y) ⊆ Shv^all(Y)` for an algebraic stack `Y = [U/R]` and a conical Lagrangian
`N ⊆ T*Y` (recorded by `N_U`): the full subcategory of the `F` whose pullback to the atlas has
singular support in `N_U`, `SingSupp(F|_U) ⊆ N_U`.
See more: agkrrv-restricted-variation, §G.7.3, formula (G.16).
Catalogue: rt-def-betti-sheaves-prescribed-singular-support-algebraic-stack. -/
def withSingSupp (N : {N : Set (CotangentVector (ArtinStack.atlas 𝒳)) //
      MicrolocalSheafTheory.IsConicalLagrangianStack 𝒳 N}) :
    ObjectProperty (StackSheaves.{w} e 𝒳) :=
  fun F => AllSheaves.singSupp (toAtlas.{w, w'}.obj F) ⊆ N.1

end StackSheaves

end AlgebraicGeometry.BettiSheafTheory
