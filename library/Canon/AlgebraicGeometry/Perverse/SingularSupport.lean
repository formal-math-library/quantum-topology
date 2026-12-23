import Canon.AlgebraicGeometry.Perverse.CotangentVector
import Canon.RepresentationTheory.GeometricLanglands.SpectralDecomposition
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.CategoryTheory.Limits.Indization.IndObject
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.CategoryTheory.Triangulated.Triangulated
import Mathlib.FieldTheory.IsAlgClosed.Basic

universe w v u u'

open ComplementaryLemmas CategoryTheory DirectSum Limits Opposite

namespace CategoryTheory

/-- An object `X` of a preadditive category is compact if `Hom(X, -)` commutes with `v`-small
coproducts: for every family `Y : ι → C` with a coproduct, the canonical map
`⨁ᵢ (X ⟶ Y i) → (X ⟶ ∐ Y)`, `(gᵢ) ↦ ∑ gᵢ ≫ ιᵢ`, is bijective (`F_S ∈ Shv(S)^c`).
See more: agkrrv-restricted-variation, §F.1.1–F.1.2.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
def IsHomCoproductCompact {C : Type u} [Category.{v} C] [Preadditive C] (X : C) : Prop :=
  ∀ (ι : Type v) [DecidableEq ι] (Y : ι → C) [HasCoproduct Y], Function.Bijective
    (toAddMonoid fun i => Preadditive.rightComp X (Sigma.ι Y i) : (⨁ i, (X ⟶ Y i)) →+ _)

end CategoryTheory

namespace AlgebraicGeometry

/-- A set `N ⊆ T*Y` of cotangent vectors is conical: with `(y, ξ)` it contains `(y, c ξ)` for every
nonzero `c` in the ground field.
See more: agkrrv-restricted-variation, §H.3.1, formula (H.2).
Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
def MicrolocalSheafTheory.IsConical {k : Type u} [Field k] {Y : Over (Spec (.of k))}
    (N : Set (CotangentVector Y)) : Prop :=
  ∀ v ∈ N, ∀ c : k, c ≠ 0 → (⟨v.point, c • v.covector⟩ : CotangentVector Y) ∈ N

set_option linter.checkUnivs false in
/-- A theory of sheaves with singular supports over a field `k`: for every scheme `Y` over `k` a
triangulated category `Shv(Y)` with a t-structure, and the singular support `SingSupp(F) ⊆ T*Y` of
an object `F`, a conical set of cotangent vectors. It is closed if `F` is constructible (compact),
and empty for `F ≅ 0`; if `k` is algebraically closed and `Y` of finite type, it is empty only for
`F ≅ 0`. It depends only on the isomorphism class of `F`, is not enlarged by the truncations
`τ^{≤n}`, `τ^{≥n}`, is invariant under shift, and `SingSupp(B) ⊆ SingSupp(A) ∪ SingSupp(C)` on a
distinguished triangle `A → B → C → A[1]`. The functors between the categories `Shv(Y)` are not part
of the structure. In the source `k` is algebraically closed; over other fields only the cotangent
vectors at rational points are recorded.
See more: agkrrv-restricted-variation, §H.3.1, formula (H.2).
See more: agkrrv-restricted-variation, §H.1.4.
See more: agkrrv-restricted-variation, §20.1.1, §E.5.4, §E.6.4.
Catalogue: rt-def-sheaves-isolated-characteristic-points,
rt-def-sheaves-quasi-finite-fixed-irreducible-component-singular-su. -/
structure MicrolocalSheafTheory (k : Type u) [Field k] where
  /-- The category `Shv(Y)`. -/
  Shv : Over (Spec (.of k)) → Type w
  /-- `Shv(Y)` is a category. -/
  [category : ∀ Y, Category.{v} (Shv Y)]
  /-- `Shv(Y)` is preadditive. -/
  [preadditive : ∀ Y, Preadditive (Shv Y)]
  /-- `Shv(Y)` has a zero object. -/
  [hasZeroObject : ∀ Y, HasZeroObject (Shv Y)]
  /-- The shift `[1]` on `Shv(Y)`. -/
  [hasShift : ∀ Y, HasShift (Shv Y) ℤ]
  /-- The shifts are additive. -/
  [shiftFunctor_additive : ∀ Y (n : ℤ), (shiftFunctor (Shv Y) n).Additive]
  /-- `Shv(Y)` is pretriangulated. -/
  [pretriangulated : ∀ Y, Pretriangulated (Shv Y)]
  /-- `Shv(Y)` is triangulated (octahedra exist). -/
  [isTriangulated : ∀ Y, IsTriangulated (Shv Y)]
  /-- The t-structure on `Shv(Y)`. -/
  tStructure (Y : Over (Spec (.of k))) : Triangulated.TStructure (Shv Y)
  /-- The singular support `SingSupp(F) ⊆ T*Y`. -/
  singSupp {Y : Over (Spec (.of k))} : Shv Y → Set (CotangentVector Y)
  /-- `SingSupp(F)` is closed for `F` constructible. -/
  isClosed_singSupp {Y : Over (Spec (.of k))} (F : Shv Y) (hF : IsHomCoproductCompact F) :
    IsClosed (singSupp F)
  /-- `SingSupp(F)` is conical. -/
  conical_singSupp {Y : Over (Spec (.of k))} (F : Shv Y) :
    MicrolocalSheafTheory.IsConical (singSupp F)
  /-- `SingSupp(0)` is empty. -/
  singSupp_eq_empty {Y : Over (Spec (.of k))} {F : Shv Y} (hF : IsZero F) : singSupp F = ∅
  /-- `SingSupp(F)` is empty only for `F ≅ 0`. -/
  isZero_of_singSupp_eq_empty [IsAlgClosed k] {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom]
    [CompactSpace Y.left] {F : Shv Y} (hF : singSupp F = ∅) : IsZero F
  /-- `SingSupp(F)` depends only on the isomorphism class of `F`. -/
  singSupp_eq_of_iso {Y : Over (Spec (.of k))} {F G : Shv Y} (e : F ≅ G) : singSupp F = singSupp G
  /-- `SingSupp(τ^{≤n} F) ⊆ SingSupp(F)`: `SingSupp` is the union over the perverse cohomologies.
  See more: agkrrv-restricted-variation, §20.1.1, unnumbered. -/
  singSupp_truncLE_subset {Y : Over (Spec (.of k))} (F : Shv Y) (n : ℤ) :
    singSupp (((tStructure Y).truncLE n).obj F) ⊆ singSupp F
  /-- `SingSupp(τ^{≥n} F) ⊆ SingSupp(F)`: `SingSupp` is the union over the perverse cohomologies.
  See more: agkrrv-restricted-variation, §20.1.1, unnumbered. -/
  singSupp_truncGE_subset {Y : Over (Spec (.of k))} (F : Shv Y) (n : ℤ) :
    singSupp (((tStructure Y).truncGE n).obj F) ⊆ singSupp F
  /-- `SingSupp(F[n]) = SingSupp(F)`: shifting only reindexes the perverse cohomologies.
  See more: agkrrv-restricted-variation, §20.1.1, unnumbered. -/
  singSupp_shift {Y : Over (Spec (.of k))} (F : Shv Y) (n : ℤ) : singSupp (F⟦n⟧) = singSupp F
  /-- `SingSupp(B) ⊆ SingSupp(A) ∪ SingSupp(C)` for a distinguished triangle `A → B → C → A[1]`
  (`Shv_N(Y)` is a triangulated subcategory).
  See more: agkrrv-restricted-variation, §20.1.1, unnumbered.
  See more: agkrrv-restricted-variation, §E.5.4, unnumbered. -/
  singSupp_subset_union_of_distinguished {Y : Over (Spec (.of k))}
    (T : Pretriangulated.Triangle (Shv Y)) (hT : T ∈ Pretriangulated.distinguishedTriangles) :
    singSupp T.obj₂ ⊆ singSupp T.obj₁ ∪ singSupp T.obj₃

attribute [instance] MicrolocalSheafTheory.category MicrolocalSheafTheory.preadditive
  MicrolocalSheafTheory.hasZeroObject MicrolocalSheafTheory.hasShift
  MicrolocalSheafTheory.shiftFunctor_additive MicrolocalSheafTheory.pretriangulated
  MicrolocalSheafTheory.isTriangulated

namespace MicrolocalSheafTheory

section IsolatedPoint

variable {k : Type u} [Field k] {Y : Over (Spec (.of k))}

/-- `y` is an isolated point for the pair `(N, g)`: `g(y) = 0`, `g` is `N`-characteristic at `y`
(`dg_y ∈ N`), and on `U - {y}`, for some Zariski neighbourhood `U` of `y`, `g` is
non-characteristic for `N`.
See more: agkrrv-restricted-variation, §H.3.1, formula (H.2).
Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
def IsIsolatedPoint (N : Set (CotangentVector Y)) (g : Γ(Y.left, ⊤)) (y : RationalPoint Y) :
    Prop :=
  y.value g = 0 ∧ CotangentVector.differential g y ∈ N ∧ ∃ U : Y.left.Opens, y.image ∈ U ∧
    ∀ y' : RationalPoint Y, y'.image ∈ U → y' ≠ y → CotangentVector.differential g y' ∉ N

end IsolatedPoint

variable {k : Type u} [Field k] (P : MicrolocalSheafTheory.{w, v, u} k) {Y : Over (Spec (.of k))}

/-- `Shv_{(g,y)-isol}(Y)`: the sheaves `F` such that `y` is isolated for `(N, g)` for every
conical closed irreducible `N ⊆ SingSupp(F)` through `(dg_y, y)`.
See more: agkrrv-restricted-variation, §H.3.1, formula (H.2).
Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
def isolatedAt (g : Γ(Y.left, ⊤)) (y : RationalPoint Y) : ObjectProperty (P.Shv Y) := fun F =>
  ∀ N : Set (CotangentVector Y), IsClosed N → IsIrreducible N → IsConical N →
    N ⊆ P.singSupp F → CotangentVector.differential g y ∈ N → IsIsolatedPoint N g y

/-- `Shv_{Ñ-q.f.}(Y₁)` for `f : Y₁ ⟶ Y₂` and `Ñ ⊆ Y₁ ×_{Y₂} T*Y₂`: the sheaves `F` such that `Ñ`
is an irreducible component of `(df*)⁻¹(N)` for every closed irreducible `N ⊆ SingSupp(F)` with
`Ñ ⊆ (df*)⁻¹(N)`.
See more: agkrrv-restricted-variation, §H.1.4.
Catalogue: rt-def-sheaves-quasi-finite-fixed-irreducible-component-singular-su. -/
def quasiFiniteOver {Y₁ Y₂ : Over (Spec (.of k))} (f : Y₁ ⟶ Y₂) (Ñ : Set (CotangentVectorAlong f)) :
    ObjectProperty (P.Shv Y₁) := fun F =>
  ∀ N : Set (CotangentVector Y₁), IsClosed N → IsIrreducible N → N ⊆ P.singSupp F →
    Ñ ⊆ CotangentVectorAlong.pullback ⁻¹' N →
      Maximal (fun s => IsIrreducible s ∧ s ⊆ CotangentVectorAlong.pullback ⁻¹' N) Ñ

end MicrolocalSheafTheory

/-- A category `C` of stacks with its open embeddings, a topology (for ⸢locally⸣), and for every
vector bundle `E` (over some base) the open embedding `P(E) ⟶ E/𝔾_m`.
See more: agkrrv-restricted-variation, §19, unnumbered, prose.
Catalogue: rt-def-contractive-open-embedding. -/
structure ContractiveModels (C : Type u) [Category.{v} C] where
  /-- The open embeddings of stacks. -/
  openEmbedding : MorphismProperty C
  /-- The topology in which ⸢locally⸣ is meant. -/
  topology : GrothendieckTopology C
  /-- The vector bundles `E`. -/
  Bundle : Type w
  /-- The quotient stack `E/𝔾_m`. -/
  quotient : Bundle → C
  /-- The projectivisation `P(E)`. -/
  projectivization : Bundle → C
  /-- The open embedding `P(E) ⟶ E/𝔾_m`. -/
  incl (E : Bundle) : projectivization E ⟶ quotient E
  /-- `P(E) ⟶ E/𝔾_m` is an open embedding. -/
  openEmbedding_incl (E : Bundle) : openEmbedding (incl E)

/-- A contractive open embedding `j : U ⟶ Z`: an open embedding which, over the members `W_i ⟶ Z`
of a covering family, is a pullback of the form `P(E) ⟶ E/𝔾_m`, `W_i ≅ E/𝔾_m`.
See more: agkrrv-restricted-variation, §19, unnumbered, prose.
Catalogue: rt-def-contractive-open-embedding. -/
def ContractiveModels.contractive {C : Type u} [Category.{v} C] (M : ContractiveModels.{w} C) :
    MorphismProperty C := fun U Z j =>
  M.openEmbedding j ∧ ∃ (ι : Type w) (W : ι → C) (g : ∀ i, W i ⟶ Z),
    Sieve.ofArrows W g ∈ M.topology Z ∧ ∀ i, ∃ (E : M.Bundle) (e : M.quotient E ≅ W i)
      (a : M.projectivization E ⟶ U), IsPullback a (M.incl E) j (e.hom ≫ g i)

end AlgebraicGeometry

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]

/-- A functor `P : C ⥤ Type v` is pro-representable: a cofiltered limit of corepresentables,
i.e. `P ∘ unop` is an ind-object of `Cᵒᵖ`.
See more: ben-zvi-sakellaridis-venkatesh-relative, unnumbered, cited as [AGK+20b, §17.1].
Catalogue: rt-con-pro-counterpart-spectral-projector-tale-setting. -/
def IsProRepresentable : ObjectProperty (C ⥤ Type v) := fun P => IsIndObject (unopUnop C ⋙ P)

variable (C) in
/-- The category `Pro(C)` of pro-objects, the opposite of the pro-representable functors.
See more: ben-zvi-sakellaridis-venkatesh-relative, unnumbered, cited as [AGK+20b, §17.1].
Catalogue: rt-con-pro-counterpart-spectral-projector-tale-setting. -/
abbrev Pro : Type (max u (v + 1)) := (IsProRepresentable (C := C)).FullSubcategoryᵒᵖ

/-- The constant pro-objects `C ⥤ Pro(C)`, `c ↦ ⸢c⸣ = Hom(c, -)` (as `Ind.yoneda` for `Ind`).
See more: ben-zvi-sakellaridis-venkatesh-relative, unnumbered, cited as [AGK+20b, §17.1].
Catalogue: rt-con-pro-counterpart-spectral-projector-tale-setting. -/
protected def Pro.yoneda : C ⥤ Pro C :=
  (ObjectProperty.lift IsProRepresentable coyoneda fun c => (isIndObject_yoneda c).map
    (NatIso.ofComponents (fun Z => (opEquiv Z.unop c).toIso) (by intros; ext; rfl)).hom).rightOp

/-- `ι` has a pro-left adjoint: `c ↦ Hom(d, ι c)` is pro-representable for every `d`.
See more: ben-zvi-sakellaridis-venkatesh-relative, unnumbered, cited as [AGK+20b, §17.1].
Catalogue: rt-con-pro-counterpart-spectral-projector-tale-setting. -/
def Functor.HasProLeftAdjoint (ι : C ⥤ D) : Prop :=
  ∀ d : D, IsProRepresentable (ι ⋙ coyoneda.obj (op d))

/-- The pro-left adjoint `D ⥤ Pro(C)` of `ι`, `d ↦ Hom(d, ι -)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, unnumbered, cited as [AGK+20b, §17.1].
Catalogue: rt-con-pro-counterpart-spectral-projector-tale-setting. -/
def Functor.proLeftAdjoint (ι : C ⥤ D) (h : ι.HasProLeftAdjoint) : D ⥤ Pro C :=
  (ObjectProperty.lift IsProRepresentable (coyoneda ⋙ (Functor.whiskeringLeft C D (Type v)).obj ι)
    fun d => h d.unop).rightOp

end CategoryTheory

namespace GeometricLanglands

/-- The pro-spectral projector (étale setting): the pro-left adjoint `Shv(Bun_G) ⥤ Pro(Shv_Nilp)`
of the embedding of the nilpotent sheaves `SingSupp(F) ⊆ Nilp`.
See more: ben-zvi-sakellaridis-venkatesh-relative, unnumbered, cited as [AGK+20b, §17.1].
Catalogue: rt-con-pro-counterpart-spectral-projector-tale-setting. -/
def proNilpotentProjection {A : Type u} [Category.{v} A] {Λ : Type u'} (SS : A → Set Λ)
    (N : Set Λ) (h : (nilpotentSheaves SS N).ι.HasProLeftAdjoint) :
    A ⥤ Pro (nilpotentSheaves SS N).FullSubcategory :=
  (nilpotentSheaves SS N).ι.proLeftAdjoint h

end GeometricLanglands
