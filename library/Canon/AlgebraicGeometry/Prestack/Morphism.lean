import Canon.AlgebraicGeometry.Prestack.Basic
import Canon.AlgebraicGeometry.Prestack.Truncation
import Canon.AlgebraicGeometry.Prestack.Stack
import Canon.CategoryTheory.Presentable.DGCategory.InternalHom

universe v u u₁ u₂

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.ConnectiveCommAlgebraModel

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

/-- `B ∈ ≤nSch^aff` is of finite type.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §A.4.2, unnumbered.
Catalogue: rt-def-n-coconnective-prestacks-locally-finite-type. -/
abbrev IsFiniteTypeCoconnective (n : ℕ) : ObjectProperty (M.Coconn n) :=
  fun B => M.IsFiniteType (M.spec ((M.ι n).obj B))

/-- The set-valued functors on the `n`-coconnective algebras of finite type: those objects of
`≤nPreStk^lft := Funct((≤nSch^aff_ft)ᵒᵖ, Spc)` whose values are sets. The source allows all spaces
as values, with higher homotopy groups, so that the classifying prestack of a group is not here.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §A.4.2, unnumbered.
Catalogue: rt-def-n-coconnective-prestacks-locally-finite-type. -/
abbrev CoconnectivePrestackLFT (n : ℕ) : Type (u + 1) :=
  (M.IsFiniteTypeCoconnective n).FullSubcategory ⥤ Type u

/-- The restriction `≤nPreStk → ≤nPreStk^lft` along `≤nSch^aff_ft ↪ ≤nSch^aff`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §A.4.2, unnumbered.
Catalogue: rt-def-n-coconnective-prestacks-locally-finite-type. -/
def restrictFiniteType (n : ℕ) : M.CoconnectivePrestack n ⥤ M.CoconnectivePrestackLFT n :=
  (Functor.whiskeringLeft _ _ _).obj (M.IsFiniteTypeCoconnective n).ι

/-- `f : Z → Y` is a relative `P`-stack (a `P`-sheaf in `PreStk/Y`): for `y ∈ Y(S)` and a
`P`-covering `Sᵢ → S`, compatible `zᵢ ∈ Z(Sᵢ)` over `y|Sᵢ` glue uniquely to `z ∈ Z(S)` over `y`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, Corollary 1.5.5(b),(b').
Catalogue: rt-not-fppf-sheafification-functors-l-l-y. -/
def IsRelativeStackFor (P : MorphismProperty M.AffineScheme) {Z Y : M.Alg ⥤ Type u} (f : Z ⟶ Y) :
    Prop :=
  ∀ (S : M.AffineScheme) (ι : Type u) (Si : ι → M.AffineScheme) (g : ∀ i, Si i ⟶ S),
    M.IsCovering P g → ∀ (y : Y.obj S.unop) (z : ∀ i, Z.obj (Si i).unop),
      Presieve.Arrows.Compatible (unopUnop M.Alg ⋙ Z) g z →
        (∀ i, f.app _ (z i) = Y.map (g i).unop y) →
          ∃! t : Z.obj S.unop, f.app _ t = y ∧ ∀ i, Z.map (g i).unop t = z i

/-- `L : PreStk → PreStk`, fppf sheafification (`ppf` = flat, classically of finite presentation).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, Corollary 1.5.5(b),(b').
Catalogue: rt-not-fppf-sheafification-functors-l-l-y. -/
noncomputable abbrev fppfSheafify [Reflective (ObjectProperty.ι (M.IsStackFor M.ppf))] :
    (M.Alg ⥤ Type u) ⥤ (M.Alg ⥤ Type u) :=
  M.sheafify M.ppf

/-- `L/Y : PreStk/Y → PreStk/Y`, fppf sheafification inside prestacks over `Y`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, Corollary 1.5.5(b),(b').
Catalogue: rt-not-fppf-sheafification-functors-l-l-y. -/
noncomputable def fppfSheafifyOver (Y : M.Alg ⥤ Type u)
    [Reflective (ObjectProperty.ι fun X : Over Y => M.IsRelativeStackFor M.ppf X.hom)] :
    Over Y ⥤ Over Y :=
  reflector (ObjectProperty.ι fun X : Over Y => M.IsRelativeStackFor M.ppf X.hom) ⋙
    ObjectProperty.ι _

end AlgebraicGeometry.ConnectiveCommAlgebraModel

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

open scoped MonoidalLeftAction

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] {D : Type u₂} [Category.{v} D]
  [MonoidalLeftAction C D]

/-- The *inner Hom* `Hom_D(d, d') ∈ C` of a `C`-module category `D` (`C = QCoh(S)`): `H` with
`Hom_C(F, H) ≃ Hom_D(F ⊙ d, d')`, natural in `F`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §D.3.1.
Catalogue: rt-def-inner-hom-object-tensor-hom-comparison-map. -/
abbrev InnerHom (d d' : D) (H : C) : Type _ :=
  ((actionRight C d).op ⋙ yoneda.obj d').RepresentableBy H

/-- The comparison map `F ⊗ Hom_D(d, d') → Hom_D(d, F ⊙ d')` (D.2): adjoint to
`(F ⊗ Hom_D(d, d')) ⊙ d ≅ F ⊙ (Hom_D(d, d') ⊙ d) → F ⊙ d'`, `F ⊙ ev`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §D.3.1.
Catalogue: rt-def-inner-hom-object-tensor-hom-comparison-map. -/
def InnerHom.comparison {d d' : D} {H H' : C} (F : C) (h : InnerHom d d' H)
    (h' : InnerHom d (F ⊙ₗ d') H') : F ⊗ H ⟶ H' :=
  h'.homEquiv.symm ((αₗ F H d).hom ≫ F ⊴ₗ h.homEquiv (𝟙 H))

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
