import Canon.AlgebraicGeometry.Prestack.DerivedScheme
import Canon.AlgebraicGeometry.Prestack.Placid
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Comma.Over.Basic

universe w u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace PlacidPresentation

attribute [local instance] PlacidPresentation.cat

variable {S X Y : Scheme.{u}} {fX : X ⟶ S} {fY : Y ⟶ S}

/-- A factorisation of `g : X → Y` through smooth coverings of the stages of placid presentations
`P` of `X` and `Q` of `Y`: each stage `V_j` of `Q` receives a smooth surjective `S`-map
`U_{i(j)} → V_j` from a stage of `P`, and `X → U_{i(j)} → V_j` is `X → Y → V_j`.
See more: ben-zvi-sakellaridis-venkatesh-relative, [Ras17c, Sec. 4.10], p. 396.
Catalogue: rt-def-placid-morphism. -/
structure SmoothCoveringFactorization (P : PlacidPresentation fX) (Q : PlacidPresentation fY)
    (g : X ⟶ Y) where
  /-- The stage `U_{i(j)}` of `P` over the stage `V_j` of `Q`. -/
  idx : Q.ι → P.ι
  /-- The level map `U_{i(j)} → V_j`. -/
  map (j : Q.ι) : P.D.obj (idx j) ⟶ Q.D.obj j
  smooth (j : Q.ι) : Smooth (map j)
  surjective (j : Q.ι) : Surjective (map j)
  /-- The level maps are `S`-maps. -/
  map_toBase (j : Q.ι) : map j ≫ Q.toBase.app j = P.toBase.app (idx j)
  /-- The level maps are compatible with `g`. -/
  comm (j : Q.ι) : P.iso.inv ≫ P.cone.π.app (idx j) ≫ map j = g ≫ Q.iso.inv ≫ Q.cone.π.app j

end PlacidPresentation

/-- A morphism `g : X → Y` of placid `S`-schemes `fX : X → S`, `fY : Y → S` is placid if there
exist placid presentations of its source and target through which `g` admits a
smooth-covering factorization.
See more: ben-zvi-sakellaridis-venkatesh-relative, [Ras17c, Sec. 4.10], p. 396.
Catalogue: rt-def-placid-morphism. -/
def IsPlacidHom {S X Y : Scheme.{u}} (fX : X ⟶ S) (fY : Y ⟶ S) (g : X ⟶ Y) : Prop :=
  ∃ (P : PlacidPresentation fX) (Q : PlacidPresentation fY),
    Nonempty (P.SmoothCoveringFactorization Q g)

/-- `Sch^aff_ft` over `S₀`, the affine `S₀`-schemes locally of finite type and
quasi-compact over `S₀`.
See more: glc-ii-kac-moody-fle, §Appendix A introduction, unnumbered, prose.
Catalogue: rt-def-indcoh-indcoh-affine-schemes-not-finite-type. -/
def affineFiniteType (S₀ : Scheme.{u}) : ObjectProperty (Over S₀) :=
  fun T => IsAffine T.left ∧ LocallyOfFiniteType T.hom ∧ QuasiCompact T.hom

/-- The category `Sch^aff_ft` over `S₀`.
See more: glc-ii-kac-moody-fle, §Appendix A introduction, unnumbered, prose.
Catalogue: rt-def-indcoh-indcoh-affine-schemes-not-finite-type. -/
abbrev AffineFiniteType (S₀ : Scheme.{u}) : Type (u + 1) :=
  (affineFiniteType S₀).FullSubcategory

/-- An approximation `T ≃ lim_α S_α` of an `S₀`-scheme `T` by affine schemes of finite type: a
cofiltered diagram `α ↦ S_α` in `Sch^aff_ft` and a limit cone over it in `Over S₀` with vertex
`T`.
See more: glc-ii-kac-moody-fle, §Appendix A introduction, unnumbered, prose.
Catalogue: rt-def-indcoh-indcoh-affine-schemes-not-finite-type. -/
structure AffineApproximation {S₀ : Scheme.{u}} (T : Over S₀) where
  /-- The index category. -/
  ι : Type u
  [cat : SmallCategory ι]
  [isCofiltered : IsCofiltered ι]
  /-- The system `α ↦ S_α`. -/
  D : ι ⥤ AffineFiniteType S₀
  /-- The limit cone. -/
  cone : Cone (D ⋙ (affineFiniteType S₀).ι)
  isLimit : IsLimit cone
  /-- Its vertex is `T`. -/
  iso : cone.pt ≅ T

attribute [instance] AffineApproximation.cat AffineApproximation.isCofiltered

namespace AffineApproximation

variable {S₀ : Scheme.{u}} {T : Over S₀} (A : AffineApproximation T)
  {𝒟 : Type u₁} [Category.{v₁} 𝒟]

/-- `IndCoh^!(T) = colim_α IndCoh(S_α)`, the colimit along the `!`-pullbacks
`IndCoh(S_α) → IndCoh(S_β)` of the transition maps `S_β → S_α`.
See more: glc-ii-kac-moody-fle, §Appendix A introduction, unnumbered, prose.
Catalogue: rt-def-indcoh-indcoh-affine-schemes-not-finite-type. -/
noncomputable def indCohShriek (IndCoh : (AffineFiniteType S₀)ᵒᵖ ⥤ 𝒟)
    [HasColimit (A.D.op ⋙ IndCoh)] : 𝒟 :=
  colimit (A.D.op ⋙ IndCoh)

/-- `IndCoh^*(T) = lim_α IndCoh(S_α)`, the limit along the pushforwards
`IndCoh(S_β) → IndCoh(S_α)` of the transition maps `S_β → S_α`.
See more: glc-ii-kac-moody-fle, §Appendix A introduction, unnumbered, prose.
Catalogue: rt-def-indcoh-indcoh-affine-schemes-not-finite-type. -/
noncomputable def indCohStar (IndCoh : AffineFiniteType S₀ ⥤ 𝒟) [HasLimit (A.D ⋙ IndCoh)] : 𝒟 :=
  limit (A.D ⋙ IndCoh)

end AffineApproximation

section PullbackCompatibility

variable {𝒳₂ : Type u₁} {𝒴₂ : Type u₂} {𝒳₁ : Type u₃} {𝒴₁ : Type u₄} [Category.{v₁} 𝒳₂]
  [Category.{v₂} 𝒴₂] [Category.{v₃} 𝒳₁] [Category.{v₄} 𝒴₁]
  {push₂ : 𝒳₂ ⥤ 𝒴₂} {shriek₂ : 𝒴₂ ⥤ 𝒳₂} {push₁ : 𝒳₁ ⥤ 𝒴₁} {shriek₁ : 𝒴₁ ⥤ 𝒳₁}
  {starX : 𝒳₂ ⥤ 𝒳₁} {starY : 𝒴₂ ⥤ 𝒴₁}

/-- The pullback-compatibility map (5.5) `g_X^{IndCoh,*} ∘ f₂^! → f₁^! ∘ g_Y^{IndCoh,*}` of a
square `f₁ : X₁ → Y₁`, `f₂ : X₂ → Y₂`, `g_X : X₁ → X₂`, `g_Y : Y₁ → Y₂`: the mate, through
`(f₂)_* ⊣ f₂^!` and `(f₁)_* ⊣ f₁^!`, of the base change
`(f₁)_* ∘ g_X^{IndCoh,*} ≃ g_Y^{IndCoh,*} ∘ (f₂)_*`; on `F` it is
`g_X^* f₂^! F → f₁^! (f₁)_* g_X^* f₂^! F ≃ f₁^! g_Y^* (f₂)_* f₂^! F → f₁^! g_Y^* F`.
See more: gaitsgory-rozenblyum-vol1, Section 5.3.1, map (5.5).
Catalogue: rt-con-pullback-compatibility-natural-transformation-between-pullba. -/
def pullbackCompatibilityMap (adj₂ : push₂ ⊣ shriek₂) (adj₁ : push₁ ⊣ shriek₁)
    (baseChange : starX ⋙ push₁ ≅ push₂ ⋙ starY) : shriek₂ ⋙ starX ⟶ starY ⋙ shriek₁ :=
  (mateEquiv adj₂ adj₁ (TwoSquare.mk _ _ _ _ baseChange.hom)).natTrans

end PullbackCompatibility

end AlgebraicGeometry

namespace CategoryTheory.Pseudofunctor.PresheafLimit

open Opposite

variable {C : Type u₁} [Category.{v₁} C] (Φ : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₂, u₂})

/-- `g^! : IndCoh(X) → IndCoh(X')` for a map of prestacks `g : X' → X`, on the (2,1)-limit
`IndCoh(X) = lim_{(Z, x)} IndCoh(Z)` (2.1) of the `!`-pullback pseudofunctor `Φ`
(`PresheafLimit`): the family `(F_{Z,x})` with its comparison maps goes to `(F_{Z', g ∘ x'})`,
restriction along the points `(Z', x') ↦ (Z', g ∘ x')`.
See more: gaitsgory-rozenblyum-vol1, §2.7, unnumbered.
Catalogue: rt-con-g-map-inf-schemes. -/
def comap {X' X : Cᵒᵖ ⥤ Type w} (g : X' ⟶ X) : Φ.PresheafLimit X ⥤ Φ.PresheafLimit X' where
  obj M :=
    { obj S y := M.obj S (g.app (op S) y)
      hom T S₁ S₂ f₁ f₂ y₁ y₂ h := M.hom f₁ f₂ (by
        rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h])
      pullHom_hom := by
        intro T' T S₁ S₂ g' f₁ f₂ gf₁ gf₂ hgf₁ hgf₂ y₁ y₂ h h'
        exact M.pullHom_hom g' f₁ f₂ gf₁ gf₂ hgf₁ hgf₂ _ _
      hom_self := by
        intro T S f y
        exact M.hom_self f _
      hom_comp := by
        intro T S₁ S₂ S₃ f₁ f₂ f₃ y₁ y₂ y₃ h₁₂ h₂₃
        exact M.hom_comp f₁ f₂ f₃ _ _ }
  map {M N} φ :=
    { hom S y := Hom.hom φ S (g.app (op S) y)
      comm := by
        intro T S₁ S₂ f₁ f₂ y₁ y₂ h
        exact Hom.comm φ f₁ f₂ _ }

end CategoryTheory.Pseudofunctor.PresheafLimit
