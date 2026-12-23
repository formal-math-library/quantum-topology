import Canon.AlgebraicGeometry.Perverse.SpreadingOut
import Mathlib.CategoryTheory.Monad.Adjunction

universe v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory

namespace CategoryTheory

variable {𝒜 : Type u₁} {ℬ : Type u₂} {𝒞 : Type u₃} [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Category.{v₃} 𝒞]

/-- The open stratum `j : U ↪ Z`: `j^*`, `ᵖj_! ⊣ j^* ⊣ ᵖj_*` (fully faithful) and `F_λ` (MV (A.3)).
See more: Mirković–Vilonen, Geometric Langlands duality and representations of algebraic groups
over commutative rings, (A.3)–(A.4), p. 41.
Catalogue: rt-con-comparison-functor-e-embedding-p-s-gluing-category-via-open-. -/
structure OpenStratumData (𝒜 : Type u₁) (ℬ : Type u₂) (𝒞 : Type u₃) [Category.{v₁} 𝒜]
    [Category.{v₂} ℬ] [Category.{v₃} 𝒞] where
  /-- `j^*`. -/ restrict : 𝒜 ⥤ ℬ
  /-- `ᵖj_!`. -/ extShriek : ℬ ⥤ 𝒜
  /-- `ᵖj_*`. -/ extStar : ℬ ⥤ 𝒜
  /-- `ᵖj_! ⊣ j^*`. -/ adjShriek : extShriek ⊣ restrict
  /-- `j^* ⊣ ᵖj_*`. -/ adjStar : restrict ⊣ extStar
  [isIso_unit : IsIso adjShriek.unit]
  [isIso_counit : IsIso adjStar.counit]
  /-- `F_λ`. -/ stalk : 𝒜 ⥤ 𝒞
attribute [instance] OpenStratumData.isIso_unit OpenStratumData.isIso_counit

namespace OpenStratumData

variable (D : OpenStratumData 𝒜 ℬ 𝒞)

/-- The canonical map `ᵖj_! → ᵖj_*`, `ᵖj_! → ᵖj_* j^* ᵖj_! ≃ ᵖj_*`.
See more: Mirković–Vilonen, Geometric Langlands duality and representations of algebraic groups
over commutative rings, (A.3)–(A.4), p. 41.
Catalogue: rt-con-comparison-functor-e-embedding-p-s-gluing-category-via-open-. -/
noncomputable def canonicalMap : D.extShriek ⟶ D.extStar :=
  Functor.whiskerLeft D.extShriek D.adjStar.unit ≫
    Functor.whiskerRight (inv D.adjShriek.unit) D.extStar

/-- `E : P_S(Z,k) → C(F₁, F₂; T)`, `F₁ = F_λ ᵖj_!`, `F₂ = F_λ ᵖj_*`, `T = F_λ(ᵖj_! → ᵖj_*)`:
`F ↦ (F|_U, F_λ(F))` with `F_λ(ᵖj_! F|_U → F)` and `F_λ(F → ᵖj_* F|_U)`.
See more: Mirković–Vilonen, Geometric Langlands duality and representations of algebraic groups
over commutative rings, (A.3)–(A.4), p. 41.
Catalogue: rt-con-comparison-functor-e-embedding-p-s-gluing-category-via-open-. -/
noncomputable def comparison : 𝒜 ⥤ GluingCategory (D.extShriek ⋙ D.stalk)
    (D.extStar ⋙ D.stalk) (Functor.whiskerRight D.canonicalMap D.stalk) where
  obj F :=
    { objA := D.restrict.obj F, objB := D.stalk.obj F
      m := D.stalk.map (D.adjShriek.counit.app F), n := D.stalk.map (D.adjStar.unit.app F)
      m_comp_n := by
        rw [Functor.whiskerRight_app, ← Functor.map_comp]
        congr 1
        simp only [canonicalMap, NatTrans.comp_app, Functor.whiskerLeft_app,
          Functor.whiskerRight_app, NatIso.isIso_inv_app]
        rw [← D.adjStar.unit_naturality,
          IsIso.eq_inv_of_hom_inv_id (D.adjShriek.right_triangle_components F)] }
  map φ :=
    { homA := D.restrict.map φ, homB := D.stalk.map φ
      m_comm := by simp only [Functor.comp_map, ← Functor.map_comp, Adjunction.counit_naturality]
      n_comm := by simp only [Functor.comp_map, ← Functor.map_comp, Adjunction.unit_naturality] }
  map_id F := GluingCategory.Hom.ext (D.restrict.map_id F) (D.stalk.map_id F)
  map_comp φ ψ := GluingCategory.Hom.ext (D.restrict.map_comp φ ψ) (D.stalk.map_comp φ ψ)

end OpenStratumData

/-- Čech data of `f : U → Y`: `ev₀ : Tot(QCoh(U•/Y)^⋆) → QCoh(U)`, `Φ : QCoh(Y) → Tot`, with left
adjoints; by (6.7) `f^⋆ = ev₀ ∘ Φ`, with left adjoint `f_* = Φ^L ∘ ev₀^L`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.3.4, unnumbered
(p. 37).
Catalogue: rt-con-monad-homomorphism-av-u-y-f-f. -/
structure CechAveraging (𝒜 : Type u₁) (ℬ : Type u₂) (𝒞 : Type u₃) [Category.{v₁} 𝒜]
    [Category.{v₂} ℬ] [Category.{v₃} 𝒞] where
  /-- `ev₀`. -/ ev₀ : 𝒞 ⥤ 𝒜
  /-- `ev₀^L`. -/ ev₀L : 𝒜 ⥤ 𝒞
  /-- `ev₀^L ⊣ ev₀`. -/ adjEv : ev₀L ⊣ ev₀
  /-- `Φ`. -/ pullback : ℬ ⥤ 𝒞
  /-- `Φ^L`. -/ pullbackL : 𝒞 ⥤ ℬ
  /-- `Φ^L ⊣ Φ`. -/ adjPullback : pullbackL ⊣ pullback

/-- The monad map (6.8) `Av_⋆^{U/Y} = ev₀ ∘ ev₀^L → f^⋆ ∘ f_*`, from the unit of `Φ^L ⊣ Φ`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.3.4, unnumbered
(p. 37).
Catalogue: rt-con-monad-homomorphism-av-u-y-f-f. -/
def CechAveraging.avToPullbackPush (A : CechAveraging 𝒜 ℬ 𝒞) :
    A.adjEv.toMonad ⟶ (A.adjEv.comp A.adjPullback).toMonad where
  toNatTrans := Functor.whiskerLeft A.ev₀L (Functor.whiskerRight A.adjPullback.unit A.ev₀)
  app_η X := (A.adjEv.comp_unit_app A.adjPullback X).symm
  app_μ X := by
    have key : A.adjEv.counit.app (A.ev₀L.obj X) ≫ A.adjPullback.unit.app (A.ev₀L.obj X) =
        A.ev₀L.map (A.ev₀.map (A.adjPullback.unit.app (A.ev₀L.obj X))) ≫
          A.adjPullback.unit.app _ ≫ A.pullback.map
            ((A.adjEv.comp A.adjPullback).counit.app (A.pullbackL.obj (A.ev₀L.obj X))) := by
      rw [Adjunction.comp_counit_app, Functor.map_comp, Adjunction.unit_naturality_assoc,
        Adjunction.right_triangle_components, Category.comp_id]
      exact (A.adjEv.counit_naturality _).symm
    have h := congrArg A.ev₀.map key
    simp only [Functor.map_comp] at h
    exact h.trans (Category.assoc _ _ _).symm

end CategoryTheory
