import Canon.AlgebraicGeometry.RanSpace.Unital.Crystal
import Canon.AlgebraicGeometry.RanSpace.Monoidal
import Canon.AlgebraicGeometry.RanSpace.NonUnitalAction
import Canon.PrTensor.DeligneKelly
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Center

universe w v v₁ v₂ u u₁ u₂

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction

noncomputable section

namespace SSet

/-- The *pointwise monoidal structure* `A⊗!_Ran` on sections over the non-unital Ran space
(`D` the diagonal pull–push situation of `Ran`), recorded without its unit: the tensor
`x ⊗! y = Δ^!(x ⊠ y)` and the associator only. The unit and unitors are omitted: §H.5.5 defines
`A⊗!_Ran` without restating that `A⊗!_{Ran^untl}` is unital, although mathematically the unit
`1_Ran = t^!(1_{Ran^untl})` exists (the unital form is `DiagonalPullPush.PointwiseMonoidal`).
`id : A⋆_Ran → A⊗!_Ran` is right-lax by `DiagonalPullPush.μ`.
See more: GLC II (Kac–Moody localization and the FLE), §H.5.5.
Catalogue: rt-con-pointwise-monoidal-structure-sections-non-unital-ran-space. -/
structure DiagonalPullPush.NonUnitalPointwiseMonoidal (D : DiagonalPullPush.{u})
    extends NonUnitalMonoidalData D.sections.obj where
  tensor_eq : tensor = D.pointwise

end SSet

namespace AlgebraicGeometry

section Crystal

namespace ComplementaryLemmas

/-- Let monoidal categories `C` and `C'` act on `M` and `M'`, and let `F : C ⥤ C'` be a
monoidal functor. Maps `L : G(c · m) → F(c) · G(m)` are *maps of actions over `F`* if they are
compatible with the associators and the unitors of the two actions. For `F` the identity this is
Mathlib's `Functor.OplaxLeftLinear`.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.1, second bullet.
Catalogue: rt-def-local-lax-ran-unital-action-sheaf-unital-monoidal-categories. -/
structure IsActionMap {C C' M M' : Type*} [Category C] [Category C'] [Category M] [Category M']
    [MonoidalCategory C] [MonoidalCategory C'] (F : C ⥤ C') [F.OplaxMonoidal]
    (act : MonoidalLeftAction C M) (act' : MonoidalLeftAction C' M') (G : M ⥤ M')
    (L : leftActionFunctor act ⋙ G ⟶ F.prod G ⋙ leftActionFunctor act') : Prop where
  assoc (a b : C) (m : M) :
    L.app (a ⊗ b, m) ≫ (Functor.OplaxMonoidal.δ F a b ⊵ₗ G.obj m) ≫ (αₗ _ _ _).hom =
      G.map (αₗ a b m).hom ≫ L.app (a, b ⊙ₗ m) ≫ (F.obj a ⊴ₗ L.app (b, m))
  unit (m : M) : (λₗ (G.obj m)).inv =
    G.map (λₗ m).inv ≫ L.app (𝟙_ C, m) ≫ (Functor.OplaxMonoidal.η F ⊵ₗ G.obj m)

end ComplementaryLemmas

variable {𝒜 : Type u} [Category.{v} 𝒜] (D : 𝒜ᵒᵖ ⥤ Cat.{v₂, u₂})
  [∀ S : 𝒜ᵒᵖ, MonoidalCategory (D.obj S)] [∀ S : 𝒜ᵒᵖ, SymmetricCategory (D.obj S)]
  [∀ {S S' : 𝒜ᵒᵖ} (f : S ⟶ S'), (D.map f).toFunctor.Monoidal]

/-- A sheaf of unital monoidal categories `A^{loc,untl}` on `Y` (`Y = Ran^untl`): monoidal
categories `A(S, y)` and monoidal transitions (`ins.unit` included), monoidal functorially in the
arrows: `η`, `δ` of `A(𝟙)` are identities and those of `A(φ ≫ ψ)` the composites of those of
`A(φ)` and `A(ψ)`. They are monoidal `D-mod(S)`-linear categories: the functor `N ↦ N · 1` goes
from `D-mod(S)` to the Drinfeld centre of `A(S, y)`, is braided and commutes with the transitions.
So `D-mod(S)` acts by `N · a = (N · 1) ⊗ a`, and this action passes through both variables of the
tensor product. Higher coherences and base change are not recorded.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.1, second bullet.
Catalogue: rt-def-local-lax-ran-unital-action-sheaf-unital-monoidal-categories. -/
structure UnitalMonoidalCrystal (Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}) where
  /-- `(S, y) ↦ A(S, y)`; an arrow of `Y(S)` goes to `ins.unit`. -/
  cat : Grothendieck Y ⥤ Cat.{v₂, u₂}
  /-- The monoidal structure of `A(S, y)`. -/
  monoidal (i : Grothendieck Y) : MonoidalCategory (cat.obj i)
  /-- The transitions are monoidal functors. -/
  monoidalMap {i j : Grothendieck Y} (φ : i ⟶ j) :
    letI := monoidal i; letI := monoidal j; (cat.map φ).toFunctor.Monoidal
  /-- The monoidal structure of `A(𝟙 i)` is the identity one: `η` and `δ` are identities. -/
  monoidalMap_id (i : Grothendieck Y) :
    letI := monoidal i; letI := monoidalMap (𝟙 i)
    Functor.OplaxMonoidal.η (cat.map (𝟙 i)).toFunctor = eqToHom (by
        simp only [CategoryTheory.Functor.map_id, Cat.Hom.id_toFunctor, Functor.id_obj]) ∧
      ∀ a b : cat.obj i, Functor.OplaxMonoidal.δ (cat.map (𝟙 i)).toFunctor a b = eqToHom (by
        simp only [CategoryTheory.Functor.map_id, Cat.Hom.id_toFunctor, Functor.id_obj]) := by
    intros; exact ⟨rfl, fun _ _ => rfl⟩
  /-- The monoidal structure of `A(φ ≫ ψ)` is the composite of those of `A(φ)` and `A(ψ)`. -/
  monoidalMap_comp {i j k : Grothendieck Y} (φ : i ⟶ j) (ψ : j ⟶ k) :
    letI := monoidal i; letI := monoidal j; letI := monoidal k
    letI := monoidalMap φ; letI := monoidalMap ψ; letI := monoidalMap (φ ≫ ψ)
    Functor.OplaxMonoidal.η (cat.map (φ ≫ ψ)).toFunctor =
        eqToHom (by simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) ≫
          (cat.map ψ).toFunctor.map (Functor.OplaxMonoidal.η (cat.map φ).toFunctor) ≫
            Functor.OplaxMonoidal.η (cat.map ψ).toFunctor ∧
      ∀ a b : cat.obj i, Functor.OplaxMonoidal.δ (cat.map (φ ≫ ψ)).toFunctor a b =
        eqToHom (by simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) ≫
          (cat.map ψ).toFunctor.map (Functor.OplaxMonoidal.δ (cat.map φ).toFunctor a b) ≫
            Functor.OplaxMonoidal.δ (cat.map ψ).toFunctor _ _ ≫
              eqToHom (by simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj])
    := by intros; exact ⟨rfl, fun _ _ => rfl⟩
  /-- The functor `N ↦ N · 1` from `D-mod(S)` to the Drinfeld centre of `A(S, y)`: the
  half-braiding `(N · 1) ⊗ a ≅ a ⊗ (N · 1)` moves the action of `N` past `a`. -/
  central (i : Grothendieck Y) : letI := monoidal i; D.obj i.base ⥤ Center (cat.obj i)
  /-- The functor `N ↦ N · 1` is monoidal and carries braidings to braidings. -/
  centralBraided (i : Grothendieck Y) : letI := monoidal i; (central i).Braided
  /-- `A(φ)(N · 1) ≅ φ^! N · 1`. -/
  centralMap {i j : Grothendieck Y} (φ : i ⟶ j) :
    letI := monoidal i; letI := monoidal j
    central i ⋙ Center.forget (cat.obj i) ⋙ (cat.map φ).toFunctor ≅
      (D.map φ.base).toFunctor ⋙ central j ⋙ Center.forget (cat.obj j)
  centralMap_isMonoidal {i j : Grothendieck Y} (φ : i ⟶ j) :
    letI := monoidal i; letI := monoidal j; letI := monoidalMap φ
    letI := centralBraided i; letI := centralBraided j
    NatTrans.IsMonoidal (centralMap φ).hom
  /-- The half-braidings are compatible with the transitions: `A(φ)` carries the one of `N · 1`
  to the one of `φ^! N · 1`. -/
  centralMap_β {i j : Grothendieck Y} (φ : i ⟶ j) (N : D.obj i.base) (a : cat.obj i) :
    letI := monoidal i; letI := monoidal j; letI := monoidalMap φ
    Functor.OplaxMonoidal.δ (cat.map φ).toFunctor ((central i).obj N).1 a ≫
        ((centralMap φ).hom.app N ▷ (cat.map φ).toFunctor.obj a) ≫
          (((central j).obj ((D.map φ.base).toFunctor.obj N)).2.β _).hom =
      (cat.map φ).toFunctor.map (((central i).obj N).2.β a).hom ≫
        Functor.OplaxMonoidal.δ (cat.map φ).toFunctor a ((central i).obj N).1 ≫
          ((cat.map φ).toFunctor.obj a ◁ (centralMap φ).hom.app N)
  centralMap_id (i : Grothendieck Y) (N : D.obj i.base) :
    letI := monoidal i
    (centralMap (𝟙 i)).hom.app N = eqToHom (by
      simp only [CategoryTheory.Functor.map_id, Cat.Hom.id_toFunctor, Functor.id_obj,
        Functor.comp_obj, Grothendieck.id_base]) := by
    intros; rfl
  centralMap_comp {i j k : Grothendieck Y} (φ : i ⟶ j) (ψ : j ⟶ k) (N : D.obj i.base) :
    letI := monoidal i; letI := monoidal j; letI := monoidal k
    (centralMap (φ ≫ ψ)).hom.app N =
      eqToHom (by simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) ≫
        (cat.map ψ).toFunctor.map ((centralMap φ).hom.app N) ≫
          (centralMap ψ).hom.app ((D.map φ.base).toFunctor.obj N) ≫
            eqToHom (by simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj,
              Grothendieck.comp_base]) := by
    intros; rfl

attribute [instance] UnitalMonoidalCrystal.monoidal

namespace UnitalMonoidalCrystal

variable {D}
variable {Y Y₀ : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}} (A : UnitalMonoidalCrystal D Y)

attribute [local instance] UnitalMonoidalCrystal.monoidalMap UnitalMonoidalCrystal.centralBraided

/-- The monoidal functor `N ↦ N · 1` from `D-mod(S)` to `A(S, y)`.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.1, second bullet.
Catalogue: rt-def-local-lax-ran-unital-action-sheaf-unital-monoidal-categories. -/
abbrev ComplementaryLemmas.baseFunctor (i : Grothendieck Y) : D.obj i.base ⥤ A.cat.obj i :=
  A.central i ⋙ Center.forget (A.cat.obj i)

/-- The unital crystal underlying `A`: `D-mod(S)` acts by `N · a = (N · 1) ⊗ a`.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.1, second bullet.
Catalogue: rt-def-local-lax-ran-unital-action-sheaf-unital-monoidal-categories. -/
def toUnitalCrystal : UnitalCrystal D Y where
  cat := A.cat
  act i := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (ComplementaryLemmas.baseFunctor A i ⋙
      MonoidalLeftAction.curriedActionMop (A.cat.obj i) (A.cat.obj i))
  actMap {i j} φ := NatIso.ofComponents
    (fun x => whiskerRightIso ((A.centralMap φ).symm.app x.1) _ ≪≫
      Functor.Monoidal.μIso (A.cat.map φ).toFunctor _ _) fun {x y} f => by
    have key : ∀ (G : A.cat.obj i ⥤ A.cat.obj j) [G.Monoidal] {a a' b b' : A.cat.obj i}
        {c c' : A.cat.obj j} (f : a ⟶ a') (g : b ⟶ b') (p : c ⟶ G.obj a) (p' : c' ⟶ G.obj a')
        (q : c ⟶ c') (_ : q ≫ p' = p ≫ G.map f),
        (q ▷ G.obj b ≫ c' ◁ G.map g) ≫ p' ▷ G.obj b' ≫ Functor.LaxMonoidal.μ G a' b' =
          (p ▷ G.obj b ≫ Functor.LaxMonoidal.μ G a b) ≫ G.map (f ▷ b ≫ a' ◁ g) := by
      intro G _ a a' b b' c c' f g p p' q h
      simp only [Functor.map_comp, Category.assoc, Functor.LaxMonoidal.μ_natural_right,
        whisker_exchange_assoc]
      rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc,
        Functor.LaxMonoidal.μ_natural_left_assoc]
    exact key (A.cat.map φ).toFunctor _ f.2 _ _ _ ((A.centralMap φ).inv.naturality f.1)

/-- `A^loc = t^* A^{loc,untl}`, the restriction along `t : Y₀ → Y` (`Ran → Ran^untl`).
See more: GLC II (Kac–Moody localization and the FLE), §H.6.1, first bullet.
Catalogue: rt-def-local-action-crystal-monoidal-categories. -/
def restrict (t : Y₀ ⟶ Y) : UnitalMonoidalCrystal D Y₀ where
  cat := Grothendieck.map t ⋙ A.cat
  monoidal i := A.monoidal ((Grothendieck.map t).obj i)
  monoidalMap φ := A.monoidalMap ((Grothendieck.map t).map φ)
  monoidalMap_id i := by
    have key : ∀ (f : (Grothendieck.map t).obj i ⟶ (Grothendieck.map t).obj i) (h : f = 𝟙 _),
        Functor.OplaxMonoidal.η (A.cat.map f).toFunctor = eqToHom (by
            subst h
            simp only [CategoryTheory.Functor.map_id, Cat.Hom.id_toFunctor, Functor.id_obj]) ∧
          ∀ a b, Functor.OplaxMonoidal.δ (A.cat.map f).toFunctor a b = eqToHom (by
            subst h
            simp only [CategoryTheory.Functor.map_id, Cat.Hom.id_toFunctor, Functor.id_obj]) := by
      rintro f rfl
      exact A.monoidalMap_id _
    exact key _ ((Grothendieck.map t).map_id i)
  monoidalMap_comp {i j k} φ ψ := by
    have key : ∀ (f : (Grothendieck.map t).obj i ⟶ (Grothendieck.map t).obj k)
        (h : f = (Grothendieck.map t).map φ ≫ (Grothendieck.map t).map ψ),
        Functor.OplaxMonoidal.η (A.cat.map f).toFunctor = eqToHom (by
            subst h
            simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) ≫
          (A.cat.map ((Grothendieck.map t).map ψ)).toFunctor.map
            (Functor.OplaxMonoidal.η (A.cat.map ((Grothendieck.map t).map φ)).toFunctor) ≫
            Functor.OplaxMonoidal.η (A.cat.map ((Grothendieck.map t).map ψ)).toFunctor ∧
        ∀ a b, Functor.OplaxMonoidal.δ (A.cat.map f).toFunctor a b = eqToHom (by
            subst h
            simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) ≫
          (A.cat.map ((Grothendieck.map t).map ψ)).toFunctor.map
            (Functor.OplaxMonoidal.δ (A.cat.map ((Grothendieck.map t).map φ)).toFunctor a b) ≫
            Functor.OplaxMonoidal.δ (A.cat.map ((Grothendieck.map t).map ψ)).toFunctor _ _ ≫
              eqToHom (by
                subst h
                simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) := by
      rintro f rfl
      exact A.monoidalMap_comp _ _
    exact key _ ((Grothendieck.map t).map_comp φ ψ)
  central i := A.central ((Grothendieck.map t).obj i)
  centralBraided i := A.centralBraided ((Grothendieck.map t).obj i)
  centralMap φ := A.centralMap ((Grothendieck.map t).map φ)
  centralMap_isMonoidal φ := A.centralMap_isMonoidal ((Grothendieck.map t).map φ)
  centralMap_β φ := A.centralMap_β ((Grothendieck.map t).map φ)
  centralMap_id i N := by
    have key : ∀ (f : (Grothendieck.map t).obj i ⟶ (Grothendieck.map t).obj i) (h : f = 𝟙 _)
        (N : D.obj ((Grothendieck.map t).obj i).base),
        (A.centralMap f).hom.app N = eqToHom (by
          subst h
          simp only [CategoryTheory.Functor.map_id, Cat.Hom.id_toFunctor, Functor.id_obj,
            Functor.comp_obj, Grothendieck.id_base]) := by
      rintro f rfl N
      exact A.centralMap_id _ N
    exact key _ ((Grothendieck.map t).map_id i) N
  centralMap_comp {i j k} φ ψ N := by
    have key : ∀ (f : (Grothendieck.map t).obj i ⟶ (Grothendieck.map t).obj k)
        (h : f = (Grothendieck.map t).map φ ≫ (Grothendieck.map t).map ψ)
        (N : D.obj ((Grothendieck.map t).obj i).base),
        (A.centralMap f).hom.app N = eqToHom (by
            subst h
            simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) ≫
          (A.cat.map ((Grothendieck.map t).map ψ)).toFunctor.map
            ((A.centralMap ((Grothendieck.map t).map φ)).hom.app N) ≫
            (A.centralMap ((Grothendieck.map t).map ψ)).hom.app
              ((D.map ((Grothendieck.map t).map φ).base).toFunctor.obj N) ≫ eqToHom (by
                subst h
                simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj,
                  Grothendieck.comp_base]) := by
      rintro f rfl N
      exact A.centralMap_comp _ _ N
    exact key _ ((Grothendieck.map t).map_comp φ ψ) N

/-- The fibrewise tensor product `(s ⊗ s')_i = s_i ⊗ s'_i` of lax sections of `A`, with
transitions `A(φ)(s_i ⊗ s'_i) → A(φ)(s_i) ⊗ A(φ)(s'_i) → s_j ⊗ s'_j` through `δ` of `A(φ)`.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.5, unnumbered.
Catalogue: rt-con-induced-action-pointwise-monoidal-category-d-local-lax-ran-u. -/
def tensorSection (s s' : LaxSection A.cat) : LaxSection A.cat where
  obj i := s.obj i ⊗ s'.obj i
  map φ := Functor.OplaxMonoidal.δ (A.cat.map φ).toFunctor _ _ ≫ (s.map φ ⊗ₘ s'.map φ)
  map_id i := by
    have hp : ∀ {a a' b b' : A.cat.obj i} (h₁ : a = a') (h₂ : b = b'),
        eqToHom h₁ ⊗ₘ eqToHom h₂ = eqToHom (by rw [h₁, h₂]) := by
      rintro _ _ _ _ rfl rfl
      simp only [eqToHom_refl, id_tensorHom_id]
    rw [(A.monoidalMap_id i).2, s.map_id, s'.map_id, hp, eqToHom_trans]
  map_comp {i j k} φ ψ := by
    have hp : ∀ {a a' b c c' d : A.cat.obj k} (h₁ : a = a') (h₂ : c = c') (f : a' ⟶ b)
        (g : c' ⟶ d),
        (eqToHom h₁ ≫ f) ⊗ₘ (eqToHom h₂ ≫ g) = eqToHom (by rw [h₁, h₂]) ≫ (f ⊗ₘ g) := by
      rintro _ _ _ _ _ _ rfl rfl f g
      simp only [eqToHom_refl, Category.id_comp]
    rw [(A.monoidalMap_comp φ ψ).2, s.map_comp, s'.map_comp, hp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Functor.map_comp]
    rw [← tensorHom_comp_tensorHom, Functor.OplaxMonoidal.δ_natural_assoc]

/-- The unit lax section `i ↦ 𝟙_{A(i)}`, with transitions `η : A(φ)(𝟙) → 𝟙`.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.5, unnumbered.
Catalogue: rt-con-induced-action-pointwise-monoidal-category-d-local-lax-ran-u. -/
def unitSection : LaxSection A.cat where
  obj i := 𝟙_ (A.cat.obj i)
  map φ := Functor.OplaxMonoidal.η (A.cat.map φ).toFunctor
  map_id i := (A.monoidalMap_id i).1
  map_comp φ ψ := (A.monoidalMap_comp φ ψ).1

variable {A} in
/-- The fibrewise tensor product `f_i ⊗ g_i` of morphisms of lax sections.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.5, unnumbered.
Catalogue: rt-con-induced-action-pointwise-monoidal-category-d-local-lax-ran-u. -/
def tensorSectionHom {s₁ s₂ s₁' s₂' : LaxSection A.cat} (f : s₁ ⟶ s₂) (g : s₁' ⟶ s₂') :
    A.tensorSection s₁ s₁' ⟶ A.tensorSection s₂ s₂' where
  app i := f.app i ⊗ₘ g.app i
  naturality φ := by
    dsimp only [tensorSection]
    rw [Category.assoc, tensorHom_comp_tensorHom, f.naturality, g.naturality,
      ← tensorHom_comp_tensorHom, Functor.OplaxMonoidal.δ_natural_assoc]

/-- An isomorphism of lax sections from isomorphisms of their components commuting with
the transitions.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.5, unnumbered.
Catalogue: rt-con-induced-action-pointwise-monoidal-category-d-local-lax-ran-u. -/
def sectionIsoMk {F : Grothendieck Y ⥤ Cat.{v₂, u₂}} {s t : LaxSection F}
    (e : ∀ i, s.obj i ≅ t.obj i)
    (h : ∀ ⦃i j : Grothendieck Y⦄ (φ : i ⟶ j),
      s.map φ ≫ (e j).hom = (F.map φ).toFunctor.map (e i).hom ≫ t.map φ) : s ≅ t where
  hom := ⟨fun i => (e i).hom, fun φ => h φ⟩
  inv := ⟨fun i => (e i).inv, fun {i j} φ => by
    rw [← cancel_epi ((F.map φ).toFunctor.map (e i).hom), ← reassoc_of% (h φ),
      Iso.hom_inv_id, Category.comp_id, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]⟩
  hom_inv_id := LaxSection.Hom.ext (funext fun i => (e i).hom_inv_id)
  inv_hom_id := LaxSection.Hom.ext (funext fun i => (e i).inv_hom_id)

/-- The pointwise monoidal structure on lax sections of `A`: `(s ⊗ s')_i = s_i ⊗ s'_i`, unit
`i ↦ 𝟙_{A(i)}`, associator and unitors those of the fibres.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.5, unnumbered.
Catalogue: rt-con-induced-action-pointwise-monoidal-category-d-local-lax-ran-u. -/
instance laxSectionMonoidal : MonoidalCategory (LaxSection A.cat) where
  tensorObj := A.tensorSection
  whiskerLeft s _ _ g := ⟨fun i => s.obj i ◁ g.app i, fun φ => by
    rw [← id_tensorHom, ← id_tensorHom]
    exact (tensorSectionHom (𝟙 s) g).naturality φ⟩
  whiskerRight f s := ⟨fun i => f.app i ▷ s.obj i, fun φ => by
    rw [← tensorHom_id, ← tensorHom_id]
    exact (tensorSectionHom f (𝟙 s)).naturality φ⟩
  tensorHom := tensorSectionHom
  tensorUnit := A.unitSection
  associator s t u := sectionIsoMk (fun i => α_ (s.obj i) (t.obj i) (u.obj i)) fun {i j} φ => by
    dsimp only [tensorSection]
    simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
      associator_naturality_right, associator_naturality_left_assoc,
      associator_naturality_middle_assoc, Functor.OplaxMonoidal.associativity_assoc,
      whisker_exchange_assoc]
  leftUnitor s := sectionIsoMk (fun i => λ_ (s.obj i)) fun {i j} φ => by
    dsimp only [tensorSection, unitSection]
    simp only [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality,
      Functor.OplaxMonoidal.left_unitality_hom_assoc]
  rightUnitor s := sectionIsoMk (fun i => ρ_ (s.obj i)) fun {i j} φ => by
    dsimp only [tensorSection, unitSection]
    simp only [MonoidalCategory.tensorHom_def', Category.assoc, rightUnitor_naturality,
      Functor.OplaxMonoidal.right_unitality_hom_assoc]
  tensorHom_def _ _ := LaxSection.Hom.ext (funext fun _ => MonoidalCategory.tensorHom_def _ _)
  id_tensorHom_id _ _ := LaxSection.Hom.ext (funext fun _ => id_tensorHom_id _ _)
  tensorHom_comp_tensorHom _ _ _ _ :=
    LaxSection.Hom.ext (funext fun _ => tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id _ _ := LaxSection.Hom.ext (funext fun _ => whiskerLeft_id _ _)
  id_whiskerRight _ _ := LaxSection.Hom.ext (funext fun _ => id_whiskerRight _ _)
  associator_naturality _ _ _ :=
    LaxSection.Hom.ext (funext fun _ => associator_naturality _ _ _)
  leftUnitor_naturality _ := LaxSection.Hom.ext (funext fun _ => leftUnitor_naturality _)
  rightUnitor_naturality _ := LaxSection.Hom.ext (funext fun _ => rightUnitor_naturality _)
  pentagon _ _ _ _ := LaxSection.Hom.ext (funext fun _ => pentagon _ _ _ _)
  triangle _ _ := LaxSection.Hom.ext (funext fun _ => triangle _ _)

/-- The lax sections strict along pure pullbacks are closed under the pointwise tensor product
and contain the unit section (`δ`, `η` of the strong monoidal `A(φ)` are invertible).
See more: GLC II (Kac–Moody localization and the FLE), §H.6.5, unnumbered.
Catalogue: rt-con-induced-action-pointwise-monoidal-category-d-local-lax-ran-u. -/
instance isMonoidal_laxSections : (laxSections A.cat).IsMonoidal where
  prop_unit _ _ φ _ :=
    (inferInstance : IsIso (Functor.OplaxMonoidal.η (A.cat.map φ).toFunctor))
  prop_tensor s s' hs hs' _ _ φ hφ := by
    have := hs φ hφ
    have := hs' φ hφ
    exact (inferInstance : IsIso (Functor.OplaxMonoidal.δ (A.cat.map φ).toFunctor _ _ ≫
      (s.map φ ⊗ₘ s'.map φ)))

variable (M : UnitalCrystal D Y)

/-- A unital action of `A` on the crystal `M` in crystals and right-lax functors:
monoidal actions of `A(i)` on `M(i)`, maps `M(φ)(a · m) → A(φ)(a) · M(φ)(m)`, unital and
multiplicative in `φ`, invertible along pure pullbacks (arrows with invertible fibre). The action is
`D-mod(S)`-linear in both variables: isomorphisms `N · m ≅ (N · 1) · m`, compatible with the
associators, the unitors and the transitions, say that `D-mod(S)` acts on `M(i)` through `A(i)`.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.1, second bullet.
Catalogue: rt-def-local-lax-ran-unital-action-sheaf-unital-monoidal-categories. -/
structure LaxAction where
  /-- The action of `A(i)` on `M(i)`. -/
  act (i : Grothendieck Y) : MonoidalLeftAction (A.cat.obj i) (M.cat.obj i)
  /-- The lax structure map `M(φ)(a · m) → A(φ)(a) · M(φ)(m)`. -/
  laxMap {i j : Grothendieck Y} (φ : i ⟶ j) :
    leftActionFunctor (act i) ⋙ (M.cat.map φ).toFunctor ⟶
      (A.cat.map φ).toFunctor.prod (M.cat.map φ).toFunctor ⋙ leftActionFunctor (act j)
  laxMap_id (i : Grothendieck Y) (x : A.cat.obj i × M.cat.obj i) :
    (laxMap (𝟙 i)).app x = eqToHom (by
      simp only [CategoryTheory.Functor.map_id, Cat.Hom.id_toFunctor, Functor.comp_obj,
        Functor.id_obj, Functor.prod_obj, Prod.mk.eta])
  laxMap_comp {i j k : Grothendieck Y} (φ : i ⟶ j) (ψ : j ⟶ k) (x : A.cat.obj i × M.cat.obj i) :
    (laxMap (φ ≫ ψ)).app x =
      eqToHom (by simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) ≫
        (M.cat.map ψ).toFunctor.map ((laxMap φ).app x) ≫
          (laxMap ψ).app ((A.cat.map φ).toFunctor.obj x.1, (M.cat.map φ).toFunctor.obj x.2) ≫
            eqToHom (by simp only [Functor.comp_obj, Functor.prod_obj, Functor.map_comp,
              Cat.Hom.comp_toFunctor])
  /-- Compatibility with the associators and the unitors of the actions. -/
  isActionMap_laxMap {i j : Grothendieck Y} (φ : i ⟶ j) :
    ComplementaryLemmas.IsActionMap (A.cat.map φ).toFunctor (act i) (act j) (M.cat.map φ).toFunctor
      (laxMap φ)
  isIso_laxMap {i j : Grothendieck Y} (φ : i ⟶ j) : IsIso φ.fiber → IsIso (laxMap φ)
  /-- `N · m ≅ (N · 1) · m`. -/
  linear (i : Grothendieck Y) :
    leftActionFunctor (M.act i) ⋙ 𝟭 (M.cat.obj i) ≅
      (ComplementaryLemmas.baseFunctor A i).prod (𝟭 (M.cat.obj i)) ⋙ leftActionFunctor (act i)
  isActionMap_linear (i : Grothendieck Y) :
    ComplementaryLemmas.IsActionMap (ComplementaryLemmas.baseFunctor A i) (M.act i) (act i) (𝟭 (M.cat.obj i))
      (linear i).hom
  /-- The two ways from `M(φ)(N · m)` to `(φ^! N · 1) · M(φ)(m)` agree. -/
  laxMap_linear {i j : Grothendieck Y} (φ : i ⟶ j) (N : D.obj i.base) (m : M.cat.obj i) :
    letI := act j
    (M.cat.map φ).toFunctor.map ((linear i).hom.app (N, m)) ≫
        (laxMap φ).app ((ComplementaryLemmas.baseFunctor A i).obj N, m) ≫
          ((A.centralMap φ).hom.app N ⊵ₗ (M.cat.map φ).toFunctor.obj m) =
      (M.actMap φ).inv.app (N, m) ≫
        (linear j).hom.app ((D.map φ.base).toFunctor.obj N, (M.cat.map φ).toFunctor.obj m)

variable {A M}

/-- A lax action is *strict* when every structure map is invertible.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.1, third bullet.
Catalogue: rt-def-local-ran-unital-action-sheaf-unital-monoidal-categories. -/
def LaxAction.IsStrict (ρ : A.LaxAction M) : Prop :=
  ∀ ⦃i j : Grothendieck Y⦄ (φ : i ⟶ j), IsIso (ρ.laxMap φ)

variable (A M) in
/-- A unital action of `A` on `M` in crystals and strict functors.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.1, third bullet.
Catalogue: rt-def-local-ran-unital-action-sheaf-unital-monoidal-categories. -/
structure Action extends A.LaxAction M where
  isStrict : toLaxAction.IsStrict

/-- The lax structure maps of a lax action are compatible with the action associators,
through `δ` of `A(φ)`.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.1, second bullet.
Catalogue: rt-def-local-lax-ran-unital-action-sheaf-unital-monoidal-categories. -/
theorem LaxAction.laxMap_assoc (ρ : A.LaxAction M) {i j : Grothendieck Y} (φ : i ⟶ j)
    (a b : A.cat.obj i) (m : M.cat.obj i) :
    letI := ρ.act i; letI := ρ.act j
    (ρ.laxMap φ).app (a ⊗ b, m) ≫
        (Functor.OplaxMonoidal.δ (A.cat.map φ).toFunctor a b ⊵ₗ (M.cat.map φ).toFunctor.obj m) ≫
          (αₗ _ _ _).hom =
      (M.cat.map φ).toFunctor.map (αₗ a b m).hom ≫ (ρ.laxMap φ).app (a, b ⊙ₗ m) ≫
        ((A.cat.map φ).toFunctor.obj a ⊴ₗ (ρ.laxMap φ).app (b, m)) :=
  (ρ.isActionMap_laxMap φ).assoc a b m

/-- The lax structure maps of a lax action are compatible with the action unitors,
through `η` of `A(φ)`.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.1, second bullet.
Catalogue: rt-def-local-lax-ran-unital-action-sheaf-unital-monoidal-categories. -/
theorem LaxAction.laxMap_unit (ρ : A.LaxAction M) {i j : Grothendieck Y} (φ : i ⟶ j)
    (m : M.cat.obj i) :
    letI := ρ.act i; letI := ρ.act j
    (λₗ ((M.cat.map φ).toFunctor.obj m)).inv =
      (M.cat.map φ).toFunctor.map (λₗ m).inv ≫ (ρ.laxMap φ).app (𝟙_ (A.cat.obj i), m) ≫
        (Functor.OplaxMonoidal.η (A.cat.map φ).toFunctor ⊵ₗ (M.cat.map φ).toFunctor.obj m) :=
  (ρ.isActionMap_laxMap φ).unit m

/-- The pointwise action `(a, m) ↦ (a_i · m_i)_i` of `A_{Ran^untl}` on lax sections of
`M`, with transitions `M(φ)(a_i · m_i) → A(φ)(a_i) · M(φ)(m_i) → a_j · m_j`.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.5, unnumbered.
Catalogue: rt-con-induced-action-pointwise-monoidal-category-d-local-lax-ran-u. -/
def LaxAction.sectionAction (ρ : A.LaxAction M) :
    LaxGlobalSections A.cat × M.LaxSections ⥤ M.LaxSections where
  obj p := ⟨
    { obj i := (leftActionFunctor (ρ.act i)).obj (p.1.obj.obj i, p.2.obj.obj i)
      map {i j} φ := (ρ.laxMap φ).app (p.1.obj.obj i, p.2.obj.obj i) ≫
        (leftActionFunctor (ρ.act j)).map (Prod.mkHom (p.1.obj.map φ) (p.2.obj.map φ))
      map_id i := by
        have hp : ∀ {a a' : A.cat.obj i} {m m' : M.cat.obj i} (h₁ : a = a') (h₂ : m = m'),
            Prod.mkHom (eqToHom h₁) (eqToHom h₂) = eqToHom (by rw [h₁, h₂]) := by
          rintro _ _ _ _ rfl rfl; rfl
        rw [ρ.laxMap_id, p.1.obj.map_id, p.2.obj.map_id]
        rw [hp, eqToHom_map]
        simp only [Functor.comp_obj, Functor.prod_obj, eqToHom_trans]
      map_comp {i j k} φ ψ := by
        have hp : ∀ {a a' b : A.cat.obj k} {m m' n : M.cat.obj k} (h₁ : a = a') (h₂ : m = m')
            (f : a' ⟶ b) (g : m' ⟶ n),
            (leftActionFunctor (ρ.act k)).map (Prod.mkHom (eqToHom h₁ ≫ f) (eqToHom h₂ ≫ g)) =
              eqToHom (by rw [h₁, h₂]) ≫ (leftActionFunctor (ρ.act k)).map (Prod.mkHom f g) := by
          rintro _ _ _ _ _ _ rfl rfl f g; simp only [eqToHom_refl, Category.id_comp]
        have hn := (ρ.laxMap ψ).naturality
          (Prod.mkHom (p.1.obj.map φ) (p.2.obj.map φ))
        simp only [Functor.comp_map, Functor.prod_map] at hn
        rw [ρ.laxMap_comp, p.1.obj.map_comp, p.2.obj.map_comp, (M.cat.map ψ).toFunctor.map_comp]
        simp only [Category.assoc]
        rw [reassoc_of% hn, ← (leftActionFunctor (ρ.act k)).map_comp, prod_comp]
        rw [hp]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] },
    fun i j φ h => by
      have := ρ.isIso_laxMap φ h
      have := p.1.property φ h
      have := p.2.property φ h
      have : IsIso (Prod.mkHom (p.1.obj.map φ) (p.2.obj.map φ)) :=
        (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
      infer_instance⟩
  map {p q} f := ObjectProperty.homMk
    { app i := (leftActionFunctor (ρ.act i)).map (Prod.mkHom (f.1.hom.app i) (f.2.hom.app i))
      naturality {i j} φ := by
        have hn := (ρ.laxMap φ).naturality
          (Prod.mkHom (f.1.hom.app i) (f.2.hom.app i))
        simp only [Functor.comp_map, Functor.prod_map] at hn
        dsimp only
        rw [Category.assoc, ← Functor.map_comp, reassoc_of% hn, ← Functor.map_comp, prod_comp,
          prod_comp, f.1.hom.naturality, f.2.hom.naturality] }
  map_id x := by
    ext1; apply LaxSection.Hom.ext; funext i
    exact ((leftActionFunctor (ρ.act i)).map_id (x.1.obj.obj i, x.2.obj.obj i) :)
  map_comp f g := by
    ext1; apply LaxSection.Hom.ext; funext i
    exact ((leftActionFunctor (ρ.act i)).map_comp (Prod.mkHom (f.1.hom.app i) (f.2.hom.app i))
      (Prod.mkHom (g.1.hom.app i) (g.2.hom.app i)) :)

/-- `sectionAction` as a monoidal left action of the pointwise monoidal category of lax
sections of `A` (`A⊗!_{Ran^untl}`) on lax sections of `M`: `s ⊙ m = (s_i · m_i)_i`, with the
action associators and unitors of the fibres, compatible with the transitions by `laxMap_assoc`
and `laxMap_unit`.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.5, unnumbered.
Catalogue: rt-con-induced-action-pointwise-monoidal-category-d-local-lax-ran-u. -/
@[instance_reducible]
def LaxAction.sectionMonoidalAction (ρ : A.LaxAction M) :
    MonoidalLeftAction (LaxGlobalSections A.cat) M.LaxSections where
  actionObj s m := ρ.sectionAction.obj (s, m)
  actionHomLeft {s s'} f m := ObjectProperty.homMk
    ⟨fun i => letI := ρ.act i; f.hom.app i ⊵ₗ m.obj.obj i, fun {i j} φ => by
      have e : ∀ k, (ρ.sectionAction.map (Prod.mkHom f (𝟙 m))).hom.app k =
          letI := ρ.act k; f.hom.app k ⊵ₗ m.obj.obj k := fun k => by
        let := ρ.act k
        change f.hom.app k ⊵ₗ _ ≫ _ ⊴ₗ 𝟙 _ = _
        rw [MonoidalLeftAction.actionHomRight_id, Category.comp_id]
      have h := (ρ.sectionAction.map (Prod.mkHom f (𝟙 m))).hom.naturality φ
      rw [e, e] at h
      exact h⟩
  actionHomRight s {m m'} g := ObjectProperty.homMk
    ⟨fun i => letI := ρ.act i; s.obj.obj i ⊴ₗ g.hom.app i, fun {i j} φ => by
      have e : ∀ k, (ρ.sectionAction.map (Prod.mkHom (𝟙 s) g)).hom.app k =
          letI := ρ.act k; s.obj.obj k ⊴ₗ g.hom.app k := fun k => by
        let := ρ.act k
        change 𝟙 _ ⊵ₗ _ ≫ _ ⊴ₗ g.hom.app k = _
        rw [MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
      have h := (ρ.sectionAction.map (Prod.mkHom (𝟙 s) g)).hom.naturality φ
      rw [e, e] at h
      exact h⟩
  actionHom f g := ρ.sectionAction.map (Prod.mkHom f g)
  actionAssocIso s t m := ObjectProperty.isoMk _ <| sectionIsoMk
    (fun i => letI := ρ.act i; αₗ (s.obj.obj i) (t.obj.obj i) (m.obj.obj i)) fun {i j} φ => by
      let := ρ.act i; let := ρ.act j
      let Aφ := (A.cat.map φ).toFunctor
      let Mφ := (M.cat.map φ).toFunctor
      obtain ⟨L₁, h₁⟩ : ∃ L : Mφ.obj ((s.obj.obj i ⊗ t.obj.obj i) ⊙ₗ m.obj.obj i) ⟶
          Aφ.obj (s.obj.obj i ⊗ t.obj.obj i) ⊙ₗ Mφ.obj (m.obj.obj i),
          L = (ρ.laxMap φ).app (s.obj.obj i ⊗ t.obj.obj i, m.obj.obj i) := ⟨_, rfl⟩
      obtain ⟨L₂, h₂⟩ : ∃ L : Mφ.obj (s.obj.obj i ⊙ₗ t.obj.obj i ⊙ₗ m.obj.obj i) ⟶
          Aφ.obj (s.obj.obj i) ⊙ₗ Mφ.obj (t.obj.obj i ⊙ₗ m.obj.obj i),
          L = (ρ.laxMap φ).app (s.obj.obj i, t.obj.obj i ⊙ₗ m.obj.obj i) := ⟨_, rfl⟩
      obtain ⟨L₃, h₃⟩ : ∃ L : Mφ.obj (t.obj.obj i ⊙ₗ m.obj.obj i) ⟶
          Aφ.obj (t.obj.obj i) ⊙ₗ Mφ.obj (m.obj.obj i),
          L = (ρ.laxMap φ).app (t.obj.obj i, m.obj.obj i) := ⟨_, rfl⟩
      suffices key : (L₁ ≫
          (Functor.OplaxMonoidal.δ Aφ _ _ ≫ (s.obj.map φ ⊗ₘ t.obj.map φ)) ⊵ₗ
            Mφ.obj (m.obj.obj i) ≫ (s.obj.obj j ⊗ t.obj.obj j) ⊴ₗ m.obj.map φ) ≫
            (αₗ _ _ _).hom =
          Mφ.map (αₗ _ _ _).hom ≫ L₂ ≫ s.obj.map φ ⊵ₗ Mφ.obj (t.obj.obj i ⊙ₗ m.obj.obj i) ≫
            s.obj.obj j ⊴ₗ (L₃ ≫ t.obj.map φ ⊵ₗ Mφ.obj (m.obj.obj i) ≫
              t.obj.obj j ⊴ₗ m.obj.map φ) by
        subst h₁ h₂ h₃
        exact key
      have hA : L₁ ≫ Functor.OplaxMonoidal.δ Aφ (s.obj.obj i) (t.obj.obj i) ⊵ₗ
          Mφ.obj (m.obj.obj i) ≫ (αₗ _ _ _).hom =
          Mφ.map (αₗ _ _ _).hom ≫ L₂ ≫ Aφ.obj (s.obj.obj i) ⊴ₗ L₃ := by
        subst h₁ h₂ h₃
        exact ρ.laxMap_assoc φ _ _ _
      rw [MonoidalLeftAction.comp_actionHomLeft]
      simp only [Category.assoc]
      rw [← MonoidalLeftAction.actionHom_def_assoc,
        MonoidalLeftAction.actionAssocIso_hom_naturality, reassoc_of% hA]
      simp only [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHomRight_comp,
        MonoidalLeftAction.action_exchange_assoc]
  actionUnitIso m := ObjectProperty.isoMk _ <| sectionIsoMk
    (fun i => letI := ρ.act i; λₗ (m.obj.obj i)) fun {i j} φ => by
      let := ρ.act i; let := ρ.act j
      let Aφ := (A.cat.map φ).toFunctor
      let Mφ := (M.cat.map φ).toFunctor
      obtain ⟨L, hL⟩ : ∃ L : Mφ.obj (𝟙_ (A.cat.obj i) ⊙ₗ m.obj.obj i) ⟶
          Aφ.obj (𝟙_ (A.cat.obj i)) ⊙ₗ Mφ.obj (m.obj.obj i),
          L = (ρ.laxMap φ).app (𝟙_ (A.cat.obj i), m.obj.obj i) := ⟨_, rfl⟩
      suffices key : (L ≫ Functor.OplaxMonoidal.η Aφ ⊵ₗ Mφ.obj (m.obj.obj i) ≫
          𝟙_ (A.cat.obj j) ⊴ₗ m.obj.map φ) ≫ (λₗ _).hom = Mφ.map (λₗ _).hom ≫ m.obj.map φ by
        subst hL
        exact key
      have hu : L ≫ Functor.OplaxMonoidal.η Aφ ⊵ₗ Mφ.obj (m.obj.obj i) =
          Mφ.map (λₗ (m.obj.obj i)).hom ≫ (λₗ _).inv := by
        subst hL
        rw [ρ.laxMap_unit φ, ← Functor.map_comp_assoc, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.id_comp]
        rfl
      simp only [Category.assoc]
      rw [reassoc_of% hu, MonoidalLeftAction.unit_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  actionHom_def _ _ := ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun _ => rfl))
  actionHomRight_id _ _ := ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun i => by
    let := ρ.act i; exact MonoidalLeftAction.actionHomRight_id _ _))
  id_actionHomLeft _ _ := ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun i => by
    let := ρ.act i; exact MonoidalLeftAction.id_actionHomLeft _ _))
  actionHom_comp f₁ f₂ g₁ g₂ := ρ.sectionAction.map_comp (Prod.mkHom f₁ g₁) (Prod.mkHom f₂ g₂)
  actionAssocIso_hom_naturality f g h := ObjectProperty.hom_ext _ (LaxSection.Hom.ext
    (funext fun i => by
      let := ρ.act i
      change ((f.hom.app i ⊗ₘ g.hom.app i) ⊵ₗ _ ≫ _ ⊴ₗ h.hom.app i) ≫ (αₗ _ _ _).hom =
        (αₗ _ _ _).hom ≫ (f.hom.app i ⊵ₗ _ ≫ _ ⊴ₗ (g.hom.app i ⊵ₗ _ ≫ _ ⊴ₗ h.hom.app i))
      rw [← MonoidalLeftAction.actionHom_def, ← MonoidalLeftAction.actionHom_def,
        ← MonoidalLeftAction.actionHom_def]
      exact MonoidalLeftAction.actionAssocIso_hom_naturality _ _ _))
  actionUnitIso_hom_naturality _ := ObjectProperty.hom_ext _ (LaxSection.Hom.ext
    (funext fun i => by let := ρ.act i; exact MonoidalLeftAction.actionUnitIso_hom_naturality _))
  whiskerLeft_actionHomLeft _ _ _ _ _ := ObjectProperty.hom_ext _ (LaxSection.Hom.ext
    (funext fun i => by let := ρ.act i; exact MonoidalLeftAction.whiskerLeft_actionHomLeft _ _ _))
  whiskerRight_actionHomLeft _ _ _ := ObjectProperty.hom_ext _ (LaxSection.Hom.ext
    (funext fun i => by let := ρ.act i; exact MonoidalLeftAction.whiskerRight_actionHomLeft _ _ _))
  associator_actionHom _ _ _ _ := ObjectProperty.hom_ext _ (LaxSection.Hom.ext
    (funext fun i => by let := ρ.act i; exact MonoidalLeftAction.associator_actionHom _ _ _ _))
  leftUnitor_actionHom _ _ := ObjectProperty.hom_ext _ (LaxSection.Hom.ext
    (funext fun i => by let := ρ.act i; exact MonoidalLeftAction.leftUnitor_actionHom _ _))
  rightUnitor_actionHom _ _ := ObjectProperty.hom_ext _ (LaxSection.Hom.ext
    (funext fun i => by let := ρ.act i; exact MonoidalLeftAction.rightUnitor_actionHom _ _))

end UnitalMonoidalCrystal

end Crystal

section Tensor

variable (k : Type w) [Field k] {𝒜 : Type u} [Category.{v} 𝒜] (D : 𝒜ᵒᵖ ⥤ Cat.{w, w + 1})
  [∀ S : 𝒜ᵒᵖ, MonoidalCategory (D.obj S)] [∀ S : 𝒜ᵒᵖ, SymmetricCategory (D.obj S)]
  [∀ {S S' : 𝒜ᵒᵖ} (f : S ⟶ S'), (D.map f).toFunctor.Monoidal]
  [∀ S : 𝒜ᵒᵖ, Preadditive (D.obj S)] [∀ S : 𝒜ᵒᵖ, Linear k (D.obj S)]
  (𝒟 : Type (w + 1)) [Category.{w} 𝒟] [Preadditive 𝒟] [Linear k 𝒟]

/-- The value of lax sections at `j`, as a functor.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.1, first bullet.
Catalogue: rt-def-local-action-crystal-monoidal-categories. -/
@[simps]
def ComplementaryLemmas.sectionAt {J : Type u} [Category.{v} J] (F : J ⥤ Cat.{v₂, u₂}) (j : J) :
    LaxSection F ⥤ F.obj j where
  obj s := s.obj j
  map f := f.app j

/-- A category `𝒟` through the categories `𝒟 ⊗ D-mod(S)`, for all `S`. These have
`D-mod(S)`-actions, `D`-linear pullbacks and a functor `d ↦ d ⊗ ω_S` from `𝒟`, and the functor
`(d, M) ↦ M · (d ⊗ ω_S)` is universal among the functors of two variables that are `k`-linear and
preserve colimits in each of them (`PrTensor.IsDeligneKellyProduct`). So each `𝒟 ⊗ D-mod(S)` is
determined by `𝒟` and `D-mod(S)` up to equivalence. Locally presentable `k`-linear categories stand
for the DG categories of the source.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.1, first bullet.
Catalogue: rt-def-local-action-crystal-monoidal-categories. -/
structure TensorDMod where
  /-- `S ↦ 𝒟 ⊗ D-mod(S)`. -/
  obj : 𝒜ᵒᵖ ⥤ Cat.{w, w + 1}
  preadditive (S : 𝒜ᵒᵖ) : Preadditive (obj.obj S)
  /-- The `k`-linear structure of `𝒟 ⊗ D-mod(S)`. -/
  linear (S : 𝒜ᵒᵖ) : Linear k (obj.obj S)
  /-- The pullbacks are `k`-linear and preserve colimits. -/
  isCocontinuousLinear {S S' : 𝒜ᵒᵖ} (f : S ⟶ S') :
    PrTensor.IsCocontinuousLinear k (obj.map f).toFunctor
  /-- The `D-mod(S)`-action on `𝒟 ⊗ D-mod(S)`. -/
  act (S : 𝒜ᵒᵖ) : MonoidalLeftAction (D.obj S) (obj.obj S)
  /-- The action is `k`-linear and preserves colimits in each variable. -/
  isCocontinuousBilinear (S : 𝒜ᵒᵖ) : letI := act S
    PrTensor.IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction (D.obj S) (obj.obj S))
  /-- `f^! M · f^! c ≅ f^!(M · c)`. -/
  actMap {S S' : 𝒜ᵒᵖ} (f : S ⟶ S') :
    (D.map f).toFunctor.prod (obj.map f).toFunctor ⋙ leftActionFunctor (act S') ≅
      leftActionFunctor (act S) ⋙ (obj.map f).toFunctor
  /-- Compatibility with the associators and the unitors of the actions. -/
  isActionMap_actMap {S S' : 𝒜ᵒᵖ} (f : S ⟶ S') :
    ComplementaryLemmas.IsActionMap (D.map f).toFunctor (act S) (act S') (obj.map f).toFunctor
      (actMap f).inv
  actMap_id (S : 𝒜ᵒᵖ) (x : D.obj S × obj.obj S) : (actMap (𝟙 S)).hom.app x = eqToHom (by
    simp only [CategoryTheory.Functor.map_id, Cat.Hom.id_toFunctor, Functor.comp_obj,
      Functor.id_obj, Functor.prod_obj, Prod.mk.eta])
  actMap_comp {S S' S'' : 𝒜ᵒᵖ} (f : S ⟶ S') (g : S' ⟶ S'') (x : D.obj S × obj.obj S) :
    (actMap (f ≫ g)).hom.app x =
      eqToHom (by simp only [Functor.comp_obj, Functor.prod_obj, Functor.map_comp,
        Cat.Hom.comp_toFunctor]) ≫
        (actMap g).hom.app ((D.map f).toFunctor.obj x.1, (obj.map f).toFunctor.obj x.2) ≫
          (obj.map g).toFunctor.map ((actMap f).hom.app x) ≫
            eqToHom (by simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj])
  /-- `d ↦ d ⊗ ω`: the objects `d ⊗ ω_S`, with isomorphisms `f^!(d ⊗ ω_S) ≅ d ⊗ ω_{S'}`. -/
  dualizing : 𝒟 ⥤ (LaxSection.isStrict obj).FullSubcategory
  /-- `(d, M) ↦ M · (d ⊗ ω_S)` exhibits `𝒟 ⊗ D-mod(S)` as the tensor product of `𝒟` and
  `D-mod(S)`. -/
  isTensor (S : 𝒜ᵒᵖ) : letI := act S
    PrTensor.IsDeligneKellyProduct k
      ((dualizing ⋙ ObjectProperty.ι _ ⋙ ComplementaryLemmas.sectionAt obj S) ⋙
        (MonoidalLeftAction.curriedAction (D.obj S) (obj.obj S)).flip)

variable {k D 𝒟}

namespace TensorDMod

variable (E : TensorDMod k D 𝒟) (Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁})

/-- `𝒟 ⊗ D-mod(Y)` as a unital crystal over `Y`, `(S, y) ↦ 𝒟 ⊗ D-mod(S)`; the arrows
of `Y(S)` act by the identity.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.1, first bullet.
Catalogue: rt-def-local-action-crystal-monoidal-categories. -/
def crystal : UnitalCrystal D Y where
  cat := Grothendieck.forget Y ⋙ E.obj
  act i := E.act i.base
  actMap φ := E.actMap φ.base

/-- The functor `d ↦ d ⊗ ω_Y` from `𝒟` to `(𝒟 ⊗ D-mod(Y))_strict ↪ 𝒟 ⊗ D-mod(Y)`, whose
value at `(S, y)` is `d ⊗ ω_S`.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.5, unnumbered.
Catalogue: rt-con-induced-action-pointwise-monoidal-category-d-local-lax-ran-u. -/
def ComplementaryLemmas.omega : 𝒟 ⥤ (E.crystal Y).LaxSections :=
  ObjectProperty.lift _ (E.dualizing ⋙ ObjectProperty.ι _ ⋙
    LaxSection.pullback E.obj (Grothendieck.forget Y)) fun d _ _ φ _ =>
      (E.dualizing.obj d).property φ.base

end TensorDMod

namespace UnitalMonoidalCrystal

variable {Y Y₀ : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}} (A : UnitalMonoidalCrystal D Y)

/-- A *local lax-Ran-unital action* of `A^{loc,untl}` on `𝒟`: a unital action of `A^{loc,untl}`
on `𝒟 ⊗ D-mod(Ran^untl)` in crystals of categories and right-lax functors.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.1, second bullet.
Catalogue: rt-def-local-lax-ran-unital-action-sheaf-unital-monoidal-categories. -/
abbrev LocalLaxRanUnitalAction (E : TensorDMod k D 𝒟) : Type _ := A.LaxAction (E.crystal Y)

/-- A *local Ran-unital action* of `A^{loc,untl}` on `𝒟`: a unital action of `A^{loc,untl}` on
`𝒟 ⊗ D-mod(Ran^untl)` in crystals of categories and strict functors.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.1, third bullet.
Catalogue: rt-def-local-ran-unital-action-sheaf-unital-monoidal-categories. -/
abbrev LocalRanUnitalAction (E : TensorDMod k D 𝒟) : Type _ := A.Action (E.crystal Y)

/-- A *local action* of `A^loc = t^* A^{loc,untl}` (`t : Ran → Ran^untl`) on `𝒟`: a unital
action of the crystal `A^loc` on `𝒟 ⊗ D-mod(Ran)`.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.1, first bullet.
Catalogue: rt-def-local-action-crystal-monoidal-categories. -/
abbrev LocalAction (t : Y₀ ⟶ Y) (E : TensorDMod k D 𝒟) : Type _ :=
  (A.restrict t).Action (E.crystal Y₀)

variable {A} {E : TensorDMod k D 𝒟}

/-- The induced *action of `A⊗!_{Ran^untl}` on `𝒟`* from a local lax-Ran-unital action: `a` acts
by `d ↦ C·c(Ran^untl, a · (d ⊗ ω))`, through `(𝒟 ⊗ D-mod(Ran^untl))_strict ↪ 𝒟 ⊗ D-mod(Ran^untl)`;
`deRham = Id ⊗ C·c(Ran^untl, −)` is the left adjoint of `d ↦ d ⊗ ω`. In the source this is an action
because `C·c(Ran^untl, −)` is symmetric monoidal. Here two consequences of that are hypotheses:
`deRham (d ⊗ ω) ≅ d`, and `deRham` takes the maps `a · m → a · (deRham m ⊗ ω)` to isomorphisms.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.5, unnumbered.
Catalogue: rt-con-induced-action-pointwise-monoidal-category-d-local-lax-ran-u. -/
@[instance_reducible]
def LaxAction.inducedPointwiseAction (ρ : A.LocalLaxRanUnitalAction E)
    {deRham : (E.crystal Y).LaxSections ⥤ 𝒟} (adj : deRham ⊣ TensorDMod.ComplementaryLemmas.omega E Y)
    [IsIso adj.counit]
    (h : ∀ (a : LaxGlobalSections A.cat) m, letI := ρ.sectionMonoidalAction
      IsIso (deRham.map (a ⊴ₗ adj.unit.app m))) :
    MonoidalLeftAction (LaxGlobalSections A.cat) 𝒟 :=
  reflectedAction ρ.sectionMonoidalAction adj h

/-- The induced *action of `A⋆_Ran` on `𝒟`* from a local lax-Ran-unital action: the action of
`A⊗!_{Ran^untl}` precomposed with the monoidal functor
`t_! : A⋆_Ran → A⋆_{Ran^untl} ≃ A⊗!_{Ran^untl}`, a left adjoint of the restriction `t^!` of lax
sections along `t`. The convolution product has no unit; here it is any product `T` for which `t_!`
is monoidal, as it is for the source's.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.8, with Remark H.6.9.
Catalogue: rt-con-induced-action-convolution-category-non-unital-ran-space-loc. -/
def LaxAction.inducedConvolutionAction (ρ : A.LocalLaxRanUnitalAction E)
    {deRham : (E.crystal Y).LaxSections ⥤ 𝒟} (adj : deRham ⊣ TensorDMod.ComplementaryLemmas.omega E Y)
    [IsIso adj.counit]
    (h : ∀ (a : LaxGlobalSections A.cat) m, letI := ρ.sectionMonoidalAction
      IsIso (deRham.map (a ⊴ₗ adj.unit.app m)))
    (t : Y₀ ⟶ Y) {tShriek : LaxGlobalSections (A.restrict t).cat ⥤ LaxGlobalSections A.cat}
    (_adj : tShriek ⊣ LaxGlobalSections.pullback t A.cat)
    {T : NonUnitalTensor (LaxGlobalSections (A.restrict t).cat)} (δ : T.Monoidal tShriek) :
    T.Action 𝒟 :=
  δ.action (ρ.inducedPointwiseAction adj h)

end UnitalMonoidalCrystal

end Tensor

end AlgebraicGeometry
