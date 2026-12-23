import Canon.ClassicalLanglands.StackLineBundle.Module
import Canon.Lemmas.DerivedGeometry.SkyscraperNotQuasicoherent
import Canon.Lemmas.FurtherNotions.SieveDescent.Equivalence
import Canon.Lemmas.FurtherNotions.StackDescent
import Canon.Lemmas.FurtherNotions.StackDifferentials
import Canon.Lemmas.FurtherNotions.StackEquivalence
import Canon.Lemmas.FurtherNotions.StackPullback

/-!
# Tests of modules on stacks

On the points of a scheme the modules are the quasi-coherent modules on the scheme, so a skyscraper
is none of them, and on the points of a cover they are those with descent data. On the classifying
stack of a group `G` they are the quasi-coherent modules with an action of `G`. On affine points
`Spec (A y)` they are the families of modules `M y` over `A y` with base changes that compose. The
differentials are no module on all points of a line, as those of the line do not restrict to those
of the origin.

The inverse image along an equivalence of stacks is an equivalence, its values are the inverse images
of the values, and on classifying stacks the inverse image along a homomorphism restricts the action. On the points of a scheme the inverse image
along a map of schemes is the inverse image of the module. For the line and the module of the
origin, the inverse image along the translation by `c` has its only non-zero fibre at `-c`. The
inverse image of the sign character along a character `χ` of a group is trivial exactly if `χ` is.
-/

noncomputable section

universe u v v' v'' w w' w''

open CategoryTheory Limits

namespace AlgebraicGeometry.StackModuleTests

section Laws

/-- If a module is zero at the target of an arrow, it is zero at the source. -/
theorem isZero_obj_source :
    ∀ {B : Scheme.{0}} {Y : Type} [Category.{0} Y] (π : Y ⥤ Over B) (L : StackModule π)
      {a b : Y}, (a ⟶ b) → IsZero (L.obj b) → IsZero (L.obj a) :=
  fun {_ _} _ _ L {_ _} f h =>
    ((Scheme.Modules.pullback _).map_isZero h).of_iso (asIso (L.map f)).symm

/-- The comparison map of an identity is the canonical isomorphism. -/
theorem map_id_eq :
    ∀ {B : Scheme.{0}} {Y : Type} [Category.{0} Y] (π : Y ⥤ Over B) (L : StackModule π) (a : Y),
      L.map (𝟙 a) =
        (Scheme.Modules.pullbackCongr (show (π.map (𝟙 a)).left = 𝟙 _ by simp)).hom.app (L.obj a) ≫
          (Scheme.Modules.pullbackId (π.obj a).left).hom.app (L.obj a) :=
  fun _ L a => L.map_id a

/-- The inverse image along the identity is the module itself. -/
theorem pullback_id :
    ∀ {B : Scheme.{0}} {Y : Type} [Category.{0} Y] (π : Y ⥤ Over B) (L : StackModule π),
      L.pullback (𝟭 Y) = L :=
  fun _ _ => rfl

end Laws

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}
  {Z : Type w'} [Category.{v'} Z] {W : Type w''} [Category.{v''} W]

/-- Inverse images compose. -/
theorem pullback_pullback (L : StackModule π) (F : Z ⥤ Y) (G : W ⥤ Z) :
    (L.pullback F).pullback G = L.pullback (G ⋙ F) :=
  rfl

/-- The inverse image along an equivalence of stacks is an equivalence between the categories of
modules. -/
theorem isEquivalence_pullback (π : Z ⥤ Over B) (e : Y ≌ Z) :
    (StackModule.pullbackFunctor (π := π) e.functor).IsEquivalence :=
  FurtherNotions.StackEquivalence.isEquivalence_pullbackFunctor π e

section Schemes

open FurtherNotions.StackDescent

/-- On a stack with a universal point `t`, such as the stack of points of a scheme, the modules are
the quasi-coherent modules on the base of `t`. -/
theorem isEquivalence_value_universal {t : Y} (ht : IsTerminal t) :
    (ObjectProperty.lift (fun M : (π.obj t).left.Modules => M.IsQuasicoherent) (value π t)
      fun L => L.isQuasicoherent t).IsEquivalence :=
  isEquivalence_value ht

/-- The skyscraper at the point `(2)` of `Spec ℤ` with value the local ring is not the value of a
module on the points of `Spec ℤ`, as it is not quasi-coherent. -/
theorem isEmpty_obj_iso_skyscraper (L : StackModule (𝟭 (Over (Spec (CommRingCat.of ℤ))))) :
    IsEmpty (L.obj (Over.mk (𝟙 _)) ≅ Scheme.Modules.skyscraper Scheme.Modules.pointTwoInt) :=
  have : (show (Spec (CommRingCat.of ℤ)).Modules from L.obj (Over.mk (𝟙 _))).IsQuasicoherent :=
    L.isQuasicoherent _
  ⟨fun e => Scheme.Modules.not_isQuasicoherent_skyscraper_pointTwoInt
    (Scheme.Modules.isQuasicoherent_of_iso e)⟩

open FurtherNotions.SieveDescent in
/-- Let `f i : U i ⟶ S` be a family of schemes over `S`. The modules on the stack of schemes over
`S` that factor through some `f i` are the quasi-coherent modules on the `U i` with descent data. -/
theorem exists_equivalence_descentData {S : Scheme.{u}} {ι : Type w} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ S) :
    ∃ e : StackModule (points (Sieve.ofArrows U f)) ≌ ObjectProperty.FullSubcategory
        fun D : moduleInverseImage.DescentData f => ∀ i, (D.obj i : (U i).Modules).IsQuasicoherent,
      ∀ L i, Nonempty (((e.functor.obj L).obj.obj i : (U i).Modules) ≅ L.obj (member f i)) :=
  exists_equivalence f

end Schemes

section Actions

open FurtherNotions.StackDescent

variable {G : Type v} [Group G]

variable (B G) in
/-- The modules on the classifying stack of a group are the quasi-coherent modules with an action of
the group, which is given by the comparison maps. -/
theorem exists_equivalence_action :
    ∃ e : StackModule (classifying B G) ≌
        ObjectProperty.FullSubcategory fun X : Action B.Modules G => X.V.IsQuasicoherent,
      ∀ L, (e.functor.obj L).obj = toAction L :=
  ⟨actionEquivalence, fun _ => rfl⟩

/-- On classifying stacks the inverse image along a homomorphism restricts the action. -/
theorem nonempty_toAction_pullback_iso {H : Type v'} [Group H] (φ : H →* G)
    (L : StackModule (classifying B G)) :
    Nonempty (toAction (B := B) (L.pullback (SingleObj.mapHom H G φ)) ≅
      (Action.res B.Modules φ).obj (toAction L)) :=
  ⟨Action.mkIso (Iso.refl _) fun h => (Category.comp_id _).trans
    ((congrArg (fun g : G => _ ≫ L.map (a := SingleObj.star G) (b := SingleObj.star G) g)
      (map_inv φ h)).trans (Category.id_comp _).symm)⟩

end Actions

section Affine

/-- The inverse image of a global section. -/
abbrev pullSection {X X' : Scheme.{u}} (g : X' ⟶ X) {M : X.Modules} (x : Γ(M, ⊤)) :
    Γ((Scheme.Modules.pullback g).obj M, ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app ⊤ x

/-- The global section of `M^~` given by an element of `M`. -/
abbrev tildeSection {A : Type u} [CommRing A] {M : ModuleCat.{u} (CommRingCat.of A)} (x : M) :
    Γ(tilde M, ⊤) :=
  (tilde.isoTop M).hom x

/-- Let `M y` be a module over the algebra `A y` for each point `y`, and `z f : M b → M a` an
additive map for each arrow `f : a ⟶ b`. There is a module on the points `Spec (A y)` with the
values `M y^~` whose comparison maps are the `z f` on sections, exactly if the `z f` are base
changes along `A b → A a` and compose. -/
theorem exists_module_iff {k : Type u} [CommRing k] {A : Y ⥤ (CommAlgCat.{u} (CommRingCat.of k))ᵒᵖ}
    {M : ∀ y, ModuleCat.{u} (CommRingCat.of (A.obj y).unop)}
    {z : ∀ {a b : Y}, (a ⟶ b) → (M b →+ M a)} :
    (∃ (L : StackModule (A ⋙ algSpec (CommRingCat.of k))) (e : ∀ y, tilde (M y) ≅ L.obj y),
      ∀ {a b : Y} (f : a ⟶ b) (x : M b),
        (L.map f).app ⊤ (pullSection _ ((e b).hom.app ⊤ (tildeSection x))) =
          (e a).hom.app ⊤ (tildeSection (z f x))) ↔
    (∀ {a b : Y} (f : a ⟶ b), (A.map f).unop.hom.toRingHom.IsBaseChangeMap (z f)) ∧
      ∀ {a b c : Y} (f : a ⟶ b) (g : b ⟶ c) (x : M c), z (f ≫ g) x = z f (z g x) :=
  FurtherNotions.StackDifferentials.exists_iff

open KaehlerDifferential in
/-- The differentials `Ω[A⁄k]` are not the values of a module on the affine points `Spec A` over a
field `k`. -/
theorem not_exists_differentials (k : Type u) [Field k] :
    ¬ ∃ L : StackModule (algSpec (CommRingCat.of k)), ∀ A : (CommAlgCat (CommRingCat.of k))ᵒᵖ,
      Nonempty (tilde (ModuleCat.of (CommRingCat.of A.unop) (Ω[A.unop⁄k])) ≅ L.obj A) :=
  FurtherNotions.StackDifferentials.not_exists_differentials k

end Affine

section Points

open StackModule

/-- On the points of a scheme the inverse image along a map of schemes `g` is given by the inverse
image along `g` of the module. -/
theorem nonempty_pullback_points_iso {X X' : Over B} (g : X' ⟶ X) (M : X.left.Modules)
    [M.IsQuasicoherent] : Nonempty ((ofQuasicoherent (π := Over.forget X) (fun y => y.hom)
        (fun f => Over.w f) M).pullback (Over.map g) ≅
      ofQuasicoherent (π := Over.map g ⋙ Over.forget X) (X := X') (fun y => y.hom)
        (fun f => Over.w f) ((Scheme.Modules.pullback g.left).obj M)) :=
  ⟨FurtherNotions.StackPullback.ofQuasicoherentCompIso _ _ g _ (fun f => Over.w ((Over.map g).map f))
    (fun _ => rfl) M⟩

open Polynomial

variable (k : Type u) [Field k]

/-- The line over `k`. -/
abbrev line : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (C : k →+* k[X])))

/-- The translation of the line by `c`. -/
abbrev translation (c : k) : line k ⟶ line k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (compRingHom (X + C c))))
    ((Spec.map_comp _ _).symm.trans (congrArg Spec.map (by ext; simp)))

/-- The point of the line with coordinate `a`. -/
abbrev point (a : k) : Over (line k) :=
  Over.mk (Y := Over.mk (𝟙 _)) (Over.homMk (Spec.map (CommRingCat.ofHom (evalRingHom a)))
    ((Spec.map_comp _ _).symm.trans ((congrArg Spec.map (by ext; simp)).trans (Spec.map_id _))))

/-- The module `k[X]/(X)` of the origin, on the line. -/
abbrev origin : (line k).left.Modules :=
  tilde (ModuleCat.of k[X] (k[X] ⧸ (Ideal.span {X} : Ideal k[X])))

instance : (origin k).IsQuasicoherent :=
  have key (M : (Spec (CommRingCat.of k[X])).Modules) [h : M.IsQuasicoherent] :
    (show (line k).left.Modules from M).IsQuasicoherent := h
  key (tilde (ModuleCat.of k[X] (k[X] ⧸ (Ideal.span {X} : Ideal k[X]))))

/-- The module `k[X]/(X)` of the origin, on all points of the line. -/
abbrev originModule : StackModule (Over.forget (line k)) :=
  ofQuasicoherent (fun y => y.hom) (fun f => Over.w f) (origin k)

/-- The fibre at `a` of the inverse image of the module of the origin along the translation by `c`
is zero exactly if `a + c ≠ 0`. -/
theorem subsingleton_pullback_originModule_iff (c a : k) :
    Subsingleton Γ(((originModule k).pullback (Over.map (translation k c))).obj (point k a), ⊤) ↔
      a + c ≠ 0 := by
  have e : ((Over.map (translation k c)).obj (point k a)).hom.left =
      Spec.map (CommRingCat.ofHom (evalRingHom (a + c))) :=
    (Spec.map_comp _ _).symm.trans (congrArg Spec.map (by ext <;> simp))
  have h := FurtherNotions.StackPullback.subsingleton_pullback_tilde_iff
    (CommRingCat.ofHom (evalRingHom (a + c))) (Ideal.span {X} : Ideal k[X])
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at h
  have h' : IsUnit ((CommRingCat.ofHom (evalRingHom (a + c))).hom (X : k[X])) ↔ a + c ≠ 0 := by
    simp
  let i := (Scheme.Modules.pullbackCongr e).app
    (tilde (ModuleCat.of k[X] (k[X] ⧸ (Ideal.span {X} : Ideal k[X]))))
  exact (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
    (i.hom.app ⊤))).subsingleton_congr.trans (h.trans h')

end Points

/-- Let `χ` be a character of the group `H` with values `±1`. It gives a map of classifying stacks,
and the inverse image of the sign character along it, the structure sheaf on which `H` acts by `χ`,
is the structure sheaf exactly if `χ` is trivial, unless `2 = 0`. -/
theorem nonempty_pullback_signCharacter_iso_iff {k : Type u} [Field k] [NeZero (2 : k)]
    {H : Type v} [Group H] (χ : H →* ℤˣ) :
    Nonempty ((StatementNotions.signCharacter k).pullback
        ((𝟭 (Over (Spec (CommRingCat.of k)))).prod (SingleObj.mapHom _ _ χ)) ≅
      StackModule.const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of k)))) ↔ χ = 1 :=
  FurtherNotions.StackPullback.nonempty_pullback_signCharacter_iso_iff χ

end AlgebraicGeometry.StackModuleTests

namespace Supplements.StackModuleTests

open AlgebraicGeometry

/-- The value at `z` of the inverse image along `F` is the inverse image of the value at any point
`y` with an arrow `F z ⟶ y`. -/
theorem nonempty_pullback_obj_iso :
    ∀ {B : Scheme.{0}} {Y Z : Type} [Category.{0} Y] [Category.{0} Z] (π : Y ⥤ Over B)
      (L : StackModule π) (F : Z ⥤ Y) (z : Z) (y : Y) (f : F.obj z ⟶ y),
      Nonempty ((L.pullback F).obj z ≅ (Scheme.Modules.pullback (π.map f).left).obj (L.obj y)) :=
  fun _ L _ _ _ f => ⟨(asIso (L.map f)).symm⟩

end Supplements.StackModuleTests

end
