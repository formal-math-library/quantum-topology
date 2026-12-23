import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Bicategory.Yoneda
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.PathCategory.Basic

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory.Bicategory CategoryTheory.Limits

namespace CategoryTheory

namespace Bicategory

section Linearization

/-- The *`k`-linearization* `kA` of a 2-category `A`: the objects and 1-arrows of `A`, and
`Hom_{kA}(a, a') = k Hom_A(a, a')`, the free `k`-linear category on the hom-category.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.2, unnumbered.
Catalogue: qt-def-k-linearization-of-a-bicategory. -/
@[nolint unusedArguments]
structure Linearization (k : Type w₁) (B : Type u₁) where
  /-- The object of `A`. -/
  as : B

namespace Linearization

variable {k : Type w₁} [CommRing k] {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- The 1-arrows of `kA` are those of `A`; a hom-category is the free `k`-linear category.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.2, unnumbered.
Catalogue: qt-def-k-linearization-of-a-bicategory. -/
instance : CategoryStruct (Linearization k B) where
  Hom a b := Free k (a.as ⟶ b.as)
  id a := 𝟙 a.as
  comp {a b c} f g := @CategoryStruct.comp B _ a.as b.as c.as f g

/-- Normal form of juxtapositions and composites of basis 2-arrows `single η r` of `kA`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.2, unnumbered.
Catalogue: qt-def-k-linearization-of-a-bicategory. -/
local macro "linearization_simp" : tactic => `(tactic| (
  simp only [Free.lift_map_single,
    Functor.comp_map, Free.embedding_map, precomp_map, postcomp_map, Functor.mapIso_hom,
    Functor.mapIso_inv, Free.single_comp_single, Finsupp.smul_single, smul_eq_mul, mul_one,
    one_mul]
  repeat rw [Finsupp.smul_single_one]
  try simp only [Free.lift_map_single, Functor.comp_map, Free.embedding_map, precomp_map,
    postcomp_map]
  repeat rw [Finsupp.smul_single_one]
  try dsimp +instances [categoryFree]
  try simp only [Finsupp.sum_single_index, zero_mul, mul_zero, Finsupp.single_zero, mul_one,
    one_mul, Finsupp.smul_single, smul_eq_mul]))

/-- A law linear in one 2-arrow `η` of `kA`, checked on the basis from the law `h` of `A`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.2, unnumbered.
Catalogue: qt-def-k-linearization-of-a-bicategory. -/
local macro "linearization_induction " η:ident h:term : tactic => `(tactic|
  induction $η:ident using Finsupp.induction_linear with
  | zero => first
      | exact (Functor.map_zero _ _ _).trans
          (Limits.comp_zero.symm.trans (congrArg _ Limits.zero_comp.symm))
      | simp only [Functor.map_zero, zero_comp, comp_zero]
      | ((simp only [Functor.map_zero, zero_comp, comp_zero]) <;> rfl)
  | add _ _ h₁ h₂ => first
      | ((repeat rw [Functor.map_add]); rw [h₁, h₂]
         exact (Preadditive.comp_add (C := Free k _) ..).symm.trans
           (congrArg _ (Preadditive.add_comp (C := Free k _) ..).symm))
      | simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]
  | single _ r => linearization_simp; exact congrArg (Finsupp.single · r) $h)

set_option backward.isDefEq.respectTransparency false in
/-- `kA` is a 2-category: juxtaposition is the `k`-linear extension of that of `A`; associators
and unitors are those of `A`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.2, unnumbered.
Catalogue: qt-def-k-linearization-of-a-bicategory. -/
noncomputable instance : Bicategory (Linearization k B) where
  homCategory a b := categoryFree k (a.as ⟶ b.as)
  whiskerLeft {_ _ c} f {_ _} η :=
    (Free.lift k (precomp (B := B) c.as f ⋙ Free.embedding k _)).map η
  whiskerRight {a _ _} {_ _} η h :=
    (Free.lift k (postcomp (B := B) a.as h ⋙ Free.embedding k _)).map η
  associator {a b c d} f g h := (Free.embedding k (a.as ⟶ d.as)).mapIso
    (α_ (show a.as ⟶ b.as from f) (show b.as ⟶ c.as from g) (show c.as ⟶ d.as from h))
  leftUnitor {a b} f := (Free.embedding k (a.as ⟶ b.as)).mapIso (λ_ (show a.as ⟶ b.as from f))
  rightUnitor {a b} f := (Free.embedding k (a.as ⟶ b.as)).mapIso (ρ_ (show a.as ⟶ b.as from f))
  whiskerLeft_id _ _ := Functor.map_id _ _
  whiskerLeft_comp _ _ _ _ _ _ := Functor.map_comp _ _ _
  id_whiskerLeft := by intro _ _ _ _ η; linearization_induction η (id_whiskerLeft (B := B) _)
  comp_whiskerLeft := by
    intro _ _ _ _ _ _ _ _ η; linearization_induction η (comp_whiskerLeft (B := B) _ _ _)
  id_whiskerRight _ _ := Functor.map_id _ _
  comp_whiskerRight _ _ _ := Functor.map_comp _ _ _
  whiskerRight_id := by intro _ _ _ _ η; linearization_induction η (whiskerRight_id (B := B) _)
  whiskerRight_comp := by
    intro _ _ _ _ _ _ η _ _; linearization_induction η (whiskerRight_comp (B := B) _ _ _)
  whisker_assoc := by
    intro _ _ _ _ _ _ _ η _; linearization_induction η (whisker_assoc (B := B) _ _ _)
  whisker_exchange := by
    intro _ _ _ _ _ _ _ η θ
    induction η using Finsupp.induction_linear with
    | zero =>
      simp only [Free.lift_map, Functor.comp_obj, Functor.comp_map, precomp_map, Free.embedding_map,
        postcomp_map, Finsupp.sum_zero_index]
      exact (Limits.comp_zero (C := Free k _)).trans (Limits.zero_comp (C := Free k _)).symm
    | add _ _ h₁ h₂ =>
      rw [Functor.map_add, Functor.map_add, Preadditive.add_comp (C := Free k _),
        Preadditive.comp_add (C := Free k _), h₁, h₂]
    | single _ r =>
      induction θ using Finsupp.induction_linear with
      | zero =>
        simp only [Free.lift_map, Functor.comp_obj, Functor.comp_map, precomp_map,
          Free.embedding_map, Finsupp.sum_zero_index, postcomp_map, zero_smul,
          Finsupp.sum_single_index, Linear.comp_smul]
        exact ((congrArg (r • ·) (Limits.zero_comp (C := Free k _))).trans (smul_zero r)).trans
          (Limits.comp_zero (C := Free k _)).symm
      | add _ _ h₁ h₂ =>
        rw [Functor.map_add, Functor.map_add, Preadditive.comp_add (C := Free k _),
          Preadditive.add_comp (C := Free k _), h₁, h₂]
      | single _ s =>
        linearization_simp; rw [mul_comm]
        exact congrArg (Finsupp.single · _) (whisker_exchange (B := B) _ _)
  pentagon _ _ _ _ := by
    linearization_simp; exact congrArg (Finsupp.single · 1) (pentagon (B := B) _ _ _ _)
  triangle _ _ := by
    linearization_simp; exact congrArg (Finsupp.single · 1) (triangle (B := B) _ _)

/-- The hom-categories of `kA` are preadditive.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.2, unnumbered.
Catalogue: qt-def-k-linearization-of-a-bicategory. -/
noncomputable instance (a b : Linearization k B) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (Free k (a.as ⟶ b.as)))

/-- The hom-categories of `kA` are `k`-linear.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.2, unnumbered.
Catalogue: qt-def-k-linearization-of-a-bicategory. -/
noncomputable instance (a b : Linearization k B) : Linear k (a ⟶ b) :=
  inferInstanceAs (Linear k (Free k (a.as ⟶ b.as)))

end Linearization

end Linearization

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- `S̃`: the smallest set of 2-arrows containing `S` and the invertible 2-arrows and closed under
composition and juxtaposition (`η`, `θ` ↦ `η ▷ f' ≫ g ◁ θ`).
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-closure-s-of-a-set-of-2-arrows-under-composition-and-juxtapo. -/
inductive LocalizingClosure (S : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g)) :
    ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, (f ⟶ g) → Prop
  | of {a b : B} {f g : a ⟶ b} {η : f ⟶ g} : η ∈ @S a b f g → LocalizingClosure S η
  | isIso {a b : B} {f g : a ⟶ b} (η : f ⟶ g) [IsIso η] : LocalizingClosure S η
  | comp {a b : B} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h} :
      LocalizingClosure S η → LocalizingClosure S θ → LocalizingClosure S (η ≫ θ)
  | juxtapose {a b c : B} {f g : a ⟶ b} {f' g' : b ⟶ c} {η : f ⟶ g} {θ : f' ⟶ g'} :
      LocalizingClosure S η → LocalizingClosure S θ → LocalizingClosure S (η ▷ f' ≫ g ◁ θ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The representable 2-functor `Hom(a, −) : A → Cat`: juxtaposition with 1-arrows out of `a`,
with the unit and associativity constraints of `A` as structure 2-isomorphisms.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.4, unnumbered, prose.
Catalogue: qt-con-representable-2-functor. -/
@[simps!]
def coyoneda₀ (a : B) : Pseudofunctor B Cat.{w₁, v₁} where
  toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (fun x => Cat.of (a ⟶ x))
    (fun x y => postcomposingCat a x y)
  mapId x := rightUnitorNatIsoCat a x
  mapComp f g := (associatorNatIsoLeftCat a f g).symm

end Bicategory

/-- A strict 2-functor `Q : A → A'` *exhibits `A'` as `A[S⁻¹]`*: bijective on objects and
1-arrows, and each `Hom_A(a, a') → Hom_{A'}(Q a, Q a')` a localization at `S̃ ∩ Hom_A(a, a')`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
structure StrictPseudofunctor.IsLocalization {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] (S : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g))
    (Q : StrictPseudofunctor B C) : Prop where
  obj_bijective : Function.Bijective Q.obj
  map_bijective : ∀ a b : B, Function.Bijective (Q.map : (a ⟶ b) → (Q.obj a ⟶ Q.obj b))
  isLocalization : ∀ a b : B,
    (Q.toPrelaxFunctor.mapFunctor a b).IsLocalization (fun _ _ η => LocalizingClosure S η)

namespace Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- The localization `A[S⁻¹]` of a 2-category `A` at a set `S` of 2-arrows: the objects and
1-arrows of `A`, and `Hom_{A[S⁻¹]}(a, a') = Hom_A(a, a')[S(a, a')⁻¹]`, the localization of the
hom-category at the 2-arrows of `S̃` in it.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
@[nolint unusedArguments]
structure Localization (S : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g)) where
  /-- The object of `A`. -/
  as : B

namespace Localization

variable (S : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g))

/-- `S(a, b)`: the 2-arrows of `S̃` in `Hom_A(a, b)`, as a morphism property.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
abbrev homW (a b : B) : MorphismProperty (a ⟶ b) := fun _ _ η => LocalizingClosure S η

/-- The 1-arrows of `A[S⁻¹]` are those of `A`, the objects of the localized hom-categories.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
instance : CategoryStruct (Localization S) where
  Hom a b := (homW S a.as b.as).Localization
  id a := (homW S a.as a.as).Q.obj (𝟙 a.as)
  comp f g := (homW S _ _).Q.obj (f.as.obj ≫ g.as.obj)

/-- The hom-categories of `A[S⁻¹]` are the localized categories `Hom_A(a, b)[S(a, b)⁻¹]`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
instance homCategory (a b : Localization S) : Category (a ⟶ b) :=
  inferInstanceAs (Category (homW S a.as b.as).Localization)

variable {S}

/-- Whiskering on the left by `f` in `A[S⁻¹]`, descended from `A` to the localizations.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
noncomputable def whiskerLeftFunctor {a b : Localization S} (c : Localization S) (f : a ⟶ b) :
    (b ⟶ c) ⥤ (a ⟶ c) :=
  Localization.Construction.lift (precomp c.as f.as.obj ⋙ (homW S a.as c.as).Q)
    (fun _ _ _ hθ => (homW S a.as c.as).Q_inverts _ (show LocalizingClosure S (_ ◁ _) by
      simpa only [id_whiskerRight, Category.id_comp] using
        (LocalizingClosure.isIso (S := S) (𝟙 f.as.obj)).juxtapose hθ))

/-- Whiskering on the right by `h` in `A[S⁻¹]`, descended from `A` to the localizations.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
noncomputable def whiskerRightFunctor (a : Localization S) {b c : Localization S} (h : b ⟶ c) :
    (a ⟶ b) ⥤ (a ⟶ c) :=
  Localization.Construction.lift (postcomp a.as h.as.obj ⋙ (homW S a.as c.as).Q)
    (fun _ _ _ hη => (homW S a.as c.as).Q_inverts _ (show LocalizingClosure S (_ ▷ _) by
      simpa only [whiskerLeft_id, Category.comp_id] using
        hη.juxtapose (LocalizingClosure.isIso (S := S) (𝟙 h.as.obj))))

/-- A family of morphisms `F (Q X) ⟶ G (Q X)` natural in the morphisms of `C` is natural in all
morphisms of the localization `W.Localization`; used to descend the structure 2-arrows of `A[S⁻¹]`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
private theorem naturality_of_Q {C : Type u} [Category.{v} C] {D : Type u₂} [Category.{v₂} D]
    {W : MorphismProperty C} {F G : W.Localization ⥤ D}
    (e : ∀ X : C, F.obj (W.Q.obj X) ⟶ G.obj (W.Q.obj X))
    (he : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), F.map (W.Q.map f) ≫ e Y = e X ≫ G.map (W.Q.map f))
    {X Y : W.Localization} (η : X ⟶ Y) : F.map η ≫ e Y.as.obj = e X.as.obj ≫ G.map η := by
  let τ : W.Q ⋙ F ⟶ W.Q ⋙ G := ⟨e, he⟩
  have hX : (Localization.Construction.natTransExtension τ).app X = e X.as.obj :=
    Localization.Construction.NatTransExtension.app_eq τ X.as.obj
  have hY : (Localization.Construction.natTransExtension τ).app Y = e Y.as.obj :=
    Localization.Construction.NatTransExtension.app_eq τ Y.as.obj
  rw [← hX, ← hY]
  exact (Localization.Construction.natTransExtension τ).naturality η

/-- Whiskering on the left in `A[S⁻¹]` extends that of `A`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
private theorem whiskerLeftFunctor_map_Q {a b c : Localization S} (f : a ⟶ b)
    {g h : b.as ⟶ c.as} (θ : g ⟶ h) :
    (whiskerLeftFunctor c f).map ((homW S b.as c.as).Q.map θ) =
      (homW S a.as c.as).Q.map (f.as.obj ◁ θ) :=
  Category.id_comp ((homW S a.as c.as).Q.map (f.as.obj ◁ θ))

/-- Whiskering on the right in `A[S⁻¹]` extends that of `A`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
private theorem whiskerRightFunctor_map_Q {a b c : Localization S} {f g : a.as ⟶ b.as}
    (η : f ⟶ g) (h : b ⟶ c) :
    (whiskerRightFunctor a h).map ((homW S a.as b.as).Q.map η) =
      (homW S a.as c.as).Q.map (η ▷ h.as.obj) :=
  Category.id_comp ((homW S a.as c.as).Q.map (η ▷ h.as.obj))

/-- The localization functor carries a commutative square to a commutative square.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
private theorem Q_map_sq {a b : B} {W : MorphismProperty (a ⟶ b)} {X Y X' Y' : a ⟶ b}
    {p : X ⟶ Y} {q : Y ⟶ Y'} {r : X ⟶ X'} {t : X' ⟶ Y'} (h : p ≫ q = r ≫ t) :
    W.Q.map p ≫ W.Q.map q = W.Q.map r ≫ W.Q.map t := by
  rw [← Functor.map_comp, ← Functor.map_comp, h]

/-- The localization functor carries a commutative pentagon to a commutative pentagon.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
private theorem Q_map_comp₃ {a b : B} {W : MorphismProperty (a ⟶ b)} {X Y Z T X' : a ⟶ b}
    {p : X ⟶ Y} {q : Y ⟶ Z} {r : Z ⟶ T} {t : X ⟶ X'} {t' : X' ⟶ T}
    (h : p ≫ q ≫ r = t ≫ t') :
    W.Q.map p ≫ W.Q.map q ≫ W.Q.map r = W.Q.map t ≫ W.Q.map t' := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h]

open Localization.Construction in
/-- `A[S⁻¹]` is a 2-category: whiskering descends from `A` to the localized hom-categories
because `S̃` is closed under juxtaposition; associators and unitors are the images of those of `A`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
noncomputable instance : Bicategory (Localization S) where
  homCategory a b := homCategory S a b
  whiskerLeft {_ _ c} f _ _ η := (whiskerLeftFunctor c f).map η
  whiskerRight {a _ _} _ _ η h := (whiskerRightFunctor a h).map η
  associator f g h := (homW S _ _).Q.mapIso (α_ f.as.obj g.as.obj h.as.obj)
  leftUnitor f := (homW S _ _).Q.mapIso (λ_ f.as.obj)
  rightUnitor f := (homW S _ _).Q.mapIso (ρ_ f.as.obj)
  whiskerLeft_id _ _ := Functor.map_id _ _
  whiskerLeft_comp _ _ _ _ _ _ := Functor.map_comp _ _ _
  id_whiskerRight _ _ := Functor.map_id _ _
  comp_whiskerRight _ _ _ := Functor.map_comp _ _ _
  id_whiskerLeft {a b} _ _ η := by
    have hn := naturality_of_Q (F := whiskerLeftFunctor b (𝟙 a)) (G := 𝟭 _)
      (fun X => (homW S a.as b.as).Q.map (λ_ X).hom) (fun _ _ φ =>
        (congrArg (· ≫ _) (whiskerLeftFunctor_map_Q (𝟙 a) φ)).trans
          (Q_map_sq (leftUnitor_naturality φ))) η
    exact ((Iso.eq_comp_inv _).2 hn).trans (Category.assoc _ _ _)
  comp_whiskerLeft {a b c d} f g _ _ η := by
    have hn := naturality_of_Q (F := whiskerLeftFunctor d (f ≫ g))
      (G := whiskerLeftFunctor d g ⋙ whiskerLeftFunctor d f)
      (fun X => (homW S a.as d.as).Q.map (α_ f.as.obj g.as.obj X).hom) (fun _ _ φ =>
        (congrArg (· ≫ _) (whiskerLeftFunctor_map_Q (f ≫ g) φ)).trans
          ((Q_map_sq (associator_naturality_right _ _ φ)).trans (congrArg (_ ≫ ·)
            ((whiskerLeftFunctor_map_Q f (g.as.obj ◁ φ)).symm.trans
              (congrArg (whiskerLeftFunctor d f).map (whiskerLeftFunctor_map_Q g φ).symm))))) η
    exact ((Iso.eq_comp_inv _).2 hn).trans (Category.assoc _ _ _)
  whiskerRight_id {a b} _ _ η := by
    have hn := naturality_of_Q (F := whiskerRightFunctor a (𝟙 b)) (G := 𝟭 _)
      (fun X => (homW S a.as b.as).Q.map (ρ_ X).hom) (fun _ _ φ =>
        (congrArg (· ≫ _) (whiskerRightFunctor_map_Q φ (𝟙 b))).trans
          (Q_map_sq (rightUnitor_naturality φ))) η
    exact ((Iso.eq_comp_inv _).2 hn).trans (Category.assoc _ _ _)
  whiskerRight_comp {a b c d} _ _ η g h := by
    have hn := naturality_of_Q (F := whiskerRightFunctor a (g ≫ h))
      (G := whiskerRightFunctor a g ⋙ whiskerRightFunctor a h)
      (fun X => (homW S a.as d.as).Q.map (α_ X g.as.obj h.as.obj).inv) (fun _ _ φ =>
        (congrArg (· ≫ _) (whiskerRightFunctor_map_Q φ (g ≫ h))).trans
          ((Q_map_sq (associator_inv_naturality_left φ _ _)).trans (congrArg (_ ≫ ·)
            ((whiskerRightFunctor_map_Q (φ ▷ g.as.obj) h).symm.trans
              (congrArg (whiskerRightFunctor a h).map (whiskerRightFunctor_map_Q φ g).symm))))) η
    exact ((Iso.eq_comp_inv ((homW S a.as d.as).Q.mapIso (α_ _ g.as.obj h.as.obj)).symm).2
      hn).trans (Category.assoc _ _ _)
  whisker_assoc {a b c d} f _ _ η h := by
    have hn := naturality_of_Q (F := whiskerLeftFunctor c f ⋙ whiskerRightFunctor a h)
      (G := whiskerRightFunctor b h ⋙ whiskerLeftFunctor d f)
      (fun X => (homW S a.as d.as).Q.map (α_ f.as.obj X h.as.obj).hom) (fun _ _ φ =>
        (congrArg (· ≫ _) ((congrArg (whiskerRightFunctor a h).map
          (whiskerLeftFunctor_map_Q f φ)).trans (whiskerRightFunctor_map_Q (f.as.obj ◁ φ) h))).trans
          ((Q_map_sq (associator_naturality_middle _ φ _)).trans (congrArg (_ ≫ ·)
            ((whiskerLeftFunctor_map_Q f (φ ▷ h.as.obj)).symm.trans
              (congrArg (whiskerLeftFunctor d f).map (whiskerRightFunctor_map_Q φ h).symm))))) η
    exact ((Iso.eq_comp_inv _).2 hn).trans (Category.assoc _ _ _)
  whisker_exchange {a b c} f g h i η θ := by
    have hn := naturality_of_Q (F := whiskerRightFunctor a h) (G := whiskerRightFunctor a i)
      (fun X => (whiskerLeftFunctor c ((homW S a.as b.as).Q.obj X)).map θ) (fun X Y φ =>
        (congrArg (· ≫ _) (whiskerRightFunctor_map_Q φ h)).trans
          (Eq.trans (naturality_of_Q (F := whiskerLeftFunctor c ((homW S a.as b.as).Q.obj X))
            (G := whiskerLeftFunctor c ((homW S a.as b.as).Q.obj Y))
            (fun Z => (homW S a.as c.as).Q.map (φ ▷ Z)) (fun _ _ ψ =>
              (congrArg (· ≫ _) (whiskerLeftFunctor_map_Q ((homW S a.as b.as).Q.obj X) ψ)).trans
                ((Q_map_sq (whisker_exchange φ ψ)).trans (congrArg (_ ≫ ·)
                  (whiskerLeftFunctor_map_Q ((homW S a.as b.as).Q.obj Y) ψ).symm))) θ).symm
            (congrArg (_ ≫ ·) (whiskerRightFunctor_map_Q φ i).symm))) η
    exact hn.symm
  pentagon f g h i := by
    have h₁ := whiskerRightFunctor_map_Q (α_ f.as.obj g.as.obj h.as.obj).hom i
    have h₂ := whiskerLeftFunctor_map_Q f (α_ g.as.obj h.as.obj i.as.obj).hom
    exact (congrArg₂ (fun x y => x ≫ _ ≫ y) h₁ h₂).trans (Q_map_comp₃ (pentagon _ _ _ _))
  triangle f g := by
    have h₁ := whiskerRightFunctor_map_Q (ρ_ f.as.obj).hom g
    have h₂ := whiskerLeftFunctor_map_Q f (λ_ g.as.obj).hom
    exact (congrArg (fun y => _ ≫ y) h₂).trans (((homW S _ _).Q.map_comp _ _).symm.trans
      ((congrArg _ (triangle _ _)).trans h₁.symm))

variable (S) in
/-- The canonical strict 2-functor `A → A[S⁻¹]`: the identity on objects and 1-arrows, and the
localization functors `Hom_A(a, b) → Hom_A(a, b)[S(a, b)⁻¹]` on 2-arrows.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
noncomputable def Q : StrictPseudofunctor B (Localization S) :=
  StrictPseudofunctor.mk'
    { obj := fun a => ⟨a⟩
      map := fun {a b} f => (homW S a b).Q.obj f
      map₂ := fun {a b} _ _ η => (homW S a b).Q.map η
      map₂_id := fun _ => Functor.map_id _ _
      map₂_comp := fun _ _ => Functor.map_comp _ _ _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map₂_whisker_left := fun f _ _ η =>
        (whiskerLeftFunctor_map_Q (S := S) (c := ⟨_⟩) ((homW S _ _).Q.obj f) η).symm.trans
        ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
      map₂_whisker_right := fun η g =>
        (whiskerRightFunctor_map_Q (S := S) (a := ⟨_⟩) η ((homW S _ _).Q.obj g)).symm.trans
        ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
      map₂_left_unitor := fun _ => (Category.id_comp _).symm
      map₂_right_unitor := fun _ => (Category.id_comp _).symm
      map₂_associator := fun _ _ _ =>
        (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm) }

end Localization

end Bicategory

end CategoryTheory

namespace Quiver

open CategoryTheory

variable {V : Type u} [Quiver.{v + 1} V]

/-- The edges `(d, c, d')` of `I(a, a')`, from `d p d'` to `d q d'` for a 2-cell `c : p ⇒ q`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-the-quiver-i-a-a-of-2-cells-between-two-vertices-of-a-2-quiv. -/
inductive CellEdge (I₂ : ∀ {a b : V}, Quiver.Path a b → Quiver.Path a b → Type w) {a a' : V} :
    Quiver.Path a a' → Quiver.Path a a' → Type (max u (v + 1) w)
  | mk {x y : V} (d : Quiver.Path a x) {p q : Quiver.Path x y} (c : I₂ p q)
      (d' : Quiver.Path y a') :
      CellEdge I₂ ((d.comp p).comp d') ((d.comp q).comp d')

/-- The quiver `I(a, a')` of a 2-quiver: its vertices are the paths from `a` to `a'`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-the-quiver-i-a-a-of-2-cells-between-two-vertices-of-a-2-quiv. -/
structure CellQuiver (I₂ : ∀ {a b : V}, Quiver.Path a b → Quiver.Path a b → Type w) (a a' : V) where
  /-- The path from `a` to `a'`. -/
  path : Quiver.Path a a'

variable (I₂ : ∀ {a b : V}, Quiver.Path a b → Quiver.Path a b → Type w)

/-- The arrows of `I(a, a')` are the `CellEdge`s.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-the-quiver-i-a-a-of-2-cells-between-two-vertices-of-a-2-quiv. -/
instance (a a' : V) : Quiver (CellQuiver I₂ a a') where
  Hom u v := CellEdge I₂ u.path v.path

/-- The edge `(d, c, d')` as a morphism of the path category of `I(a, a')`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-the-quiver-i-a-a-of-2-cells-between-two-vertices-of-a-2-quiv. -/
def CellQuiver.edge {a a' x y : V} (d : Quiver.Path a x) {p q : Quiver.Path x y} (c : I₂ p q)
    (d' : Quiver.Path y a') :
    (Paths.of (CellQuiver I₂ a a')).obj ⟨(d.comp p).comp d'⟩ ⟶
      (Paths.of _).obj ⟨(d.comp q).comp d'⟩ :=
  (Paths.of _).map (CellEdge.mk d c d')

/-- The exchange relation `∼` on paths of `I(a, a')`: 2-cells `c`, `c'` in disjoint parts
`d₀ p d₁ p' d₂` of a path may be applied in either order.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-con-the-quiver-i-a-a-of-2-cells-between-two-vertices-of-a-2-quiv. -/
inductive CellQuiver.Exchange {a a' : V} : HomRel (Paths (CellQuiver I₂ a a'))
  | mk {x y x' y' : V} (d₀ : Quiver.Path a x) {p q : Quiver.Path x y} (c : I₂ p q)
      (d₁ : Quiver.Path y x') {p' q' : Quiver.Path x' y'} (c' : I₂ p' q')
      (d₂ : Quiver.Path y' a') :
      CellQuiver.Exchange
        (edge I₂ (d₀.comp (p.comp d₁)) c' d₂ ≫
          eqToHom (by simp only [Quiver.Path.comp_assoc, Paths.of_obj]; rfl) ≫
          edge I₂ d₀ c (d₁.comp (q'.comp d₂)))
        (eqToHom (by simp only [Quiver.Path.comp_assoc, Paths.of_obj]; rfl) ≫
          edge I₂ d₀ c (d₁.comp (p'.comp d₂)) ≫
          eqToHom (by simp only [Quiver.Path.comp_assoc, Paths.of_obj]; rfl) ≫
          edge I₂ (d₀.comp (q.comp d₁)) c' d₂ ≫
          eqToHom (by simp only [Quiver.Path.comp_assoc, Paths.of_obj]; rfl))

end Quiver

namespace CategoryTheory

namespace Bicategory

variable {V : Type u} [Quiver.{v + 1} V] {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- The composite `b_p = b_{p₁} ⋯ b_{pₙ}` of the 1-arrows along a path, bracketed to the left.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-i-diagram-in-a-strict-2-category. -/
def composePath (obj : V → B) (map : ∀ {i j : V}, (i ⟶ j) → (obj i ⟶ obj j)) {i : V} :
    ∀ {j : V}, Quiver.Path i j → (obj i ⟶ obj j)
  | _, .nil => 𝟙 (obj i)
  | _, .cons p e => composePath obj map p ≫ map e

/-- The coherence isomorphism `b_{p q} ≅ b_p b_q` for composable paths `p`, `q`, built from the
unitors and associators.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-i-diagram-in-a-strict-2-category. -/
def composePathComp (obj : V → B) (map : ∀ {i j : V}, (i ⟶ j) → (obj i ⟶ obj j)) {i j : V}
    (p : Quiver.Path i j) : ∀ {l : V} (q : Quiver.Path j l),
      composePath obj map (p.comp q) ≅ composePath obj map p ≫ composePath obj map q
  | _, .nil => (ρ_ _).symm
  | _, .cons q e => whiskerRightIso (composePathComp obj map p q) (map e) ≪≫ α_ _ _ _

/-- The coherence isomorphism `b_{d p d'} ≅ b_d (b_p b_{d'})` for a path split in three.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-i-diagram-in-a-strict-2-category. -/
def composePathComp₃ (obj : V → B) (map : ∀ {i j : V}, (i ⟶ j) → (obj i ⟶ obj j))
    {i x y i' : V} (d : Quiver.Path i x) (p : Quiver.Path x y) (d' : Quiver.Path y i') :
    composePath obj map ((d.comp p).comp d') ≅
      composePath obj map d ≫ (composePath obj map p ≫ composePath obj map d') :=
  composePathComp obj map (d.comp p) d' ≪≫ whiskerRightIso (composePathComp obj map d p) _ ≪≫
    α_ _ _ _

/-- An *I-diagram* in `B`: objects `a_i`, 1-arrows `b_j : a_{s j} → a_{t j}` and 2-arrows
`c_k : b_{s₂ k} → b_{t₂ k}` for the vertices, arrows and 2-cells of the 2-quiver `I`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-i-diagram-in-a-strict-2-category. -/
structure TwoQuiverDiagram (I₂ : ∀ {a b : V}, Quiver.Path a b → Quiver.Path a b → Type w)
    (B : Type u₁) [Bicategory.{w₁, v₁} B] where
  /-- The object `a_i`. -/
  obj : V → B
  /-- The 1-arrow `b_j`. -/
  map : ∀ {i j : V}, (i ⟶ j) → (obj i ⟶ obj j)
  /-- The 2-arrow `c_k`. -/
  map₂ : ∀ {i j : V} {p q : Quiver.Path i j}, I₂ p q →
    (composePath obj map p ⟶ composePath obj map q)

namespace TwoQuiverDiagram

variable {I₂ : ∀ {a b : V}, Quiver.Path a b → Quiver.Path a b → Type w}

/-- The 2-arrow `b_d c b_{d'}` of `Hom(a_i, a_i')` for the edge `(d, c, d')` of `I(i, i')`,
conjugated by the coherence isomorphisms `b_{d p d'} ≅ b_d (b_p b_{d'})`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-i-diagram-in-a-strict-2-category. -/
def cellEdgeMap (D : TwoQuiverDiagram I₂ B) {i i' : V} :
    ∀ {s t : Quiver.Path i i'}, Quiver.CellEdge I₂ s t →
      (composePath D.obj D.map s ⟶ composePath D.obj D.map t)
  | _, _, .mk d c d' => (composePathComp₃ D.obj D.map d _ d').hom ≫
      composePath D.obj D.map d ◁ D.map₂ c ▷ composePath D.obj D.map d' ≫
      (composePathComp₃ D.obj D.map d _ d').inv

/-- The data of an I-diagram with endpoints `i`, `i'` as an `I(i, i')`-diagram in
`Hom(a_i, a_i')`: the path `p` goes to `b_p`, the edge `(d, c, d')` to `b_d c b_{d'}`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-i-diagram-in-a-strict-2-category. -/
def cellPrefunctor (D : TwoQuiverDiagram I₂ B) (i i' : V) :
    Prefunctor (Quiver.CellQuiver I₂ i i') (D.obj i ⟶ D.obj i') where
  obj u := composePath D.obj D.map u.path
  map e := D.cellEdgeMap e

/-- The pasting `σ_p : σ_i b'_p ≅ b_p σ_j` of the 2-arrows `σ_e` along a path `p`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-morphism-of-i-diagrams. -/
def pathNaturality (D D' : TwoQuiverDiagram I₂ B) (app : ∀ i, D.obj i ⟶ D'.obj i)
    (nat : ∀ {i j : V} (e : i ⟶ j), app i ≫ D'.map e ≅ D.map e ≫ app j) {i : V} :
    ∀ {j : V} (p : Quiver.Path i j),
      app i ≫ composePath D'.obj D'.map p ≅ composePath D.obj D.map p ≫ app j
  | _, .nil => ρ_ _ ≪≫ (λ_ _).symm
  | _, .cons p e => (α_ _ _ _).symm ≪≫ whiskerRightIso (pathNaturality D D' app nat p) _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (nat e) ≪≫ (α_ _ _ _).symm

/-- A *morphism* `σ : D → D'` of I-diagrams: 1-arrows `σ_i`, invertible 2-arrows
`σ_e : σ_i b'_e ≅ b_e σ_j`, whose pastings commute with the 2-arrows `c_k`, `c'_k`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-morphism-of-i-diagrams. -/
structure Hom (D D' : TwoQuiverDiagram I₂ B) where
  /-- The 1-arrow `σ_i : a_i → a'_i`. -/
  app : ∀ i, D.obj i ⟶ D'.obj i
  /-- The invertible 2-arrow `σ_e`. -/
  naturality : ∀ {i j : V} (e : i ⟶ j), app i ≫ D'.map e ≅ D.map e ≫ app j
  /-- Compatibility with the 2-cells. -/
  naturality_cell : ∀ {i j : V} {p q : Quiver.Path i j} (c : I₂ p q),
    app i ◁ D'.map₂ c ≫ (pathNaturality D D' app naturality q).hom =
      (pathNaturality D D' app naturality p).hom ≫ D.map₂ c ▷ app j

/-- A 2-arrow `γ : σ → τ` of morphisms of I-diagrams: 2-arrows `γ_i : σ_i → τ_i` with
`(γ_t b_e) ∘ σ_e = τ_e ∘ (b'_e γ_s)` for every arrow `e`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-2-morphism-between-morphisms-of-i-diagrams-and-the-2-categor. -/
@[ext]
structure Hom₂ {D D' : TwoQuiverDiagram I₂ B} (σ τ : Hom D D') where
  /-- The 2-arrow `γ_i`. -/
  app : ∀ i, σ.app i ⟶ τ.app i
  /-- The naturality square at an arrow. -/
  naturality : ∀ {i j : V} (e : i ⟶ j),
    (σ.naturality e).hom ≫ D.map e ◁ app j = app i ▷ D'.map e ≫ (τ.naturality e).hom

/-- The hom-category `Hom(I, B)(D, D')`: morphisms of I-diagrams and their 2-arrows, composed
componentwise.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-2-morphism-between-morphisms-of-i-diagrams-and-the-2-categor. -/
instance (D D' : TwoQuiverDiagram I₂ B) : Category (Hom D D') where
  Hom := Hom₂
  id σ := ⟨fun _ => 𝟙 _, fun _ => by
    simp only [whiskerLeft_id, Category.comp_id, id_whiskerRight, Category.id_comp]⟩
  comp γ δ := ⟨fun i => γ.app i ≫ δ.app i, fun e => by
    rw [whiskerLeft_comp, reassoc_of% (γ.naturality e), δ.naturality e, comp_whiskerRight,
      Category.assoc]⟩
  id_comp _ := Hom₂.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom₂.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom₂.ext (funext fun _ => Category.assoc _ _ _)

/-- The pasting of the unitor squares `𝟙 b_e ≅ b_e 𝟙` along a path is the unitor square of `b_p`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-2-morphism-between-morphisms-of-i-diagrams-and-the-2-categor. -/
private theorem pathNaturality_id (D : TwoQuiverDiagram I₂ B) {i : V} :
    ∀ {j : V} (p : Quiver.Path i j),
      pathNaturality D D (fun i => 𝟙 (D.obj i)) (fun _ => λ_ _ ≪≫ (ρ_ _).symm) p =
        λ_ _ ≪≫ (ρ_ _).symm
  | _, .nil => by
    ext
    simp only [pathNaturality, composePath, Iso.trans_hom, Iso.symm_hom]
    bicategory
  | _, .cons p e => by
    ext
    simp only [pathNaturality, composePath, pathNaturality_id D p, Iso.trans_hom, Iso.symm_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom]
    bicategory

/-- The pasting along a path of the squares of a composite `σ τ` is the pasting of the squares
of `τ`, then of `σ`: `(σ τ)_p = (σ_p τ_j) ∘ (σ_i τ_p)` up to associators.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-2-morphism-between-morphisms-of-i-diagrams-and-the-2-categor. -/
private theorem pathNaturality_comp {D D' D'' : TwoQuiverDiagram I₂ B} (a : ∀ i, D.obj i ⟶ D'.obj i)
    (n : ∀ {i j : V} (e : i ⟶ j), a i ≫ D'.map e ≅ D.map e ≫ a j)
    (b : ∀ i, D'.obj i ⟶ D''.obj i)
    (m : ∀ {i j : V} (e : i ⟶ j), b i ≫ D''.map e ≅ D'.map e ≫ b j) {i : V} :
    ∀ {j : V} (p : Quiver.Path i j),
      pathNaturality D D'' (fun i => a i ≫ b i) (fun e => α_ _ _ _ ≪≫
          whiskerLeftIso (a _) (m e) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (n e) (b _) ≪≫
          α_ _ _ _) p =
        α_ _ _ _ ≪≫ whiskerLeftIso (a i) (pathNaturality D' D'' b m p) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (pathNaturality D D' a n p) (b _) ≪≫ α_ _ _ _
  | _, .nil => by
    ext
    simp only [pathNaturality, composePath, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    bicategory
  | k, .cons (b := j) p e => by
    ext
    simp only [pathNaturality, composePath, pathNaturality_comp a n b m p, Iso.trans_hom,
      Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    generalize pathNaturality D D' a n p = σp
    generalize pathNaturality D' D'' b m p = τp
    generalize n e = σe
    generalize m e = τe
    let P := (α_ _ _ _).hom ≫ a i ◁ (α_ (b i) (composePath D''.obj D''.map p) (D''.map e)).inv ≫
      a i ◁ (τp.hom ▷ D''.map e) ≫
      a i ◁ (α_ (composePath D'.obj D'.map p) (b j) (D''.map e)).hom ≫
      (α_ (a i) (composePath D'.obj D'.map p) (b j ≫ D''.map e)).inv
    let Q := (α_ (composePath D.obj D.map p) (a j) (D'.map e ≫ b k)).hom ≫
      composePath D.obj D.map p ◁ (α_ (a j) (D'.map e) (b k)).inv ≫
      composePath D.obj D.map p ◁ (σe.hom ▷ b k) ≫
      composePath D.obj D.map p ◁ (α_ (D.map e) (a k) (b k)).hom ≫
      (α_ (composePath D.obj D.map p) (D.map e) (a k ≫ b k)).inv
    calc _ = P ≫ (σp.hom ▷ (b j ≫ D''.map e) ≫
          (composePath D.obj D.map p ≫ a j) ◁ τe.hom) ≫ Q := by
          simp only [P, Q]; bicategory
      _ = P ≫ ((a i ≫ composePath D'.obj D'.map p) ◁ τe.hom ≫
          σp.hom ▷ (D'.map e ≫ b k)) ≫ Q := by
          rw [whisker_exchange]
      _ = _ := by simp only [P, Q]; bicategory

/-- The identity morphism `D → D` of I-diagrams: identity 1-arrows `𝟙_{a_i}`, with the unitor
squares `𝟙 b_e ≅ b_e 𝟙`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-2-morphism-between-morphisms-of-i-diagrams-and-the-2-categor. -/
def Hom.id (D : TwoQuiverDiagram I₂ B) : Hom D D where
  app i := 𝟙 (D.obj i)
  naturality _ := λ_ _ ≪≫ (ρ_ _).symm
  naturality_cell c := by
    rw [pathNaturality_id, pathNaturality_id]
    simp only [Iso.trans_hom, Iso.symm_hom]
    bicategory

/-- The composite `σ τ : D → D''` of morphisms of I-diagrams: 1-arrows `σ_i τ_i`, and the squares
`σ_e`, `τ_e` pasted side by side.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-2-morphism-between-morphisms-of-i-diagrams-and-the-2-categor. -/
def Hom.comp {D D' D'' : TwoQuiverDiagram I₂ B} (σ : Hom D D') (τ : Hom D' D'') :
    Hom D D'' where
  app i := σ.app i ≫ τ.app i
  naturality e := α_ _ _ _ ≪≫ whiskerLeftIso (σ.app _) (τ.naturality e) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (σ.naturality e) (τ.app _) ≪≫ α_ _ _ _
  naturality_cell {i j p q} c := by
    rw [pathNaturality_comp, pathNaturality_comp]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = (α_ _ _ _).hom ≫ σ.app i ◁ (τ.app i ◁ D''.map₂ c ≫
          (pathNaturality D' D'' τ.app τ.naturality q).hom) ≫ (α_ _ _ _).inv ≫
          (pathNaturality D D' σ.app σ.naturality q).hom ▷ τ.app j ≫ (α_ _ _ _).hom := by
          bicategory
      _ = (α_ _ _ _).hom ≫ σ.app i ◁ ((pathNaturality D' D'' τ.app τ.naturality p).hom ≫
          D'.map₂ c ▷ τ.app j) ≫ (α_ _ _ _).inv ≫
          (pathNaturality D D' σ.app σ.naturality q).hom ▷ τ.app j ≫ (α_ _ _ _).hom := by
          rw [τ.naturality_cell]
      _ = (α_ _ _ _).hom ≫ σ.app i ◁ (pathNaturality D' D'' τ.app τ.naturality p).hom ≫
          (α_ _ _ _).inv ≫ (σ.app i ◁ D'.map₂ c ≫
          (pathNaturality D D' σ.app σ.naturality q).hom) ▷ τ.app j ≫ (α_ _ _ _).hom := by
          bicategory
      _ = (α_ _ _ _).hom ≫ σ.app i ◁ (pathNaturality D' D'' τ.app τ.naturality p).hom ≫
          (α_ _ _ _).inv ≫ ((pathNaturality D D' σ.app σ.naturality p).hom ≫
          D.map₂ c ▷ σ.app j) ▷ τ.app j ≫ (α_ _ _ _).hom := by
          rw [σ.naturality_cell]
      _ = _ := by bicategory

variable {D D' D'' : TwoQuiverDiagram I₂ B}

/-- Whiskering `σ γ : σ τ → σ τ'` of a 2-arrow `γ : τ → τ'` by a morphism `σ`, with components
`σ_i γ_i`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-2-morphism-between-morphisms-of-i-diagrams-and-the-2-categor. -/
def Hom₂.whiskerLeft (σ : Hom D D') {τ τ' : Hom D' D''} (γ : τ ⟶ τ') :
    Hom.comp σ τ ⟶ Hom.comp σ τ' where
  app i := σ.app i ◁ γ.app i
  naturality {i j} e := by
    dsimp only [Hom.comp]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = (α_ _ _ _).hom ≫ σ.app i ◁ (τ.naturality e).hom ≫ (α_ _ _ _).inv ≫
          ((σ.naturality e).hom ▷ τ.app j ≫ (D.map e ≫ σ.app j) ◁ γ.app j) ≫
          (α_ _ _ _).hom := by
          bicategory
      _ = (α_ _ _ _).hom ≫ σ.app i ◁ (τ.naturality e).hom ≫ (α_ _ _ _).inv ≫
          ((σ.app i ≫ D'.map e) ◁ γ.app j ≫ (σ.naturality e).hom ▷ τ'.app j) ≫
          (α_ _ _ _).hom := by
          rw [whisker_exchange]
      _ = (α_ _ _ _).hom ≫ σ.app i ◁ ((τ.naturality e).hom ≫ D'.map e ◁ γ.app j) ≫
          (α_ _ _ _).inv ≫ (σ.naturality e).hom ▷ τ'.app j ≫ (α_ _ _ _).hom := by
          bicategory
      _ = (α_ _ _ _).hom ≫ σ.app i ◁ (γ.app i ▷ D''.map e ≫ (τ'.naturality e).hom) ≫
          (α_ _ _ _).inv ≫ (σ.naturality e).hom ▷ τ'.app j ≫ (α_ _ _ _).hom := by
          rw [γ.naturality]
      _ = _ := by bicategory

/-- Whiskering `γ τ : σ τ → σ' τ` of a 2-arrow `γ : σ → σ'` by a morphism `τ`, with components
`γ_i τ_i`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-2-morphism-between-morphisms-of-i-diagrams-and-the-2-categor. -/
def Hom₂.whiskerRight {σ σ' : Hom D D'} (γ : σ ⟶ σ') (τ : Hom D' D'') :
    Hom.comp σ τ ⟶ Hom.comp σ' τ where
  app i := γ.app i ▷ τ.app i
  naturality {i j} e := by
    dsimp only [Hom.comp]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = (α_ _ _ _).hom ≫ σ.app i ◁ (τ.naturality e).hom ≫ (α_ _ _ _).inv ≫
          ((σ.naturality e).hom ≫ D.map e ◁ γ.app j) ▷ τ.app j ≫ (α_ _ _ _).hom := by
          bicategory
      _ = (α_ _ _ _).hom ≫ σ.app i ◁ (τ.naturality e).hom ≫ (α_ _ _ _).inv ≫
          (γ.app i ▷ D'.map e ≫ (σ'.naturality e).hom) ▷ τ.app j ≫ (α_ _ _ _).hom := by
          rw [γ.naturality]
      _ = (α_ _ _ _).hom ≫ (σ.app i ◁ (τ.naturality e).hom ≫
          γ.app i ▷ (D'.map e ≫ τ.app j)) ≫ (α_ _ _ _).inv ≫
          (σ'.naturality e).hom ▷ τ.app j ≫ (α_ _ _ _).hom := by
          bicategory
      _ = (α_ _ _ _).hom ≫ (γ.app i ▷ (τ.app i ≫ D''.map e) ≫
          σ'.app i ◁ (τ.naturality e).hom) ≫ (α_ _ _ _).inv ≫
          (σ'.naturality e).hom ▷ τ.app j ≫ (α_ _ _ _).hom := by
          rw [whisker_exchange]
      _ = _ := by bicategory

/-- An invertible 2-arrow of `Hom(I, B)` from invertible components satisfying the squares.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-2-morphism-between-morphisms-of-i-diagrams-and-the-2-categor. -/
private def Hom₂.isoMk {σ τ : Hom D D'} (app : ∀ i, σ.app i ≅ τ.app i)
    (naturality : ∀ {i j : V} (e : i ⟶ j), (σ.naturality e).hom ≫ D.map e ◁ (app j).hom =
      (app i).hom ▷ D'.map e ≫ (τ.naturality e).hom) :
    σ ≅ τ where
  hom := ⟨fun i => (app i).hom, naturality⟩
  inv := ⟨fun i => (app i).inv, fun {i j} e => by
    rw [← cancel_epi ((app i).hom ▷ D'.map e), ← cancel_mono (D.map e ◁ (app j).hom)]
    simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
      Category.comp_id, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
    exact (naturality e).symm⟩
  hom_inv_id := Hom₂.ext (funext fun i => (app i).hom_inv_id)
  inv_hom_id := Hom₂.ext (funext fun i => (app i).inv_hom_id)

/-- The 2-category `Hom(I, B)`: I-diagrams in `B`, their morphisms and the 2-arrows between
these; composition, whiskering, associators and unitors are componentwise those of `B`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3, unnumbered, prose.
Catalogue: qt-def-2-morphism-between-morphisms-of-i-diagrams-and-the-2-categor. -/
instance : Bicategory (TwoQuiverDiagram I₂ B) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  homCategory := inferInstance
  whiskerLeft σ _ _ γ := Hom₂.whiskerLeft σ γ
  whiskerRight γ τ := Hom₂.whiskerRight γ τ
  associator σ τ υ := Hom₂.isoMk (fun i => α_ (σ.app i) (τ.app i) (υ.app i)) (fun e => by
    dsimp only [Hom.comp]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory)
  leftUnitor σ := Hom₂.isoMk (fun i => λ_ (σ.app i)) (fun e => by
    dsimp only [Hom.comp, Hom.id]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory)
  rightUnitor σ := Hom₂.isoMk (fun i => ρ_ (σ.app i)) (fun e => by
    dsimp only [Hom.comp, Hom.id]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory)
  whiskerLeft_id _ _ := Hom₂.ext (funext fun _ => whiskerLeft_id _ _)
  whiskerLeft_comp _ _ _ _ _ _ := Hom₂.ext (funext fun _ => whiskerLeft_comp _ _ _)
  id_whiskerLeft _ := Hom₂.ext (funext fun _ => id_whiskerLeft _)
  comp_whiskerLeft _ _ _ _ _ := Hom₂.ext (funext fun _ => comp_whiskerLeft _ _ _)
  id_whiskerRight _ _ := Hom₂.ext (funext fun _ => id_whiskerRight _ _)
  comp_whiskerRight _ _ _ := Hom₂.ext (funext fun _ => comp_whiskerRight _ _ _)
  whiskerRight_id _ := Hom₂.ext (funext fun _ => whiskerRight_id _)
  whiskerRight_comp _ _ _ := Hom₂.ext (funext fun _ => whiskerRight_comp _ _ _)
  whisker_assoc _ _ _ _ _ := Hom₂.ext (funext fun _ => whisker_assoc _ _ _)
  whisker_exchange _ _ := Hom₂.ext (funext fun _ => whisker_exchange _ _)
  pentagon _ _ _ _ := Hom₂.ext (funext fun _ => pentagon _ _ _ _)
  triangle _ _ := Hom₂.ext (funext fun _ => triangle _ _)

end TwoQuiverDiagram

end Bicategory

variable {C : Type u} [Category.{v} C] {X : Type w} [AddCommGroup X]

/-- The weight `ĥ(M, N)` of an object `(M, N)` of `B × B^opp`, where `h` gives the weights of the
objects of `B`: the weight of `M` minus that of `N`. An object `N` of `B^opp` is a product of duals
`F_s` of the objects `E_s` of `B`, and `F_s` has the weight `-α_s` where `E_s` has `α_s`. The source
writes `h(M) + h(N)`, with these negative weights for the second term.
See more: Rouquier, 2-Kac–Moody algebras, Remark 4.13 and §4.1.3.
Catalogue: qt-con-the-category-b-1-b-b-opp-and-the-sketch-2-category-1. -/
def prodOpDegree (h : C → X) (P : C × Cᵒᵖ) : X := h P.1 - h P.2.unop

/-- `Hom_{Â₁}(λ, λ') = ĥ⁻¹(λ' - λ)`, the full subcategory of `B × B^opp` of the objects of weight
`λ' - λ`. It holds the arrows `E_s` that raise the weight `λ` by `α_s`, the arrows `F_s` that lower
it by `α_s`, and their products.
See more: Rouquier, 2-Kac–Moody algebras, Remark 4.13.
Catalogue: qt-con-the-category-b-1-b-b-opp-and-the-sketch-2-category-1. -/
abbrev SketchHom (h : C → X) (l l' : X) : Type u :=
  ObjectProperty.FullSubcategory fun P : C × Cᵒᵖ => prodOpDegree h P = l' - l

namespace Limits

variable (C) [HasTerminal C] [HasBinaryCoproducts C]

/-- The *pointification* `T ↦ T₊ = (∗ → T ⨿ ∗)`: the coproduct with the terminal object, pointed
by the terminal summand.
See more: Ayala–Francis, The cobordism hypothesis, §5.1, unnumbered.
Catalogue: qt-con-pointification-functor-on-n-k-categories. -/
@[simps]
noncomputable def pointification : C ⥤ Under (⊤_ C) where
  obj T := Under.mk (coprod.inr : ⊤_ C ⟶ T ⨿ ⊤_ C)
  map f := Under.homMk (coprod.map f (𝟙 _))

end Limits

end CategoryTheory
