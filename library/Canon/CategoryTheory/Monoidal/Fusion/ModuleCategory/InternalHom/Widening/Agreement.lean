import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Linear.LinearFunctor

namespace CategoryTheory

open MonoidalCategory Opposite

universe v v₁ u₁ v₂ u₂

namespace MonoidalCategory.MonoidalLeftAction

/-- `M` has internal Homs over `C` iff for all `m, n : M` the presheaf `X ↦ (X ⊙ₗ m ⟶ n)` on `C`,
`(actionRight C m).op ⋙ yoneda.obj n`, is representable. Stated with `C` and `M` at a common
Hom universe, as Mathlib's `Functor.IsRepresentable` asks.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.2.
Catalogue: qt-def-internal-hom-of-a-module-category. -/
theorem hasInternalHom_iff_isRepresentable (C : Type u₁) [Category.{v} C] [MonoidalCategory C]
    (M : Type u₂) [Category.{v} M] [MonoidalLeftAction C M] :
    HasInternalHom C M ↔ ∀ m n : M, ((actionRight C m).op ⋙ yoneda.obj n).IsRepresentable := by
  constructor
  · intro h m n
    exact Functor.rightAdjointObjIsDefined_of_adjunction (internalHomAdjunction C m) n
  · intro h
    exact ⟨fun m => (Functor.isLeftAdjoint_iff_rightAdjointObjIsDefined_eq_top _).2
      (top_unique fun n _ => h m n)⟩

/-- `M` has internal Homs over `C` iff for all `m, n : M` the presheaf `X ↦ (X ⊙ₗ m ⟶ n)` on `C`,
`(actionRight C m).op ⋙ yoneda.obj n`, is represented by some `Y : C`, i.e. there is a
bijection `(X ⟶ Y) ≃ (X ⊙ₗ m ⟶ n)` natural in `X`. Any Hom universes.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.2.
Catalogue: qt-def-internal-hom-of-a-module-category. -/
theorem hasInternalHom_iff_representableBy (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M] :
    HasInternalHom C M ↔
      ∀ m n : M, ∃ Y : C, Nonempty (((actionRight C m).op ⋙ yoneda.obj n).RepresentableBy Y) := by
  constructor
  · intro h m n
    exact ⟨(internalHomFunctor C m).obj n, ⟨(internalHomAdjunction C m).representableBy n⟩⟩
  · intro h
    refine ⟨fun m => ?_⟩
    choose Y hY using h m
    exact (Adjunction.adjunctionOfEquivRight (F := actionRight C m) (G_obj := Y)
      (fun _ n => (hY n).some.homEquiv.symm)
      (fun _ _ n f g => ((hY n).some.comp_homEquiv_symm g f).symm)).isLeftAdjoint

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] [HasInternalHom C M]

/-- The transpose `(X ⊙ₗ m ⟶ n) → (X ⟶ Hom(m, n))` of the defining adjunction is a bijection.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.2.
Catalogue: qt-def-internal-hom-of-a-module-category. -/
theorem internalHomAdjunction_homEquiv_bijective (m : M) (X : C) (n : M) :
    Function.Bijective ((internalHomAdjunction C m).homEquiv X n) :=
  ((internalHomAdjunction C m).homEquiv X n).bijective

/-- The transpose `(X ⊙ₗ m ⟶ n) ≃ (X ⟶ Hom(m, n))` is natural in `X`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.2.
Catalogue: qt-def-internal-hom-of-a-module-category. -/
theorem internalHomAdjunction_homEquiv_naturality_left (m : M) {X' X : C} (f : X' ⟶ X) {n : M}
    (g : X ⊙ₗ m ⟶ n) :
    (internalHomAdjunction C m).homEquiv X' n (f ⊵ₗ m ≫ g) =
      f ≫ (internalHomAdjunction C m).homEquiv X n g :=
  (internalHomAdjunction C m).homEquiv_naturality_left f g

/-- The transpose `(X ⊙ₗ m ⟶ n) ≃ (X ⟶ Hom(m, n))` is natural in `n`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.2.
Catalogue: qt-def-internal-hom-of-a-module-category. -/
theorem internalHomAdjunction_homEquiv_naturality_right (m : M) {X : C} {n n' : M}
    (g : X ⊙ₗ m ⟶ n) (h : n ⟶ n') :
    (internalHomAdjunction C m).homEquiv X n' (g ≫ h) =
      (internalHomAdjunction C m).homEquiv X n g ≫ (internalHomFunctor C m).map h :=
  (internalHomAdjunction C m).homEquiv_naturality_right g h

/-- When `C` and `M` are `k`-linear and `X ↦ X ⊙ₗ m` is a `k`-linear functor, the transpose
`(X ⊙ₗ m ⟶ n) ≃ (X ⟶ Hom(m, n))` is `k`-linear.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.2.
Catalogue: qt-def-internal-hom-of-a-module-category. -/
theorem internalHomAdjunction_homEquiv_smul {k : Type*} [Semiring k] [Preadditive C]
    [Preadditive M] [Linear k C] [Linear k M] (m : M) [(actionRight C m).Additive]
    [(actionRight C m).Linear k] (X : C) (n : M) (r : k) (g : X ⊙ₗ m ⟶ n) :
    (internalHomAdjunction C m).homEquiv X n (r • g) =
      r • (internalHomAdjunction C m).homEquiv X n g := by
  have key : ((internalHomAdjunction C m).homEquiv X n).symm
      (r • (internalHomAdjunction C m).homEquiv X n g) = r • g := by
    rw [Adjunction.homEquiv_counit, Functor.map_smul, Linear.smul_comp,
      ← Adjunction.homEquiv_counit]
    exact congrArg (r • ·) (((internalHomAdjunction C m).homEquiv X n).symm_apply_apply g)
  exact ((Equiv.symm_apply_eq _).mp key).symm

variable (M) in
/-- Naturality of the transpose in `m`: for `f : m' ⟶ m` and `g : X ⟶ Hom(m, n)`, the transpose
of `g ≫ Hom(f, n)` is `X ⊴ₗ f` followed by the transpose of `g`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.2.
Catalogue: qt-def-internal-hom-of-a-module-category. -/
theorem internalHomBifunctor_map_homEquiv_symm {X : C} {m m' : M} (f : m' ⟶ m) {n : M}
    (g : X ⟶ (internalHomFunctor C m).obj n) :
    ((internalHomAdjunction C m').homEquiv X n).symm
        (g ≫ ((internalHomBifunctor C M).map f.op).app n) =
      X ⊴ₗ f ≫ ((internalHomAdjunction C m).homEquiv X n).symm g := by
  have h : (actionRight C m').map (((internalHomBifunctor C M).map f.op).app n) ≫
      (internalHomAdjunction C m').counit.app n =
        ((curriedAction C M).flip.map f).app ((internalHomFunctor C m).obj n) ≫
          (internalHomAdjunction C m).counit.app n :=
    conjugateEquiv_counit (internalHomAdjunction C m) (internalHomAdjunction C m')
      ((curriedAction C M).flip.map f) n
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  refine ((actionRight C m').map_comp_assoc g _ _).trans
    ((congrArg ((actionRight C m').map g ≫ ·) h).trans ?_)
  exact (action_exchange_assoc g f _).symm

variable (M) in
/-- The bifunctor uncurried to `Mᵒᵖ × M ⥤ C` sends `(m, n)` to `Hom(m, n)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.2.
Catalogue: qt-def-internal-hom-of-a-module-category. -/
theorem internalHomBifunctor_uncurry_obj (m n : M) :
    (Functor.uncurry.obj (internalHomBifunctor C M)).obj (op m, n) =
      (internalHomFunctor C m).obj n :=
  rfl

variable (M) in
/-- The bifunctor uncurried to `Mᵒᵖ × M ⥤ C` sends `(f, g)`, `f : m' ⟶ m`, `g : n ⟶ n'`, to
`Hom(f, n) ≫ Hom(m', g)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.2.
Catalogue: qt-def-internal-hom-of-a-module-category. -/
theorem internalHomBifunctor_uncurry_map {m m' n n' : M} (f : m' ⟶ m) (g : n ⟶ n') :
    (Functor.uncurry.obj (internalHomBifunctor C M)).map
        (X := (op m, n)) (Y := (op m', n')) (f.op, g) =
      ((internalHomBifunctor C M).map f.op).app n ≫ (internalHomFunctor C m').map g :=
  rfl

variable (M) in
/-- Currying the uncurried bifunctor `Mᵒᵖ × M ⥤ C` gives back `internalHomBifunctor C M`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.2.
Catalogue: qt-def-internal-hom-of-a-module-category. -/
theorem internalHomBifunctor_curry_uncurry :
    Functor.curry.obj (Functor.uncurry.obj (internalHomBifunctor C M)) =
      internalHomBifunctor C M :=
  Functor.curry_obj_uncurry_obj _

/-- The evaluation `ev : Hom(m, n) ⊙ₗ m ⟶ n` is the transpose of `𝟙 Hom(m, n)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, p. 149, prose (eqs. (7.28)-(7.30)).
Catalogue: qt-con-evaluation-composition-and-unit-morphisms-for-internal-hom. -/
theorem internalHomAdjunction_homEquiv_symm_id (m n : M) :
    ((internalHomAdjunction C m).homEquiv _ n).symm (𝟙 _) = internalHomEv C m n :=
  (internalHomAdjunction C m).homEquiv_symm_id n

end MonoidalCategory.MonoidalLeftAction

namespace MonoidalCategory.MonoidalLeftAction

open MonoidalOpposite

attribute [local instance] monoidalOppositeLeftAction

/-- The dictionary for a right action `m ⊙ᵣ X` of `C` on `M` (Cooke's `m · x`): with the left
action `mop X ⊙ₗ m = m ⊙ᵣ X` of `Cᴹᵒᵖ` (Mathlib's `monoidalOppositeLeftAction`), `M` has internal
Homs over `Cᴹᵒᵖ` iff for all `m, n : M` the presheaf `X ↦ (m ⊙ᵣ X ⟶ n)` on `C` is represented by
some `Y : C`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 3.10.
Catalogue: qt-def-internal-hom-of-a-module-category. -/
theorem hasInternalHom_mop_iff_representableBy (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [MonoidalRightAction C M] :
    HasInternalHom Cᴹᵒᵖ M ↔ ∀ m n : M, ∃ Y : C,
      Nonempty (((MonoidalRightAction.actionLeft C m).op ⋙ yoneda.obj n).RepresentableBy Y) := by
  rw [hasInternalHom_iff_representableBy]
  constructor
  · intro h m n
    obtain ⟨Y, ⟨e⟩⟩ := h m n
    exact ⟨unmop Y, ⟨{
      homEquiv := fun {X} => (show (X ⟶ unmop Y) ≃ (mop X ⟶ Y) from
        ⟨Quiver.Hom.mop, Quiver.Hom.unmop, fun _ => rfl, fun _ => rfl⟩).trans e.homEquiv
      homEquiv_comp := fun f g => e.homEquiv_comp f.mop g.mop }⟩⟩
  · intro h m n
    obtain ⟨Y, ⟨e⟩⟩ := h m n
    exact ⟨mop Y, ⟨{
      homEquiv := fun {X} => (show (X ⟶ mop Y) ≃ (unmop X ⟶ Y) from
        ⟨Quiver.Hom.unmop, Quiver.Hom.mop, fun _ => rfl, fun _ => rfl⟩).trans e.homEquiv
      homEquiv_comp := fun f g => e.homEquiv_comp f.unmop g.unmop }⟩⟩

end MonoidalCategory.MonoidalLeftAction

end CategoryTheory
