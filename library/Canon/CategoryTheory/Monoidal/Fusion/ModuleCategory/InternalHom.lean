/-
Internal Homs of a module category as right adjoints.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Canon.CategoryTheory.Monoidal.Module.Category
import Canon.Lemmas.TensorCat.Finite.AdjointFunctor
import Canon.TensorCat.ModuleCategory
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Internal Homs of a module category

Let a monoidal category `C` act on the left on a category `M`. When every functor `X ↦ X ⊙ₗ m`
has a right adjoint, these right adjoints form the internal Hom bifunctor; evaluation gives the
algebras `Hom(m, m)` and their right modules `Hom(m, n)`.

* `MonoidalLeftAction.HasInternalHom`: the internal Homs exist.
* `MonoidalLeftAction.hasInternalHom_of_isModuleCategory`: they exist for a module category over a
  finite multitensor category.
* `MonoidalLeftAction.internalHomFunctor`, `internalHomAdjunction`, `internalHomBifunctor`: the
  internal Hom in one and in two variables, with its defining bijections.
* `MonoidalLeftAction.internalHomModFunctor`: `n ↦ Hom(m, n)` into right `Hom(m, m)`-modules.
* `Adjunction.rightAdjointLeftLinear.mate`: the structure map of a right adjoint of a module
  functor.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction Opposite Functor.OplaxLeftLinear
  Functor.LaxLeftLinear

open scoped RightMod

namespace MonoidalCategory.MonoidalLeftAction

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

variable (M) in
/-- `M` has internal Homs over `C`: for every object `m` of `M` the functor `X ↦ X ⊙ₗ m` from
`C` to `M` has a right adjoint, so that each functor `X ↦ Hom_M(X ⊙ₗ m, n)` is representable.

See more: egno-tensor-categories p.164
Convention: `C` is any monoidal category acting on the left on any category `M`; where the source takes a module category over a finite multitensor category, in which the representing objects exist, their existence is here the hypothesis `HasInternalHom`, without which they need not exist. -/
class HasInternalHom : Prop where
  isLeftAdjoint_actionRight (m : M) : (actionRight C m).IsLeftAdjoint

attribute [instance] HasInternalHom.isLeftAdjoint_actionRight

/-- A module category over a finite multitensor category has internal Homs: each functor
`X ↦ X ⊙ₗ m` is linear and right exact on a finite abelian category, so it has a right adjoint,
and `X ↦ Hom(X ⊙ₗ m, n)` is representable for all `m` and `n`. -/
theorem hasInternalHom_of_isModuleCategory {k : Type*} [Field k] {C : Type u₁}
    [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [TensorCat.IsFiniteAbelian k C] {M : Type u₂} [Category.{v₁} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [TensorCat.IsModuleCategory k C M] : HasInternalHom C M := by
  refine ⟨fun m => ?_⟩
  obtain ⟨a, ha⟩ := TensorCat.IsLocallyFinite.abelian k (C := M)
  subst ha
  have : (actionRight C m).Additive :=
    ⟨fun {_ _} f g => TensorCat.ActionLinear.add_actionHomLeft k f g m⟩
  have : (actionRight C m).Linear k :=
    ⟨fun f r => TensorCat.ActionLinear.smul_actionHomLeft r f m⟩
  have := TensorCat.IsModuleCategory.preservesFiniteColimits_actionRight (k := k) (C := C) m
  exact TensorCat.IsFiniteAbelian.isLeftAdjoint_of_preservesFiniteColimits (k := k)
    (actionRight C m) (TensorCat.IsLocallyFinite.finite_hom (k := k))

variable [HasInternalHom C M]

/-- The functor `n ↦ Hom(m, n)` from `M` to `C`: the right adjoint of `X ↦ X ⊙ₗ m`, so that
`Hom(m, n)` represents `X ↦ Hom_M(X ⊙ₗ m, n)`.

See more: egno-tensor-categories p.164
Convention: `C` is any monoidal category acting on the left on any category `M`; where the source takes a module category over a finite multitensor category, in which the representing objects exist, their existence is here the hypothesis `HasInternalHom`, without which they need not exist. -/
noncomputable def internalHomFunctor (m : M) : M ⥤ C := (actionRight C m).rightAdjoint

/-- The bijections `Hom_M(X ⊙ₗ m, n) ≃ Hom_C(X, Hom(m, n))`, natural in `X` and in `n`, that
exhibit `Hom(m, n)` as the internal Hom from `m` to `n`.

See more: egno-tensor-categories p.164
Convention: `C` is any monoidal category acting on the left on any category `M`; where the source takes a module category over a finite multitensor category, in which the representing objects exist, their existence is here the hypothesis `HasInternalHom`, without which they need not exist. -/
noncomputable def internalHomAdjunction (m : M) : actionRight C m ⊣ internalHomFunctor C m :=
  Adjunction.ofIsLeftAdjoint _

variable (M) in
/-- The internal Hom in both variables, `(m, n) ↦ Hom(m, n)`, as a functor `Mᵒᵖ ⥤ M ⥤ C`: a
morphism `f : m' ⟶ m` acts by the map `Hom(m, n) ⟶ Hom(m', n)` that corresponds to
`Hom(m, n) ⊴ₗ f` followed by the evaluation.

See more: egno-tensor-categories p.164
Convention: `C` is any monoidal category acting on the left on any category `M`; where the source takes a module category over a finite multitensor category, in which the representing objects exist, their existence is here the hypothesis `HasInternalHom`, without which they need not exist. -/
noncomputable def internalHomBifunctor : Mᵒᵖ ⥤ M ⥤ C where
  obj m := internalHomFunctor C m.unop
  map f := conjugateEquiv (internalHomAdjunction C _) (internalHomAdjunction C _)
    ((curriedAction C M).flip.map f.unop)
  map_id m := by rw [unop_id, Functor.map_id, conjugateEquiv_id]
  map_comp f g := by rw [unop_comp, Functor.map_comp, conjugateEquiv_comp]

/-- The evaluation `Hom(m, n) ⊙ₗ m ⟶ n`, the morphism that corresponds to the identity of
`Hom(m, n)`. -/
noncomputable def internalHomEv (m n : M) : (internalHomFunctor C m).obj n ⊙ₗ m ⟶ n :=
  (internalHomAdjunction C m).counit.app n

/-- The composition `Hom(m₂, m₃) ⊗ Hom(m₁, m₂) ⟶ Hom(m₁, m₃)`: the morphism that corresponds to
the associator followed by the two evaluations. -/
noncomputable def internalHomMul (m₁ m₂ m₃ : M) :
    (internalHomFunctor C m₂).obj m₃ ⊗ (internalHomFunctor C m₁).obj m₂ ⟶
      (internalHomFunctor C m₁).obj m₃ :=
  (internalHomAdjunction C m₁).homEquiv _ _ ((αₗ ((internalHomFunctor C m₂).obj m₃)
    ((internalHomFunctor C m₁).obj m₂) m₁).hom ≫
      _ ⊴ₗ internalHomEv C m₁ m₂ ≫ internalHomEv C m₂ m₃)

/-- The unit `𝟙_ C ⟶ Hom(m, m)`: the morphism that corresponds to `λₗ : 𝟙_ C ⊙ₗ m ≅ m`. -/
noncomputable def internalHomOne (m : M) : 𝟙_ C ⟶ (internalHomFunctor C m).obj m :=
  (internalHomAdjunction C m).homEquiv _ _ (λₗ m).hom

/-- Transposition through `ev`. -/
private lemma homEquiv_ev {X : C} {m n : M} (g : X ⊙ₗ m ⟶ n) :
    (internalHomAdjunction C m).homEquiv X n g ⊵ₗ m ≫ internalHomEv C m n = g :=
  ((internalHomAdjunction C m).homEquiv_counit X n _).symm.trans (Equiv.symm_apply_apply _ g)

/-- Maps into `Hom(m, n)` agree when their transposes do. -/
private lemma ext_ev {X : C} {m n : M} {f g : X ⟶ (internalHomFunctor C m).obj n}
    (h : f ⊵ₗ m ≫ internalHomEv C m n = g ⊵ₗ m ≫ internalHomEv C m n) : f = g :=
  ((internalHomAdjunction C m).homEquiv X n).symm.injective
    (((internalHomAdjunction C m).homEquiv_counit X n f).trans
      (h.trans ((internalHomAdjunction C m).homEquiv_counit X n g).symm))

/-- `ev` is natural. -/
@[reassoc] private lemma map_ev (m : M) {n n' : M} (f : n ⟶ n') :
    (internalHomFunctor C m).map f ⊵ₗ m ≫ internalHomEv C m n' = internalHomEv C m n ≫ f :=
  (internalHomAdjunction C m).counit_naturality f

/-- Transpose of the composition. -/
@[reassoc] private lemma comp_ev (m₁ m₂ m₃ : M) :
    internalHomMul C m₁ m₂ m₃ ⊵ₗ m₁ ≫ internalHomEv C m₁ m₃ =
      (αₗ _ _ m₁).hom ≫ _ ⊴ₗ internalHomEv C m₁ m₂ ≫ internalHomEv C m₂ m₃ := homEquiv_ev C _

/-- Transpose of the unit. -/
private lemma unit_ev (m : M) : internalHomOne C m ⊵ₗ m ≫ internalHomEv C m m = (λₗ m).hom :=
  homEquiv_ev C _

/-- Left unit law of composition. -/
private lemma unit_comp (m₁ m₂ : M) :
    internalHomOne C m₂ ▷ _ ≫ internalHomMul C m₁ m₂ m₂ = (λ_ _).hom := by
  apply ext_ev C
  rw [comp_actionHomLeft_assoc, comp_ev, whiskerRight_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, unit_ev, ← actionUnitIso_hom_naturality,
    leftUnitor_actionHom_assoc]

/-- Right unit law of composition. -/
private lemma comp_unit (m₁ m₂ : M) :
    _ ◁ internalHomOne C m₁ ≫ internalHomMul C m₁ m₁ m₂ = (ρ_ _).hom := by
  apply ext_ev C
  rw [comp_actionHomLeft_assoc, comp_ev, whiskerLeft_actionHomLeft_assoc]
  simp only [Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp_assoc, unit_ev, rightUnitor_actionHom_assoc]

/-- Associativity of composition. -/
private lemma comp_assoc (m₁ m₂ m₃ m₄ : M) :
    internalHomMul C m₂ m₃ m₄ ▷ _ ≫ internalHomMul C m₁ m₂ m₄ =
      (α_ _ _ _).hom ≫ _ ◁ internalHomMul C m₁ m₂ m₃ ≫ internalHomMul C m₁ m₃ m₄ := by
  apply ext_ev C
  simp only [comp_actionHomLeft, Category.assoc]
  rw [comp_ev C m₁ m₂ m₄, comp_ev C m₁ m₃ m₄, whiskerRight_actionHomLeft,
    whiskerLeft_actionHomLeft_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, comp_ev C m₂ m₃ m₄, ← actionHomRight_comp_assoc,
    comp_ev C m₁ m₂ m₃, actionHomRight_comp_assoc, actionHomRight_comp_assoc,
    associator_actionHom_assoc, tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc]

/-- Composition commutes with `Hom(m, f)`. -/
private lemma comp_natural (m : M) {n n' : M} (f : n ⟶ n') :
    internalHomMul C m m n ≫ (internalHomFunctor C m).map f =
      (internalHomFunctor C m).map f ▷ _ ≫ internalHomMul C m m n' := by
  apply ext_ev C
  simp only [comp_actionHomLeft, Category.assoc]
  rw [map_ev, comp_ev_assoc C m m n, comp_ev C m m n', whiskerRight_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, map_ev]

/-- A map `c ⊗ Hom(m, n) ⟶ Hom(m, c ⊙ₗ n)` transposing to `αₗ ≫ c ⊴ₗ ev` is a right
`Hom(m, m)`-module map. -/
private lemma lineator_act (m n : M) (c : C)
    (f : c ⊗ (internalHomFunctor C m).obj n ⟶ (internalHomFunctor C m).obj (c ⊙ₗ n))
    (hf : f ⊵ₗ m ≫ internalHomEv C m (c ⊙ₗ n) =
      (αₗ c ((internalHomFunctor C m).obj n) m).hom ≫ c ⊴ₗ internalHomEv C m n) :
    (α_ c _ _).hom ≫ c ◁ internalHomMul C m m n ≫ f =
      f ▷ _ ≫ internalHomMul C m m (c ⊙ₗ n) := by
  apply ext_ev C
  simp only [comp_actionHomLeft, Category.assoc]
  rw [hf, comp_ev, whiskerLeft_actionHomLeft_assoc, whiskerRight_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, hf, ← actionHomRight_comp, comp_ev, actionHomRight_comp,
    actionHomRight_comp, associator_actionHom_assoc, tensor_actionHomRight_assoc,
    Iso.inv_hom_id_assoc]

/-- `Hom(m, m)` is an algebra in `C` by composition and unit. -/
noncomputable instance internalEndMonObj (m : M) : MonObj ((internalHomFunctor C m).obj m) where
  one := internalHomOne C m
  mul := internalHomMul C m m m
  one_mul := unit_comp C m m
  mul_one := comp_unit C m m
  mul_assoc := comp_assoc C m m m m

/-- The functor `n ↦ Hom(m, n)` from `M` to the category of right `Hom(m, m)`-modules in `C`, with
`Hom(m, m)` acting on `Hom(m, n)` by composition.

See more: standard textbooks
Convention: this is a functor of categories; `C` is any monoidal category acting on the left on a category `M` that has internal Homs. -/
noncomputable def internalHomModFunctor (m : M) :
    M ⥤ RightMod C ((internalHomFunctor C m).obj m) where
  obj n :=
    { X := (internalHomFunctor C m).obj n
      mod :=
        { smul := internalHomMul C m m n
          one_smul := comp_unit C m n
          mul_smul := (Iso.eq_inv_comp _).mpr (comp_assoc C m m m n).symm } }
  map f := RightMod.homMk ((internalHomFunctor C m).map f) (comp_natural C m f)
  map_id n := Mod.hom_ext _ _ ((internalHomFunctor C m).map_id n)
  map_comp f g := Mod.hom_ext _ _ ((internalHomFunctor C m).map_comp f g)

end MonoidalCategory.MonoidalLeftAction

namespace Adjunction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]
  {F : M ⥤ N} {G : N ⥤ M} (adj : F ⊣ G) [F.OplaxLeftLinear C]

namespace rightAdjointLeftLinear

/-- The structure map `c ⊙ₗ G n ⟶ G (c ⊙ₗ n)` of a right adjoint `G` of a module functor `F`:
the morphism corresponding under the adjunction to
`F (c ⊙ₗ G n) ⟶ c ⊙ₗ F (G n) ⟶ c ⊙ₗ n`, the structure map of `F` followed by the counit. -/
noncomputable def mate (c : C) (n : N) : c ⊙ₗ G.obj n ⟶ G.obj (c ⊙ₗ n) :=
  adj.homEquiv _ _ (δₗ F c (G.obj n) ≫ c ⊴ₗ adj.counit.app n)

theorem mate_naturality_left {c c' : C} (f : c ⟶ c') (n : N) :
    f ⊵ₗ G.obj n ≫ mate adj c' n = mate adj c n ≫ G.map (f ⊵ₗ n) :=
  (adj.homEquiv _ _).symm.injective (by
    rw [homEquiv_naturality_right_symm, homEquiv_naturality_left_symm]
    simp only [mate, Equiv.symm_apply_apply, Category.assoc, δₗ_naturality_left_assoc,
      action_exchange])

theorem mate_naturality_right (c : C) {n n' : N} (g : n ⟶ n') :
    c ⊴ₗ G.map g ≫ mate adj c n' = mate adj c n ≫ G.map (c ⊴ₗ g) :=
  (adj.homEquiv _ _).symm.injective (by
    rw [homEquiv_naturality_right_symm, homEquiv_naturality_left_symm]
    simp only [mate, Equiv.symm_apply_apply, Category.assoc, δₗ_naturality_right_assoc]
    simp only [← actionHomRight_comp, counit_naturality])

theorem mate_associativity (c c' : C) (n : N) :
    mate adj (c ⊗ c') n ≫ G.map (αₗ c c' n).hom =
      (αₗ c c' (G.obj n)).hom ≫ c ⊴ₗ mate adj c' n ≫ mate adj c (c' ⊙ₗ n) :=
  (adj.homEquiv _ _).symm.injective (by
    have key : F.map (mate adj c' n) ≫ adj.counit.app (c' ⊙ₗ n) =
        δₗ F c' (G.obj n) ≫ c' ⊴ₗ adj.counit.app n :=
      (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
    rw [homEquiv_naturality_right_symm]
    simp only [mate, homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
      Category.assoc, δₗ_naturality_right_assoc]
    rw [← actionHomRight_comp, ← mate, key, actionHomRight_comp,
      tensor_actionHomRight_assoc, Iso.inv_hom_id, Category.comp_id, δₗ_associativity_assoc])

theorem mate_unitality (n : N) :
    (λₗ (G.obj n)).hom = mate adj (𝟙_ C) n ≫ G.map (λₗ n).hom :=
  (adj.homEquiv _ _).symm.injective (by
    rw [homEquiv_naturality_right_symm, mate, Equiv.symm_apply_apply, homEquiv_counit,
      Category.assoc, ← actionUnitIso_hom_naturality, δₗ_unitality_hom_assoc])

end rightAdjointLeftLinear

end Adjunction

namespace MonoidalCategory.MonoidalLeftAction

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] [HasInternalHom C M]

/-- The canonical maps `c ⊗ Hom(m, n) ⟶ Hom(m, c ⊙ₗ n)`, which make `Hom(m, -)` a lax module
functor: they correspond to the associator followed by `c` acting on the evaluation. -/
noncomputable instance internalHomFunctorLaxLeftLinear (m : M) :
    (internalHomFunctor C m).LaxLeftLinear C :=
  letI : (actionRight C m).OplaxLeftLinear C := (actionRightLeftLinear M m).toOplaxLeftLinear
  { μₗ := Adjunction.rightAdjointLeftLinear.mate (internalHomAdjunction C m)
    μₗ_naturality_left :=
      Adjunction.rightAdjointLeftLinear.mate_naturality_left (internalHomAdjunction C m)
    μₗ_naturality_right :=
      Adjunction.rightAdjointLeftLinear.mate_naturality_right (internalHomAdjunction C m)
    μₗ_associativity :=
      Adjunction.rightAdjointLeftLinear.mate_associativity (internalHomAdjunction C m)
    μₗ_unitality := Adjunction.rightAdjointLeftLinear.mate_unitality (internalHomAdjunction C m) }

/-- The canonical maps `c ⊗ Hom(m, n) ⟶ Hom(m, c ⊙ₗ n)` are maps of right `Hom(m, m)`-modules
and make `n ↦ Hom(m, n)` a lax module functor into right modules. -/
noncomputable instance internalHomModFunctorLaxLeftLinear (m : M) :
    (internalHomModFunctor C m).LaxLeftLinear C where
  μₗ c n := RightMod.homMk (μₗ (internalHomFunctor C m) c n)
    ((Category.assoc _ _ _).trans (lineator_act C m n c _ (homEquiv_ev C _)))
  μₗ_naturality_left f n := Mod.hom_ext _ _ (μₗ_naturality_left (internalHomFunctor C m) f n)
  μₗ_naturality_right c _ _ g :=
    Mod.hom_ext _ _ (μₗ_naturality_right (internalHomFunctor C m) c g)
  μₗ_associativity c c' n :=
    Mod.hom_ext _ _ (μₗ_associativity (internalHomFunctor C m) c c' n)
  μₗ_unitality n := Mod.hom_ext _ _ (μₗ_unitality (internalHomFunctor C m) (C := C) n)

end MonoidalCategory.MonoidalLeftAction

end CategoryTheory
