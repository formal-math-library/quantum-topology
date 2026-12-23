import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Rigid
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Sanity
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe v₁ u₁ v₂ u₂

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction Functor.LaxLeftLinear

namespace MonoidalCategory.MonoidalLeftAction

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] [HasInternalHom C M]

/-- The inverse lineator `Hom(m, c ⊗ n) ⟶ c ⊗ Hom(m, n)` is the mate, under the duality of `c`, of
`cᘁ ⊗ Hom(m, c ⊗ n) ⟶ Hom(m, cᘁ ⊗ c ⊗ n) ⟶ Hom(m, n)`: the lax lineator at `cᘁ` followed by the
evaluation of `c`. -/
theorem tensorLeftHomEquiv_symm_internalHomLineatorInv (m : M) (c : C) [HasRightDual c] (n : M) :
    (tensorLeftHomEquiv ((internalHomFunctor C m).obj (c ⊙ₗ n)) c cᘁ
        ((internalHomFunctor C m).obj n)).symm (internalHomLineatorInv C m c n) =
      μₗ (internalHomFunctor C m) cᘁ (c ⊙ₗ n) ≫
        (internalHomFunctor C m).map ((αₗ cᘁ c n).inv ≫ ε_ c cᘁ ⊵ₗ n ≫ (λₗ n).hom) := by
  rw [internalHomLineatorInv_eq_tensorLeftHomEquiv, Equiv.symm_apply_apply]

/-- Maps into `Hom(m, n)` with the same transpose `f ⊵ₗ m ≫ ev` are equal: the universal property
of the internal Hom. -/
theorem internalHom_hom_ext_ev {X : C} {m n : M} {f g : X ⟶ (internalHomFunctor C m).obj n}
    (h : f ⊵ₗ m ≫ internalHomEv C m n = g ⊵ₗ m ≫ internalHomEv C m n) : f = g :=
  ((internalHomAdjunction C m).homEquiv X n).symm.injective
    (((internalHomAdjunction C m).homEquiv_counit X n f).trans
      (h.trans ((internalHomAdjunction C m).homEquiv_counit X n g).symm))

section Strong

open scoped RightMod

variable [RightRigidCategory C]

/-- The lineator `c ⊗ Hom(m, n) ⟶ Hom(m, c ⊗ n)` of the module functor `N ↦ Hom(m, N)` is the
canonical map of internal Homs: its transpose is `(c ⊗ Hom(m, n)) ⊗ m ≅ c ⊗ (Hom(m, n) ⊗ m)`
followed by the evaluation of `Hom(m, n)`. -/
theorem internalHomFunctorLeftLinear_μₗ_ev (m : M) (c : C) (n : M) :
    (internalHomFunctorLeftLinear C m).μₗ c n ⊵ₗ m ≫ internalHomEv C m (c ⊙ₗ n) =
      (αₗ c ((internalHomFunctor C m).obj n) m).hom ≫ c ⊴ₗ internalHomEv C m n :=
  internalHomFunctor_μₗ_ev C m c n

/-- It is the only map with that transpose. -/
theorem internalHomFunctorLeftLinear_μₗ_unique (m : M) (c : C) (n : M)
    (f : c ⊗ (internalHomFunctor C m).obj n ⟶ (internalHomFunctor C m).obj (c ⊙ₗ n))
    (hf : f ⊵ₗ m ≫ internalHomEv C m (c ⊙ₗ n) =
      (αₗ c ((internalHomFunctor C m).obj n) m).hom ≫ c ⊴ₗ internalHomEv C m n) :
    f = (internalHomFunctorLeftLinear C m).μₗ c n :=
  internalHom_hom_ext_ev C (hf.trans (internalHomFunctorLeftLinear_μₗ_ev C m c n).symm)

/-- The lineator of the module functor `N ↦ Hom(m, N)` is an isomorphism
`c ⊗ Hom(m, n) ≅ Hom(m, c ⊗ n)`. -/
theorem isIso_internalHomFunctorLeftLinear_μₗ (m : M) (c : C) (n : M) :
    IsIso ((internalHomFunctorLeftLinear C m).μₗ c n) :=
  ⟨internalHomLineatorInv C m c n, μₗ_comp_internalHomLineatorInv C m c n,
    internalHomLineatorInv_comp_μₗ C m c n⟩

/-- The inverse lineator `Hom(m, c ⊗ n) ⟶ c ⊗ Hom(m, n)` through evaluation: followed by
`(c ⊗ Hom(m, n)) ⊗ m ≅ c ⊗ (Hom(m, n) ⊗ m)` and the evaluation of `Hom(m, n)`, it is the
evaluation of `Hom(m, c ⊗ n)`. -/
theorem internalHomFunctorLeftLinear_δₗ_ev (m : M) (c : C) (n : M) :
    (internalHomFunctorLeftLinear C m).δₗ c n ⊵ₗ m ≫
        (αₗ c ((internalHomFunctor C m).obj n) m).hom ≫ c ⊴ₗ internalHomEv C m n =
      internalHomEv C m (c ⊙ₗ n) := by
  rw [← internalHomFunctorLeftLinear_μₗ_ev, ← comp_actionHomLeft_assoc]
  erw [internalHomLineatorInv_comp_μₗ C m c n]
  rw [id_actionHomLeft, Category.id_comp]

/-- It is the only map with that property. -/
theorem internalHomFunctorLeftLinear_δₗ_unique (m : M) (c : C) (n : M)
    (g : (internalHomFunctor C m).obj (c ⊙ₗ n) ⟶ c ⊗ (internalHomFunctor C m).obj n)
    (hg : g ⊵ₗ m ≫ (αₗ c ((internalHomFunctor C m).obj n) m).hom ≫ c ⊴ₗ internalHomEv C m n =
      internalHomEv C m (c ⊙ₗ n)) :
    g = (internalHomFunctorLeftLinear C m).δₗ c n := by
  have h1 : g ≫ (internalHomFunctorLeftLinear C m).μₗ c n = 𝟙 _ := by
    apply internalHom_hom_ext_ev C
    rw [comp_actionHomLeft_assoc, internalHomFunctorLeftLinear_μₗ_ev, hg, id_actionHomLeft,
      Category.id_comp]
  have h2 : (internalHomFunctorLeftLinear C m).μₗ c n ≫ (internalHomFunctorLeftLinear C m).δₗ c n =
      𝟙 _ := μₗ_comp_internalHomLineatorInv C m c n
  rw [← Category.id_comp ((internalHomFunctorLeftLinear C m).δₗ c n), ← h1, Category.assoc]
  erw [h2]
  exact (Category.comp_id g).symm

/-- The functor `N ↦ Hom(m, N)` is a strong `C`-module functor: `c ⊗ Hom(m, n) ≅ Hom(m, c ⊗ n)`,
by the lineator. -/
theorem exists_iso_internalHomFunctor_act (m : M) (c : C) (n : M) :
    ∃ e : c ⊗ (internalHomFunctor C m).obj n ≅ (internalHomFunctor C m).obj (c ⊙ₗ n),
      e.hom = μₗ (internalHomFunctor C m) c n ∧ e.inv = internalHomLineatorInv C m c n :=
  letI := internalHomFunctorLeftLinear C m
  ⟨Functor.LeftLinear.μₗIso (internalHomFunctor C m) c n, rfl, rfl⟩

/-- The lineator of the functor `N ↦ Hom(m, N)` to right `Hom(m, m)`-modules has, on underlying
objects, the canonical map of internal Homs: its transpose is the associator followed by the
evaluation of `Hom(m, n)`. -/
theorem internalHomModFunctorLeftLinear_μₗ_hom_ev (m : M) (c : C) (n : M) :
    ((internalHomModFunctorLeftLinear C m).μₗ c n).hom ⊵ₗ m ≫ internalHomEv C m (c ⊙ₗ n) =
      (αₗ c ((internalHomFunctor C m).obj n) m).hom ≫ c ⊴ₗ internalHomEv C m n :=
  internalHomFunctor_μₗ_ev C m c n

/-- Its inverse lineator, on underlying objects and through evaluation: followed by the
associator and the evaluation of `Hom(m, n)`, it is the evaluation of `Hom(m, c ⊗ n)`. -/
theorem internalHomModFunctorLeftLinear_δₗ_hom_ev (m : M) (c : C) (n : M) :
    ((internalHomModFunctorLeftLinear C m).δₗ c n).hom ⊵ₗ m ≫
        (αₗ c ((internalHomFunctor C m).obj n) m).hom ≫ c ⊴ₗ internalHomEv C m n =
      internalHomEv C m (c ⊙ₗ n) :=
  internalHomFunctorLeftLinear_δₗ_ev C m c n

/-- The inverse lineator is compatible with the right `Hom(m, m)`-module structures, which are
composition of internal Homs, on `c ⊗ Hom(m, n)` in the right factor: composing and then applying
it is applying it and then composing inside `c ⊗ -`. -/
theorem internalHomModFunctorLeftLinear_δₗ_hom_comp (m : M) (c : C) (n : M) :
    internalHomMul C m m (c ⊙ₗ n) ≫ ((internalHomModFunctorLeftLinear C m).δₗ c n).hom =
      ((internalHomModFunctorLeftLinear C m).δₗ c n).hom ▷ (internalHomFunctor C m).obj m ≫
        (α_ c ((internalHomFunctor C m).obj n) ((internalHomFunctor C m).obj m)).hom ≫
          c ◁ internalHomMul C m m n :=
  internalHomLineatorInv_act C m c n

/-- So is the lineator. -/
theorem internalHomModFunctorLeftLinear_μₗ_hom_comp (m : M) (c : C) (n : M) :
    (α_ c ((internalHomFunctor C m).obj n) ((internalHomFunctor C m).obj m)).hom ≫
        c ◁ internalHomMul C m m n ≫ ((internalHomModFunctorLeftLinear C m).μₗ c n).hom =
      ((internalHomModFunctorLeftLinear C m).μₗ c n).hom ▷ (internalHomFunctor C m).obj m ≫
        internalHomMul C m m (c ⊙ₗ n) :=
  (Category.assoc _ _ _).symm.trans
    (RightMod.act_hom ((internalHomModFunctorLeftLinear C m).μₗ c n))

/-- The functor `N ↦ Hom(m, N)` to right `Hom(m, m)`-modules is a strong `C`-module functor:
`c ⊗ Hom(m, n) ≅ Hom(m, c ⊗ n)` as right `Hom(m, m)`-modules. -/
theorem nonempty_iso_internalHomModFunctor_act (m : M) (c : C) (n : M) :
    Nonempty (c ⊙ₗ (internalHomModFunctor C m).obj n ≅
      (internalHomModFunctor C m).obj (c ⊙ₗ n)) :=
  letI := internalHomModFunctorLeftLinear C m
  ⟨Functor.LeftLinear.μₗIso (internalHomModFunctor C m) c n⟩

end Strong

section Regular

open scoped RightMod

variable {C} [RightRigidCategory C]

/-- The counit of `(- ⊗ m) ⊣ (- ⊗ mᘁ)` is `(n ⊗ mᘁ) ⊗ m ≅ n ⊗ (mᘁ ⊗ m) ⟶ n ⊗ 𝟙 ≅ n`, the
evaluation of the dual. -/
theorem regularAdjunction_counit_app (m n : C) :
    (regularAdjunction m).counit.app n = (α_ n mᘁ m).hom ≫ n ◁ ε_ m mᘁ ≫ (ρ_ n).hom := by
  change (Functor.whiskerLeft _ (Iso.refl (tensorRight m)).inv ≫
    (tensorRightAdjunction m mᘁ).counit).app n = _
  simp [tensorRightAdjunction, tensorRightHomEquiv, Adjunction.mkOfHomEquiv_counit_app]

/-- The comparison `Hom(m, n) ≅ n ⊗ mᘁ` of the two right adjoints of `- ⊗ m`, for a right rigid
category acting on itself. -/
noncomputable def internalHomRegularIso (m n : C) : (internalHomFunctor C m).obj n ≅ n ⊗ mᘁ :=
  (Adjunction.rightAdjointUniq (internalHomAdjunction C m) (regularAdjunction m)).app n

/-- It carries the evaluation of `Hom(m, n)` to that of the dual. -/
theorem internalHomRegularIso_ev (m n : C) :
    (internalHomRegularIso m n).hom ▷ m ≫ (α_ n mᘁ m).hom ≫ n ◁ ε_ m mᘁ ≫ (ρ_ n).hom =
      internalHomEv C m n := by
  have h := Adjunction.rightAdjointUniq_hom_app_counit (internalHomAdjunction C m)
    (regularAdjunction m) n
  rw [regularAdjunction_counit_app] at h
  exact h

/-- Under it the lineator is the associator. -/
theorem μₗ_comp_internalHomRegularIso (m c n : C) :
    μₗ (internalHomFunctor C m) c n ≫ (internalHomRegularIso m (c ⊗ n)).hom =
      c ◁ (internalHomRegularIso m n).hom ≫ (α_ c n mᘁ).inv := by
  apply ((regularAdjunction m).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, regularAdjunction_counit_app]
  change (μₗ (internalHomFunctor C m) c n ≫ (internalHomRegularIso m (c ⊗ n)).hom) ▷ m ≫ _ =
    (c ◁ (internalHomRegularIso m n).hom ≫ (α_ c n mᘁ).inv) ▷ m ≫ _
  rw [comp_whiskerRight, Category.assoc, internalHomRegularIso_ev]
  have h1 : μₗ (internalHomFunctor C m) c n ▷ m ≫ internalHomEv C m (c ⊗ n) =
      (α_ c ((internalHomFunctor C m).obj n) m).hom ≫ c ◁ internalHomEv C m n :=
    internalHomFunctor_μₗ_ev C m c n
  rw [h1, ← internalHomRegularIso_ev]
  monoidal

/-- Value on the regular module category of a right rigid category `C` (`C` acting on itself by
`⊗`): there are isomorphisms `Hom(m, n) ≅ n ⊗ mᘁ` carrying the evaluation of the internal Hom to
the evaluation of the dual, and under them the lineator of `N ↦ Hom(m, N)` is the associator
`c ⊗ (n ⊗ mᘁ) ≅ (c ⊗ n) ⊗ mᘁ` and its inverse lineator the associator the other way. -/
theorem exists_iso_internalHomFunctorLeftLinear_regular (m : C) :
    ∃ e : ∀ n : C, (internalHomFunctor C m).obj n ≅ n ⊗ mᘁ,
      (∀ n, (e n).hom ▷ m ≫ (α_ n mᘁ m).hom ≫ n ◁ ε_ m mᘁ ≫ (ρ_ n).hom = internalHomEv C m n) ∧
      (∀ c n, (internalHomFunctorLeftLinear C m).μₗ c n ≫ (e (c ⊗ n)).hom =
        c ◁ (e n).hom ≫ (α_ c n mᘁ).inv) ∧
      ∀ c n, (internalHomFunctorLeftLinear C m).δₗ c n =
        (e (c ⊗ n)).hom ≫ (α_ c n mᘁ).hom ≫ c ◁ (e n).inv := by
  refine ⟨internalHomRegularIso m, internalHomRegularIso_ev m,
    μₗ_comp_internalHomRegularIso m, fun c n => ?_⟩
  have h := μₗ_comp_internalHomRegularIso m c n
  have h2 : (internalHomRegularIso m (c ⊗ n)).hom =
      internalHomLineatorInv C m c n ≫ c ◁ (internalHomRegularIso m n).hom ≫ (α_ c n mᘁ).inv := by
    rw [← h, ← Category.assoc]
    erw [internalHomLineatorInv_comp_μₗ C m c n]
    exact (Category.id_comp _).symm
  change internalHomLineatorInv C m c n = _
  rw [h2]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The same value for the functor to right `Hom(m, m)`-modules, on underlying objects: under
`Hom(m, n) ≅ n ⊗ mᘁ` its inverse lineator is the associator
`(c ⊗ n) ⊗ mᘁ ≅ c ⊗ (n ⊗ mᘁ)`. -/
theorem exists_iso_internalHomModFunctorLeftLinear_regular (m : C) :
    ∃ e : ∀ n : C, (internalHomFunctor C m).obj n ≅ n ⊗ mᘁ,
      (∀ n, (e n).hom ▷ m ≫ (α_ n mᘁ m).hom ≫ n ◁ ε_ m mᘁ ≫ (ρ_ n).hom = internalHomEv C m n) ∧
      ∀ c n, ((internalHomModFunctorLeftLinear C m).δₗ c n).hom =
        (e (c ⊗ n)).hom ≫ (α_ c n mᘁ).hom ≫ c ◁ (e n).inv := by
  obtain ⟨e, h1, -, h3⟩ := exists_iso_internalHomFunctorLeftLinear_regular m
  exact ⟨e, h1, h3⟩

end Regular

/-- The source's kind of example, the tensor category `Vec_ℚ` of finite-dimensional rational
vector spaces acting on itself by `⊗`: with `Hom(m, n) ≅ n ⊗ m*` carrying evaluation to
evaluation, the isomorphism `Hom(m, c ⊗ n) ≅ c ⊗ Hom(m, n)` of the module functor structure is
the associator `(c ⊗ n) ⊗ m* ≅ c ⊗ (n ⊗ m*)`. -/
theorem exists_iso_internalHomFunctorLeftLinear_vec (m : FGModuleCat ℚ) :
    ∃ e : ∀ n : FGModuleCat ℚ, (internalHomFunctor (FGModuleCat ℚ) m).obj n ≅ n ⊗ mᘁ,
      (∀ n, (e n).hom ▷ m ≫ (α_ n mᘁ m).hom ≫ n ◁ ε_ m mᘁ ≫ (ρ_ n).hom =
        internalHomEv (FGModuleCat ℚ) m n) ∧
      ∀ c n, (internalHomFunctorLeftLinear (FGModuleCat ℚ) m).δₗ c n =
        (e (c ⊗ n)).hom ≫ (α_ c n mᘁ).hom ≫ c ◁ (e n).inv := by
  obtain ⟨e, h1, -, h3⟩ := exists_iso_internalHomFunctorLeftLinear_regular m
  exact ⟨e, h1, h3⟩

/-- In the regular module category of `Vec_ℚ` (finite-dimensional rational vector spaces acting
on themselves by `⊗`), `Hom(m, c ⊗ n) ≅ c ⊗ Hom(m, n)` for all `m`, `c`, `n`. -/
theorem nonempty_iso_internalHomFunctor_vec (m c n : FGModuleCat ℚ) :
    Nonempty ((internalHomFunctor (FGModuleCat ℚ) m).obj (c ⊗ n) ≅
      c ⊗ (internalHomFunctor (FGModuleCat ℚ) m).obj n) :=
  ⟨{ hom := (internalHomFunctorLeftLinear (FGModuleCat ℚ) m).δₗ c n
     inv := (internalHomFunctorLeftLinear (FGModuleCat ℚ) m).μₗ c n
     hom_inv_id := internalHomLineatorInv_comp_μₗ (FGModuleCat ℚ) m c n
     inv_hom_id := μₗ_comp_internalHomLineatorInv (FGModuleCat ℚ) m c n }⟩

section NonRigid

attribute [local instance] hasInternalHom_type

/-- Duals are needed for the module functor structure. Over a right rigid category acting on
itself the lineator of `N ↦ Hom(m, N)` is an isomorphism `c ⊗ Hom(m, n) ≅ Hom(m, c ⊗ n)`. The
category of sets, acting on itself by the cartesian product, has internal Homs and no duals, and
there `Hom(∅, ∅ × n)` has an element while `∅ × Hom(∅, n)` is empty: for `m = c = ∅` there is no
isomorphism `Hom(m, c ⊗ n) ≅ c ⊗ Hom(m, n)` at all. -/
theorem isIso_internalHomFunctorLeftLinear_μₗ_regular_and_isEmpty_iso_type (n : Type u₁) :
    (∀ (C : Type (u₁ + 1)) [Category.{u₁} C] [MonoidalCategory C] [RightRigidCategory C]
        (m c n : C), IsIso ((internalHomFunctorLeftLinear C m).μₗ c n)) ∧
      IsEmpty ((internalHomFunctor (Type u₁) PEmpty.{u₁ + 1}).obj (PEmpty.{u₁ + 1} ⊗ n) ≅
        PEmpty.{u₁ + 1} ⊗ (internalHomFunctor (Type u₁) PEmpty.{u₁ + 1}).obj n) := by
  refine ⟨fun C _ _ _ m c n => isIso_internalHomFunctorLeftLinear_μₗ C m c n, ⟨fun e => ?_⟩⟩
  have f : PUnit.{u₁ + 1} ⊗ PEmpty.{u₁ + 1} ⟶ PEmpty.{u₁ + 1} ⊗ n :=
    ↾(fun p : PUnit.{u₁ + 1} × PEmpty.{u₁ + 1} => p.2.elim)
  have x := (internalHomAdjunction (Type u₁) PEmpty.{u₁ + 1}).homEquiv PUnit.{u₁ + 1}
    (PEmpty.{u₁ + 1} ⊗ n) f PUnit.unit
  exact (e.hom x).1.elim

end NonRigid

end MonoidalCategory.MonoidalLeftAction

end CategoryTheory
