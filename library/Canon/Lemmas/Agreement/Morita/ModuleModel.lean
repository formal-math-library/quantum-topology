/-
A model of a module category on a chosen family of objects.
-/
import Canon.Lemmas.TensorCat.MoritaCentre.Bridge
import Canon.Lemmas.TensorCat.MoritaUniverse
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.OppositeDualCategory

/-!
# Models of module categories with objects in any universe

An action of a monoidal category `C` on a category `M` passes to the category induced by a family
of objects of `M` that meets every isomorphism class. Hence a Morita equivalence of fusion
categories is given by an indecomposable finite semisimple module category whose objects lie in
whichever universe is wanted.

* `RefAgreement.familyAction`, `RefAgreement.familyLeftLinear`: the action on the induced category
  and the module structure of its functor to `M`.
* `RefAgreement.isMoritaEquivalent_of_isTensorEquivalent_oppositeDualCat`: a semisimple module
  category in any universes with the required dual category gives a Morita equivalence.
* `RefAgreement.exists_of_isMoritaEquivalent_universe`: the module category of a Morita
  equivalence with objects in any universe.
-/

universe w v₁ u₁ v₂ u₂ u₃ v₄ u₄

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace RefAgreement

section Family

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₄} [Category.{v₄} M] [MonoidalLeftAction C M] {T : Type u₃} {g : T → M}
  {act : C → T → T}

/-- The associativity isomorphism of the action on the category induced by a family. -/
@[simps]
def familyAssocIso (j : ∀ c t, g (act c t) ≅ c ⊙ₗ g t) (c c' : C) (x : T) :
    g (act (c ⊗ c') x) ≅ g (act c (act c' x)) where
  hom := (j (c ⊗ c') x).hom ≫ (αₗ c c' (g x)).hom ≫ c ⊴ₗ (j c' x).inv ≫ (j c (act c' x)).inv
  inv := (j c (act c' x)).hom ≫ c ⊴ₗ (j c' x).hom ≫ (αₗ c c' (g x)).inv ≫ (j (c ⊗ c') x).inv

/-- The action of `C` on the category induced by a family `g` of objects of `M`, when `act c t`
indexes an object isomorphic to `c ⊙ₗ g t`: morphisms act as in `M`, through these
isomorphisms. -/
@[instance_reducible]
def familyAction (j : ∀ c t, g (act c t) ≅ c ⊙ₗ g t) :
    MonoidalLeftAction C (InducedCategory M g) where
  actionObj c x := act c x
  actionHomLeft {c c'} f x := InducedCategory.homMk ((j c x).hom ≫ f ⊵ₗ g x ≫ (j c' x).inv)
  actionHomRight c {x y} f := InducedCategory.homMk ((j c x).hom ≫ c ⊴ₗ f.hom ≫ (j c y).inv)
  actionHom {c c' x y} f h :=
    InducedCategory.homMk ((j c x).hom ≫ (f ⊙ₗₘ h.hom) ≫ (j c' y).inv)
  actionAssocIso c c' x := InducedCategory.isoMk (familyAssocIso j c c' x)
  actionUnitIso x := InducedCategory.isoMk (j (𝟙_ C) x ≪≫ λₗ (g x))
  actionHom_def f h := by ext; simp [actionHom_def]
  actionHomRight_id c x := by ext; simp
  id_actionHomLeft c x := by ext; simp
  actionHom_comp f₁ f₂ h₁ h₂ := by ext; simp [actionHom_comp]
  actionAssocIso_hom_naturality f f' h := by
    ext; simp [actionHom_def, action_exchange_assoc, MonoidalCategory.tensorHom_def]
  actionUnitIso_hom_naturality h := by ext; simp
  whiskerLeft_actionHomLeft c {_ _} f x := by ext; simp
  whiskerRight_actionHomLeft c f x := by ext; simp [action_exchange_assoc]
  associator_actionHom c₁ c₂ c₃ x := by ext; simp
  leftUnitor_actionHom c x := by ext; simp
  rightUnitor_actionHom c x := by ext; simp

/-- With the action `RefAgreement.familyAction` the functor from the induced category to `M` is a
module functor, whose structure morphisms are the given isomorphisms. -/
@[instance_reducible]
def familyLeftLinear (j : ∀ c t, g (act c t) ≅ c ⊙ₗ g t) :
    letI := familyAction j
    (inducedFunctor g).LeftLinear C :=
  letI := familyAction j
  { μₗ := fun c (x : T) => ((j c x).inv : c ⊙ₗ g x ⟶ g (act c x))
    δₗ := fun c (x : T) => ((j c x).hom : g (act c x) ⟶ c ⊙ₗ g x)
    μₗ_naturality_left := fun {c c'} f (x : T) => by
      change f ⊵ₗ g x ≫ (j c' x).inv =
        (j c x).inv ≫ (j c x).hom ≫ f ⊵ₗ g x ≫ (j c' x).inv
      simp
    μₗ_naturality_right := fun c {x y} h => by
      change c ⊴ₗ h.hom ≫ (j c y).inv =
        (j c x).inv ≫ (j c x).hom ≫ c ⊴ₗ h.hom ≫ (j c y).inv
      simp
    μₗ_associativity := fun c c' (x : T) => by
      change (j (c ⊗ c') x).inv ≫ (familyAssocIso j c c' x).hom =
        (αₗ c c' (g x)).hom ≫ c ⊴ₗ (j c' x).inv ≫ (j c (act c' x)).inv
      simp
    μₗ_unitality := fun (x : T) => by
      change (λₗ (g x)).hom = (j (𝟙_ C) x).inv ≫ (j (𝟙_ C) x).hom ≫ (λₗ (g x)).hom
      simp
    δₗ_naturality_left := fun {c c'} f (x : T) => by
      change ((j c x).hom ≫ f ⊵ₗ g x ≫ (j c' x).inv) ≫ (j c' x).hom = (j c x).hom ≫ f ⊵ₗ g x
      simp
    δₗ_naturality_right := fun c {x y} h => by
      change ((j c x).hom ≫ c ⊴ₗ h.hom ≫ (j c y).inv) ≫ (j c y).hom = (j c x).hom ≫ c ⊴ₗ h.hom
      simp
    δₗ_associativity := fun c c' (x : T) => by
      change (j (c ⊗ c') x).hom ≫ (αₗ c c' (g x)).hom =
        (familyAssocIso j c c' x).hom ≫ (j c (act c' x)).hom ≫ c ⊴ₗ (j c' x).hom
      simp
    δₗ_unitality_inv := fun (x : T) => by
      change (λₗ (g x)).inv = ((λₗ (g x)).inv ≫ (j (𝟙_ C) x).inv) ≫ (j (𝟙_ C) x).hom
      simp
    μₗ_comp_δₗ := fun c x => Iso.inv_hom_id _
    δₗ_comp_μₗ := fun c x => Iso.hom_inv_id _ }

end Family

open TensorCat

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

omit [IsFusion k C] in
/-- A module category whose dual category, with the opposite tensor product, is a tensor category
is indecomposable. -/
theorem isIndecomposableModuleCategory_of_isTensor (M : Type u₄) [Category.{v₄} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] [IsExactModuleCategory k C M]
    [IsTensor k (ModuleEnd k C M)ᴹᵒᵖ] : IsIndecomposableModuleCategory C M := by
  let _ := IsLocallyFinite.toAbelian k M
  have hunit := Ostrik.bijective_algebraMap_end_unit_moduleEnd k (C := C) (M := M)
  refine MoritaCentre.isIndecomposableModuleCategory_of_bijective (k := k) (fun hall => ?_)
    fun ν hnat hν => ?_
  · refine one_ne_zero (α := k) (hunit.1 ?_)
    refine ModuleEnd.hom_ext fun n => ?_
    exact (hall n).eq_of_src _ _
  · obtain ⟨a, ha⟩ := hunit.2 (⟨⟨ν, fun _ _ f => hnat f⟩, fun c n =>
      (Category.id_comp _).trans ((hν c n).symm.trans (Category.comp_id _).symm)⟩ :
      End (𝟙_ (ModuleEnd k C M)))
    refine ⟨a, fun n => ?_⟩
    have h1 := congrArg (fun f : End (𝟙_ (ModuleEnd k C M)) => (ModuleEnd.natTrans f).app n) ha
    rw [Algebra.algebraMap_eq_smul_one] at h1
    exact h1.symm

/-- The module category of a Morita equivalence of fusion categories may be taken indecomposable,
finite semisimple, and with objects in any given universe. -/
theorem exists_of_isMoritaEquivalent_universe (h : IsMoritaEquivalent k C D) :
    ∃ (M : Type u₃) (_ : Category.{v₁} M) (_ : Preadditive M) (_ : Linear k M)
      (_ : MonoidalLeftAction C M) (_ : IsModuleCategory k C M),
      IsFiniteAbelian k M ∧ TensorCat.IsSemisimple M ∧ IsIndecomposableModuleCategory C M ∧
        IsTensorEquivalent k D (oppositeDualCat k C M) := by
  obtain ⟨-, hD, M₀, _, _, _, _, _, he⟩ := h
  have : IsTensor k (ModuleEnd k C M₀)ᴹᵒᵖ := he.isTensor_iff.1 hD
  have hss₀ : TensorCat.IsSemisimple M₀ := Ostrik.isSemisimple_of_isExactModuleCategory k C M₀
  have hfin₀ : IsFiniteAbelian k M₀ := IsExactModuleCategory.isFiniteAbelian (C := C) M₀
  obtain ⟨T, g, hg⟩ := exists_family_forall_exists_iso.{w, v₁, u₃, u₁} k M₀ hss₀ hfin₀
  choose act hact using fun (c : C) (t : T) => hg (c ⊙ₗ g t)
  let j : ∀ c t, g (act c t) ≅ c ⊙ₗ g t := fun c t => (hact c t).some.symm
  let _ := familyAction j
  let F : InducedCategory M₀ g ⥤ M₀ := inducedFunctor _
  have : F.EssSurj := ⟨fun X => (hg X).imp fun _ h => ⟨h.some.symm⟩⟩
  have : F.IsEquivalence := { }
  have : F.LeftLinear C := familyLeftLinear j
  have : IsExactModuleCategory k C (InducedCategory M₀ g) :=
    IsExactModuleCategory.of_equivalence F
  have hDM : IsTensorEquivalent k D (ModuleEnd k C (InducedCategory M₀ g))ᴹᵒᵖ :=
    he.trans (isTensorEquivalent_mop_moduleEnd_of_equivalence F)
  have : IsTensor k (ModuleEnd k C (InducedCategory M₀ g))ᴹᵒᵖ := hDM.isTensor_iff.1 hD
  exact ⟨InducedCategory M₀ g, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, IsExactModuleCategory.isFiniteAbelian (C := C) _,
    Ostrik.isSemisimple_of_isExactModuleCategory k C _,
    isIndecomposableModuleCategory_of_isTensor (k := k) _, hDM⟩

/-- Fusion categories `C` and `D` are Morita equivalent when `D` is the dual, with the opposite
composition, of a semisimple module category over `C` with objects and morphisms in any
universes. -/
theorem isMoritaEquivalent_of_isTensorEquivalent_oppositeDualCat [IsFusion k D]
    {M : Type u₄} [Category.{v₄} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [IsModuleCategory k C M] [TensorCat.IsSemisimple M]
    (h : IsTensorEquivalent k D (oppositeDualCat k C M)) : IsMoritaEquivalent k C D :=
  have := isExactModuleCategory_of_isSemisimple k C M
  IsMoritaEquivalent.of_isExactModuleCategory_of_isFusion inferInstance M h

end RefAgreement
