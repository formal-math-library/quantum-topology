import Canon.CategoryTheory.Monoidal.Module.Category
import Canon.Models.RepZModTwoRat
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Tests for module functors and their morphisms

* `ModuleFunctor`: the structure isomorphisms `s_{c,m} = δₗ : F (c ⊙ₗ m) ⟶ c ⊙ₗ F m`, their
  naturality, pentagon and triangle; `F c ≅ c ⊗ F 𝟙` on the regular module category; the functors
  `- ⊙ₗ m`, among them `- ⊗ ℚ²` on finite dimensional rational vector spaces; a functor on
  `Rep_ℚ(ℤ/2)` that is not a module functor.
* `ModuleFunctor.Hom` and `ModuleFunctor.isoMk`: the compatibility in the source's form, identity
  and composition, the morphism `- ⊗ ℚ² ⟶ - ⊗ ℚ` given by the first projection, which is not
  invertible, and the isomorphisms of module functors.
-/

namespace CategoryTheory.ModuleFunctorCategorySanity

universe v₁ u₁ v₂ u₂ v₃ u₃

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear

/-! ### Module functors -/

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

/-- The structure morphism `s_{c,m} = δₗ : F (c ⊙ₗ m) ⟶ c ⊙ₗ F m` of a module functor is an
isomorphism, with inverse `μₗ`. -/
theorem δₗ_hom_inv (F : ModuleFunctor C M N) (c : C) (m : M) :
    δₗ F.toFunctor c m ≫ μₗ F.toFunctor c m = 𝟙 _ ∧
      μₗ F.toFunctor c m ≫ δₗ F.toFunctor c m = 𝟙 _ :=
  ⟨Functor.LeftLinear.δₗ_comp_μₗ _ _ _, Functor.LeftLinear.μₗ_comp_δₗ _ _ _⟩

/-- `s_{c,m}` is natural in `c` and in `m`. -/
theorem δₗ_natural (F : ModuleFunctor C M N) {c c' : C} (g : c ⟶ c') {m m' : M} (h : m ⟶ m') :
    F.toFunctor.map (g ⊵ₗ m) ≫ δₗ F.toFunctor c' m = δₗ F.toFunctor c m ≫ g ⊵ₗ F.toFunctor.obj m ∧
      F.toFunctor.map (c ⊴ₗ h) ≫ δₗ F.toFunctor c m' =
        δₗ F.toFunctor c m ≫ c ⊴ₗ F.toFunctor.map h :=
  ⟨δₗ_naturality_left F.toFunctor g m, δₗ_naturality_right F.toFunctor c h⟩

/-- The pentagon of a module functor: `s_{c ⊗ c', m}` followed by the associativity isomorphism
of `N` is `F` of the associativity isomorphism of `M`, then `s_{c, c' ⊙ₗ m}`, then
`c ⊙ₗ s_{c',m}`. -/
theorem δₗ_pentagon (F : ModuleFunctor C M N) (c c' : C) (m : M) :
    δₗ F.toFunctor (c ⊗ c') m ≫ (αₗ c c' (F.toFunctor.obj m)).hom =
      F.toFunctor.map (αₗ c c' m).hom ≫ δₗ F.toFunctor c (c' ⊙ₗ m) ≫ c ⊴ₗ δₗ F.toFunctor c' m :=
  δₗ_associativity F.toFunctor c c' m

/-- The triangle of a module functor: `s_{𝟙,m}` followed by the unit isomorphism of `N` is `F` of
the unit isomorphism of `M`. -/
theorem δₗ_triangle (F : ModuleFunctor C M N) (m : M) :
    δₗ F.toFunctor (𝟙_ C) m ≫ (λₗ (F.toFunctor.obj m)).hom = F.toFunctor.map (λₗ m).hom :=
  δₗ_unitality_hom F.toFunctor m

/-- A module endofunctor of the regular module category is given on objects by its value at the
unit: `F c ≅ c ⊗ F 𝟙`. -/
theorem nonempty_obj_iso (F : ModuleFunctor C C C) (c : C) :
    Nonempty (F.toFunctor.obj c ≅ c ⊗ F.toFunctor.obj (𝟙_ C)) :=
  ⟨F.toFunctor.mapIso (ρ_ c).symm ≪≫ (Functor.LeftLinear.μₗIso F.toFunctor c (𝟙_ C)).symm⟩

/-- Acting on a fixed object, `c ↦ c ⊙ₗ m`, as a module functor from the regular module category:
its structure isomorphism is the associativity isomorphism of the action. -/
def actOn (m : M) : ModuleFunctor C C M where
  toFunctor := actionRight C m

/-- The values of `actOn m`: `c ↦ c ⊙ₗ m` and `s_{c,c'} = α_{c,c',m}`. -/
theorem actOn_obj_δₗ (m : M) (c c' : C) :
    (actOn m).toFunctor.obj c = c ⊙ₗ m ∧
      δₗ (actOn (C := C) m).toFunctor c c' = (αₗ c c' m).hom :=
  ⟨rfl, rfl⟩

/-! ### Morphisms of module functors -/

/-- The condition on a morphism `ν : (F, s) ⟶ (G, t)` of module functors, in the source's form:
`t_{c,m} ∘ ν_{c ⊙ₗ m} = (c ⊙ₗ ν_m) ∘ s_{c,m}`. -/
theorem hom_comm {F G : ModuleFunctor C M N} (ν : ModuleFunctor.Hom F G) (c : C) (m : M) :
    ν.natTrans.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m = δₗ F.toFunctor c m ≫ c ⊴ₗ ν.natTrans.app m :=
  ν.comm c m

/-- Every natural transformation with this compatibility is a morphism of module functors, and a
morphism is determined by its natural transformation. -/
theorem exists_unique_hom {F G : ModuleFunctor C M N} (ν : F.toFunctor ⟶ G.toFunctor)
    (h : ∀ (c : C) (m : M),
      ν.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m = δₗ F.toFunctor c m ≫ c ⊴ₗ ν.app m) :
    ∃! α : ModuleFunctor.Hom F G, α.natTrans = ν :=
  ⟨⟨ν, h⟩, rfl, fun _ hα => ModuleFunctor.Hom.ext hα⟩

/-- In the category of module functors the identity is the identity transformation and morphisms
compose as natural transformations. -/
theorem natTrans_id_comp {F G H : ModuleFunctor C M N} (α : F ⟶ G) (β : G ⟶ H) :
    (𝟙 F : F ⟶ F).natTrans = 𝟙 F.toFunctor ∧ (α ≫ β).natTrans = α.natTrans ≫ β.natTrans :=
  ⟨rfl, rfl⟩

/-- A morphism between module endofunctors of the regular module category is determined by its
component at the unit object. -/
theorem hom_ext_unit {F G : ModuleFunctor C C C} (α β : ModuleFunctor.Hom F G)
    (h : α.natTrans.app (𝟙_ C) = β.natTrans.app (𝟙_ C)) : α = β := by
  refine ModuleFunctor.Hom.ext (NatTrans.ext (funext fun c => ?_))
  have h1 : α.natTrans.app (c ⊗ 𝟙_ C) = β.natTrans.app (c ⊗ 𝟙_ C) := by
    rw [← cancel_mono (δₗ G.toFunctor c (𝟙_ C))]
    exact (α.comm c (𝟙_ C)).trans ((congrArg (fun f => δₗ F.toFunctor c (𝟙_ C) ≫ c ◁ f) h).trans
      (β.comm c (𝟙_ C)).symm)
  have h2 : ∀ γ : ModuleFunctor.Hom F G, γ.natTrans.app c =
      F.toFunctor.map (ρ_ c).inv ≫ γ.natTrans.app (c ⊗ 𝟙_ C) ≫ G.toFunctor.map (ρ_ c).hom := by
    intro γ
    rw [← γ.natTrans.naturality, ← Functor.map_comp_assoc, Iso.inv_hom_id, Functor.map_id,
      Category.id_comp]
  rw [h2 α, h2 β, h1]

/-- The morphism `actOn m ⟶ actOn m'` of module functors given by a morphism `f : m ⟶ m'`, with
components `c ⊙ₗ f`. -/
def actOnMap {m m' : M} (f : m ⟶ m') : (actOn (C := C) m) ⟶ actOn m' where
  natTrans := (curriedAction C M).flip.map f
  comm c c' := by
    change (c ⊗ c') ⊴ₗ f ≫ (αₗ c c' m').hom = (αₗ c c' m).hom ≫ c ⊴ₗ c' ⊴ₗ f
    simp

/-- The components of `actOnMap f` are `c ⊙ₗ f`. -/
theorem actOnMap_app {m m' : M} (f : m ⟶ m') (c : C) :
    (actOnMap (C := C) f).natTrans.app c = c ⊴ₗ f :=
  rfl

/-! ### Isomorphisms of module functors -/

/-- `isoMk e h` is the isomorphism of module functors with natural isomorphism `e`. -/
theorem isoMk_natTrans {F G : ModuleFunctor C M N} (e : F.toFunctor ≅ G.toFunctor)
    (h : ∀ (c : C) (m : M),
      e.hom.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m = δₗ F.toFunctor c m ≫ c ⊴ₗ e.hom.app m) :
    (ModuleFunctor.isoMk e h).hom.natTrans = e.hom ∧
      (ModuleFunctor.isoMk e h).inv.natTrans = e.inv :=
  ⟨rfl, rfl⟩

/-- A morphism of module functors is an isomorphism exactly when its natural transformation is:
the inverse transformation is then compatible with the structure isomorphisms. -/
theorem isIso_iff_isIso_natTrans {F G : ModuleFunctor C M N} (α : F ⟶ G) :
    IsIso α ↔ IsIso α.natTrans := by
  constructor
  · intro hα
    refine ⟨⟨(inv α).natTrans, ?_, ?_⟩⟩
    · rw [← ModuleFunctor.comp_natTrans, IsIso.hom_inv_id, ModuleFunctor.id_natTrans]
    · rw [← ModuleFunctor.comp_natTrans, IsIso.inv_hom_id, ModuleFunctor.id_natTrans]
  · intro hα
    have h : α = (ModuleFunctor.isoMk (asIso α.natTrans) α.comm).hom := rfl
    rw [h]
    infer_instance

end General

/-! ### Finite dimensional rational vector spaces -/

section Vect

/-- The plane `ℚ²`, a finite dimensional rational vector space. -/
noncomputable abbrev plane : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- The line `ℚ`, a finite dimensional rational vector space. -/
noncomputable abbrev line : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ

/-- The first projection `ℚ² ⟶ ℚ`. -/
noncomputable def pr₁ : plane ⟶ line :=
  FGModuleCat.ofHom (LinearMap.proj 0)

/-- `- ⊗ ℚ²` is a module functor of the finite dimensional rational vector spaces over
themselves, with the associator as structure isomorphism. -/
theorem actOn_plane_obj_δₗ (X Y : FGModuleCat.{0} ℚ) :
    (actOn plane).toFunctor.obj X = X ⊗ plane ∧
      δₗ (actOn (C := FGModuleCat.{0} ℚ) plane).toFunctor X Y = (α_ X Y plane).hom :=
  ⟨rfl, rfl⟩

/-- The first projection gives a morphism `- ⊗ ℚ² ⟶ - ⊗ ℚ` of module functors, with components
`X ⊗ pr₁`. -/
theorem actOnMap_pr₁_app (X : FGModuleCat.{0} ℚ) :
    (actOnMap (C := FGModuleCat.{0} ℚ) pr₁).natTrans.app X = X ◁ pr₁ :=
  rfl

/-- The first projection `ℚ² ⟶ ℚ` is not an isomorphism: it sends `(0, 1)` to `0`. -/
theorem not_isIso_pr₁ : ¬ IsIso pr₁ := by
  intro h
  have hm : Mono ((forget₂ (FGModuleCat ℚ) (ModuleCat ℚ)).map pr₁) := inferInstance
  have hi : Function.Injective pr₁.hom.hom := (ModuleCat.mono_iff_injective _).1 hm
  have h0 : pr₁.hom.hom (Pi.single 1 1 : Fin 2 → ℚ) = pr₁.hom.hom (0 : Fin 2 → ℚ) := by
    show (Pi.single 1 1 : Fin 2 → ℚ) 0 = (0 : Fin 2 → ℚ) 0
    simp
  have h1 := congrFun (hi h0) 1
  simp at h1

/-- A morphism of module functors need not be invertible: the natural transformation of the
morphism `- ⊗ ℚ² ⟶ - ⊗ ℚ` given by the first projection is not an isomorphism (its component at
the unit object is the first projection, up to the unit isomorphisms). -/
theorem exists_hom_natTrans_not_isIso :
    ∃ (F G : ModuleFunctor (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ))
      (α : ModuleFunctor.Hom F G), ¬ IsIso α.natTrans := by
  refine ⟨actOn plane, actOn line, actOnMap pr₁, fun h => not_isIso_pr₁ ?_⟩
  have h1 : IsIso ((actOnMap (C := FGModuleCat.{0} ℚ) pr₁).natTrans.app (𝟙_ _)) := inferInstance
  rw [actOnMap_pr₁_app] at h1
  have h2 : pr₁ = (λ_ plane).inv ≫ (𝟙_ (FGModuleCat.{0} ℚ) ◁ pr₁) ≫ (λ_ line).hom := by
    rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [h2]
  have h3 : IsIso (𝟙_ (FGModuleCat.{0} ℚ) ◁ pr₁ ≫ (λ_ line).hom) :=
    IsIso.comp_isIso' h1 inferInstance
  exact IsIso.comp_isIso' inferInstance h3

/-- The identity functor of the finite dimensional rational vector spaces, a module functor of
the regular module category with identities as structure isomorphisms. -/
noncomputable def idVect :
    ModuleFunctor (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) where
  toFunctor := 𝟭 _

/-- Multiplication by `2` on a finite dimensional rational vector space, an automorphism with
inverse the multiplication by `1/2`. -/
noncomputable def scaleIso (X : FGModuleCat.{0} ℚ) : X ≅ X where
  hom := (2 : ℚ) • 𝟙 X
  inv := (2⁻¹ : ℚ) • 𝟙 X
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
    norm_num
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
    norm_num

/-- Multiplication by `2`, a natural automorphism of the identity functor. -/
noncomputable def twoIso : idVect.toFunctor ≅ idVect.toFunctor :=
  NatIso.ofComponents (fun X => scaleIso X) (fun {X Y} f => by
    show f ≫ ((2 : ℚ) • 𝟙 Y) = ((2 : ℚ) • 𝟙 X) ≫ f
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, Category.id_comp])

/-- Multiplication by `2` commutes with the structure isomorphisms of the identity functor. -/
theorem twoIso_comm (c m : FGModuleCat.{0} ℚ) :
    twoIso.hom.app (c ⊙ₗ m) ≫ δₗ idVect.toFunctor c m =
      δₗ idVect.toFunctor c m ≫ c ⊴ₗ twoIso.hom.app m := by
  show ((2 : ℚ) • 𝟙 (c ⊗ m)) ≫ 𝟙 (c ⊗ m) = 𝟙 (c ⊗ m) ≫ c ◁ ((2 : ℚ) • 𝟙 m)
  rw [Category.comp_id, Category.id_comp, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]

/-- The direction of `isoMk`: built from multiplication by `2`, its morphism has multiplication
by `2` as components, not multiplication by `1/2` (the components of its inverse). -/
theorem isoMk_twoIso_hom_app (X : FGModuleCat.{0} ℚ) :
    (ModuleFunctor.isoMk twoIso twoIso_comm).hom.natTrans.app X = (2 : ℚ) • 𝟙 X :=
  rfl

/-- On the line, the morphism of `isoMk` of multiplication by `2` sends `1` to `2` and its
inverse sends `1` to `1/2`. -/
theorem isoMk_twoIso_app_line_one :
    ((ModuleFunctor.isoMk twoIso twoIso_comm).hom.natTrans.app line).hom.hom (1 : ℚ) = (2 : ℚ) ∧
      ((ModuleFunctor.isoMk twoIso twoIso_comm).inv.natTrans.app line).hom.hom (1 : ℚ) =
        (2⁻¹ : ℚ) := by
  constructor
  · show ((2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) (1 : ℚ) = (2 : ℚ)
    simp
  · show ((2⁻¹ : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) (1 : ℚ) = (2⁻¹ : ℚ)
    simp

end Vect

/-! ### Representations of the group of order two -/

section Rep

open Canon.Models.RepZModTwoRat

/-- A module endofunctor `F` of the regular module category `Rep_ℚ(ℤ/2)` has
`F sign ≅ sign ⊗ F 𝟙`. So none sends both the unit and the sign representation to the unit: the
functor that forgets the action and puts the trivial one is not a module functor. -/
theorem not_exists_sign_unit :
    ¬ ∃ F : ModuleFunctor (FDRep ℚ G2) (FDRep ℚ G2) (FDRep ℚ G2),
      Nonempty (F.toFunctor.obj (𝟙_ (FDRep ℚ G2)) ≅ 𝟙_ (FDRep ℚ G2)) ∧
        Nonempty (F.toFunctor.obj sign ≅ 𝟙_ (FDRep ℚ G2)) := by
  rintro ⟨F, ⟨e₁⟩, ⟨e₂⟩⟩
  obtain ⟨e⟩ := nonempty_obj_iso F sign
  exact not_nonempty_iso_sign_unit
    ⟨(ρ_ sign).symm ≪≫ whiskerLeftIso sign e₁.symm ≪≫ e.symm ≪≫ e₂⟩

/-- The identity module functor of `Rep_ℚ(ℤ/2)`. -/
noncomputable def idRep : ModuleFunctor (FDRep ℚ G2) (FDRep ℚ G2) (FDRep ℚ G2) where
  toFunctor := 𝟭 (FDRep ℚ G2)

/-- The action of the generator of `ℤ/2`, a natural endomorphism of the identity functor of
`Rep_ℚ(ℤ/2)`. -/
noncomputable def genTrans : 𝟭 (FDRep ℚ G2) ⟶ 𝟭 (FDRep ℚ G2) where
  app X := homOfLinear (X.ρ gen) fun h => by
    change X.ρ gen * X.ρ h = X.ρ h * X.ρ gen
    rw [← map_mul, ← map_mul, mul_comm]
  naturality X Y f := by
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    ext x
    exact (hom_apply_rho f gen x).symm

/-- The action of the generator is a natural endomorphism of the identity functor of
`Rep_ℚ(ℤ/2)` that is not a morphism of module functors: it is the identity on the unit and `-1` on
the sign representation. -/
theorem not_exists_hom_genTrans : ¬ ∃ α : ModuleFunctor.Hom idRep idRep, α.natTrans = genTrans := by
  rintro ⟨α, hα⟩
  have h1 : α = 𝟙 idRep := by
    apply hom_ext_unit
    rw [hα]
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    rfl
  have h2 : genTrans.app sign = 𝟙 sign := by
    rw [← hα, h1]
    rfl
  have h3 := congrArg (fun f : sign ⟶ sign => f.hom.hom.hom (1 : ℚ)) h2
  have h4 : sign.ρ gen (1 : ℚ) = 1 := h3
  rw [sign_rho_gen] at h4
  norm_num at h4

end Rep

end CategoryTheory.ModuleFunctorCategorySanity
