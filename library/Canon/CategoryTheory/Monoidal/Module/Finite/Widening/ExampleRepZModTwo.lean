import Canon.CategoryTheory.Monoidal.Module.Finite
import Canon.Models.RepZModTwoRat
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe w v u

namespace CategoryTheory.FiniteModuleRepZModTwo

open Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction Canon.Models.RepZModTwoRat
open scoped TensorProduct

section Rigid

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- In a braided right rigid monoidal category, `c ⊗ −` preserves finite colimits: through the
braiding `c` has a left dual `ᘁc`, and `c ⊗ −` is left adjoint to `ᘁc ⊗ −`.

See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem preservesFiniteColimits_tensorLeft (c : C) : PreservesFiniteColimits (tensorLeft c) := by
  let _ : HasLeftDual c := BraidedCategory.hasLeftDualOfHasRightDual
  have := (tensorLeftAdjunction (ᘁc) c).leftAdjoint_preservesColimits
  infer_instance

end Rigid

section General

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C]

/-- A braided right rigid `k`-linear monoidal category whose underlying category is finite abelian
is a finite left module category over itself (the regular left module): the action `⊗` is
`k`-bilinear, and right exact in each variable.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem isFiniteLeftModuleCategory_self (h : IsFiniteAbelian k C) :
    IsFiniteLeftModuleCategory k C C :=
  { toIsFiniteAbelian := h
    add_actionHomLeft := fun f g _ => MonoidalPreadditive.add_whiskerRight f g
    smul_actionHomLeft := by intro c _ _ f m; exact MonoidalLinear.smul_whiskerRight c f m
    actionHomRight_add := by intro _ _ _ f g; exact MonoidalPreadditive.whiskerLeft_add f g
    actionHomRight_smul := by intro c a _ _ f; exact MonoidalLinear.whiskerLeft_smul a c f
    preservesFiniteColimits_actionLeft := fun c => preservesFiniteColimits_tensorLeft C c
    preservesFiniteColimits_actionRight := fun m =>
      have := preservesFiniteColimits_tensorLeft C m
      preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight m) }

/-- A braided right rigid `k`-linear monoidal category whose underlying category is finite abelian
is a finite right module category over itself (the regular right module).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem isFiniteRightModuleCategory_self (h : IsFiniteAbelian k C) :
    IsFiniteRightModuleCategory k C C :=
  { toIsFiniteAbelian := h
    add_actionHomLeft := fun f g _ => MonoidalPreadditive.add_whiskerRight f g
    smul_actionHomLeft := by intro c _ _ f a; exact MonoidalLinear.smul_whiskerRight c f a
    actionHomRight_add := by intro _ _ _ f g; exact MonoidalPreadditive.whiskerLeft_add f g
    actionHomRight_smul := by intro c m _ _ f; exact MonoidalLinear.whiskerLeft_smul m c f
    preservesFiniteColimits_actionRight := fun c =>
      have := preservesFiniteColimits_tensorLeft C c
      preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight c)
    preservesFiniteColimits_actionLeft := fun m => preservesFiniteColimits_tensorLeft C m }

end General

/-- `Rep_ℚ(ℤ/2)`, the finite-dimensional rational representations of the group of order two,
acting on itself by `⊗`, is a finite left module category over itself.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem isFiniteLeftModuleCategory_repRat :
    IsFiniteLeftModuleCategory ℚ (FDRep ℚ G2) (FDRep ℚ G2) :=
  isFiniteLeftModuleCategory_self ℚ (FDRep ℚ G2) isFiniteAbelian

/-- `Rep_ℚ(ℤ/2)` acting on itself on the right by `⊗` is a finite right module category.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem isFiniteRightModuleCategory_repRat :
    IsFiniteRightModuleCategory ℚ (FDRep ℚ G2) (FDRep ℚ G2) :=
  isFiniteRightModuleCategory_self ℚ (FDRep ℚ G2) isFiniteAbelian

/-- In the regular left module `Rep_ℚ(ℤ/2)`, acting by the one-dimensional sign representation
moves the unit (the trivial representation) to an object not isomorphic to it. For `Vect_ℚ^{fd}`
acting on itself every one-dimensional object acts on the unit by an object isomorphic to the
unit.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem not_nonempty_iso_sign_actLeft_unit :
    ¬ Nonempty ((sign ⊙ₗ 𝟙_ (FDRep ℚ G2)) ≅ 𝟙_ (FDRep ℚ G2)) := fun ⟨e⟩ =>
  not_nonempty_iso_sign_unit ⟨(ρ_ sign).symm ≪≫ e⟩

/-- The action functor `sign ⊙ₗ −` of the regular left module `Rep_ℚ(ℤ/2)` is not isomorphic
to the identity functor, although `sign` is one-dimensional.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem not_nonempty_iso_actionLeft_sign_id :
    ¬ Nonempty (MonoidalLeftAction.actionLeft (FDRep ℚ G2) sign ≅ 𝟭 (FDRep ℚ G2)) :=
  fun ⟨e⟩ => not_nonempty_iso_sign_actLeft_unit ⟨e.app (𝟙_ (FDRep ℚ G2))⟩

/-- In the regular right module `Rep_ℚ(ℤ/2)`, acting by the one-dimensional sign representation
moves the unit to an object not isomorphic to it.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem not_nonempty_iso_unit_actRight_sign :
    ¬ Nonempty ((𝟙_ (FDRep ℚ G2) ⊙ᵣ sign) ≅ 𝟙_ (FDRep ℚ G2)) := fun ⟨e⟩ =>
  not_nonempty_iso_sign_unit ⟨(λ_ sign).symm ≪≫ e⟩

/-- `Rep_{𝔽₂}(ℤ/2)`, the finite-dimensional representations of the group of order two over the
field with two elements, acting on itself by `⊗`, is a finite left module category over itself.
Its underlying category is not semisimple.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem isFiniteLeftModuleCategory_repTwo :
    IsFiniteLeftModuleCategory (ZMod 2) (FDRep (ZMod 2) G2) (FDRep (ZMod 2) G2) :=
  isFiniteLeftModuleCategory_self (ZMod 2) (FDRep (ZMod 2) G2) isFiniteAbelian_two

/-- `Rep_{𝔽₂}(ℤ/2)` acting on itself on the right by `⊗` is a finite right module category.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem isFiniteRightModuleCategory_repTwo :
    IsFiniteRightModuleCategory (ZMod 2) (FDRep (ZMod 2) G2) (FDRep (ZMod 2) G2) :=
  isFiniteRightModuleCategory_self (ZMod 2) (FDRep (ZMod 2) G2) isFiniteAbelian_two

/-- In the regular left module `Rep_{𝔽₂}(ℤ/2)`, acting by the free cover `𝔽₂[ℤ/2]` of the unit
sends the unit, which is not projective, to a projective object; so this action is not
isomorphic to the identity on the unit.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem projective_cover_actLeft_unit :
    Projective (cover (𝟙_ (FDRep (ZMod 2) G2)) ⊙ₗ 𝟙_ (FDRep (ZMod 2) G2)) ∧
      ¬ Projective (𝟙_ (FDRep (ZMod 2) G2)) := by
  have := projective_cover (𝟙_ (FDRep (ZMod 2) G2))
  exact ⟨Projective.of_iso (ρ_ _).symm inferInstance, not_projective_unit_two⟩

/-- In the regular right module `Rep_{𝔽₂}(ℤ/2)`, acting by the free cover `𝔽₂[ℤ/2]` of the unit
sends the unit, which is not projective, to a projective object.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem projective_unit_actRight_cover :
    Projective (𝟙_ (FDRep (ZMod 2) G2) ⊙ᵣ cover (𝟙_ (FDRep (ZMod 2) G2))) ∧
      ¬ Projective (𝟙_ (FDRep (ZMod 2) G2)) := by
  have := projective_cover (𝟙_ (FDRep (ZMod 2) G2))
  exact ⟨Projective.of_iso (λ_ _).symm inferInstance, not_projective_unit_two⟩

/-- The action of `Rep_{𝔽₂}(ℤ/2)` on itself is right exact where right exactness is not free:
`c ⊙ₗ −` sends the non-split epimorphism from the free cover onto the unit to an epimorphism.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem epi_actionLeft_coverπ_unit (c : FDRep (ZMod 2) G2) :
    Epi ((MonoidalLeftAction.actionLeft (FDRep (ZMod 2) G2) c).map
        (coverπ (𝟙_ (FDRep (ZMod 2) G2)))) ∧
      ¬ ∃ s, s ≫ coverπ (𝟙_ (FDRep (ZMod 2) G2)) = 𝟙 _ := by
  have := epi_coverπ (𝟙_ (FDRep (ZMod 2) G2))
  have := isFiniteLeftModuleCategory_repTwo.preservesFiniteColimits_actionLeft c
  refine ⟨inferInstance, fun ⟨s, hs⟩ => not_projective_unit_two ?_⟩
  have := projective_cover (𝟙_ (FDRep (ZMod 2) G2))
  exact ⟨fun f e _ => ⟨s ≫ Projective.factorThru (coverπ _ ≫ f) e, by
    rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hs, Category.id_comp]⟩⟩

section VectFinite

variable (k : Type) [Field k]

/-- A monomorphism of finite-dimensional vector spaces is injective.

See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
lemma injective_of_mono_fg {X Y : FGModuleCat.{0} k} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.hom := by
  have : Mono ((forget₂ (FGModuleCat.{0} k) (ModuleCat k)).map f) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

/-- An epimorphism of finite-dimensional vector spaces is surjective.

See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
lemma surjective_of_epi_fg {X Y : FGModuleCat.{0} k} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.hom.hom := by
  have : Epi ((forget₂ (FGModuleCat.{0} k) (ModuleCat k)).map f) := inferInstance
  exact (ModuleCat.epi_iff_surjective _).1 this

/-- A bijective linear map of finite-dimensional vector spaces is an isomorphism.

See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
lemma isIso_of_bijective_fg {X Y : FGModuleCat.{0} k} (f : X ⟶ Y)
    (hf : Function.Bijective f.hom.hom) : IsIso f := by
  have : IsIso ((forget₂ (FGModuleCat.{0} k) (ModuleCat k)).map f) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hf
  exact isIso_of_reflects_iso f (forget₂ (FGModuleCat.{0} k) (ModuleCat k))

/-- Every finite-dimensional vector space has finite length: the dimension of a subobject is
strictly monotone in the subobject and bounded by the dimension of the space.

See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
lemma isFiniteLengthObject_fg (X : FGModuleCat.{0} k) : IsFiniteLengthObject X := by
  have : Module.Finite k X.obj := X.property
  have hmono : StrictMono fun S : Subobject X => Module.finrank k (S : FGModuleCat.{0} k).obj := by
    intro S T hST
    have : Module.Finite k (T : FGModuleCat.{0} k).obj := (T : FGModuleCat.{0} k).property
    have : Module.Finite k (S : FGModuleCat.{0} k).obj := (S : FGModuleCat.{0} k).property
    let g := Subobject.ofLE S T hST.le
    have hinj : Function.Injective g.hom.hom := injective_of_mono_fg k g
    refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj) fun heq => hST.ne ?_
    have : IsIso g := isIso_of_bijective_fg k g
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj⟩
    exact Subobject.eq_of_comm (asIso g) (Subobject.ofLE_arrow hST.le)
  let d : Subobject X → Fin (Module.finrank k X.obj + 1) := fun S =>
    ⟨Module.finrank k (S : FGModuleCat.{0} k).obj, by
      have : Module.Finite k (S : FGModuleCat.{0} k).obj := (S : FGModuleCat.{0} k).property
      exact Nat.lt_succ_of_le
        (LinearMap.finrank_le_finrank_of_injective (injective_of_mono_fg k S.arrow))⟩
  have hd : StrictMono d := fun S T h => by
    change Module.finrank k _ < Module.finrank k _
    exact hmono h
  exact ⟨(isArtinianObject_iff_not_strictAnti X).2 fun f hf =>
      not_strictAnti_of_wellFoundedLT (d ∘ f) (hd.comp_strictAnti hf),
    (isNoetherianObject_iff_not_strictMono X).2 fun f hf =>
      not_strictMono_of_wellFoundedGT (d ∘ f) (hd.comp hf)⟩

/-- Every finite-dimensional vector space is projective.

See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
lemma projective_fg (P : FGModuleCat.{0} k) : Projective P where
  factors {E X} f e _ := by
    obtain ⟨g, hg⟩ := Module.projective_lifting_property e.hom.hom f.hom.hom
      (surjective_of_epi_fg k e)
    exact ⟨⟨ModuleCat.ofHom g⟩, by ext x; exact LinearMap.congr_fun hg x⟩

/-- Every simple finite-dimensional vector space is isomorphic to the line `k`: a nonzero map
from `k` exists, and it is an isomorphism onto a simple object.

See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
lemma nonempty_iso_line_of_simple (X : FGModuleCat.{0} k) [Simple X] :
    Nonempty (X ≅ FGModuleCat.of k k) := by
  obtain ⟨x, hx⟩ : ∃ x : X.obj, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply id_nonzero X
    ext x
    exact (hcon _).trans (hcon _).symm
  let h : FGModuleCat.of k k ⟶ X := ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k X.obj x)⟩
  have hh : h ≠ 0 := fun h0 => hx (by
    have := congrArg (fun φ : FGModuleCat.of k k ⟶ X => φ.hom.hom (1 : k)) h0
    simpa [h] using this)
  have : Mono h := by
    refine (forget₂ (FGModuleCat.{0} k) (ModuleCat k)).mono_of_mono_map ?_
    refine (ModuleCat.mono_iff_injective _).2 fun (a b : k) hab => ?_
    have hab' : a • x = b • x := hab
    have : (a - b) • x = 0 := by
      rw [sub_smul]; exact sub_eq_zero.2 hab'
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hx)
  have : IsIso h := isIso_of_mono_of_nonzero hh
  exact ⟨(asIso h).symm⟩

/-- The category `Vect_k^{fd}` of finite-dimensional vector spaces is finite abelian.

See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem isFiniteAbelian_fg : IsFiniteAbelian k (FGModuleCat.{0} k) where
  finiteDimensional_hom _ _ := inferInstance
  isFiniteLengthObject X := isFiniteLengthObject_fg k X
  enoughProjectives := ⟨fun X => ⟨{ p := X, projective := projective_fg k X, f := 𝟙 X }⟩⟩
  exists_finset_simple := by
    classical
    exact ⟨{FGModuleCat.of k k}, fun X _ =>
      ⟨_, Finset.mem_singleton_self _, nonempty_iso_line_of_simple k X⟩⟩

end VectFinite

section Forget

variable {k : Type} [Field k] {G : Type} [Group G]

/-- The action of `Rep_k(G)` on `Vect_k^{fd}` through the forgetful functor: a representation
`c` acts on a space `V` by `c ⊙ₗ V = c ⊗ V`, the tensor product of the underlying spaces, with the
associator and left unitor of `Vect_k^{fd}` as constraints.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
@[reducible]
noncomputable def forgetLeftAction : MonoidalLeftAction (FDRep k G) (FGModuleCat.{0} k) where
  actionObj c d := c.V ⊗ d
  actionHomLeft f d := f.hom ▷ d
  actionHomRight c _ _ g := c.V ◁ g
  actionHom f g := f.hom ⊗ₘ g
  actionAssocIso c c' d := α_ c.V c'.V d
  actionUnitIso d := λ_ d
  actionHom_def f g := MonoidalCategory.tensorHom_def _ _
  actionHomRight_id c d := MonoidalCategory.whiskerLeft_id _ _
  id_actionHomLeft c d := MonoidalCategory.id_whiskerRight _ _
  actionHom_comp f₁ f₂ g₁ g₂ := MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _ |>.symm
  actionAssocIso_hom_naturality f g h := MonoidalCategory.associator_naturality f.hom g.hom h
  actionUnitIso_hom_naturality f := (MonoidalCategory.leftUnitor_naturality f).symm
  whiskerLeft_actionHomLeft c _ _ f d := MonoidalCategory.whisker_assoc c.V f.hom d
  whiskerRight_actionHomLeft c'' f d := by
    show f.hom ▷ c''.V ▷ d = _
    rw [MonoidalCategory.whiskerRight_tensor]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  associator_actionHom c₁ c₂ c₃ d := by
    simpa only [Action.associator_hom_hom, Action.tensorObj_V] using
      MonoidalCategory.pentagon c₁.V c₂.V c₃.V d
  leftUnitor_actionHom c d := by
    simpa only [Action.leftUnitor_hom_hom, Action.tensorUnit_V] using
      MonoidalCategory.leftUnitor_whiskerRight c.V d
  rightUnitor_actionHom c d := by
    simpa only [Action.rightUnitor_hom_hom, Action.tensorUnit_V] using
      (MonoidalCategory.triangle c.V d).symm

/-- The right action of `Rep_k(G)` on `Vect_k^{fd}` through the forgetful functor: a
representation `c` acts on a space `V` by `V ⊙ᵣ c = V ⊗ c`, the tensor product of the underlying
spaces, with the inverse associator and the right unitor of `Vect_k^{fd}` as constraints.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
@[reducible]
noncomputable def forgetRightAction : MonoidalRightAction (FDRep k G) (FGModuleCat.{0} k) where
  actionObj d c := d ⊗ c.V
  actionHomLeft f c := f ▷ c.V
  actionHomRight d _ _ g := d ◁ g.hom
  actionHom f g := f ⊗ₘ g.hom
  actionAssocIso d c c' := (α_ d c.V c'.V).symm
  actionUnitIso d := ρ_ d
  actionHom_def f g := MonoidalCategory.tensorHom_def _ _
  actionHomRight_id c d := MonoidalCategory.whiskerLeft_id _ _
  id_actionHomLeft c d := MonoidalCategory.id_whiskerRight _ _
  actionHom_comp f₁ f₂ g₁ g₂ := MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _ |>.symm
  actionAssocIso_hom_naturality f g h := by
    simp only [Iso.symm_hom, Action.tensorHom_hom]
    exact MonoidalCategory.associator_inv_naturality f g.hom h.hom
  actionUnitIso_hom_naturality f := (MonoidalCategory.rightUnitor_naturality f).symm
  actionHomRight_whiskerRight f c d := by
    simp only [Iso.symm_hom, Iso.symm_inv, Action.whiskerRight_hom]
    monoidal
  whiskerRight_actionHomLeft c _ _ f d := by
    simp only [Iso.symm_hom, Iso.symm_inv, Action.whiskerLeft_hom]
    monoidal
  actionHom_associator c₁ c₂ c₃ d := by
    simp only [Iso.symm_hom, Action.associator_hom_hom, Action.tensorObj_V]
    monoidal
  actionHom_leftUnitor c d := by
    simp only [Iso.symm_hom, Action.leftUnitor_hom_hom, Action.tensorUnit_V]
    monoidal
  actionHom_rightUnitor c d := by
    simp only [Iso.symm_hom, Action.rightUnitor_hom_hom, Action.tensorUnit_V]
    monoidal

end Forget

section ForgetRat

attribute [local instance] forgetLeftAction

/-- `Vect_ℚ^{fd}` is a finite left module category over `Rep_ℚ(ℤ/2)`, acting through
the forgetful functor: `c ⊙ₗ V = c ⊗ V`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem isFiniteLeftModuleCategory_forget :
    IsFiniteLeftModuleCategory ℚ (FDRep ℚ G2) (FGModuleCat ℚ) :=
  { toIsFiniteAbelian := isFiniteAbelian_fg ℚ
    add_actionHomLeft := fun f g _ => MonoidalPreadditive.add_whiskerRight f.hom g.hom
    smul_actionHomLeft := fun c _ _ f d => MonoidalLinear.smul_whiskerRight c f.hom d
    actionHomRight_add := fun _ _ _ f g => MonoidalPreadditive.whiskerLeft_add f g
    actionHomRight_smul := fun r c _ _ f => MonoidalLinear.whiskerLeft_smul c.V r f
    preservesFiniteColimits_actionLeft := fun c =>
      (inferInstance : PreservesFiniteColimits (tensorLeft c.V))
    preservesFiniteColimits_actionRight := fun m =>
      have : PreservesFiniteColimits (tensorLeft m) := inferInstance
      have : PreservesFiniteColimits (tensorRight m) :=
        preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight m)
      (comp_preservesFiniteColimits (Action.forget (FGModuleCat ℚ) G2) (tensorRight m) :
        PreservesFiniteColimits (Action.forget (FGModuleCat ℚ) G2 ⋙ tensorRight m)) }

/-- In `Vect_ℚ^{fd}` as a module over `Rep_ℚ(ℤ/2)`, the sign and the trivial representation,
which are not isomorphic, act on the line `ℚ` by isomorphic objects.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem nonempty_iso_sign_actLeft_forget :
    Nonempty ((sign ⊙ₗ FGModuleCat.of ℚ ℚ) ≅ (triv ⊙ₗ FGModuleCat.of ℚ ℚ)) ∧
      ¬ Nonempty (sign ≅ triv) :=
  ⟨⟨Iso.refl _⟩, not_nonempty_iso_sign_triv⟩

/-- In `Vect_ℚ^{fd}` as a module over `Rep_ℚ(ℤ/2)`, the free cover `ℚ[ℤ/2]` of the unit acts on
the line `ℚ` by a plane.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem finrank_cover_actLeft_line :
    Module.finrank ℚ (cover (𝟙_ (FDRep ℚ G2)) ⊙ₗ FGModuleCat.of ℚ ℚ).obj = 2 := by
  change Module.finrank ℚ ((ℚ × ℚ) ⊗[ℚ] ℚ) = 2
  rw [Module.finrank_tensorProduct, Module.finrank_self, Module.finrank_prod,
    Module.finrank_self]

end ForgetRat

section ForgetRatRight

attribute [local instance] forgetRightAction

/-- `Vect_ℚ^{fd}` is a finite right module category over `Rep_ℚ(ℤ/2)`, acting through
the forgetful functor: `V ⊙ᵣ c = V ⊗ c`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem isFiniteRightModuleCategory_forget :
    IsFiniteRightModuleCategory ℚ (FDRep ℚ G2) (FGModuleCat ℚ) :=
  { toIsFiniteAbelian := isFiniteAbelian_fg ℚ
    add_actionHomLeft := fun f g _ => MonoidalPreadditive.add_whiskerRight f g
    smul_actionHomLeft := by intro r _ _ f c; exact MonoidalLinear.smul_whiskerRight r f c.V
    actionHomRight_add := by intro _ _ _ f g; exact MonoidalPreadditive.whiskerLeft_add f.hom g.hom
    actionHomRight_smul := by intro r m _ _ f; exact MonoidalLinear.whiskerLeft_smul m r f.hom
    preservesFiniteColimits_actionRight := fun c =>
      have : PreservesFiniteColimits (tensorLeft c.V) := inferInstance
      (preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight c.V) :
        PreservesFiniteColimits (tensorRight c.V))
    preservesFiniteColimits_actionLeft := fun m =>
      have : PreservesFiniteColimits (tensorLeft m) := inferInstance
      (comp_preservesFiniteColimits (Action.forget (FGModuleCat ℚ) G2) (tensorLeft m) :
        PreservesFiniteColimits (Action.forget (FGModuleCat ℚ) G2 ⋙ tensorLeft m)) }

/-- In `Vect_ℚ^{fd}` as a right module over `Rep_ℚ(ℤ/2)`, the free cover `ℚ[ℤ/2]` of the unit
acts on the line `ℚ` by a plane.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem finrank_line_actRight_cover :
    Module.finrank ℚ (FGModuleCat.of ℚ ℚ ⊙ᵣ cover (𝟙_ (FDRep ℚ G2))).obj = 2 := by
  change Module.finrank ℚ (ℚ ⊗[ℚ] (ℚ × ℚ)) = 2
  rw [Module.finrank_tensorProduct, Module.finrank_self, Module.finrank_prod,
    Module.finrank_self]

end ForgetRatRight

end CategoryTheory.FiniteModuleRepZModTwo
