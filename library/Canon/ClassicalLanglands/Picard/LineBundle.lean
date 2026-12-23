import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Limits.IsConnected

/-!
# Line bundles on schemes

An `𝒪_X`-module is invertible when it is locally isomorphic to the structure sheaf; the invertible
modules form a full subcategory which is stable under inverse images. The tensor product of
`𝒪_X`-modules is the sheafification of the sectionwise tensor product.
-/

open CategoryTheory Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

/-- The inverse image of opens along a morphism of schemes is a final functor, as it sends the
largest open to the largest open. -/
instance Hom.final_opensMap (f : X ⟶ Y) : (TopologicalSpace.Opens.map f.base).Final :=
  ⟨fun U => isConnected_of_isTerminal _ (x := StructuredArrow.mk (Y := ⊤) (homOfLE (by
    simp only [TopologicalSpace.Opens.map_top, le_top])))
    (IsTerminal.ofUniqueHom (fun _ => StructuredArrow.homMk (homOfLE (show _ ≤ (⊤ : Y.Opens)
      from le_top)) (Subsingleton.elim _ _)) (fun _ _ => StructuredArrow.ext _ _
        (Subsingleton.elim _ _)))⟩

/-- The canonical isomorphism between the inverse image of the structure sheaf and the structure
sheaf. -/
noncomputable def Modules.pullbackUnitIso (f : X ⟶ Y) :
    (Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf :=
  haveI : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    (Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  @asIso _ _ _ _ (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)
    (SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal _)

/-- The map `𝒪_Y ⟶ f_*𝒪_X` underlying a morphism of schemes. -/
noncomputable abbrev Modules.unitToPushforward (f : X ⟶ Y) :
    (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶
      (Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

/-- The inverse image isomorphism of structure sheaves is adjoint to `𝒪_Y ⟶ f_*𝒪_X`. -/
lemma Modules.homEquiv_pullbackUnitIso (f : X ⟶ Y) :
    (Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (Modules.pullbackUnitIso f).hom =
      Modules.unitToPushforward f :=
  Equiv.apply_symm_apply _ _

/-- The adjoint of a composite of inverse images, transported to the composite morphism. -/
lemma Modules.homEquiv_pullbackComp_inv_comp {Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {M : Z.Modules} {N : Y.Modules} {P : X.Modules} (a : (Modules.pullback g).obj M ⟶ N)
    (b : (Modules.pullback f).obj N ⟶ P) :
    (Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv M P
        ((Modules.pullbackComp f g).inv.app M ≫ (Modules.pullback f).map a ≫ b) =
      (Modules.pullbackPushforwardAdjunction g).homEquiv M N a ≫
        (Modules.pushforward g).map ((Modules.pullbackPushforwardAdjunction f).homEquiv N P b) ≫
          (Modules.pushforwardComp f g).hom.app P := by
  have hconj := unit_conjugateEquiv
    ((Modules.pullbackPushforwardAdjunction g).comp (Modules.pullbackPushforwardAdjunction f))
    (Modules.pullbackPushforwardAdjunction (f ≫ g)) (Modules.pullbackComp f g).inv M
  rw [Modules.conjugateEquiv_pullbackComp_inv] at hconj
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, ← hconj, Category.assoc]
  refine (congrArg (_ ≫ ·) ((Modules.pushforwardComp f g).hom.naturality
    ((Modules.pullback f).map a ≫ b)).symm).trans ?_
  have h₁ : ((Modules.pullbackPushforwardAdjunction g).comp
        (Modules.pullbackPushforwardAdjunction f)).homEquiv M P
          ((Modules.pullback f).map a ≫ b) =
      (Modules.pullbackPushforwardAdjunction g).homEquiv M N a ≫
        (Modules.pushforward g).map ((Modules.pullbackPushforwardAdjunction f).homEquiv N P b) := by
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_left,
      Adjunction.homEquiv_naturality_right]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (Modules.pushforwardComp f g).hom.app P)
    ((Adjunction.homEquiv_unit _ _ _ _).symm.trans h₁)

/-- Inverse image isomorphisms of structure sheaves compose. -/
lemma Modules.pullbackComp_hom_app_unit {Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Modules.pullbackComp f g).hom.app (SheafOfModules.unit Z.ringCatSheaf) ≫
        (Modules.pullbackUnitIso (f ≫ g)).hom =
      (Modules.pullback f).map (Modules.pullbackUnitIso g).hom ≫
        (Modules.pullbackUnitIso f).hom := by
  have h₂ : Modules.unitToPushforward g ≫
      (Modules.pushforward g).map (Modules.unitToPushforward f) ≫
        (Modules.pushforwardComp f g).hom.app _ = Modules.unitToPushforward (f ≫ g) := by
    ext U
    rfl
  have key : (Modules.pullbackUnitIso (f ≫ g)).hom =
      (Modules.pullbackComp f g).inv.app _ ≫
        (Modules.pullback f).map (Modules.pullbackUnitIso g).hom ≫
          (Modules.pullbackUnitIso f).hom := by
    refine ((Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _).injective ?_
    refine Eq.trans ?_ (Modules.homEquiv_pullbackComp_inv_comp f g
      (Modules.pullbackUnitIso g).hom (Modules.pullbackUnitIso f).hom).symm
    refine (Modules.homEquiv_pullbackUnitIso (f ≫ g)).trans (h₂.symm.trans ?_)
    exact (congrArg₂ (fun p q => p ≫ (Modules.pushforward g).map q ≫
      (Modules.pushforwardComp f g).hom.app _) (Modules.homEquiv_pullbackUnitIso g)
      (Modules.homEquiv_pullbackUnitIso f)).symm
  refine (congrArg _ key).trans ?_
  exact Iso.hom_inv_id_app_assoc (Modules.pullbackComp f g) _ _

/-- The inverse image isomorphism along the identity is the canonical one. -/
lemma Modules.pullbackId_hom_app_unit (X : Scheme.{u}) :
    (Modules.pullbackId X).hom.app (SheafOfModules.unit X.ringCatSheaf) =
      (Modules.pullbackUnitIso (𝟙 X)).hom := by
  refine ((Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).injective ?_
  refine Eq.trans ?_ (Modules.homEquiv_pullbackUnitIso (𝟙 X)).symm
  refine (Adjunction.homEquiv_unit _ _ _ _).trans ?_
  refine (unit_conjugateEquiv Adjunction.id (Modules.pullbackPushforwardAdjunction (𝟙 X))
    (Modules.pullbackId X).hom _).symm.trans ?_
  rw [Modules.conjugateEquiv_pullbackId_hom]
  ext U a
  rfl

/-- An `𝒪_X`-module is invertible (a line bundle) if each point has an open neighbourhood on which
it is isomorphic to the structure sheaf.

Original citation: Milne (2008), Abelian Varieties, p.27.
See more: Stacks Project, Lemma 17.25.4; Edixhoven, van der Geer and Moonen, Abelian Varieties; Riche,
Lectures on modular representation theory of reductive algebraic groups
See more: standard textbooks -/
def Modules.IsInvertible (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- The tensor product `M ⊗ N` over `𝒪_X`: the sheaf associated with the presheaf
`U ↦ M(U) ⊗_{𝒪(U)} N(U)`.

See more: standard textbooks -/
noncomputable def Modules.tensorObj (M N : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (MonoidalCategory.tensorObj
      (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) M.val N.val)

/-- The tensor product of `𝒪_X`-linear maps. -/
noncomputable def Modules.tensorMap {M M' N N' : X.Modules} (φ : M ⟶ M') (ψ : N ⟶ N') :
    Modules.tensorObj M N ⟶ Modules.tensorObj M' N' :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (MonoidalCategory.tensorHom (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _))
      ((SheafOfModules.forget _).map φ) ((SheafOfModules.forget _).map ψ))

lemma Modules.tensorMap_id (M N : X.Modules) :
    Modules.tensorMap (𝟙 M) (𝟙 N) = 𝟙 (Modules.tensorObj M N) :=
  (congrArg _ (MonoidalCategory.id_tensorHom_id
    (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) M.val N.val)).trans
    ((PresheafOfModules.sheafification _).map_id _)

lemma Modules.tensorMap_comp {M M' M'' N N' N'' : X.Modules} (φ : M ⟶ M') (φ' : M' ⟶ M'')
    (ψ : N ⟶ N') (ψ' : N' ⟶ N'') :
    Modules.tensorMap (φ ≫ φ') (ψ ≫ ψ') = Modules.tensorMap φ ψ ≫ Modules.tensorMap φ' ψ' :=
  (congrArg _ (MonoidalCategory.tensorHom_comp_tensorHom
    (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _))
    ((SheafOfModules.forget _).map φ) ((SheafOfModules.forget _).map ψ)
    ((SheafOfModules.forget _).map φ') ((SheafOfModules.forget _).map ψ')).symm).trans
    ((PresheafOfModules.sheafification _).map_comp _ _)

/-- The tensor product as a functor of two variables. -/
noncomputable def Modules.tensorFunctor (X : Scheme.{u}) : X.Modules ⥤ X.Modules ⥤ X.Modules where
  obj M :=
    { obj := fun N => Modules.tensorObj M N
      map := fun ψ => Modules.tensorMap (𝟙 M) ψ
      map_id := fun N => Modules.tensorMap_id M N
      map_comp := fun ψ ψ' => (congrArg (Modules.tensorMap · _) (Category.id_comp (𝟙 M)).symm).trans
        (Modules.tensorMap_comp _ _ ψ ψ') }
  map {M M'} φ :=
    { app := fun N => Modules.tensorMap φ (𝟙 N)
      naturality := fun N N' ψ => (Modules.tensorMap_comp _ _ _ _).symm.trans
        ((congrArg₂ Modules.tensorMap ((Category.id_comp φ).trans (Category.comp_id φ).symm)
          ((Category.comp_id ψ).trans (Category.id_comp ψ).symm)).trans
          (Modules.tensorMap_comp _ _ _ _)) }
  map_id M := by
    ext N : 2
    exact Modules.tensorMap_id M N
  map_comp φ φ' := by
    ext N : 2
    exact (congrArg (Modules.tensorMap _) (Category.id_comp (𝟙 N)).symm).trans
      (Modules.tensorMap_comp _ _ _ _)

/-- The tensor product of two isomorphisms of `𝒪_X`-modules. -/
noncomputable def Modules.tensorMapIso {M M' N N' : X.Modules} (e : M ≅ M') (e' : N ≅ N') :
    Modules.tensorObj M N ≅ Modules.tensorObj M' N' :=
  ((Modules.tensorFunctor X).mapIso e).app N ≪≫ ((Modules.tensorFunctor X).obj M').mapIso e'

/-- The category of line bundles on `X`: invertible `𝒪_X`-modules and all `𝒪_X`-linear maps.

See more: standard textbooks -/
abbrev LineBundle (X : Scheme.{u}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (Modules.IsInvertible (X := X))

/-- The structure sheaf is invertible. -/
lemma Modules.isInvertible_unit (X : Scheme.{u}) :
    Modules.IsInvertible (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
  fun _ => ⟨⊤, trivial, ⟨Modules.restrictUnitIso _⟩⟩

/-- Invertibility is invariant under isomorphism. -/
lemma Modules.IsInvertible.of_iso {L L' : X.Modules} (h : L.IsInvertible) (e : L ≅ L') :
    L'.IsInvertible := fun x => by
  obtain ⟨U, hU, ⟨φ⟩⟩ := h x
  exact ⟨U, hU, ⟨(Modules.restrictFunctor U.ι).mapIso e.symm ≪≫ φ⟩⟩

/-- An inverse image of an invertible module is invertible. -/
lemma Modules.IsInvertible.pullback {L : Y.Modules} (h : L.IsInvertible) (f : X ⟶ Y) :
    Modules.IsInvertible ((Modules.pullback f).obj L) := fun x => by
  obtain ⟨U, hU, ⟨φ⟩⟩ := h (f.base x)
  exact ⟨f ⁻¹ᵁ U, hU, ⟨(Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app _ ≪≫
    (Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app L ≪≫
    (Modules.pullbackCongr (morphismRestrict_ι f U).symm).app L ≪≫
    ((Modules.pullbackComp (f ∣_ U) U.ι).app L).symm ≪≫
    (Modules.pullback (f ∣_ U)).mapIso
      (((Modules.restrictFunctorIsoPullback U.ι).app L).symm ≪≫ φ) ≪≫
    Modules.pullbackUnitIso (f ∣_ U)⟩⟩

/-- The trivial line bundle. -/
noncomputable def LineBundle.trivial (X : Scheme.{u}) : X.LineBundle :=
  ⟨SheafOfModules.unit X.ringCatSheaf, Modules.isInvertible_unit X⟩

/-- The inverse image of line bundles along a morphism of schemes.

See more: standard textbooks -/
noncomputable def LineBundle.pullback (f : X ⟶ Y) : Y.LineBundle ⥤ X.LineBundle :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Modules.pullback f) fun L => L.2.pullback f

end AlgebraicGeometry.Scheme
