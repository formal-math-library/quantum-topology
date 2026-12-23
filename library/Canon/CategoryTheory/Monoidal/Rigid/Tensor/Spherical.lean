import Canon.CategoryTheory.Monoidal.Fusion.CanonicalAlgebra
import Canon.CategoryTheory.Monoidal.Fusion.Distinguished.DoubleDualSwap
import Canon.CategoryTheory.Monoidal.Fusion.Distinguished.Descent


universe w v u v₁ u₁ v₃ u₃

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction

open scoped RightMod

noncomputable def Iso.leftDualMate {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}
    [HasLeftDual X] [HasLeftDual Y] (i : X ≅ Y) : (ᘁY) ≅ (ᘁX) where
  hom := ᘁi.hom
  inv := ᘁi.inv
  hom_inv_id := by rw [← comp_leftAdjointMate, i.inv_hom_id, leftAdjointMate_id]
  inv_hom_id := by rw [← comp_leftAdjointMate, i.hom_inv_id, leftAdjointMate_id]

noncomputable def MonoidalCategory.isoLeftDualLeftDual {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [LeftRigidCategory C] (V Z W : C) (p : ExactPairing V Z)
    (q : ExactPairing Z W) : V ≅ ᘁᘁW :=
  leftDualIso p (HasLeftDual.exact (Y := Z)) ≪≫
    Iso.leftDualMate (leftDualIso (HasLeftDual.exact (Y := W)) q)

noncomputable def MonoidalCategory.leftDualDoubleDualIso {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [RigidCategory C] (V : C) :=
  MonoidalCategory.isoLeftDualLeftDual V (Vᘁ) ((Vᘁ)ᘁ) HasRightDual.exact HasRightDual.exact

namespace EnvelopingCategory

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P]
  [MonoidalLeftAction P T] [MonoidalLeftAction.HasInternalHom P T]

attribute [local instance] internalHomModFunctorLeftLinear

variable (E : EnvelopingCategory k T P) in
noncomputable def freeBoxFunctor :
    T ⥤ RightMod P ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) :=
  E.tensor.flip.obj (𝟙_ T) ⋙
    (curriedAction P (RightMod P ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))).flip.obj
      ((internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T))

variable (E : EnvelopingCategory k T P) in
def HasFreeBoxDescent : Prop :=
  E.freeBoxFunctor.Full ∧ E.freeBoxFunctor.Faithful

theorem hasFreeBoxDescent {E : EnvelopingCategory k T P} [RightRigidCategory P]
    (φ : E.tensor ⋙ (Functor.whiskeringRight T P (T ⥤ T)).obj (curriedAction P T) ≅
      curriedTensor T ⋙ Functor.whiskeringLeft T T T ⋙
        (Functor.whiskeringLeft T (T ⥤ T) (T ⥤ T)).obj (curriedTensor T).flip) :
    E.HasFreeBoxDescent := by
  refine ⟨⟨fun {V W} g => ?_⟩, ⟨fun {V W} f g hfg => ?_⟩⟩
  · obtain ⟨f, hf⟩ := (freeModuleMap_bijective V W φ).2 g
    exact ⟨f, hf⟩
  · exact (freeModuleMap_bijective V W φ).1 hfg

section BoxDual

variable [RightRigidCategory P] [RigidCategory T]

variable (E : EnvelopingCategory k T P) in
noncomputable def boxRightDualEvaluation (V : T) :
    (E.tensor.obj (Vᘁ)).obj (𝟙_ T) ⊗ (E.tensor.obj V).obj (𝟙_ T) ⟶ 𝟙_ P :=
  letI := E.tensorMonoidal
  Functor.LaxMonoidal.μ (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)
      ((Vᘁ, 𝟙_ Tᴹᵒᵖ) : T × Tᴹᵒᵖ) (V, 𝟙_ Tᴹᵒᵖ) ≫
    (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor).map
      (((ε_ V (Vᘁ) : Vᘁ ⊗ V ⟶ 𝟙_ T), (λ_ (𝟙_ Tᴹᵒᵖ)).hom) :
        ((Vᘁ, 𝟙_ Tᴹᵒᵖ) : T × Tᴹᵒᵖ) ⊗ (V, 𝟙_ Tᴹᵒᵖ) ⟶ 𝟙_ (T × Tᴹᵒᵖ)) ≫
    Functor.OplaxMonoidal.η (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)

variable (E : EnvelopingCategory k T P) in
noncomputable def boxLeftDualEvaluation (V : T) :
    (E.tensor.obj (𝟙_ T)).obj (ᘁV) ⊗ (E.tensor.obj (𝟙_ T)).obj V ⟶ 𝟙_ P :=
  letI := E.tensorMonoidal
  Functor.LaxMonoidal.μ (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)
      ((𝟙_ T, MonoidalOpposite.mop (ᘁV)) : T × Tᴹᵒᵖ) (𝟙_ T, MonoidalOpposite.mop V) ≫
    (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor).map
      (((λ_ (𝟙_ T)).hom, (ε_ (ᘁV) V).mop) :
        ((𝟙_ T, MonoidalOpposite.mop (ᘁV)) : T × Tᴹᵒᵖ) ⊗ (𝟙_ T, MonoidalOpposite.mop V) ⟶
          𝟙_ (T × Tᴹᵒᵖ)) ≫
    Functor.OplaxMonoidal.η (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)

variable (E : EnvelopingCategory k T P) in
def IsBoxDualIso
    (e₁ : ∀ V : T, (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P) ≅ (E.tensor.obj (Vᘁ)).obj (𝟙_ T))
    (e₂ : ∀ V : T, (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁV)) :
    Prop :=
  (∀ V : T, (e₁ V).inv ▷ _ ≫ ε_ _ _ = E.boxRightDualEvaluation V) ∧
    ∀ V : T, (e₂ V).inv ▷ _ ≫ ε_ _ _ = E.boxLeftDualEvaluation V

omit [MonoidalLeftAction P T] [MonoidalLeftAction.HasInternalHom P T] in
theorem IsBoxDualIso.ext {E : EnvelopingCategory k T P}
    {e₁ e₁' : ∀ V : T, (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P) ≅ (E.tensor.obj (Vᘁ)).obj (𝟙_ T)}
    {e₂ e₂' : ∀ V : T, (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁV)}
    (he : E.IsBoxDualIso e₁ e₂) (he' : E.IsBoxDualIso e₁' e₂') : e₁ = e₁' ∧ e₂ = e₂' := by
  refine ⟨funext fun V => Iso.ext ?_, funext fun V => Iso.ext ?_⟩
  · rw [← Iso.inv_eq_inv]
    have h := congrArg (tensorRightHomEquiv ((E.tensor.obj (Vᘁ)).obj (𝟙_ T))
      ((E.tensor.obj V).obj (𝟙_ T)) (((E.tensor.obj V).obj (𝟙_ T))ᘁ) (𝟙_ P))
      ((he.1 V).trans (he'.1 V).symm)
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
      tensorRightHomEquiv_whiskerRight_comp_evaluation] at h
    exact (cancel_mono _).1 h
  · rw [← Iso.inv_eq_inv]
    have h := congrArg (tensorRightHomEquiv ((E.tensor.obj (𝟙_ T)).obj (ᘁV))
      ((E.tensor.obj (𝟙_ T)).obj V) (((E.tensor.obj (𝟙_ T)).obj V)ᘁ) (𝟙_ P))
      ((he.2 V).trans (he'.2 V).symm)
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
      tensorRightHomEquiv_whiskerRight_comp_evaluation] at h
    exact (cancel_mono _).1 h

variable (E : EnvelopingCategory k T P) in
noncomputable def boxDoubleDualIso
    (e₁ : ∀ V : T, (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P) ≅ (E.tensor.obj (Vᘁ)).obj (𝟙_ T))
    (V : T) : (((((E.tensor.obj V).obj (𝟙_ T))ᘁ : P)ᘁ : P)) ≅ (E.tensor.obj ((Vᘁ)ᘁ)).obj (𝟙_ T) :=
  (MonoidalCategory.rightAdjointMateIso (e₁ V)).symm ≪≫ e₁ (Vᘁ)

variable (E : EnvelopingCategory k T P) in
noncomputable def boxDoubleDualIsoOp
    (e₂ : ∀ V : T, (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁV))
    (V : T) : (((((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P)ᘁ : P)) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁᘁV) :=
  (MonoidalCategory.rightAdjointMateIso (e₂ V)).symm ≪≫ e₂ (ᘁV)

end BoxDual

section Radford

variable {E : EnvelopingCategory k T P} [RightRigidCategory P] [RigidCategory T]
  (φ : E.tensor ⋙ (Functor.whiskeringRight T P (T ⥤ T)).obj (curriedAction P T) ≅
      curriedTensor T ⋙ Functor.whiskeringLeft T T T ⋙
        (Functor.whiskeringLeft T (T ⥤ T) (T ⥤ T)).obj (curriedTensor T).flip)
  {hE : E.IsNaturalAction} (D : E.DualDistinguishedObject hE) (u : 𝟙_ T ≅ D.obj)

noncomputable def hopfFreeSwapTildeModIso (V : T) :
    ((((E.tensor.obj V).obj (𝟙_ T))ᘁ : P)ᘁ : P) ⊙ₗ ((E.tensor.obj D.obj).obj (𝟙_ T) ⊙ₗ
        (internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T)) ≅
      ((((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P)ᘁ : P) ⊙ₗ ((E.tensor.obj D.obj).obj (𝟙_ T) ⊙ₗ
        (internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T)) where
  hom := RightMod.homMk (DualDistinguishedObject.hopfFreeSwapTilde φ D V) (by
    have h := (Category.assoc _ _ _).trans
      (DualDistinguishedObject.hopfFreeSwapTilde_mul φ D V).symm
    exact h)
  inv := RightMod.homMk (DualDistinguishedObject.hopfFreeSwapTildeIso φ D V).inv (by
    have key : ∀ {Z₁ Z₂ : P} (g : Z₁ ≅ Z₂) (L₁ : Z₁ ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⟶ Z₁)
        (L₂ : Z₂ ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⟶ Z₂),
        g.hom ▷ _ ≫ L₂ = L₁ ≫ g.hom → L₂ ≫ g.inv = g.inv ▷ _ ≫ L₁ := by
      intro Z₁ Z₂ g L₁ L₂ hg
      rw [Iso.comp_inv_eq, Category.assoc, ← hg, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
        id_whiskerRight, Category.id_comp]
    exact key (DualDistinguishedObject.hopfFreeSwapTildeIso φ D V) _ _
      ((DualDistinguishedObject.hopfFreeSwapTilde_mul φ D V).trans (Category.assoc _ _ _).symm))
  hom_inv_id := by
    ext
    exact (DualDistinguishedObject.hopfFreeSwapTildeIso φ D V).hom_inv_id
  inv_hom_id := by
    ext
    exact (DualDistinguishedObject.hopfFreeSwapTildeIso φ D V).inv_hom_id

noncomputable def hopfFreeSwapTildeBoxIso
    (e₁ : ∀ V : T, (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P) ≅ (E.tensor.obj (Vᘁ)).obj (𝟙_ T))
    (e₂ : ∀ V : T, (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁV))
    (V : T) :
    ((E.tensor.obj ((Vᘁ)ᘁ)).obj (𝟙_ T) ⊗ (E.tensor.obj D.obj).obj (𝟙_ T)) ⊙ₗ
        (internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T) ≅
      ((E.tensor.obj (𝟙_ T)).obj (ᘁᘁV) ⊗ (E.tensor.obj D.obj).obj (𝟙_ T)) ⊙ₗ
        (internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T) :=
  αₗ _ _ _ ≪≫
    ((curriedAction P (RightMod P ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))).flip.obj
      ((E.tensor.obj D.obj).obj (𝟙_ T) ⊙ₗ (internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T))).mapIso
      (E.boxDoubleDualIso e₁ V).symm ≪≫
    hopfFreeSwapTildeModIso φ D V ≪≫
    ((curriedAction P (RightMod P ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))).flip.obj
      ((E.tensor.obj D.obj).obj (𝟙_ T) ⊙ₗ (internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T))).mapIso
      (E.boxDoubleDualIsoOp e₂ V) ≪≫
    (αₗ _ _ _).symm

noncomputable def dualDistinguishedUnitIso : (E.tensor.obj D.obj).obj (𝟙_ T) ≅ 𝟙_ P :=
  letI := E.tensorMonoidal
  (E.tensor.mapIso u.symm).app (𝟙_ T) ≪≫
    (Functor.Monoidal.εIso ((𝟭 T).prod (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)).symm

noncomputable def radfordFreeIso
    (e₁ : ∀ V : T, (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P) ≅ (E.tensor.obj (Vᘁ)).obj (𝟙_ T))
    (e₂ : ∀ V : T, (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁV))
    (V : T) :
    E.freeBoxFunctor.obj ((Vᘁ)ᘁ) ≅ E.freeBoxFunctor.obj (ᘁᘁV) :=
  ((curriedAction P (RightMod P ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))).flip.obj
      ((internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T))).mapIso
      (whiskerLeftIso _ (dualDistinguishedUnitIso D u) ≪≫ ρ_ _).symm ≪≫
    hopfFreeSwapTildeBoxIso φ D e₁ e₂ V ≪≫
    ((curriedAction P (RightMod P ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))).flip.obj
      ((internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T))).mapIso
      (whiskerLeftIso _ (dualDistinguishedUnitIso D u) ≪≫ ρ_ _) ≪≫
    (hopfFreeSwapIso φ (ᘁᘁV)).symm

def IsRadfordIso
    (e₁ : ∀ V : T, (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P) ≅ (E.tensor.obj (Vᘁ)).obj (𝟙_ T))
    (e₂ : ∀ V : T, (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁV))
    (δ : ∀ V : T, (Vᘁ)ᘁ ≅ ᘁᘁV) : Prop :=
  ∀ V : T, E.freeBoxFunctor.map (δ V).hom = (radfordFreeIso φ D u e₁ e₂ V).hom

noncomputable def radfordIso
    (e₁ : ∀ V : T, (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P) ≅ (E.tensor.obj (Vᘁ)).obj (𝟙_ T))
    (e₂ : ∀ V : T, (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁV))
    (V : T) : (Vᘁ)ᘁ ≅ ᘁᘁV :=
  haveI := (hasFreeBoxDescent φ).1
  haveI := (hasFreeBoxDescent φ).2
  E.freeBoxFunctor.preimageIso (radfordFreeIso φ D u e₁ e₂ V)

theorem isRadfordIso_iff_eq_radfordIso
    (e₁ : ∀ V : T, (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P) ≅ (E.tensor.obj (Vᘁ)).obj (𝟙_ T))
    (e₂ : ∀ V : T, (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁV))
    (δ : ∀ V : T, (Vᘁ)ᘁ ≅ ᘁᘁV) :
    IsRadfordIso φ D u e₁ e₂ δ ↔ δ = radfordIso φ D u e₁ e₂ := by
  have := (hasFreeBoxDescent φ).1
  have := (hasFreeBoxDescent φ).2
  constructor
  · intro hδ
    funext V
    ext
    apply E.freeBoxFunctor.map_injective
    rw [hδ V]
    simp [radfordIso]
  · rintro rfl V
    simp [radfordIso]

theorem existsUnique_isRadfordIso
    (e₁ : ∀ V : T, (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P) ≅ (E.tensor.obj (Vᘁ)).obj (𝟙_ T))
    (e₂ : ∀ V : T, (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁV)) :
    ∃! δ : ∀ V : T, (Vᘁ)ᘁ ≅ ᘁᘁV, IsRadfordIso φ D u e₁ e₂ δ :=
  ⟨radfordIso φ D u e₁ e₂, (isRadfordIso_iff_eq_radfordIso φ D u e₁ e₂ _).2 rfl,
    fun δ hδ => (isRadfordIso_iff_eq_radfordIso φ D u e₁ e₂ δ).1 hδ⟩

noncomputable def radfordEquivalence
    (e₁ : ∀ V : T, (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P) ≅ (E.tensor.obj (Vᘁ)).obj (𝟙_ T))
    (e₂ : ∀ V : T, (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁV))
    (V : T) : V ≅ ((((Vᘁ)ᘁ)ᘁ)ᘁ) :=
  MonoidalCategory.leftDualDoubleDualIso V ≪≫ (radfordIso φ D u e₁ e₂ ((Vᘁ)ᘁ)).symm

end Radford

end EnvelopingCategory

namespace MonoidalCategory

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Abelian T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P]
  [MonoidalLeftAction P T] [MonoidalLeftAction.HasInternalHom P T]
  [RightRigidCategory P] [RigidCategory T]

def PivotalStructure.IsSpherical [IsFiniteTensorCategory k T] [IsAbsolutelySimple k (𝟙_ T)]
    {E : EnvelopingCategory k T P} (hE : E.IsNaturalAction) (D : E.DualDistinguishedObject hE)
    (e₁ : ∀ V : T, (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P) ≅ (E.tensor.obj (Vᘁ)).obj (𝟙_ T))
    (e₂ : ∀ V : T, (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁV))
    (_he : E.IsBoxDualIso e₁ e₂) (P' : PivotalStructure T) : Prop :=
  IsDistinguishedInvertibleObject (𝟙_ T) ∧
    ∃ u : 𝟙_ T ≅ D.obj, ∀ V : T,
      (P'.iso V).hom ≫ (P'.iso ((Vᘁ)ᘁ)).hom =
        (EnvelopingCategory.radfordEquivalence (Classical.choose hE.2) D u e₁ e₂ V).hom

end MonoidalCategory

end CategoryTheory
