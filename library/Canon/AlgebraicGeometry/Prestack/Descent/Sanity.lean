import Canon.AlgebraicGeometry.Prestack.Descent
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
import Mathlib.CategoryTheory.SingleObj
import Canon.Models.ExtendScalarsMonoidal

universe w v u v' u' v₁ u₁

open CategoryTheory Limits Opposite Simplicial
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor.DescentSanity

section Cech

variable {𝒞 : Type u} [Category.{v} 𝒞]

/-- The wide pullback of copies of `𝟙 B` is `B`, by its base projection.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §5.5.1.
Catalogue: rt-con-ech-nerve-cosimplicial-category-global-sections. -/
noncomputable def widePullbackIdIso (J : Type) (B : 𝒞)
    [HasWidePullback.{0} B (fun _ : J => B) fun _ => 𝟙 B] :
    widePullback B (fun _ : J => B) (fun _ => 𝟙 B) ≅ B where
  hom := WidePullback.base _
  inv := WidePullback.lift (𝟙 B) (fun _ => 𝟙 B) fun _ => Category.id_comp _
  hom_inv_id := WidePullback.hom_ext _ _ _
    (fun j => by
      simp only [Category.assoc, WidePullback.lift_π, Category.comp_id, Category.id_comp]
      exact (WidePullback.π_arrow _ j).symm.trans (Category.comp_id _))
    (by simp only [Category.assoc, WidePullback.lift_base, Category.comp_id, Category.id_comp])
  inv_hom_id := by simp only [WidePullback.lift_base]

/-- A pseudofunctor sends an isomorphism `X ≅ Y` to an equivalence `G(X) ≌ G(Y)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §5.5.1.
Catalogue: rt-con-ech-nerve-cosimplicial-category-global-sections. -/
noncomputable def equivOfIso (G : LocallyDiscrete 𝒞ᵒᵖ ⥤ᵖ Cat.{v', u'}) {X Y : 𝒞} (e : X ≅ Y) :
    Equivalence (G.obj ⟨op X⟩) (G.obj ⟨op Y⟩) :=
  Equivalence.mk (G.map e.inv.op.toLoc).toFunctor (G.map e.hom.op.toLoc).toFunctor
    (Cat.Hom.toNatIso ((G.mapId ⟨op X⟩).symm ≪≫ G.mapComp' e.inv.op.toLoc e.hom.op.toLoc (𝟙 _)
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, e.hom_inv_id, op_id, Quiver.Hom.id_toLoc])))
    (Cat.Hom.toNatIso ((G.mapComp' e.hom.op.toLoc e.inv.op.toLoc (𝟙 _)
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, e.inv_hom_id, op_id,
        Quiver.Hom.id_toLoc])).symm ≪≫ G.mapId ⟨op Y⟩))

/-- In degree `n` the Čech cosimplicial category is `G` of the `(n + 1)`-fold fibre product
`U ×_Y ⋯ ×_Y U` (so degree `0` is `G(U)`, degree `1` is `G(U ×_Y U)`).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §5.5.1.
Catalogue: rt-con-ech-nerve-cosimplicial-category-global-sections. -/
theorem cech_obj [HasFiniteWidePullbacks 𝒞] (G : LocallyDiscrete 𝒞ᵒᵖ ⥤ᵖ Cat.{v', u'})
    (f : Arrow 𝒞) (n : ℕ) :
    (G.cech f).obj ⟨⦋n⦌⟩ =
      G.obj ⟨op (widePullback.{0} f.right (fun _ : Fin (n + 1) => f.left) fun _ => f.hom)⟩ :=
  rfl

/-- For the identity cover `Y → Y` every term of the Čech cosimplicial category is
equivalent to `G(Y)` (the constant cosimplicial category).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §5.5.1.
Catalogue: rt-con-ech-nerve-cosimplicial-category-global-sections. -/
theorem cech_identityCover [HasFiniteWidePullbacks 𝒞] (G : LocallyDiscrete 𝒞ᵒᵖ ⥤ᵖ Cat.{v', u'})
    (Y : 𝒞) (n : ℕ) : Nonempty (Equivalence ((G.cech (Arrow.mk (𝟙 Y))).obj ⟨⦋n⦌⟩) (G.obj ⟨op Y⟩)) :=
  ⟨equivOfIso G (widePullbackIdIso (Fin (n + 1)) Y)⟩

/-- Test, map level: for the identity cover `Y → Y` every structure functor of the Čech
cosimplicial category is an equivalence (the constant cosimplicial category, up to equivalence).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §5.5.1.
Catalogue: rt-con-ech-nerve-cosimplicial-category-global-sections. -/
theorem cech_identityCover_map [HasFiniteWidePullbacks 𝒞]
    (G : LocallyDiscrete 𝒞ᵒᵖ ⥤ᵖ Cat.{v', u'}) (Y : 𝒞) {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    ((G.cech (Arrow.mk (𝟙 Y))).map α.toLoc).toFunctor.IsEquivalence := by
  let h := (Arrow.mk (𝟙 Y)).cechNerve.map α.op
  have hb : h ≫ (widePullbackIdIso (Fin (m + 1)) Y).hom = (widePullbackIdIso (Fin (n + 1)) Y).hom :=
    WidePullback.lift_base _ _ _ _
  have : IsIso (h ≫ (widePullbackIdIso (Fin (m + 1)) Y).hom) := by rw [hb]; infer_instance
  have : IsIso h := IsIso.of_isIso_comp_right h (widePullbackIdIso (Fin (m + 1)) Y).hom
  exact (equivOfIso G (asIso h).symm).isEquivalence_functor

/-- The one-fold wide pullback of `f : U ⟶ Y` is `U`, by its projection.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §5.5.1.
Catalogue: rt-con-ech-nerve-cosimplicial-category-global-sections. -/
noncomputable def widePullbackFinOneIso (f : Arrow 𝒞)
    [HasWidePullback.{0} f.right (fun _ : Fin 1 => f.left) fun _ => f.hom] :
    widePullback f.right (fun _ : Fin 1 => f.left) (fun _ => f.hom) ≅ f.left where
  hom := WidePullback.π _ 0
  inv := WidePullback.lift f.hom (fun _ => 𝟙 f.left) fun _ => Category.id_comp _
  hom_inv_id := WidePullback.hom_ext _ _ _
    (fun j => by
      rw [Subsingleton.elim j 0]
      simp only [Category.assoc, WidePullback.lift_π, Category.comp_id, Category.id_comp])
    (by
      simp only [Category.assoc, WidePullback.lift_base, Category.id_comp]
      exact WidePullback.π_arrow _ 0)
  inv_hom_id := WidePullback.lift_π _ _ _ _ _

/-- Degree `0` of the Čech cosimplicial category of a cover `f : U ⟶ Y` is `G(U)`: the one-fold
fibre product is `U`, so `(G.cech f)([0]) ≌ G(U)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §5.5.1.
Catalogue: rt-con-ech-nerve-cosimplicial-category-global-sections. -/
theorem cech_zero_equiv (G : LocallyDiscrete 𝒞ᵒᵖ ⥤ᵖ Cat.{v', u'}) (f : Arrow 𝒞)
    [∀ n : ℕ, HasWidePullback.{0} f.right (fun _ : Fin (n + 1) => f.left) fun _ => f.hom] :
    Nonempty (Equivalence ((G.cech f).obj ⟨⦋0⦌⟩) (G.obj ⟨op f.left⟩)) :=
  ⟨equivOfIso G (widePullbackFinOneIso f)⟩

end Cech

section Enhanced

open MonoidalCategory MonoidalCategory.MonoidalLeftAction Functor.OplaxMonoidal

variable {I : Type u₁} [Category.{v₁} I] {A C : LocallyDiscrete I ⥤ᵖ Cat.{v', u'}}
  [∀ i : I, MonoidalCategory (A.obj ⟨i⟩)] [MonoidalTransitions A]
  [∀ i : I, MonoidalLeftAction (A.obj ⟨i⟩) (C.obj ⟨i⟩)] {a : LocalAction A C}

/-- The unit of `QCoh(Y) = Tot A` is pointwise: its value at `(S, y)` is `𝟙_{QCoh(S)} = O_S`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.1.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem tensorUnit_eval (i : I) : (Tot.eval A i).obj (Tot.tensorUnit A) = 𝟙_ (A.obj ⟨i⟩) :=
  rfl

/-- The tensor product of `QCoh(Y) = Tot A` is pointwise: `(F ⊗ G)|_{(S,y)} = F|_{(S,y)} ⊗
G|_{(S,y)}`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.1.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem tensorObj_eval (F G : Tot A) (i : I) :
    (Tot.eval A i).obj (Tot.tensorObj A F G) = (Tot.eval A i).obj F ⊗ (Tot.eval A i).obj G :=
  rfl

/-- An isomorphism of `Tot F` from isomorphisms of the components compatible with the
gluing maps.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def totIsoMk {F : LocallyDiscrete I ⥤ᵖ Cat.{v', u'}} {K L : Tot F}
    (e : ∀ i, K.obj.obj i ≅ L.obj.obj i)
    (he : ∀ {i j : I} (f : i ⟶ j),
      K.obj.map f ≫ (e j).hom = (F.map f.toLoc).toFunctor.map (e i).hom ≫ L.obj.map f) :
    K ≅ L where
  hom := ObjectProperty.homMk { app := fun i => (e i).hom, naturality := he }
  inv := ObjectProperty.homMk
    { app := fun i => (e i).inv
      naturality := fun {i j} f => by
        rw [← cancel_epi ((F.map f.toLoc).toFunctor.map (e i).hom), ← Functor.map_comp_assoc,
          Iso.hom_inv_id, Functor.map_id, Category.id_comp, ← reassoc_of% (he f),
          Iso.hom_inv_id, Category.comp_id] }
  hom_inv_id := ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun i => (e i).hom_inv_id))
  inv_hom_id := ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun i => (e i).inv_hom_id))

/-- The unit law in `Γ(Y, C) = Tot C`, glued from the local unit laws: `𝟙_{QCoh(Y)} · c ≅ c`,
with components the restriction isomorphisms `act_eval` followed by the unit isomorphisms
`𝟙 ⊙ c|_{(S,y)} ≅ c|_{(S,y)}` of the local actions (the field `unitIso` is not used). It needs the
local actions to be unital and the restriction functors to preserve the unit isomorphisms.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem enhancedSections_unitLaw (E : EnhancedSections A C a) (c : Tot C) :
    Nonempty ((E.act.obj (Tot.tensorUnit A)).obj c ≅ c) := by
  refine ⟨totIsoMk (fun i => ((E.act_eval i).app (Tot.tensorUnit A)).app c ≪≫
    λₗ[A.obj ⟨i⟩] ((Tot.eval C i).obj c)) fun {i j} f => ?_⟩
  have h := E.act_eval_trans f (Tot.tensorUnit A) c
  have hu := a.naturality_unit f ((Tot.eval C i).obj c)
  have key := (MonoidalLeftAction.actionUnitIso_hom_naturality (C := A.obj ⟨j⟩)
    ((Tot.evalTrans C f).app c)).symm
  change (Tot.evalTrans C f).app _ ≫ ((E.act_eval j).hom.app (Tot.tensorUnit A)).app c ≫
      (λₗ[A.obj ⟨j⟩] ((Tot.eval C j).obj c)).hom =
    (C.map f.toLoc).toFunctor.map (((E.act_eval i).hom.app (Tot.tensorUnit A)).app c ≫
      (λₗ[A.obj ⟨i⟩] ((Tot.eval C i).obj c)).hom) ≫ (Tot.evalTrans C f).app c
  erw [Functor.map_comp, hu, reassoc_of% h, Category.assoc, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) key))

/-- The action of an `EnhancedSections` is unique up to isomorphism: two actions of
`QCoh(Y) = Tot A` on `Γ(Y, C) = Tot C` restricting to the same pseudonatural local actions `a`,
compatibly with the gluing maps, are isomorphic (the sign twist `sgn ⊗ F ⊗ c` of `F ⊗ c` on
`Rep(ℤ/2)` restricts to the same components but not to the same gluing maps).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem enhancedSections_act_unique (E E' : EnhancedSections A C a) :
    Nonempty (E.act ≅ E'.act) := by
  let η : ∀ i : I, E.act ⋙ (Functor.whiskeringRight _ _ _).obj (Tot.eval C i) ≅
      E'.act ⋙ (Functor.whiskeringRight _ _ _).obj (Tot.eval C i) :=
    fun i => E.act_eval i ≪≫ (E'.act_eval i).symm
  have hη : ∀ {i j : I} (f : i ⟶ j) (F : Tot A) (c : Tot C),
      (Tot.evalTrans C f).app ((E.act.obj F).obj c) ≫ ((η j).hom.app F).app c =
        (C.map f.toLoc).toFunctor.map (((η i).hom.app F).app c) ≫
          (Tot.evalTrans C f).app ((E'.act.obj F).obj c) := by
    intro i j f F c
    simp only [η, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    rw [reassoc_of% (E.act_eval_trans f F c), Functor.map_comp, Category.assoc, cancel_epi,
      ← cancel_epi ((C.map f.toLoc).toFunctor.map (((E'.act_eval i).hom.app F).app c)),
      ← Functor.map_comp_assoc, Iso.hom_inv_id_app_app, Functor.map_id, Category.id_comp,
      ← reassoc_of% (E'.act_eval_trans f F c), Iso.hom_inv_id_app_app]
    exact Category.comp_id _
  let φ : ∀ (F : Tot A) (c : Tot C), (E.act.obj F).obj c ⟶ (E'.act.obj F).obj c :=
    fun F c => ObjectProperty.homMk
      { app := fun i => ((η i).hom.app F).app c
        naturality := fun f => hη f F c }
  let ψ : ∀ (F : Tot A) (c : Tot C), (E'.act.obj F).obj c ⟶ (E.act.obj F).obj c :=
    fun F c => ObjectProperty.homMk
      { app := fun i => ((η i).inv.app F).app c
        naturality := fun {i j} f => by
          change (Tot.evalTrans C f).app ((E'.act.obj F).obj c) ≫ ((η j).inv.app F).app c =
            (C.map f.toLoc).toFunctor.map (((η i).inv.app F).app c) ≫
              (Tot.evalTrans C f).app ((E.act.obj F).obj c)
          rw [← cancel_epi ((C.map f.toLoc).toFunctor.map (((η i).hom.app F).app c)),
            ← reassoc_of% hη f F c, ← Functor.map_comp_assoc]
          simp only [Iso.hom_inv_id_app_app, Functor.map_id, Category.id_comp]
          exact Category.comp_id ((Tot.evalTrans C f).app ((E.act.obj F).obj c)) }
  refine ⟨NatIso.ofComponents (fun F => NatIso.ofComponents (fun c =>
    { hom := φ F c
      inv := ψ F c
      hom_inv_id := ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun i =>
        congrArg (fun t => NatTrans.app t c) (congrArg (fun t => NatTrans.app t F)
          (η i).hom_inv_id)))
      inv_hom_id := ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun i =>
        congrArg (fun t => NatTrans.app t c) (congrArg (fun t => NatTrans.app t F)
          (η i).inv_hom_id))) }) fun {c c'} β =>
      ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun i =>
        ((η i).hom.app F).naturality β))) fun {F F'} α => ?_⟩
  ext c : 2
  exact ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun i =>
    congrArg (fun t => NatTrans.app t c) ((η i).hom.naturality α)))

/-- Degenerate case: over the empty prestack (no affine points) the enhancement exists.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem enhancedSections_of_isEmpty [IsEmpty I] : Nonempty (EnhancedSections A C a) :=
  ⟨{ act := (Functor.const _).obj (𝟭 _)
     act_eval := fun i => isEmptyElim i
     act_eval_trans := fun {i} => isEmptyElim i
     unitIso := Iso.refl _
     unitIso_eval := fun i => isEmptyElim i
     assocIso := fun _ _ => Iso.refl _
     assocIso_eval := fun _ _ i => isEmptyElim i }⟩

/-- Every pseudonatural family of local actions `a` has an enhancement: `QCoh(Y)` acts on
`Γ(Y, C)` by `F · c = (i ↦ F(i) ⊙ c(i))`, restricting to `a` (`LocalAction.enhancedSections`).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem enhancedSections_nonempty : Nonempty (EnhancedSections A C a) :=
  ⟨a.enhancedSections⟩

end Enhanced

section ConstantDiagram

open MonoidalCategory

variable (I : Type u) [Category.{v} I] (M : Type (u + 1)) [Category.{u} M]

/-- The constant diagram of categories with value `M` over `I`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def constDiagram : LocallyDiscrete I ⥤ᵖ Cat.{u, u + 1} :=
  ((Functor.const I).obj (Cat.of M)).toPseudofunctor'

variable {I M} [MonoidalCategory M]

/-- The monoidal structure of `M` at each point of the constant diagram.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
instance constMonoidal (i : I) : MonoidalCategory ((constDiagram I M).obj ⟨i⟩) :=
  inferInstanceAs (MonoidalCategory M)

/-- `M` acting on itself by `⊗` at each point of the constant diagram.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
instance constSelfAction (i : I) :
    MonoidalLeftAction ((constDiagram I M).obj ⟨i⟩) ((constDiagram I M).obj ⟨i⟩) :=
  inferInstanceAs (MonoidalLeftAction M M)

/-- The identity transition functors of the constant diagram are strong monoidal,
compatibly with the (identity) unit and composition isomorphisms.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
instance constMonoidalTransitions : MonoidalTransitions (constDiagram I M) where
  monoidal _ := inferInstanceAs (Functor.Monoidal (𝟭 M))
  mapId_η _ := rfl
  mapId_δ _ X Y := by
    change 𝟙 _ = 𝟙 _ ≫ (𝟙 X ⊗ₘ 𝟙 Y)
    simp only [Category.id_comp, id_tensorHom_id]
  mapComp_η _ _ := by
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 (𝟙_ M)
    simp only [Category.id_comp]
  mapComp_δ _ _ X Y := by
    change 𝟙 _ ≫ (𝟙 X ⊗ₘ 𝟙 Y) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp, id_tensorHom_id]

/-- `M` acting on itself by `⊗` over the constant diagram, the restriction isomorphisms
being identities.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def constTensorLocalAction : LocalAction (constDiagram I M) (constDiagram I M) where
  naturality _ := Iso.refl _
  naturality_id _ F c := by
    change 𝟙 _ ≫ (𝟙 F ▷ c) ≫ (F ◁ 𝟙 c) = 𝟙 _
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp]
  naturality_comp _ _ F c := by
    change 𝟙 _ ≫ (𝟙 F ▷ c) ≫ (F ◁ 𝟙 c) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp]
  naturality_unit _ c :=
    (show ∀ c : M, (λ_ c).hom = 𝟙 _ ≫ (𝟙 (𝟙_ M) ▷ c) ≫ (λ_ c).hom by
      intro c
      simp only [id_whiskerRight, Category.id_comp]) c
  naturality_assoc _ F G c := by
    change (α_ F G c).hom ≫ 𝟙 _ ≫ (F ◁ 𝟙 (G ⊗ c)) = 𝟙 _ ≫ (𝟙 (F ⊗ G) ▷ c) ≫ (α_ F G c).hom
    simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]

/-- For the constant diagram `M` acting on itself by `⊗` (for `M = ℚ-Mod` over
`SingleObj (ℤ/2)`, `QCoh(B(ℤ/2)) = Rep_ℚ(ℤ/2)` acting on itself), the canonical enhancement acts by
the pointwise tensor product `Tot.tensorObj` of `Tot`: `(K · L)(i) = K(i) ⊗ L(i)`, with gluing maps
`K(f) ⊗ L(f)` (the tensor product of representations).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem enhancedSections_constTensor (K L : Tot (constDiagram I M)) {i j : I} (f : i ⟶ j) :
    ((constTensorLocalAction.enhancedSections.act.obj K).obj L).obj.obj i =
        (Tot.tensorObj _ K L).obj.obj i ∧
      ((constTensorLocalAction.enhancedSections.act.obj K).obj L).obj.map f =
        (Tot.tensorObj _ K L).obj.map f := by
  refine ⟨rfl, ?_⟩
  change 𝟙 _ ≫ (K.obj.map f ▷ _) ≫ (_ ◁ L.obj.map f) = 𝟙 _ ≫ (K.obj.map f ⊗ₘ L.obj.map f)
  rw [MonoidalCategory.tensorHom_def]

/-- `QCoh(B(ℤ/2)) = Rep_ℚ(ℤ/2)` on the single affine point `Spec ℚ → B(ℤ/2)` (index
`SingleObj (ℤ/2)`, the automorphisms of the point): `QCoh(Spec ℚ) = ℚ-Mod` with `⊗_ℚ`, the
automorphisms acting by the identity pullback functor, which is strong monoidal. Every `η`, `δ`,
unit and composition isomorphism is an identity, so the four clauses hold by identities: a
degenerate diagram of monoidal categories. No `ℤ/2` is seen by any field.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.1.
Catalogue: rt-con-global-sections-functor-enh-y. -/
instance qcohBZ2 :
    MonoidalTransitions (constDiagram (SingleObj (Multiplicative (ZMod 2))) (ModuleCat.{0} ℚ)) :=
  constMonoidalTransitions

end ConstantDiagram

section RepZ2

open MonoidalCategory

noncomputable section

variable {I : Type u} [Category.{v} I] {M : Type (u + 1)} [Category.{u} M]

/-- The component `K i ∈ M` of a section of the constant diagram.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def secObj (K : Pseudofunctor.Tot (constDiagram I M)) (i : I) : M := K.obj.obj i

/-- The structure map `K i ⟶ K j` of a section of the constant diagram.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def secMap (K : Pseudofunctor.Tot (constDiagram I M)) {i j : I} (f : i ⟶ j) :
    secObj K i ⟶ secObj K j := K.obj.map f

/-- The component of a morphism of sections of the constant diagram.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def secHom {K L : Pseudofunctor.Tot (constDiagram I M)} (α : K ⟶ L) (i : I) :
    secObj K i ⟶ secObj L i := α.hom.app i

/-- The structure maps of a section of the constant diagram are unital.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem secMap_id (K : Pseudofunctor.Tot (constDiagram I M)) (i : I) :
    secMap K (𝟙 i) = 𝟙 _ := by
  have := K.obj.map_id i
  simp [constDiagram] at this
  exact this

/-- The structure maps of a section of the constant diagram compose.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem secMap_comp (K : Pseudofunctor.Tot (constDiagram I M)) {i j k : I} (f : i ⟶ j)
    (g : j ⟶ k) : secMap K (f ≫ g) = secMap K f ≫ secMap K g := by
  refine (K.obj.map_comp f g).trans ?_
  simp [constDiagram, secMap]
  exact Category.id_comp (obj := M) _

/-- The structure maps of a section of the constant diagram are invertible.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
scoped instance secMap_isIso (K : Pseudofunctor.Tot (constDiagram I M)) {i j : I} (f : i ⟶ j) :
    IsIso (secMap K f) :=
  K.property f

/-- The components of a morphism of sections commute with the structure maps.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
@[reassoc]
theorem secHom_naturality {K L : Pseudofunctor.Tot (constDiagram I M)} (α : K ⟶ L) {i j : I}
    (f : i ⟶ j) : secMap K f ≫ secHom α j = secHom α i ≫ secMap L f :=
  α.hom.naturality f

/-- A section of the constant diagram from a family `X i ∈ M` with invertible, unital
and composable structure maps.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def mkSec (X : I → M) (φ : ∀ {i j : I}, (i ⟶ j) → (X i ⟶ X j)) (hid : ∀ i, φ (𝟙 i) = 𝟙 _)
    (hcomp : ∀ {i j k : I} (f : i ⟶ j) (g : j ⟶ k), φ (f ≫ g) = φ f ≫ φ g)
    (hiso : ∀ {i j : I} (f : i ⟶ j), IsIso (φ f)) : Pseudofunctor.Tot (constDiagram I M) where
  obj :=
    { obj := X
      map := φ
      map_id i := by
        rw [hid]
        simp [constDiagram]
        rfl
      map_comp f g := by
        rw [hcomp]
        simp [constDiagram]
        exact (Category.id_comp (obj := M) _).symm }
  property _ _ f := hiso f

/-- A morphism of sections of the constant diagram from compatible components.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def homOfSec {K L : Pseudofunctor.Tot (constDiagram I M)} (φ : ∀ i, secObj K i ⟶ secObj L i)
    (h : ∀ {i j : I} (f : i ⟶ j), secMap K f ≫ φ j = φ i ≫ secMap L f) : K ⟶ L :=
  ObjectProperty.homMk { app := φ, naturality := h }

/-- Morphisms of sections of the constant diagram are determined by their components.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem sec_hom_ext {K L : Pseudofunctor.Tot (constDiagram I M)} {α β : K ⟶ L}
    (h : ∀ i, secHom α i = secHom β i) : α = β :=
  ObjectProperty.hom_ext _ (Pseudofunctor.LaxSection.Hom.ext (funext h))

variable [MonoidalCategory M]

/-- An isomorphism of sections of the constant diagram from componentwise isomorphisms
compatible with the structure maps.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def isoOfSec {K L : Pseudofunctor.Tot (constDiagram I M)} (e : ∀ i, secObj K i ≅ secObj L i)
    (h : ∀ {i j : I} (f : i ⟶ j), secMap K f ≫ (e j).hom = (e i).hom ≫ secMap L f) : K ≅ L where
  hom := homOfSec (fun i => (e i).hom) h
  inv := homOfSec (fun i => (e i).inv) fun {i j} f => by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h f, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  hom_inv_id := sec_hom_ext fun i => (e i).hom_inv_id
  inv_hom_id := sec_hom_ext fun i => (e i).inv_hom_id

/-- The pointwise tensor product `(K ⊗ L) i = K i ⊗ L i` of two sections of the constant
diagram.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def tensorSection (K L : Pseudofunctor.Tot (constDiagram I M)) :
    Pseudofunctor.Tot (constDiagram I M) :=
  mkSec (fun i => secObj K i ⊗ secObj L i) (fun f => secMap K f ⊗ₘ secMap L f)
    (fun i => by simp [secMap_id])
    (fun f g => by simp [secMap_comp, tensorHom_comp_tensorHom])
    (fun f => inferInstance)

/-- The pointwise tensor product as an action of the pseudo-limit on itself.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def tensorAct :
    Pseudofunctor.Tot (constDiagram I M) ⥤ Pseudofunctor.Tot (constDiagram I M) ⥤
      Pseudofunctor.Tot (constDiagram I M) where
  obj K :=
    { obj L := tensorSection K L
      map β := homOfSec (fun i => secObj K i ◁ secHom β i) fun f => by
        change (secMap K f ⊗ₘ secMap _ f) ≫ _ = _ ≫ (secMap K f ⊗ₘ secMap _ f)
        simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
          Category.comp_id, secHom_naturality]
      map_id L := sec_hom_ext fun i => whiskerLeft_id _ _
      map_comp β γ := sec_hom_ext fun i => whiskerLeft_comp _ _ _ }
  map α :=
    { app L := homOfSec (fun i => secHom α i ▷ secObj L i) fun f => by
        change (secMap _ f ⊗ₘ secMap L f) ≫ _ = _ ≫ (secMap _ f ⊗ₘ secMap L f)
        simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
          Category.comp_id, secHom_naturality]
      naturality L L' β := sec_hom_ext fun i => whisker_exchange (secHom α i) (secHom β i) }
  map_id K := by
    ext L : 2
    exact sec_hom_ext fun i => id_whiskerRight _ _
  map_comp α α' := by
    ext L : 2
    exact sec_hom_ext fun i => comp_whiskerRight _ _ _

/-- The pointwise tensor product makes the pseudo-limit of the constant diagram `M` a
module over itself, restricting at every `i` to the action `⊗` of `M` on itself, with the
pointwise unitors and associators as unit and associativity isomorphisms.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def tensorEnhancedSections :
    Pseudofunctor.EnhancedSections (constDiagram I M) (constDiagram I M)
      constTensorLocalAction where
  act := tensorAct
  act_eval _ := NatIso.ofComponents
    (fun K => NatIso.ofComponents (fun L => Iso.refl _) fun β => by
      simp only [Iso.refl_hom]
      exact (Category.comp_id (obj := M) _).trans (Category.id_comp (obj := M) _).symm)
    fun α => by
      ext L
      exact (Category.comp_id (obj := M) _).trans (Category.id_comp (obj := M) _).symm
  act_eval_trans f K L := by
    change (secMap K f ⊗ₘ secMap L f) ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ≫ (secMap K f ▷ secObj L _) ≫ (_ ◁ secMap L f)
    simp [MonoidalCategory.tensorHom_def]
  unitIso := NatIso.ofComponents
    (fun L => isoOfSec (fun i => λ_ (secObj L i)) fun f => by
      change (𝟙 (𝟙_ M) ⊗ₘ secMap L f) ≫ _ = _
      simp
      rfl)
    fun β => sec_hom_ext fun i => by
      change (𝟙_ M ◁ secHom β i) ≫ (leftUnitor _).hom = (leftUnitor _).hom ≫ secHom β i
      simp
  unitIso_eval _ L := by
    change (λ_ (secObj L _)).hom = 𝟙 _ ≫ (λ_ (secObj L _)).hom
    simp
  assocIso K K' := NatIso.ofComponents
    (fun L => isoOfSec (fun i => α_ (secObj K i) (secObj K' i) (secObj L i)) fun f => by
      change ((𝟙 _ ≫ (secMap K f ⊗ₘ secMap K' f)) ⊗ₘ secMap L f) ≫ _ =
        _ ≫ (secMap K f ⊗ₘ (secMap K' f ⊗ₘ secMap L f))
      simp)
    fun β => sec_hom_ext fun i => by
      change ((secObj K i ⊗ secObj K' i) ◁ secHom β i) ≫ (MonoidalCategory.associator _ _ _).hom =
        (MonoidalCategory.associator _ _ _).hom ≫ (secObj K i ◁ secObj K' i ◁ secHom β i)
      simp
  assocIso_eval K K' _ L := by
    change (α_ (secObj K _) (secObj K' _) (secObj L _)).hom =
      𝟙 _ ≫ (α_ (secObj K _) (secObj K' _) (secObj L _)).hom ≫ (secObj K _ ◁ 𝟙 _) ≫ 𝟙 _
    simp

/-- The index of `B(ℤ/2)` seen on its single affine point `Spec ℚ → B(ℤ/2)`: one object, whose
automorphisms are the group `ℤ/2`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
abbrev PtBZ2 : Type := SingleObj (Multiplicative (ZMod 2))

/-- `QCoh/Y` for `Y = B(ℤ/2)` over `ℚ` on its affine point: the constant diagram `ℚ-Mod`, the
automorphisms of the point acting by the identity pullback functor.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §1.1.4.
Catalogue: rt-con-global-sections-functor-enh-y. -/
abbrev qcohBZ2Diagram : LocallyDiscrete PtBZ2 ⥤ᵖ Cat.{0, 1} :=
  constDiagram PtBZ2 (ModuleCat.{0} ℚ)

/-- The local actions of `QCoh` on the sheaf of categories `QCoh/Y`, `Y = B(ℤ/2)`, over the single
affine point `Spec ℚ → B(ℤ/2)`: `ℚ-Mod` acting on itself by `⊗_ℚ`, the automorphisms of the
point acting by the identity restriction isomorphisms. The restriction functors are identities,
so the module-functor clauses hold by identities: a degenerate local action.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def repZ2Act : Pseudofunctor.LocalAction qcohBZ2Diagram qcohBZ2Diagram :=
  constTensorLocalAction

/-- `Γ^enh(B(ℤ/2), QCoh/Y)`, at `Y = B(ℤ/2)` over `ℚ`, of the source's basic sheaf of categories
(§1.1.4, p. 10), `QCoh/Y`.
Here `Γ(B(ℤ/2), QCoh/Y) = QCoh(B(ℤ/2))` is modelled by `Rep_ℚ(ℤ/2)`, the pseudo-limit of
the constant diagram `ℚ-Mod` over `ℤ/2` (a section is a `ℚ`-module `V` with an action
`σ ↦ V(σ)` of `ℤ/2`), acting on itself by the tensor product of representations
`(V · W)(σ) = V(σ) ⊗ W(σ)`, which restricts at the point of `B(ℤ/2)` to `⊗_ℚ` on `ℚ-Mod`.
The local action `repZ2Act` is degenerate: in `act_eval_trans` only the gluing maps `V(σ)`,
`W(σ)` are not identities; the tensor product of representations is over the degenerate
`repZ2Act`, and only the gluing by the `ℤ/2`-actions is in earnest. The index is one point with
automorphisms `ℤ/2` (a one-object atlas modelling `B(ℤ/2)`), not all affines over `B(ℤ/2)`.
The enhanced action on global sections is the one of GLC II §B.8.5 (p. 270); the source
(§0.2.3, p. 4) discusses the action on `Γ(Y, C)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def repZ2 : Pseudofunctor.EnhancedSections qcohBZ2Diagram qcohBZ2Diagram repZ2Act :=
  tensorEnhancedSections

/-- The generator `σ` of `ℤ/2`, the non-trivial automorphism of the point of `B(ℤ/2)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def sigmaZ2 : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- Every element of `ℤ/2` is `1` or `σ`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem z2_cases (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = sigmaZ2 := by
  revert g
  decide

/-- `σ ≠ 1` and `σ * σ = 1` in `ℤ/2`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem sigmaZ2_spec : sigmaZ2 ≠ 1 ∧ sigmaZ2 * sigmaZ2 = 1 := by
  decide

/-- The action of `g ∈ ℤ/2` on the sign representation: `1 ↦ 𝟙`, `σ ↦ -𝟙`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def sgnMap (g : Multiplicative (ZMod 2)) : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ :=
  if g = 1 then 𝟙 _ else -𝟙 _

/-- The sign action is multiplicative.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem sgnMap_mul (f g : Multiplicative (ZMod 2)) : sgnMap (g * f) = sgnMap f ≫ sgnMap g := by
  rcases z2_cases f with rfl | rfl <;> rcases z2_cases g with rfl | rfl <;>
    simp [sgnMap, sigmaZ2_spec]

/-- Each sign action is invertible (it is its own inverse).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem sgnMap_isIso (g : Multiplicative (ZMod 2)) : IsIso (sgnMap g) :=
  ⟨⟨sgnMap g,
    by rw [← sgnMap_mul]; rcases z2_cases g with rfl | rfl <;> simp [sgnMap, sigmaZ2_spec],
    by rw [← sgnMap_mul]; rcases z2_cases g with rfl | rfl <;> simp [sgnMap, sigmaZ2_spec]⟩⟩

/-- The sign representation `sgn ∈ Rep_ℚ(ℤ/2) = Γ(B(ℤ/2), QCoh/Y)`: the line `ℚ` with `σ`
acting by `-1`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def sgn : Pseudofunctor.Tot qcohBZ2Diagram :=
  mkSec (fun _ => ModuleCat.of ℚ ℚ) (fun {_ _} (g : Multiplicative (ZMod 2)) => sgnMap g)
    (fun _ => if_pos rfl) (fun f g => sgnMap_mul f g) (fun f => sgnMap_isIso f)

/-- Identification of the action of `repZ2`: `V · W` is the tensor product of representations,
`(V · W)(∗) = V(∗) ⊗_ℚ W(∗)` with `σ` acting by `V(σ) ⊗ W(σ)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem repZ2_act (V W : Pseudofunctor.Tot qcohBZ2Diagram) (i : PtBZ2) (g : i ⟶ i) :
    ((repZ2.act.obj V).obj W).obj.obj i = V.obj.obj i ⊗ W.obj.obj i ∧
      ((repZ2.act.obj V).obj W).obj.map g = V.obj.map g ⊗ₘ W.obj.map g :=
  ⟨rfl, rfl⟩

/-- The source's first assertion about this term (§0.2.3), in a non-trivial case: the
action of `QCoh(B(ℤ/2))` on `Γ(B(ℤ/2), QCoh/Y)` sees the `ℤ/2`-actions, `σ` acting on
`sgn · sgn` by `(-1) ⊗ (-1) = 1` although it acts on `sgn` by `-1 ≠ 1`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem repZ2_sgn_sgn (i : PtBZ2) :
    ((repZ2.act.obj sgn).obj sgn).obj.map (show i ⟶ i from sigmaZ2) = 𝟙 _ ∧
      sgn.obj.map (show i ⟶ i from sigmaZ2) ≠ 𝟙 (ModuleCat.of ℚ ℚ) := by
  refine ⟨?_, ?_⟩
  · change sgnMap sigmaZ2 ⊗ₘ sgnMap sigmaZ2 = 𝟙 _
    simp only [sgnMap, sigmaZ2_spec, if_false]
    refine ModuleCat.MonoidalCategory.tensor_ext fun m n => ?_
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
    simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  · change sgnMap sigmaZ2 ≠ 𝟙 _
    intro h
    simp only [sgnMap, sigmaZ2_spec, if_false] at h
    have h1 := congrArg (fun t : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => t.hom (1 : ℚ)) h
    norm_num at h1

/-- Separation from the degenerate term (the empty prestack, where `Γ` has one object up
to isomorphism): in `Γ(B(ℤ/2), QCoh/Y) = Rep_ℚ(ℤ/2)` the sign representation is not isomorphic to
the unit `𝟙 = O_Y` (the trivial representation), while `sgn · sgn ≅ 𝟙`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem sgn_not_iso_unit :
    IsEmpty (sgn ≅ Pseudofunctor.Tot.tensorUnit qcohBZ2Diagram) ∧
      Nonempty ((repZ2.act.obj sgn).obj sgn ≅ Pseudofunctor.Tot.tensorUnit qcohBZ2Diagram) := by
  refine ⟨⟨fun e => ?_⟩, ⟨isoOfSec (fun _ => λ_ (ModuleCat.of ℚ ℚ)) fun {i j} g => ?_⟩⟩
  swap
  · change (sgnMap g ⊗ₘ sgnMap g) ≫ (λ_ (ModuleCat.of ℚ ℚ)).hom =
      (λ_ (ModuleCat.of ℚ ℚ)).hom ≫ 𝟙 _
    have hs : sgnMap g ⊗ₘ sgnMap g = 𝟙 _ := by
      rcases z2_cases g with rfl | rfl
      · simp only [sgnMap, if_true, id_tensorHom_id]
      · simp only [sgnMap, sigmaZ2_spec, if_false]
        refine ModuleCat.MonoidalCategory.tensor_ext fun m n => ?_
        rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
        simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    rw [hs, Category.id_comp, Category.comp_id]
  let φ : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ := e.hom.hom.app (SingleObj.star _)
  let ψ : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ := e.inv.hom.app (SingleObj.star _)
  have hn : sgnMap sigmaZ2 ≫ φ = φ ≫ 𝟙 _ :=
    e.hom.hom.naturality (show SingleObj.star _ ⟶ SingleObj.star _ from sigmaZ2)
  have hi : φ ≫ ψ = 𝟙 _ := congrArg (fun t => t.hom.app (SingleObj.star _)) e.hom_inv_id
  simp only [sgnMap, sigmaZ2_spec, if_false, Preadditive.neg_comp, Category.id_comp,
    Category.comp_id] at hn
  have hn1 := congrArg (fun t : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => t.hom (1 : ℚ)) hn
  have hi1 := congrArg (fun t : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => t.hom (1 : ℚ)) hi
  have h0 : φ.hom 1 = 0 := by
    have h2 : -φ.hom 1 = φ.hom 1 := hn1
    linarith
  change ψ.hom (φ.hom 1) = 1 at hi1
  rw [h0, map_zero] at hi1
  exact zero_ne_one hi1

/-- Non-example (the sign twist): the action `(V, W) ↦ sgn · (V · W)` has, at the point, the same
components as `repZ2` up to the unit isomorphism `ℚ ⊗ (V ⊗ W) ≅ V ⊗ W`, but not its gluing maps:
at `V = W = 𝟙` the isomorphism `λ` does not commute with the action of `σ`, which is `-1` on the
twisted product and `1` on `𝟙 · 𝟙`. Since the restriction functors and the isomorphisms of
`repZ2Act` are identities, this square is (not proved here) the clause `act_eval_trans` at
`σ` for the twisted action with restrictions `λ`, which therefore fails.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §B.8.5.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem sgn_twist_not_glued (i : PtBZ2) :
    (show 𝟙_ (ModuleCat.{0} ℚ) ⊗ (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)) ⟶
        𝟙_ (ModuleCat.{0} ℚ) ⊗ (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)) from
      ((repZ2.act.obj sgn).obj ((repZ2.act.obj (Pseudofunctor.Tot.tensorUnit qcohBZ2Diagram)).obj
        (Pseudofunctor.Tot.tensorUnit qcohBZ2Diagram))).obj.map (show i ⟶ i from sigmaZ2)) ≫
        (λ_ (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ))).hom ≠
      (λ_ (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ))).hom ≫
        (show 𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ _ from
          ((repZ2.act.obj (Pseudofunctor.Tot.tensorUnit qcohBZ2Diagram)).obj
            (Pseudofunctor.Tot.tensorUnit qcohBZ2Diagram)).obj.map
              (show i ⟶ i from sigmaZ2)) := by
  intro h
  have e1 : (show 𝟙_ (ModuleCat.{0} ℚ) ⊗ (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)) ⟶
        𝟙_ (ModuleCat.{0} ℚ) ⊗ (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)) from
      ((repZ2.act.obj sgn).obj ((repZ2.act.obj (Pseudofunctor.Tot.tensorUnit qcohBZ2Diagram)).obj
        (Pseudofunctor.Tot.tensorUnit qcohBZ2Diagram))).obj.map (show i ⟶ i from sigmaZ2)) =
      (-𝟙 _) ⊗ₘ 𝟙 _ := by
    change sgnMap sigmaZ2 ⊗ₘ (𝟙 _ ⊗ₘ 𝟙 _) = _
    simp only [sgnMap, sigmaZ2_spec, if_false, id_tensorHom_id]
    rfl
  have e2 : (show 𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ _ from
          ((repZ2.act.obj (Pseudofunctor.Tot.tensorUnit qcohBZ2Diagram)).obj
            (Pseudofunctor.Tot.tensorUnit qcohBZ2Diagram)).obj.map
              (show i ⟶ i from sigmaZ2)) = 𝟙 _ := by
    change 𝟙 _ ⊗ₘ 𝟙 _ = _
    exact id_tensorHom_id _ _
  rw [e1, e2, Category.comp_id] at h
  have h1 := congrArg (fun t => (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom.hom
    (t.hom ((1 : ℚ) ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))))) h
  simp only [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_neg, ModuleCat.hom_id, LinearMap.neg_apply, LinearMap.id_apply] at h1
  erw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply] at h1
  norm_num at h1

end

end RepZ2

section SelfLocalAction

open MonoidalCategory Functor.OplaxMonoidal

variable {I : Type u₁} [Category.{v₁} I] (A : LocallyDiscrete I ⥤ᵖ Cat.{v', u'})
  [∀ i : I, MonoidalCategory (A.obj ⟨i⟩)] [MonoidalTransitions A]

/-- A diagram of monoidal categories with strong monoidal transition functors acts on
itself by `⊗` at each point, the restriction isomorphisms being the inverse tensorators
`A(f)(F ⊗ c) ≅ A(f)F ⊗ A(f)c` of the transition functors.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
noncomputable def selfLocalAction : LocalAction A A where
  naturality f := NatIso.ofComponents
    (fun F => NatIso.ofComponents
      (fun c => (Functor.Monoidal.μIso (A.map f.toLoc).toFunctor F c).symm)
      (fun φ => (δ_natural_right (A.map f.toLoc).toFunctor F φ).symm))
    (fun ψ => NatTrans.ext (funext fun c =>
      (δ_natural_left (A.map f.toLoc).toFunctor ψ c).symm))
  naturality_id i F c :=
    ((MonoidalTransitions.mapId_δ (A := A) i F c).trans
      (congrArg (δ _ F c ≫ ·) (MonoidalCategory.tensorHom_def _ _))).symm
  naturality_comp f g F c :=
    (congrArg (δ _ F c ≫ ·) (MonoidalCategory.tensorHom_def _ _)).symm.trans
      (MonoidalTransitions.mapComp_δ (A := A) f g F c)
  naturality_unit f c := (left_unitality_hom (A.map f.toLoc).toFunctor c).symm
  naturality_assoc f F G c := (associativity (A.map f.toLoc).toFunctor F G c).symm

end SelfLocalAction

section QCohAffine

open Canon.Models.ExtendScalarsMonoidal MonoidalCategory ChangeOfRings Functor.OplaxMonoidal

/-- `QCoh(Spec R) = R-Mod` with the pullbacks `S ⊗_R -` along ring maps `R → S` (Mathlib's
`CommRingCat.moduleCatExtendScalarsPseudofunctor`): each pullback is strong monoidal, and the
unit and composition isomorphisms `R ⊗_R M ≅ M`, `T ⊗_S (S ⊗_R M) ≅ T ⊗_R M` are monoidal.
Here `Y = Spec ℤ` (all affines), underived, not over a field of characteristic `0`. This is the
monoidal structure on `QCoh` used in the source (§0.2.1, p. 4), restricted to affines.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.1.
Catalogue: rt-con-global-sections-functor-enh-y. -/
noncomputable scoped instance qcohAffT : MonoidalTransitions qcohAff.{u} where
  monoidal f := qcohAffMonoidalMap f
  mapId_η := qcohAff_mapId_η
  mapId_δ := qcohAff_mapId_δ
  mapComp_η := qcohAff_mapComp_η
  mapComp_δ := qcohAff_mapComp_δ

/-- The basic example of the source, `QCoh/Y` on affines: `QCoh(S) = R-Mod` (`S = Spec R`, the
index being `R ∈ CommRingCat`) acting on itself by `⊗_R`, the transition functors being the
pullbacks `S' ⊗_R -` along ring maps `R → S'`, and the restriction isomorphisms the inverse
tensorators `S' ⊗_R (M ⊗_R N) ≅ (S' ⊗_R M) ⊗_{S'} (S' ⊗_R N)`, `1 ⊗ (m ⊗ n) ↦ (1 ⊗ m) ⊗ (1 ⊗ n)`.
Here `Y = Spec ℤ` (all affines), underived, not over a field of characteristic `0`. Since
`C = A`, the four laws are `mapId_δ`, `mapComp_δ` and Mathlib's oplax monoidal axioms
(`selfLocalAction`).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §1.1.4, p. 10 (the
value of `QCoh/Y` on `S` is `QCoh(S)`), and §0.1.2, p. 3; GLC II §B.8.3, p. 269.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
noncomputable def qcohAffAction : LocalAction qcohAff.{u} qcohAff.{u} :=
  selfLocalAction qcohAff

/-- Helper (the field unfolded, `rfl`): the restriction isomorphism of `qcohAffAction` along
`f : R → S` is the inverse tensorator `S ⊗_R (M ⊗_R N) ≅ (S ⊗_R M) ⊗_S (S ⊗_R N)` of the extension
of scalars.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem qcohAffAction_naturality {R S : CommRingCat.{u}} (f : R ⟶ S)
    (M N : ModuleCat.{u} R) :
    ((qcohAffAction.naturality f).hom.app M).app N =
      Functor.OplaxMonoidal.δ (ModuleCat.extendScalars f.hom) M N :=
  rfl

/-- Separation of the diagram `qcohAff` (term `qcohAffT`) from the degenerate `qcohBZ2`, whose
transition functors are identities: the transition functor of the diagram `qcohAff` along
`ℤ → ℚ` (the statement names the diagram, not the action) sends the nonzero `ℤ`-module `ℤ/2` to
zero, `ℚ ⊗_ℤ ℤ/2 = 0`. Here `ℤ` and `ℤ/2` lie outside the source's field of characteristic `0`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.1.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem qcohAff_transition_kills :
    ¬ Subsingleton (ZMod 2) ∧
      Subsingleton (ModuleCat.carrier (R := ℚ)
        ((qcohAff.{0}.map (CommRingCat.ofHom (Int.castRingHom ℚ)).toLoc).toFunctor.obj
          (ModuleCat.of ℤ (ZMod 2)))) :=
  ⟨fun h => absurd (h.elim 0 1) (by decide), extendScalars_zmod_two_subsingleton⟩

/-- Identification of `qcohAffT`: the tensorator of its strong monoidal transition functor along
`f : R → S` is Mathlib's tensorator of `extendScalars f`, sending `1 ⊗ (m ⊗ n)` to
`(1 ⊗ m) ⊗ (1 ⊗ n)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.1.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem qcohAffT_δ_tmul {R S : CommRingCat.{u}} (f : R ⟶ S) (M N : ModuleCat.{u} R) (m : M)
    (n : N) :
    (show (ModuleCat.extendScalars f.hom).obj (M ⊗ N) ⟶
        (ModuleCat.extendScalars f.hom).obj M ⊗ (ModuleCat.extendScalars f.hom).obj N from
      δ (qcohAff.map f.toLoc).toFunctor M N)
        ((1 : S) ⊗ₜ[R,f.hom] (m ⊗ₜ[R] n : (M ⊗ N : ModuleCat R))) =
      (((1 : S) ⊗ₜ[R,f.hom] m : (ModuleCat.extendScalars f.hom).obj M) ⊗ₜ[S]
        ((1 : S) ⊗ₜ[R,f.hom] n : (ModuleCat.extendScalars f.hom).obj N) :
          ((ModuleCat.extendScalars f.hom).obj M ⊗ (ModuleCat.extendScalars f.hom).obj N :
            ModuleCat S)) :=
  ModuleCat.extendScalars_δ_tmul f.hom M N m n

/-- The unit `O_Y` of `QCoh(Y) = Tot qcohAff`, for the monoidal structure given by `qcohAffT`, is
glued along `f : R → S` by `S ⊗_R R ≅ S`, `s ⊗ r ↦ f(r) s`. This is the unit of the monoidal
structure on `QCoh(Y)` considered in the source (§0.2.1, p. 4).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.1.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem qcohAffT_unit_gluing {R S : CommRingCat.{u}} (f : R ⟶ S) (s : S) (r : R) :
    (show (ModuleCat.extendScalars f.hom).obj (ModuleCat.of R R) ⟶ ModuleCat.of S S from
      (Tot.tensorUnit qcohAff).obj.map f) ((s : S) ⊗ₜ[R,f.hom] (r : ModuleCat.of R R)) =
      f.hom r * s := by
  let _ : Algebra R S := f.hom.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid_tmul (A := (S : Type u)) r s).trans
    (Algebra.smul_def r s)

/-- Separation of `qcohAffT` from the degenerate `qcohBZ2`: some transition functor of `qcohAff`,
strong monoidal by `qcohAffT` (its unit comparison `η` invertible), sends a nonzero module to
zero (`ℚ ⊗_ℤ ℤ/2 = 0` along `ℤ → ℚ`); at `qcohBZ2` no transition does (`qcohBZ2_no_kill`).
`IsIso η` holds at every term of the type.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.1.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem qcohAffT_kills :
    ∃ (R S : CommRingCat.{0}) (f : R ⟶ S) (X : ModuleCat.{0} R),
      IsIso (η (qcohAff.map f.toLoc).toFunctor) ∧ ¬ Subsingleton X ∧
        Subsingleton (ModuleCat.carrier (R := S) ((qcohAff.map f.toLoc).toFunctor.obj X)) :=
  ⟨_, _, CommRingCat.ofHom (Int.castRingHom ℚ), ModuleCat.of ℤ (ZMod 2), inferInstance,
    qcohAff_transition_kills.1, qcohAff_transition_kills.2⟩

/-- The enhancement of `Γ(Spec ℤ, QCoh/Y)` over the local action `qcohAffAction`: `QCoh(Y)` acting
on itself, term-wise. The generic `LocalAction.enhancedSections`: the canonical enhancement; it
exists for every local action, its action unique up to isomorphism (`enhancedSections_nonempty`,
`enhancedSections_act_unique`); no separation names it.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §B.8.5.
Catalogue: rt-con-global-sections-functor-enh-y. -/
noncomputable def qcohAffEnh : EnhancedSections qcohAff.{u} qcohAff.{u} qcohAffAction :=
  qcohAffAction.enhancedSections

/-- The action of `qcohAffEnh` is the tensor product of `QCoh(Y)`, on objects and on gluing maps:
`(F · G)(R) = F(R) ⊗_R G(R)`, glued along `f : R → S` by `δ ≫ (F(f) ⊗ G(f))` (`Tot.tensorObj`).
This matches the action of `QCoh(Y)` on global sections described in GLC II §B.8.5 (p. 270).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §B.8.5.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem qcohAffEnh_act (F G : Tot qcohAff.{u}) {R S : CommRingCat.{u}} (f : R ⟶ S) :
    ((qcohAffEnh.act.obj F).obj G).obj.obj R = (Tot.tensorObj qcohAff F G).obj.obj R ∧
      ((qcohAffEnh.act.obj F).obj G).obj.map f = (Tot.tensorObj qcohAff F G).obj.map f := by
  refine ⟨rfl, ?_⟩
  change δ _ _ _ ≫ (F.obj.map f ▷ _) ≫ (_ ◁ G.obj.map f) = δ _ _ _ ≫ (F.obj.map f ⊗ₘ G.obj.map f)
  rw [MonoidalCategory.tensorHom_def]

end QCohAffine

/-- Failure of the separation `qcohAffT_kills` at the degenerate `qcohBZ2`: its transition
functors are identities, so none sends a nonzero module to zero.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.1.
Catalogue: rt-con-global-sections-functor-enh-y. -/
theorem qcohBZ2_no_kill :
    ¬ ∃ (i j : PtBZ2) (g : i ⟶ j) (X : ModuleCat.{0} ℚ),
      ¬ Subsingleton X ∧
        Subsingleton (ModuleCat.carrier (R := ℚ) ((qcohBZ2Diagram.map g.toLoc).toFunctor.obj X)) :=
  fun ⟨_, _, _, _, h, h'⟩ => h h'

section CoSections

variable {𝒞 : Type u} [Category.{v} 𝒞] (P : PushforwardSystem.{v, u, v', u'} 𝒞) {U Y : 𝒞}
  (u : U ⟶ Y)

/-- Degenerate case: the pushforward along an identity is the identity, `(𝟙 X)_{C,*} ≅ 𝟭`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
theorem pushforwardSystem_push_id (X : 𝒞) : Nonempty (P.push (𝟙 X) ≅ 𝟭 _) :=
  ⟨(P.adj (𝟙 X)).leftAdjointUniq
    (Adjunction.id.ofNatIsoRight (Cat.Hom.toNatIso (P.sections.mapId ⟨op X⟩)).symm)⟩

/-- The pushforwards compose up to isomorphism, `(g ≫ h)_{C,*} ≅ g_{C,*} ⋙ h_{C,*}`: the
composition isomorphism of `sections`, conjugated along `adj`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
theorem pushforwardSystem_push_comp {X X' X'' : 𝒞} (g : X ⟶ X') (h : X' ⟶ X'') :
    Nonempty (P.push (g ≫ h) ≅ P.push g ⋙ P.push h) :=
  ⟨(P.adj (g ≫ h)).leftAdjointUniq (((P.adj g).comp (P.adj h)).ofNatIsoRight
    (Cat.Hom.toNatIso (P.sections.mapComp h.op.toLoc g.op.toLoc)).symm)⟩

/-- For the identity cover, `co-Γ_Y(Y, C) ≃ Γ(Y, C)`: pulling back to the cover is an
equivalence `Γ(Y, C) ≌ co-Γ_Y(Y, C)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
theorem coSections_identityCover (Y : 𝒞) :
    (P.sections.toDescentData (fun _ : Unit => 𝟙 Y) :
      P.sections.obj ⟨op Y⟩ ⥤ P.coSections (𝟙 Y)).IsEquivalence := by
  let e := Cat.Hom.toNatIso (P.sections.mapId ⟨op Y⟩)
  let inv : P.sections.DescentData (fun _ : Unit => 𝟙 Y) ⥤ P.sections.obj ⟨op Y⟩ :=
    { obj D := D.obj ()
      map φ := φ.hom () }
  let eqv := Equivalence.mk (P.sections.toDescentData (fun _ : Unit => 𝟙 Y)) inv
    (NatIso.ofComponents (fun M => (e.app M).symm) (fun φ => e.inv.naturality φ))
    (NatIso.ofComponents (fun D => Pseudofunctor.DescentData.isoMk (fun _ => e.app (D.obj ()))
      (by
        intro Z q _ _ f₁ f₂ hf₁ hf₂
        simp only [Category.comp_id] at hf₁ hf₂
        subst hf₁ hf₂
        simp only [Functor.comp_obj, Functor.id_obj, Cat.Hom.id_toFunctor, Iso.app_hom,
          Category.comp_id, Pseudofunctor.DescentData.hom_self, Category.id_comp]))
      (by
        intro D D' φ
        ext i
        exact e.hom.naturality (φ.hom ())))
  exact eqv.isEquivalence_functor

/-- A split epimorphic cover (for instance an isomorphism `U ≅ Y`) satisfies descent:
`Γ(Y, C) ≌ co-Γ_U(Y, C)` by pulling back along `u`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
theorem coSections_splitEpiCover [IsSplitEpi u] :
    (P.sections.toDescentData (fun _ : Unit => u) :
      P.sections.obj ⟨op Y⟩ ⥤ P.coSections u).IsEquivalence := by
  have hu : Sieve.ofArrows _ (fun _ : Unit => u) = ⊤ :=
    Sieve.generate_of_contains_isSplitEpi u (Presieve.ofArrows.mk ())
  have hY : Sieve.ofArrows _ (fun _ : Unit => 𝟙 Y) = ⊤ :=
    Sieve.generate_of_contains_isSplitEpi (𝟙 Y) (Presieve.ofArrows.mk ())
  rw [Pseudofunctor.DescentData.isEquivalence_toDescentData_iff_of_sieve_eq P.sections
    (fun _ : Unit => u) (fun _ : Unit => 𝟙 Y) (hu.trans hY.symm)]
  exact coSections_identityCover P Y

/-- Evaluation `co-Γ_U(Y, C) ⥤ Γ(U, C)` of a descent datum along `u` at the cover.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.5.
Catalogue: rt-con-comparison-functor-qcoh-qcoh. -/
def descentDataEval : P.sections.DescentData (fun _ : Unit => u) ⥤ P.sections.obj ⟨op U⟩ where
  obj D := D.obj ()
  map φ := φ.hom ()

/-- (6.4) is left adjoint to pulling back along the cover: `co-Γ_U(Y, C) ⇄ Γ(Y, C)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.5.
Catalogue: rt-con-comparison-functor-qcoh-qcoh. -/
theorem coSectionsComparison_adjunction
    [(P.sections.toDescentData fun _ : Unit => u).IsRightAdjoint] :
    Nonempty (P.coSectionsComparison u ⊣ P.sections.toDescentData fun _ : Unit => u) :=
  ⟨Adjunction.ofIsRightAdjoint _⟩

/-- Every `M ∈ Γ(Y, C)` receives the counit from (6.4) of its pullback to the cover.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.5.
Catalogue: rt-con-comparison-functor-qcoh-qcoh. -/
theorem coSectionsComparison_counit
    [(P.sections.toDescentData fun _ : Unit => u).IsRightAdjoint] :
    Nonempty ((P.sections.toDescentData fun _ : Unit => u) ⋙ P.coSectionsComparison u ⟶ 𝟭 _) :=
  ⟨(Adjunction.ofIsRightAdjoint _).counit⟩

/-- For the identity cover, (6.4) `co-Γ_Y(Y, C) ⥤ Γ(Y, C)` is an equivalence.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.5.
Catalogue: rt-con-comparison-functor-qcoh-qcoh. -/
theorem coSectionsComparison_identityCover (Y : 𝒞)
    [(P.sections.toDescentData fun _ : Unit => 𝟙 Y).IsRightAdjoint] :
    (P.coSectionsComparison (𝟙 Y)).IsEquivalence := by
  have := coSections_identityCover P Y
  exact (Adjunction.ofIsRightAdjoint
    (P.sections.toDescentData fun _ : Unit => 𝟙 Y)).isEquivalence_left_of_isEquivalence_right

/-- Degree-0 insertion: (6.4) composed with the left adjoint of evaluation at the cover (the free
descent datum on `M ∈ Γ(U, C)`) is the pushforward `u_{C,*} : Γ(U, C) ⥤ Γ(Y, C)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.5.
Catalogue: rt-con-comparison-functor-qcoh-qcoh. -/
theorem coSectionsComparison_evalLeftAdjoint
    [(P.sections.toDescentData fun _ : Unit => u).IsRightAdjoint]
    [(descentDataEval P u).IsRightAdjoint] :
    Nonempty ((descentDataEval P u).leftAdjoint ⋙ P.coSectionsComparison u ≅ P.push u) :=
  ⟨((Adjunction.ofIsRightAdjoint (descentDataEval P u)).comp
    (Adjunction.ofIsRightAdjoint (P.sections.toDescentData fun _ : Unit => u))).leftAdjointUniq
      (P.adj u)⟩

section Affine

open ModuleCat

variable (R : Type u) [CommRing R]

/-- `coextendScalars (𝟙 R) ≅ 𝟭`, the conjugate of `restrictScalarsId` along
`restrictCoextendScalarsAdj`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
noncomputable def coextendScalarsId : coextendScalars.{u} (RingHom.id R) ≅ 𝟭 (ModuleCat.{u} R) :=
  ((conjugateIsoEquiv Adjunction.id (restrictCoextendScalarsAdj.{u} (RingHom.id R)))
    (restrictScalarsId.{u} R)).symm

variable {R₁ R₂ R₃ R₄ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃] [CommRing R₄]
  (f : R₁ →+* R₂) (g : R₂ →+* R₃) (h : R₃ →+* R₄)

/-- `coextendScalars (g ∘ f) ≅ coextendScalars f ⋙ coextendScalars g`, the conjugate of
`restrictScalarsComp` along `restrictCoextendScalarsAdj`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
noncomputable def coextendScalarsComp :
    coextendScalars.{u} (g.comp f) ≅ coextendScalars.{u} f ⋙ coextendScalars.{u} g :=
  (conjugateIsoEquiv (restrictCoextendScalarsAdj.{u} (g.comp f))
    ((restrictCoextendScalarsAdj.{u} g).comp (restrictCoextendScalarsAdj.{u} f)))
    (restrictScalarsComp.{u} f g).symm

/-- `coextendScalarsId` evaluates at `1`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
@[simp]
lemma coextendScalarsId_hom_apply (M : ModuleCat.{u} R)
    (x : (coextendScalars (RingHom.id R)).obj M) :
    ((coextendScalarsId R).hom.app M).hom x =
      CoextendScalars.equiv (RingHom.id R) M x (1 : R) := rfl

/-- The inverse of `coextendScalarsId` is `m ↦ (r ↦ r • m)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
@[simp]
lemma coextendScalarsId_inv_apply (M : ModuleCat.{u} R) (m : M) (r : R) :
    CoextendScalars.equiv (RingHom.id R) M (((coextendScalarsId R).inv.app M).hom m) r =
      r • m := rfl

/-- `coextendScalarsComp` sends `x` to `t ↦ s ↦ x (g s * t)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
@[simp]
lemma coextendScalarsComp_hom_apply (M : ModuleCat.{u} R₁)
    (x : (coextendScalars (g.comp f)).obj M) (t : R₃) (s : R₂) :
    CoextendScalars.equiv f M (CoextendScalars.equiv g ((coextendScalars f).obj M)
      (((coextendScalarsComp f g).hom.app M).hom x) t) s =
      CoextendScalars.equiv (g.comp f) M x (g s * t) := by
  change CoextendScalars.equiv (g.comp f) M x ((1 : R₃) * g s * t : R₃) = _
  rw [one_mul]

/-- The inverse of `coextendScalarsComp` sends `x` to `t ↦ x t 1`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
@[simp]
lemma coextendScalarsComp_inv_apply (M : ModuleCat.{u} R₁)
    (x : (coextendScalars g).obj ((coextendScalars f).obj M)) (t : R₃) :
    CoextendScalars.equiv (g.comp f) M (((coextendScalarsComp f g).inv.app M).hom x) t =
      CoextendScalars.equiv f M
        (CoextendScalars.equiv g ((coextendScalars f).obj M) x t) (1 : R₂) := by
  change CoextendScalars.equiv f M (CoextendScalars.equiv g ((coextendScalars f).obj M) x
    ((1 : R₃) * t : R₃)) (1 : R₂) = _
  rw [one_mul]

/-- Associativity of `coextendScalarsComp`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
lemma coextendScalars_assoc' :
    (coextendScalarsComp.{u} (g.comp f) h).hom ≫
      Functor.whiskerRight (coextendScalarsComp f g).hom _ ≫
        (Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft _ (coextendScalarsComp g h).inv ≫
            (coextendScalarsComp f (h.comp g)).inv = 𝟙 _ := by
  ext M x t
  revert t
  intro (t : R₄)
  change CoextendScalars.equiv _ M x ((1 : R₄) * h ((1 : R₃) * g 1 * 1) * (1 * (1 * t))) = _
  simp only [map_one, one_mul, mul_one]
  rfl

/-- Left unitality of `coextendScalarsComp`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
lemma coextendScalars_id_comp :
    (coextendScalarsComp.{u} (RingHom.id R₁) f).hom ≫
      Functor.whiskerRight (coextendScalarsId R₁).hom _ ≫ (Functor.leftUnitor _).hom = 𝟙 _ := by
  ext M x t
  revert t
  intro (t : R₂)
  change CoextendScalars.equiv _ M x ((1 : R₂) * f 1 * t) = _
  simp only [map_one, one_mul, mul_one]
  rfl

/-- Right unitality of `coextendScalarsComp`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
lemma coextendScalars_comp_id :
    (coextendScalarsComp.{u} f (RingHom.id R₂)).hom ≫
      Functor.whiskerLeft _ (coextendScalarsId R₂).hom ≫ (Functor.rightUnitor _).hom = 𝟙 _ := by
  ext M x t
  revert t
  intro (t : R₂)
  change CoextendScalars.equiv _ M x (((1 : R₂) * t * (1 : R₂) : R₂)) =
    CoextendScalars.equiv _ M x t
  exact congrArg (fun r : R₂ => CoextendScalars.equiv _ M x r)
    (show (1 : R₂) * t * 1 = t by rw [one_mul, mul_one])

/-- The pseudofunctor `Spec R ↦ R-Mod = QCoh(Spec R)` on affine schemes
`CommRingCatᵒᵖ`, with transition functors the coextensions of scalars `coextendScalars φ`, the
right adjoints of the pushforwards `restrictScalars φ`; built by conjugating the
`restrictScalars` pseudofunctor along `restrictCoextendScalarsAdj`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
noncomputable def coextPF : LocallyDiscrete (CommRingCat.{u}ᵒᵖ)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  LocallyDiscrete.mkPseudofunctor
    (fun R : (CommRingCat.{u}ᵒᵖ)ᵒᵖ ↦ Cat.of (ModuleCat.{u} R.unop.unop))
    (fun {R S : (CommRingCat.{u}ᵒᵖ)ᵒᵖ} (f : R ⟶ S) ↦ (coextendScalars.{u} f.unop.unop.hom).toCatHom)
    (fun R : (CommRingCat.{u}ᵒᵖ)ᵒᵖ ↦ Cat.Hom.isoMk (coextendScalarsId R.unop.unop))
    (fun {R S T : (CommRingCat.{u}ᵒᵖ)ᵒᵖ} (f : R ⟶ S) (g : S ⟶ T) ↦
      Cat.Hom.isoMk (coextendScalarsComp f.unop.unop.hom g.unop.unop.hom))
    (by
      intros
      apply Cat.Hom₂.ext
      exact coextendScalars_assoc' _ _ _)
    (by
      intros
      apply Cat.Hom₂.ext
      exact coextendScalars_id_comp _)
    (by
      intros
      apply Cat.Hom₂.ext
      exact coextendScalars_comp_id _)

/-- Affine schemes: `𝒞 = CommRingCatᵒᵖ`, `Spec R ↦ QCoh(Spec R) = R-Mod`, the pushforward along
`Spec S → Spec R` (the ring map `φ : R → S`) is `restrictScalars φ`, and its right adjoint
`coextendScalars φ` is the transition functor (Mathlib's `restrictCoextendScalarsAdj`). Fibre
products are those of affine schemes (tensor products of rings).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
noncomputable def affinePF : PushforwardSystem.{u, u + 1, u, u + 1} CommRingCat.{u}ᵒᵖ where
  sections := coextPF
  push g := restrictScalars.{u} g.unop.hom
  adj g := restrictCoextendScalarsAdj.{u} g.unop.hom

/-- Identification at `affinePF`: the pushforward along `Spec S → Spec R` (the ring map
`φ : R → S`) is right adjoint to the pullback `S ⊗_R -` of `qcohAff` (Mathlib's
`extendRestrictScalarsAdj`), so both models of `QCoh` on affines are tied. This is the
adjunction between pullback and pushforward stated in Prop. 5.4.2 of the source (p. 31).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §5.4.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
theorem affinePF_push_rightAdjoint {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    Nonempty ((Canon.Models.ExtendScalarsMonoidal.qcohAff.map φ.toLoc).toFunctor ⊣
      affinePF.push φ.op) :=
  ⟨extendRestrictScalarsAdj φ.hom⟩

/-- Every additive map `ℚ → ℤ/2` vanishes, since `q = q/2 + q/2`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
theorem coextendScalars_zmod_two_subsingleton :
    Subsingleton ((coextendScalars.{0} (Int.castRingHom ℚ)).obj (ModuleCat.of ℤ (ZMod 2))) := by
  refine subsingleton_of_forall_eq 0 fun x =>
    (CoextendScalars.equiv (Int.castRingHom ℚ) (ModuleCat.of ℤ (ZMod 2))).injective ?_
  rw [map_zero]
  refine LinearMap.ext fun q => ?_
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  obtain ⟨r, rfl⟩ : ∃ r : (restrictScalars (Int.castRingHom ℚ)).obj (ModuleCat.of ℚ ℚ),
      q = r + r := ⟨(show ℚ from q) / 2, (add_halves (show ℚ from q)).symm⟩
  rw [map_add, LinearMap.zero_apply]
  exact h2 _

/-- Separation at `affinePF`: the transition functor of its sections along `Spec ℚ → Spec ℤ` is
`Hom_ℤ(ℚ, -)`, which sends the nonzero `ℤ`-module `ℤ/2` to zero.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
theorem affinePF_sections_kills :
    ¬ Subsingleton (ZMod 2) ∧
      Subsingleton (ModuleCat.carrier (R := ℚ) ((affinePF.{0}.sections.map
        (CommRingCat.ofHom (Int.castRingHom ℚ)).op.op.toLoc).toFunctor.obj
          (ModuleCat.of ℤ (ZMod 2)))) :=
  ⟨fun h => absurd (h.elim 0 1) (by decide), coextendScalars_zmod_two_subsingleton⟩

end Affine

end CoSections

end CategoryTheory.Pseudofunctor.DescentSanity

namespace AlgebraicGeometry.SheafCategories.ProperPushforward.DescentSanity

variable {C : Type u} [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}
  {S : SheafCategories.{w} C V μ} [HasTerminal C] (P : S.ProperPushforward)

/-- Degenerate case: `Γ^IndCoh(pt, -)` is the identity of `IndCoh(pt)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §A.5.8.
Catalogue: rt-def-global-sections-functor. -/
theorem globalSections_terminal : P.globalSections (⊤_ C) = 𝟙 _ := by
  show P.push (terminal.from (⊤_ C)) = 𝟙 _
  rw [show terminal.from (⊤_ C) = 𝟙 _ from terminal.hom_ext _ _]
  exact P.push_id _

/-- `Γ^IndCoh(Y, -) = Γ^IndCoh(Y', -) ∘ g^IndCoh_*` for `g : Y → Y'`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §A.5.8.
Catalogue: rt-def-global-sections-functor. -/
theorem globalSections_comp {Y Y' : C} (g : Y ⟶ Y') :
    P.push g ≫ P.globalSections Y' = P.globalSections Y := by
  show P.push g ≫ P.push (terminal.from Y') = P.push (terminal.from Y)
  rw [← P.push_comp, terminal.comp_from]

end AlgebraicGeometry.SheafCategories.ProperPushforward.DescentSanity
