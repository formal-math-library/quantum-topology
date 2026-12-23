/-
Equivalent braided G-crossed extensions induce isomorphic symmetries.
-/
import Canon.Lemmas.FurtherTheory.SkeletalExtension
import Canon.TensorCat.BraidedGroupAction

/-!
# The symmetry that a braided G-crossed extension induces

`TensorCat.BraidedGCrossedExtension k G C` fixes no symmetry of `C`: an extension induces one, the
action of `G` on its component of degree `1` carried to `C` along the identification. It is shown
here that this symmetry exists, is by braided autoequivalences, and is the same for extensions that
are equivalent in the sense of `TensorCat.BraidedGCrossedExtension.IsEquivalent`.

## Main statements

* `Checks.InducedSymmetry.Intertwines T A F`: the monoidal functor `F` carries the action `T` to the
  action `A`, up to coherent monoidal isomorphisms.
* `Checks.InducedSymmetry.exists_intertwines`: every extension induces an action on `C`.
* `Checks.InducedSymmetry.isBraided_of_intertwines`: it is by braided autoequivalences.
* `Checks.InducedSymmetry.intertwines_of_isEquivalent`: equivalent extensions induce isomorphic
  actions on `C`; in particular an extension induces only one.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherTheory.ExtensionTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v v' v'' u u' u''

namespace Checks.InducedSymmetry

section Intertwines

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {E : Type u''} [Category.{v''} E] [MonoidalCategory E]

/-- A monoidal functor intertwines two actions of a group when its composites with the functors by
which an element acts are isomorphic as monoidal functors, compatibly with products. -/
def Intertwines (T : GroupAction G C) (A : GroupAction G D) (F : C ⥤ D) [F.Monoidal] : Prop :=
  ∃ i : ∀ g, T.F g ⋙ F ≅ F ⋙ A.F g, (∀ g, NatTrans.IsMonoidal (i g).hom) ∧
    ∀ (g h : G) (X : C),
      (i g).hom.app ((T.F h).obj X) ≫ (A.F g).map ((i h).hom.app X) ≫ (A.γ g h).hom.app (F.obj X) =
        F.map ((T.γ g h).hom.app X) ≫ (i (g * h)).hom.app X

variable {T T' : GroupAction G C} {A : GroupAction G D} {B : GroupAction G E}

/-- Composites intertwine. -/
theorem Intertwines.comp {F : C ⥤ D} [F.Monoidal] {H : D ⥤ E} [H.Monoidal]
    (hF : Intertwines T A F) (hH : Intertwines A B H) : Intertwines T B (F ⋙ H) := by
  obtain ⟨i, hi, hiγ⟩ := hF
  obtain ⟨j, hj, hjγ⟩ := hH
  refine ⟨fun g => (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (i g) H ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F (j g) ≪≫ (Functor.associator _ _ _).symm,
    fun g => ?_, fun g h X => ?_⟩
  · have := hi g
    have := hj g
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  · have h₁ := hiγ g h X
    have h₂ := hjγ g h (F.obj X)
    have h₃ := (j g).hom.naturality ((i h).hom.app X)
    simp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂ h₃
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.associator_inv_app,
      Functor.associator_hom_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.comp_obj, Category.id_comp, Category.comp_id, Functor.comp_map, Category.assoc,
      Functor.map_comp]
    rw [← reassoc_of% h₃, h₂, ← H.map_comp_assoc, ← H.map_comp_assoc, ← H.map_comp_assoc,
      Category.assoc, h₁]

/-- A functor isomorphic to one that intertwines, as a monoidal functor, intertwines. -/
theorem Intertwines.of_iso {F F' : C ⥤ D} [F.Monoidal] [F'.Monoidal] (θ : F ≅ F')
    (hθ : NatTrans.IsMonoidal θ.hom) (hF : Intertwines T A F) : Intertwines T A F' := by
  obtain ⟨i, hi, hiγ⟩ := hF
  refine ⟨fun g => Functor.isoWhiskerLeft _ θ.symm ≪≫ i g ≪≫ Functor.isoWhiskerRight θ _,
    fun g => ?_, fun g h X => ?_⟩
  · have := hi g
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  · have h₁ := hiγ g h X
    have h₂ := (A.γ g h).hom.naturality (θ.hom.app X)
    have h₃ := (i g).hom.naturality
    simp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Functor.comp_obj, Category.assoc, Functor.map_comp]
    rw [h₂, ← Functor.map_comp_assoc (A.F g) (θ.hom.app _) (θ.inv.app _), Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% h₁, θ.inv.naturality_assoc]

omit [Group G] in
/-- A natural transformation is monoidal when its image under a faithful monoidal functor is. -/
theorem isMonoidal_of_whiskerRight {F F' : C ⥤ D} [F.Monoidal] [F'.Monoidal] (τ : F ⟶ F')
    (H : D ⥤ E) [H.Monoidal] [H.Faithful]
    (h : NatTrans.IsMonoidal (Functor.whiskerRight τ H)) : NatTrans.IsMonoidal τ where
  unit := by
    apply H.map_injective
    rw [← cancel_epi (ε H), H.map_comp]
    exact (Category.assoc _ _ _).symm.trans h.unit
  tensor X Y := by
    apply H.map_injective
    rw [← cancel_epi (μ H (F.obj X) (F.obj Y)), H.map_comp, H.map_comp, ← μ_natural_assoc]
    exact (Category.assoc _ _ _).symm.trans (h.tensor X Y)

/-- Two actions intertwined with a third by the same full and faithful functor are isomorphic. -/
theorem Intertwines.cancel {F : C ⥤ D} [F.Monoidal] [F.Full] [F.Faithful]
    (h : Intertwines T A F) (h' : Intertwines T' A F) : Intertwines T T' (𝟭 C) := by
  obtain ⟨i, hi, hiγ⟩ := h
  obtain ⟨j, hj, hjγ⟩ := h'
  let e : ∀ g, T.F g ≅ T'.F g := fun g => Functor.fullyFaithfulCancelRight F (i g ≪≫ (j g).symm)
  have he : ∀ g X, F.map ((e g).hom.app X) = (i g).hom.app X ≫ (j g).inv.app X := fun g X => by
    simp [e]
  have hm : ∀ g, NatTrans.IsMonoidal (e g).hom := fun g => by
    have := hi g
    have := hj g
    refine isMonoidal_of_whiskerRight _ F ?_
    have : Functor.whiskerRight (e g).hom F = (i g).hom ≫ (j g).inv := NatTrans.ext (funext (he g))
    rw [this]
    infer_instance
  refine ⟨fun g => Functor.rightUnitor _ ≪≫ e g ≪≫ (Functor.leftUnitor _).symm, fun g => ?_,
    fun g h X => ?_⟩
  · have := hm g
    simp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  · have h₁ := hiγ g h X
    have h₂ : (j g).inv.app ((T'.F h).obj X) ≫ F.map ((T'.γ g h).hom.app X) =
        (A.F g).map ((j h).hom.app X) ≫ (A.γ g h).hom.app (F.obj X) ≫ (j (g * h)).inv.app X := by
      rw [← cancel_epi ((j g).hom.app ((T'.F h).obj X)), Iso.hom_inv_id_app_assoc,
        reassoc_of% (hjγ g h X), Iso.hom_inv_id_app]
      exact (Category.comp_id _).symm
    have h₃ := (j g).inv.naturality ((e h).hom.app X)
    simp only [Functor.comp_obj, Functor.comp_map] at h₁ h₃
    apply F.map_injective
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.rightUnitor_hom_app,
      Functor.leftUnitor_inv_app, Functor.comp_obj, Functor.id_obj, Category.id_comp,
      Category.comp_id, Functor.id_map, Functor.map_comp, he, Category.assoc]
    rw [← reassoc_of% h₃, h₂, he, ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id_app]
    change _ ≫ (A.F g).map ((i h).hom.app X ≫ 𝟙 _) ≫ _ = _
    rw [Category.comp_id, reassoc_of% h₁]

end Intertwines

section Extension

variable {k : Type w} [Field k] {G : Type w'} [Group G]

/-- The restriction of a functor of braided crossed categories to the components of degree `1`
intertwines the actions on them. -/
theorem intertwines_restrict {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}
    (F : BraidedGCrossed.Hom S S') :
    Intertwines S.trivialComponentAction.1 S'.trivialComponentAction.1 (restrict F) := by
  refine ⟨fun g => NatIso.ofComponents
    (fun X => (S'.grading.component 1).isoMk ((F.η g).app X.obj))
      fun f => ObjectProperty.hom_ext _ ((F.η g).hom.naturality f.hom), fun g => ?_,
    fun g h X => ObjectProperty.hom_ext _ (F.η_γ g h X.obj)⟩
  have := F.η_monoidal g
  exact
    { unit := ObjectProperty.hom_ext _ (NatTrans.IsMonoidal.unit (τ := (F.η g).hom))
      tensor := fun X Y => ObjectProperty.hom_ext _
        (NatTrans.IsMonoidal.tensor (τ := (F.η g).hom) X.obj Y.obj) }

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- Every extension of `C` induces an action on `C`. -/
theorem exists_intertwines (E : BraidedGCrossedExtension k G C) :
    ∃ T : GroupAction G C, Intertwines T E.total.crossed.trivialComponentAction.1 E.emb := by
  have := E.isEquivalence
  let e := E.emb.asEquivalence
  let _ : e.functor.Monoidal := E.monoidal
  let _ := e.inverseMonoidal
  have := isMonoidal_inverseMonoidal e
  let A := E.total.crossed.trivialComponentAction.1
  refine ⟨GroupAction.pullback e A, fun g => GroupAction.pullbackη e A g,
    fun g => GroupAction.isMonoidal_pullbackη e A g, fun g h X => ?_⟩
  have h1 : (GroupAction.pullback e A).γ g h = GroupAction.pullbackγ e A g h := rfl
  have h2 := GroupAction.pullbackγ_hom_app e A g h X
  rw [GroupAction.pullbackη_hom_app, GroupAction.pullbackη_hom_app,
    GroupAction.pullbackη_hom_app, h1, h2]
  exact (e.counit.naturality _).symm

/-- The action that an extension induces on `C` is by braided autoequivalences. -/
theorem isBraided_of_intertwines {E : BraidedGCrossedExtension k G C} {T : GroupAction G C}
    (hT : Intertwines T E.total.crossed.trivialComponentAction.1 E.emb) : T.IsBraided := by
  obtain ⟨i, hi, -⟩ := hT
  have := E.isEquivalence
  let _ := E.total.crossed.trivialComponentBraided
  intro g X Y
  let A := E.total.crossed.trivialComponentAction.1
  have h₁ : μ (E.emb ⋙ A.F g) X Y ≫ (E.emb ⋙ A.F g).map (β_ X Y).hom =
      (β_ ((E.emb ⋙ A.F g).obj X) ((E.emb ⋙ A.F g).obj Y)).hom ≫ μ (E.emb ⋙ A.F g) Y X := by
    have h := E.total.crossed.trivialComponentAction.2 g (E.emb.obj X) (E.emb.obj Y)
    rw [comp_μ, comp_μ, Functor.comp_map, Category.assoc, ← Functor.map_comp, E.map_braiding,
      Functor.map_comp]
    exact (reassoc_of% h) _
  have h₂ : μ (T.F g ⋙ E.emb) X Y ≫ (T.F g ⋙ E.emb).map (β_ X Y).hom =
      (β_ ((T.F g ⋙ E.emb).obj X) ((T.F g ⋙ E.emb).obj Y)).hom ≫ μ (T.F g ⋙ E.emb) Y X := by
    have := hi g
    rw [← cancel_mono ((i g).hom.app (Y ⊗ X)), Category.assoc, Category.assoc,
      (i g).hom.naturality, NatTrans.IsMonoidal.tensor (τ := (i g).hom),
      reassoc_of% (NatTrans.IsMonoidal.tensor (τ := (i g).hom) X Y), h₁]
    exact BraidedCategory.braiding_naturality_assoc _ _ _
  have h₃ : μ (T.F g) X Y ≫ (T.F g).map (β_ X Y).hom =
      (β_ ((T.F g).obj X) ((T.F g).obj Y)).hom ≫ μ (T.F g) Y X := by
    apply E.emb.map_injective
    rw [comp_μ, comp_μ, Functor.comp_map, Category.assoc] at h₂
    rw [← cancel_epi (μ E.emb ((T.F g).obj X) ((T.F g).obj Y)), Functor.map_comp, Functor.map_comp,
      reassoc_of% (E.map_braiding ((T.F g).obj X) ((T.F g).obj Y))]
    exact h₂
  rw [← h₃, Functor.Monoidal.δ_μ_assoc]

/-- **Equivalent extensions induce isomorphic symmetries.** For actions `T` and `T'` on `C` that are
induced by equivalent extensions there are monoidal isomorphisms between `T_g` and `T'_g`,
compatible with the composition isomorphisms of the two actions. -/
theorem intertwines_of_isEquivalent {E E' : BraidedGCrossedExtension k G C}
    (h : E.IsEquivalent E') {T T' : GroupAction G C}
    (hT : Intertwines T E.total.crossed.trivialComponentAction.1 E.emb)
    (hT' : Intertwines T' E'.total.crossed.trivialComponentAction.1 E'.emb) :
    Intertwines T T' (𝟭 C) := by
  obtain ⟨F, hF, θ, hθ⟩ := h
  have := E'.isEquivalence
  have key : Intertwines T E'.total.crossed.trivialComponentAction.1 (E.emb ⋙ restrict F) :=
    hT.comp (intertwines_restrict F)
  let φ : E.emb ⋙ restrict F ≅ E'.emb := Functor.fullyFaithfulCancelRight
    (E'.total.crossed.grading.component 1).ι θ
  have hφ : ∀ X, (φ.hom.app X).hom = θ.hom.app X := fun X =>
    (E'.total.crossed.grading.component 1).ι.map_preimage (X := (E.emb ⋙ restrict F).obj X)
      (Y := E'.emb.obj X) (θ.hom.app X)
  refine (key.of_iso φ ⟨ObjectProperty.hom_ext _ ?_, fun X Y => ObjectProperty.hom_ext _ ?_⟩).cancel
    hT'
  · have h := hθ.unit
    simp only [comp_ε, ObjectProperty.ι_ε, ObjectProperty.ι_map, Category.id_comp] at h
    refine (congrArg (_ ≫ ·) (hφ _)).trans ?_
    exact h
  · have h := hθ.tensor X Y
    simp only [Functor.comp_obj, ObjectProperty.ι_obj, comp_μ, ObjectProperty.tensorObj_obj,
      ObjectProperty.ι_μ, ObjectProperty.ι_map, Category.id_comp] at h
    refine (congrArg (_ ≫ ·) (hφ _)).trans (Eq.trans ?_
      (congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·) (hφ X) (hφ Y))).symm)
    exact h

end Extension

end Checks.InducedSymmetry
