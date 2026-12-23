/-
The universal bifunctor of two locally finitely presentable linear categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.LocallyFinitelyPresentable
import Canon.Bridge.Proofs.FactorizationHomology.Products.Existence
import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable

/-!
# Products of two locally finitely presentable categories

The continuous linear functors on the compact objects of one locally finitely presentable
category with values in another are closed under filtered colimits.  So the pure tensors of
compact objects are compact and dense: the universal bifunctor of two locally finitely
presentable categories has a locally finitely presentable target, sends compact objects to
compact objects, and a functor out of the target preserves compact objects as soon as it does so
on the pure tensors of compact objects.

## Main results

* `FactorizationHomology.Bridge.exists_compact_dense`: the compact objects as a small dense
  subcategory.
* `FactorizationHomology.Bridge.isClosedUnderColimitsOfShape_property`: closure under filtered
  colimits.
* `FactorizationHomology.Bridge.exists_isUniversal_pair_compact`: the universal bifunctor.
-/

universe w u₁ u₂

open CategoryTheory CategoryTheory.Limits Opposite PrTensor Canon.ContinuousLinear

noncomputable section

namespace FactorizationHomology.Bridge

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The compact objects of a locally finitely presentable category form a small dense
subcategory. -/
theorem exists_compact_dense (C : Type u₁) [Category.{w} C]
    [IsLocallyFinitelyPresentable.{w} C] :
    ∃ (ℬ : Type w) (_ : SmallCategory ℬ) (j : ℬ ⥤ C), j.Full ∧ j.Faithful ∧ j.IsDense ∧
      (∀ b, IsFinitelyPresentable.{w} (j.obj b)) ∧
        ∀ x, IsFinitelyPresentable.{w} x → ∃ b, Nonempty (x ≅ j.obj b) := by
  let e := equivSmallModel.{w} (isCardinalPresentable C Cardinal.aleph0.{w}).FullSubcategory
  refine ⟨_, inferInstance, e.inverse ⋙ ObjectProperty.ι _, inferInstance, inferInstance,
    Canon.isDense_of_contains (e.inverse ⋙ ObjectProperty.ι _) _ fun b => ⟨b, ⟨Iso.refl _⟩⟩,
    fun b => (e.inverse.obj b).property, fun x hx => ⟨e.functor.obj ⟨x, hx⟩, ?_⟩⟩
  exact ⟨(ObjectProperty.ι _).mapIso (e.unitIso.app ⟨x, hx⟩)⟩

section Closed

variable (k : Type w) [CommRing k]
  {C : Type u₁} [Category.{w} C] [Preadditive C] [Linear k C]
  [IsLocallyFinitelyPresentable.{w} C]
  {D : Type u₂} [Category.{w} D] [Preadditive D] [Linear k D] [HasColimitsOfSize.{w, w} D]
  {ℬ : Type w} [SmallCategory ℬ] (j : ℬ ⥤ D) [j.Full] [j.Faithful] [j.IsDense]
  (hj : ∀ b, IsFinitelyPresentable.{w} (j.obj b))

include hj in
omit [Preadditive D] [Linear k D] [HasColimitsOfSize.{w, w} D] [j.Full] [j.Faithful]
  [j.IsDense] in
/-- The nerve at compact objects preserves filtered colimits. -/
theorem preservesColimitsOfShape_nerve (J : Type w) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (Canon.nerve j) :=
  preservesColimitsOfShape_of_evaluation _ J fun b => by
    have : PreservesColimitsOfShape J (coyoneda.obj (op (j.obj b.unop))) :=
      (isFinitelyPresentable_iff_preservesFilteredColimits.1
        (hj b.unop)).preserves_filtered_colimits J
    exact preservesColimitsOfShape_of_natIso
      (F := coyoneda.obj (op (j.obj b.unop)) ⋙ uliftFunctor.{w, w})
      (NatIso.ofComponents fun _ => Iso.refl _)

include hj in
omit [j.Faithful] in
/-- **The continuous linear functors on compact objects are closed under filtered colimits.** -/
theorem isClosedUnderColimitsOfShape_property (J : Type w) [SmallCategory J] [IsFiltered J] :
    (property k j (C := C)).IsClosedUnderColimitsOfShape J := by
  refine ⟨fun F ⟨p⟩ => ?_⟩
  have hp : ∀ l, property k j (p.diag.obj l) := p.prop_diag_obj
  let adj := Canon.realizationAdjunction j
  let N := Canon.nerve j
  have hN := preservesColimitsOfShape_nerve j hj J
  -- the condition at compact objects
  have hcompact : ∀ x : C, IsFinitelyPresentable.{w} x →
      IsIso (adj.unit.app ((homPresheaf x).obj F)) := by
    intro x hx
    have hx' := isFinitelyPresentable_iff_preservesFilteredColimits.1 hx
    have : PreservesColimitsOfShape J (coyoneda.obj (op x)) := hx'.preserves_filtered_colimits J
    let Φ := p.diag ⋙ homPresheaf (ℬ := ℬ) x
    let cF : IsColimit ((homPresheaf (ℬ := ℬ) x).mapCocone (Cocone.mk F p.ι)) :=
      isColimitOfPreserves _ p.isColimit
    have hu : ∀ l, IsIso ((Functor.whiskerLeft Φ adj.unit).app l) := fun l => (hp l).1 x
    have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft Φ adj.unit)
    let Ψ := Φ ⋙ Canon.realization j
    let e : Ψ ⋙ N ≅ Φ := (Functor.associator _ _ _) ≪≫
      (asIso (Functor.whiskerLeft Φ adj.unit)).symm ≪≫ Functor.rightUnitor _
    exact adj.isIso_unit_app_of_iso
      ((isColimitOfPreserves N (colimit.isColimit Ψ)).coconePointsIsoOfNatIso cF e).symm
  refine ⟨fun c => ?_, fun r b => ?_⟩
  · refine Canon.isIso_unit_of_surjective adj _ (Function.Bijective.surjective ?_)
    rw [← precomp_copower_bijective_iff]
    have := preservesColimits_copower (C := C) (ℬ := ℬ)
      ((𝟭 (ℬᵒᵖ ⥤ Type w)).obj ((homPresheaf c).obj F))
    have := preservesColimits_copower (C := C) (ℬ := ℬ)
      ((Canon.realization j ⋙ Canon.nerve j).obj ((homPresheaf c).obj F))
    obtain ⟨K, _, _, ⟨q⟩⟩ :=
      (isCardinalFilteredGenerator_isCardinalPresentable C
        Cardinal.aleph0.{w}).exists_colimitsOfShape c
    refine Canon.precomp_bijective_of_isColimit
      ((copower (C := C) (ℬ := ℬ)).flip.map (adj.unit.app ((homPresheaf c).obj F))) F
      (isColimitOfPreserves _ q.isColimit) (isColimitOfPreserves _ q.isColimit) fun l => ?_
    refine (precomp_copower_bijective_iff (q.diag.obj l)
      (adj.unit.app ((homPresheaf c).obj F)) F).2 ?_
    have := hcompact _ (q.prop_diag_obj l)
    let v := asIso (adj.unit.app ((homPresheaf (q.diag.obj l)).obj F))
    have h := Canon.precomp_unit_bijective adj ((homPresheaf c).obj F)
      ((Canon.realization j).obj ((homPresheaf (q.diag.obj l)).obj F))
    refine (Function.Bijective.of_comp_iff' v.homToEquiv.bijective _).1 ?_
    have he : (⇑v.homToEquiv ∘ fun g : N.obj ((Canon.realization j).obj ((homPresheaf c).obj F)) ⟶
        (homPresheaf (q.diag.obj l)).obj F => adj.unit.app ((homPresheaf c).obj F) ≫ g) =
        (fun g => adj.unit.app ((homPresheaf c).obj F) ≫ g) ∘ ⇑v.homToEquiv :=
      funext fun g => by simp [v, Iso.homToEquiv]
    exact he ▸ h.comp v.homToEquiv.bijective
  · refine (isColimitOfPreserves ((evaluation _ _).obj (op b)) p.isColimit).hom_ext fun l => ?_
    change (p.ι.app l).app (op b) ≫ F.map (scalar k j r b).op =
      (p.ι.app l).app (op b) ≫ (r • 𝟙 _)
    refine ((p.ι.app l).naturality (scalar k j r b).op).symm.trans ?_
    rw [(hp l).2, Linear.smul_comp, Linear.comp_smul]
    exact congrArg (r • ·) ((Category.id_comp _).trans (Category.comp_id _).symm)

variable [(property k j (C := C)).ι.IsRightAdjoint]
  {𝒜 : Type w} [SmallCategory 𝒜] (i : 𝒜 ⥤ C)

include hj in
/-- The pure tensors of compact objects are compact. -/
theorem isFinitelyPresentable_generators (hi : ∀ a, IsFinitelyPresentable.{w} (i.obj a))
    (x : 𝒜 × ℬ) : IsFinitelyPresentable.{w} ((generators k j i).obj x) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  refine ⟨fun J _ _ => ?_⟩
  have := isClosedUnderColimitsOfShape_property k (C := C) j hj J
  have : PreservesColimitsOfShape J (coyoneda.obj (op (i.obj x.1))) :=
    (isFinitelyPresentable_iff_preservesFilteredColimits.1 (hi x.1)).preserves_filtered_colimits J
  exact preservesColimitsOfShape_of_natIso
    (F := (property k j (C := C)).ι ⋙ (evaluation _ _).obj (op x.2) ⋙
      coyoneda.obj (op (i.obj x.1)))
    (NatIso.ofComponents (fun R => (pointEquiv k j (i.obj x.1) x.2 R).symm.toIso) fun {R R'} f => by
      ext u
      refine (pointEquiv k j (i.obj x.1) x.2 R').injective ?_
      refine (Equiv.apply_symm_apply _ _).trans ?_
      refine Eq.trans ?_ (pointEquiv_apply k j _).symm
      refine Eq.trans (congrArg (· ≫ f.hom.app (op x.2))
        ((pointEquiv_apply k j _).symm.trans (Equiv.apply_symm_apply _ u)).symm) ?_
      exact Category.assoc _ _ _)

end Closed

variable {k : Type w} [CommRing k]

/-- **The universal bifunctor of two locally finitely presentable linear categories**: its target
is locally finitely presentable, it sends compact objects to compact objects, and compactness of
a functor out of the target is detected on them. -/
theorem exists_isUniversal_pair_compact {A B : Pr.{w, w, w+1} k}
    (hA : IsLocallyFinitelyPresentable.{w} A.carrier)
    (hB : IsLocallyFinitelyPresentable.{w} B.carrier) :
    ∃ (P : Pr.{w, w, w+1} k) (T : A.carrier × B.carrier ⥤ P.carrier),
      IsUniversal (prodTests (idTests A) (idTests B)) (idTests P) T ∧
        IsLocallyFinitelyPresentable.{w} P.carrier ∧
        (∀ a b, IsFinitelyPresentable.{w} a → IsFinitelyPresentable.{w} b →
          IsFinitelyPresentable.{w} (T.obj (a, b))) ∧
        ∀ {E : Pr.{w, w, w+1} k} (G : P.carrier ⥤ E.carrier), Canon.IsCocontinuousLinear k G →
          (∀ a b, IsFinitelyPresentable.{w} a → IsFinitelyPresentable.{w} b →
            IsFinitelyPresentable.{w} (G.obj (T.obj (a, b)))) → G.IsCompact.{w} := by
  have := hA
  have := hB
  obtain ⟨ℬ, _, j, _, _, _, hj, hallB⟩ := exists_compact_dense B.carrier
  obtain ⟨𝒜, _, i, _, _, _, hi, hallA⟩ := exists_compact_dense A.carrier
  have := hasColimitsOfSize_carrier B
  have := isRightAdjoint_ι k j (C := A.carrier) hj
  have hP := Canon.ContinuousLinear.isLocallyPresentable k j (C := A.carrier) hj
  let P : Pr.{w, w, w+1} k := ⟨Product k j A.carrier⟩
  have hcol := hasColimitsOfSize_carrier P
  have : HasColimitsOfSize.{w, w} (Product k j A.carrier) := hcol
  have hB' := isCocontinuousBilinear_pureTensor k j (C := A.carrier)
  let K := generators k j i
  have : K.IsDense := isDense_generators k j i
  have hK : ∀ x, IsFinitelyPresentable.{w} (K.obj x) :=
    isFinitelyPresentable_generators k j hj i hi
  have hT : ∀ a b, IsFinitelyPresentable.{w} a → IsFinitelyPresentable.{w} b →
      IsFinitelyPresentable.{w} (((pureTensor k j (C := A.carrier)).obj a).obj b) := by
    intro a b ha hb
    obtain ⟨a', ⟨e⟩⟩ := hallA a ha
    obtain ⟨b', ⟨e'⟩⟩ := hallB b hb
    exact (isCardinalPresentable _ Cardinal.aleph0.{w}).prop_of_iso
      ((((pureTensor k j (C := A.carrier)).mapIso e).app b ≪≫
        ((pureTensor k j (C := A.carrier)).obj (i.obj a')).mapIso e').symm) (hK (a', b'))
  refine ⟨P, Functor.uncurry.obj (pureTensor k j (C := A.carrier)), isUniversal_uncurry hB'
    fun D => have := hasColimitsOfSize_carrier D; isEquivalence_postcomp (i := i) D.carrier,
    isLocallyFinitelyPresentable_of_linearNerve k K hK, hT, fun {E} G hG h d hd => ?_⟩
  obtain ⟨_, _, _⟩ := hG
  have := hasColimitsOfSize_carrier E
  have : G.IsLeftAdjoint := Canon.isLeftAdjoint_of_isDense K G
  exact isFinitelyPresentable_map_of_linearNerve k K
    (fun x => h _ _ (hi x.1) (hj x.2)) hd

end FactorizationHomology.Bridge
