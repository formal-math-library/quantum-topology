import Canon.CobordismGeneral.Values.Proofs.Forced.FirstBirths
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.CapPairs
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapComponents
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PairExtension

/-!
# Diagrams with an adjunction attached

Attach the corner of a pair to a diagram along its left sides, with idle bottom.  Into a target
with duals the maps of the result with a universal cap are the maps of the diagram: the left
adjoint is free, and with the unit the right one is determined.  So this also holds of anything
to which such maps extend and in which every cap is forced to be universal.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_capPairs_cornerLeft`: pairs with a universal cap.
* `CobordismProgram.Walls.isWeakEquivalence_capAttach`: maps out of the attachment.
* `CobordismProgram.Walls.isWeakEquivalence_precomp_of_capAttach`: maps out of what it generates.
* `CobordismProgram.Walls.extendsOver_pairLong_of_cap`: the step that removes a turn.
* `CobordismProgram.Walls.mk_precomp_mem_capClasses_of_mirrored`: two members force the caps.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (HasIdleEdge IsConstantLast IsBirthMember IsMirroredMember
  isUnitConfiguration_of_mirrored mirrorRegion cornerShift)
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismProgram.Walls

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The bottom of the left sides is idle in a diagram, up to components. -/
abbrev HasIdleBottom {A : Local.Diagram 2} (a : (Local.part Local.cornerLeft).toDiagram ⟶ A) :
    Prop :=
  HasIdleEdge a (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
    (pairFace_mem_cornerLeft_of_boundary (pairFace_mem_cornerBoundary (by decide) (by decide)
      (Or.inl (by decide)) (Or.inr (Or.inr (by decide)))) (Or.inr (by decide))
      (Or.inr (by decide)))

/-- Maps out of left sides with idle bottom lie under universal caps. -/
theorem mk_precomp_mem_image_capClasses (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    {A : Local.Diagram 2} {a : (Local.part Local.cornerLeft).toDiagram ⟶ A} (ha : HasIdleBottom a)
    (f : A ⟶ Local.model C) :
    SSet.π₀.mk ((mapSpace.precomp a (Local.model C)).app (op ⦋0⦌) (mapSpace.ofHom f)) ∈
      SSet.mapπ₀ (cornerLeftMap (Local.model C)) '' Local.capClasses hC := by
  obtain ⟨x, hx⟩ := ha.exists_π₀_mk_cellValue f
  obtain ⟨y, hy, hu⟩ := exists_isUnitCorner
    (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC))
    (Local.isSymmetricMonoidalComplete_curry_model hC)
    ((mapSpace.precomp a (Local.model C)).app (op ⦋0⦌) (mapSpace.ofHom f)) hx
    (isAdjointable_model hC hD _)
  exact ⟨SSet.π₀.mk y, ⟨y, rfl, hu⟩, (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk hy)⟩

/-- **Pairs of a map and a universal cap on its left sides are the maps.** -/
theorem isWeakEquivalence_capPairs_cornerLeft (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) {A : Local.Diagram 2} (a : (Local.part Local.cornerLeft).toDiagram ⟶ A)
    (ha : HasIdleBottom a) :
    Canon.IsWeakEquivalence ((Local.capPairs (mapSpace.precomp a (Local.model C))
      (cornerLeftMap (Local.model C)) (Local.capClasses hC)).ι ≫ pullback.fst _ _) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF := Local.isInjectivelyFibrant_model hT
  let p := cornerLeftMap (Local.model C)
  let U := Local.capClasses hC
  let S := SSet.mapπ₀ p '' U
  let π : (componentsSubcomplex _ U : SSet.{0}) ⟶ (componentsSubcomplex _ S : SSet.{0}) :=
    componentsLift S ((componentsSubcomplex _ U).ι ≫ p) fun z ↦
      ⟨_, Canon.π₀_mk_mem_of_componentsSubcomplex _ z, SSet.mapπ₀_mk _ _⟩
  have hπ : Canon.IsWeakEquivalence π := Local.isWeakEquivalence_capClasses_cornerLeft hC hD
  have := Local.kanComplex_mapSpace_model hT (Local.part Local.cornerLeft).toDiagram
  have : Fibration p := Canon.mapSpace.fibration_precomp _ hF
  have := Canon.fibration_componentsSubcomplex_ι _ U
  have := Canon.fibration_componentsSubcomplex_ι _ S
  have : SSet.KanComplex (componentsSubcomplex _ S : SSet.{0}) :=
    isFibrant_of_fibration (componentsSubcomplex _ S).ι
  have : Fibration π := Canon.fibration_of_comp_mono (i := (componentsSubcomplex _ S).ι) (by
    rw [show π ≫ (componentsSubcomplex _ S).ι = (componentsSubcomplex _ U).ι ≫ p from
      Canon.componentsLift_ι _ _ _]
    infer_instance)
  refine Canon.IsWeakEquivalence.of_rlp fun A₀ B₀ i hi ↦ ⟨fun {u v} sq ↦ ?_⟩
  have : Mono i := hi
  let P := Local.capPairs (mapSpace.precomp a (Local.model C)) p U
  have hv : ∀ b, SSet.π₀.mk ((v ≫ mapSpace.precomp a (Local.model C)).app (op ⦋0⦌) b) ∈ S := by
    intro b
    obtain ⟨f, hf⟩ := mapSpace.ofHom_surjective (v.app (op ⦋0⦌) b)
    rw [NatTrans.comp_app_apply, ← hf]
    exact mk_precomp_mem_image_capClasses hC hD ha f
  let u' : A₀ ⟶ (componentsSubcomplex _ U : SSet.{0}) :=
    componentsLift U (u ≫ P.ι ≫ pullback.snd _ _) fun x ↦ by
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex _ (u.app _ x)
  have e : u' ≫ π = i ≫ componentsLift S (v ≫ mapSpace.precomp a (Local.model C)) hv := by
    rw [← cancel_mono (componentsSubcomplex _ S).ι]
    refine (Category.assoc _ _ _).trans ((congrArg (u' ≫ ·) (Canon.componentsLift_ι _ _
        _)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ p) (Canon.componentsLift_ι _ _ _))).trans ?_
    simp only [Category.assoc, Canon.componentsLift_ι]
    rw [← pullback.condition, ← reassoc_of% sq.w]
  have := hπ.rlp_of_fibration i (inferInstanceAs (Mono i))
  let r := (CommSq.mk e).lift
  have hr : i ≫ r = u' := (CommSq.mk e).fac_left
  have hr' : r ≫ π = componentsLift S (v ≫ mapSpace.precomp a (Local.model C)) hv :=
    (CommSq.mk e).fac_right
  have hr'' : v ≫ mapSpace.precomp a (Local.model C) = (r ≫ (componentsSubcomplex _ U).ι) ≫ p := by
    have h := congrArg (· ≫ (componentsSubcomplex _ S).ι) hr'
    simp only [π, Category.assoc, Canon.componentsLift_ι] at h
    rw [Category.assoc]
    exact h.symm
  let w := pullback.lift v (r ≫ (componentsSubcomplex _ U).ι) hr''
  have hw : ∀ b, SSet.π₀.mk (w.app (op ⦋0⦌) b) ∈
      SSet.mapπ₀ (pullback.snd (mapSpace.precomp a (Local.model C)) p) ⁻¹' U := fun b ↦ by
    rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, pullback.lift_snd,
      NatTrans.comp_app_apply]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex _ _
  refine CommSq.HasLift.mk' ⟨componentsLift _ w hw, ?_, ?_⟩
  · rw [← cancel_mono P.ι, Category.assoc, Canon.componentsLift_ι]
    refine pullback.hom_ext ?_ ?_
    · simp only [w, Category.assoc, pullback.lift_fst]
      exact sq.w.symm
    · simp only [w, Category.assoc, pullback.lift_snd]
      rw [reassoc_of% hr]
      exact Canon.componentsLift_ι _ _ _
  · rw [Canon.componentsLift_ι_assoc, pullback.lift_fst]

section Attach

variable {A P B : Local.Diagram 2} {a : (Local.part Local.cornerLeft).toDiagram ⟶ A} {i₀ : A ⟶ P}
  {c₀ : (Local.part Local.pairCorner).toDiagram ⟶ P}

/-- **An attached adjunction is free on its left adjoint.** Up to a local map, the maps with a
universal cap out of a diagram with the corner attached are the maps out of the diagram. -/
theorem isWeakEquivalence_capAttach (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (ha : HasIdleBottom a)
    (sq : IsPushout a (Local.Sub.homOfLE (Local.part_mono cornerLeft_le_pairCorner)) i₀ c₀)
    {q : P ⟶ B} (hq : Local.IsLocal q) :
    Canon.IsWeakEquivalence
      ((componentsSubcomplex _ (Local.classesOver (c₀ ≫ q) (Local.capClasses hC))).ι ≫
        mapSpace.precomp (i₀ ≫ q) (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF := Local.isInjectivelyFibrant_model hT
  let p := cornerLeftMap (Local.model C)
  let pa := mapSpace.precomp a (Local.model C)
  have := Local.kanComplex_mapSpace_model hT A
  have := Local.kanComplex_mapSpace_model hT B
  have := Local.kanComplex_mapSpace_model hT P
  have : Fibration p := Canon.mapSpace.fibration_precomp _ hF
  have := Canon.fibration_pullback_fst pa p
  have : SSet.KanComplex (pullback pa p) := isFibrant_of_fibration (pullback.fst pa p)
  have pb := Canon.mapSpace.isPullback_precomp sq (Local.model C)
  let e := mapSpace.precomp q (Local.model C) ≫ pb.isoPullback.hom
  have he : Canon.IsWeakEquivalence e :=
    (hq.isWeakEquivalence hT).comp (Canon.IsWeakEquivalence.of_isIso _)
  have h₁ : e ≫ pullback.fst pa p = mapSpace.precomp (i₀ ≫ q) (Local.model C) := by
    rw [Category.assoc, pb.isoPullback_hom_fst, Canon.mapSpace.precomp_comp]
  have h₂ : e ≫ pullback.snd pa p = mapSpace.precomp (c₀ ≫ q) (Local.model C) := by
    rw [Category.assoc, pb.isoPullback_hom_snd, Canon.mapSpace.precomp_comp]
  let T := SSet.mapπ₀ (pullback.snd pa p) ⁻¹' Local.capClasses hC
  have hS : ∀ z, z ∈ Local.classesOver (c₀ ≫ q) (Local.capClasses hC) ↔ SSet.mapπ₀ e z ∈ T := by
    intro z
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective z
    rw [Local.mk_mem_classesOver, SSet.mapπ₀_mk, Set.mem_preimage, SSet.mapπ₀_mk,
      ← NatTrans.comp_app_apply, h₂]
  let e' := componentsLift T
    ((componentsSubcomplex _ (Local.classesOver (c₀ ≫ q) (Local.capClasses hC))).ι ≫ e) fun z ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
      exact (hS _).1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ z)
  have he' : Canon.IsWeakEquivalence e' :=
    Canon.isWeakEquivalence_componentsLift he hS (Canon.componentsLift_ι _ _ _)
  have key : e' ≫ (componentsSubcomplex _ T).ι =
      (componentsSubcomplex _ (Local.classesOver (c₀ ≫ q) (Local.capClasses hC))).ι ≫ e :=
    Canon.componentsLift_ι _ _ _
  rw [← h₁, ← reassoc_of% key]
  exact he'.comp (isWeakEquivalence_capPairs_cornerLeft hC hD a ha)

/-- **What an attached adjunction generates is free on its left adjoint**, when every cap there
is universal. -/
theorem isWeakEquivalence_precomp_of_capAttach (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) (ha : HasIdleBottom a)
    (sq : IsPushout a (Local.Sub.homOfLE (Local.part_mono cornerLeft_le_pairCorner)) i₀ c₀)
    {q : P ⟶ B} (hq : Local.IsLocal q) {W : Local.Diagram 2} {β : B ⟶ W} [Mono β]
    (hβ : Local.ExtendsOver C (Local.classesOver (c₀ ≫ q) (Local.capClasses hC)) β)
    (hcap : ∀ f : W ⟶ Local.model C, SSet.π₀.mk ((mapSpace.precomp (c₀ ≫ q ≫ β)
      (Local.model C)).app (op ⦋0⦌) (mapSpace.ofHom f)) ∈ Local.capClasses hC) :
    Canon.IsWeakEquivalence (mapSpace.precomp (i₀ ≫ q ≫ β) (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  let T := Local.classesOver (c₀ ≫ q) (Local.capClasses hC)
  have hall : ∀ y : (mapSpace W (Local.model C)) _⦋0⦌,
      SSet.π₀.mk y ∈ Local.classesOver β T := fun y ↦ by
    obtain ⟨f, rfl⟩ := mapSpace.ofHom_surjective y
    rw [Local.mk_mem_classesOver, Local.mk_mem_classesOver, ← NatTrans.comp_app_apply,
      ← Canon.mapSpace.precomp_comp, Category.assoc]
    exact hcap f
  let r := componentsLift (Local.classesOver β T) (𝟙 (mapSpace W (Local.model C))) hall
  have hr : r ≫ (componentsSubcomplex _ _).ι = 𝟙 _ := Canon.componentsLift_ι _ _ _
  have : IsIso r := ⟨(componentsSubcomplex _ _).ι, hr, (cancel_mono
    (componentsSubcomplex (mapSpace W (Local.model C)) (Local.classesOver β T)).ι).1 (by
      rw [Category.assoc, hr, Category.comp_id, Category.id_comp])⟩
  have key : mapSpace.precomp (i₀ ≫ q ≫ β) (Local.model C) = r ≫ Local.restrictOver β T ≫
      (componentsSubcomplex _ T).ι ≫ mapSpace.precomp (i₀ ≫ q) (Local.model C) := by
    rw [Local.restrictOver_ι_assoc, reassoc_of% hr, ← Canon.mapSpace.precomp_comp, Category.assoc]
  rw [key]
  exact (Canon.IsWeakEquivalence.of_isIso r).comp
    (((Local.extendsOver_iff hT β T).1 hβ).comp (isWeakEquivalence_capAttach hC hD ha sq hq))

end Attach

/-- **A turn next to a universal cap is removed uniquely.** Over old data with invertible regular
boxes and a universal cap in the corner, maps of the long box extend uniquely to the
configuration. -/
theorem extendsOver_pairLong_of_cap (hC : IsSymmetricMonoidalComplete C) :
    Local.ExtendsOver C
      (Local.classesOver (Local.Sub.homOfLE (Local.part_mono Local.pairOld_le_long))
        (Local.classesOver (Local.Sub.homOfLE (Local.part_mono Local.pairCorner_le_old))
          (Local.capClasses hC) ∩ Local.regularClasses C))
      (Local.Sub.homOfLE (Local.part_mono Local.pairLong_le)) := by
  rw [← Local.adjunctionClasses_inter_regularClasses hC]
  exact (Local.extendsOver_pairLong hC).mono fun _ h ↦ h.1

/-- **Two members with one corner force a universal cap** in every map out of their diagram. -/
theorem mk_precomp_mem_capClasses_of_mirrored (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) {R Y : Local.Diagram 2} (hR : IsConstantLast R) {g : R ⟶ Y}
    {v : (Local.part Local.pairRegion).toDiagram ⟶ Y} (hv : IsBirthMember v g)
    {v' : (Local.part mirrorRegion).toDiagram ⟶ Y} (hv' : IsMirroredMember v' g)
    (e : SSet.π₀.mk (mapSpace.ofHom (cornerShift ≫ v')) = SSet.π₀.mk (mapSpace.ofHom
      (Local.Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
        (Local.pairOld_le.trans Local.pairCell_le))) ≫ v)))
    (f : Y ⟶ Local.model C) :
    SSet.π₀.mk ((mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
      (Local.pairCorner_le_old.trans (Local.pairOld_le.trans Local.pairCell_le))) ≫ v)
        (Local.model C)).app (op ⦋0⦌) (mapSpace.ofHom f)) ∈ Local.capClasses hC :=
  ⟨_, rfl, (isUnitConfiguration_of_mirrored
    (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC))
    (Local.isSymmetricMonoidalComplete_curry_model hC) (isAdjointable_model hC hD) hR hv hv' e
    f).corner⟩

end CobordismProgram.Walls

end
