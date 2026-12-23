/-
The witness of a theory with colours along frames.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColouredWitness
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.FamilyImageFibres
import Canon.Bordism.Higher.FixedPointTheory
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.CapRim

/-!
# The witness along frames

Along parameters of coloured frames whose frames without colours stand still, the component of a
theory with colours with its path is, on bordisms with a frame, the family of the restrictions of
the theory along the frames, with the homotopy of their images given by the path.

## Main definitions

* `FusionFieldTheory.CircleValue.framesAlong`: bordisms with a frame along parameters of frames.
* `FusionFieldTheory.CircleValue.restrictPairs`: the same on structured bordisms.
* `FusionFieldTheory.CircleValue.frameWitness`: the restrictions with their homotopy.

## Main results

* `FusionFieldTheory.CircleValue.π₀_map_restrictPairs`: **the witness along frames.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Canon.Bordism CobordismLow Bundle
open CobordismLow.Local (Index model)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.TwoDim (toFrames)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] {K : SSet.{0}}

section Pairs

variable (k₀ : K ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB 2 E))

/-- Bordisms with a frame along parameters of frames. -/
def framesAlong : fieldBord (frameType 2 2) ⋙ tensorRight K ⟶
    fieldBord (structureClassType 2 (OrthonormalFrameB 2 E)) :=
  Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map k₀) ≫ framePairs (ContinuousMap.id _)

/-- The pairing of framed bordisms with the walking cell, with frames. -/
abbrev frameKeep (d : Index 2) :=
  pairKeep (F := Functor.uncurry.obj (PBordFrGamma 2 2)) (F' := Functor.uncurry.obj (planar E))
    (cellDiagram (op (zeroIndex 2))) (fun d ↦ PBordFrGamma.frame E d.1 d.2) d

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- The pairing is natural. -/
theorem frameKeep_natural (d d' : Index 2) (f : d ⟶ d') :
    (Functor.uncurry.obj (PBordFrGamma 2 2) ⊗ cellDiagram (op (zeroIndex 2))).map f ▷ _ ≫
        frameKeep (E := E) d' =
      frameKeep d ≫ (Functor.uncurry.obj (planar E) ⊗ cellDiagram (op (zeroIndex 2))).map f :=
  pairKeep_natural _ (symmMonoidalFun.pairing_natural
    (fun m _ _ g ↦ PBordFrGamma.frame_map m g) (fun _ _ f K ↦ PBordFrGamma.frame_app f K)) d d' f

/-- Framed bordisms along parameters of frames, as structured bordisms. -/
def restrictPairs :
    (Functor.uncurry.obj (PBordFrGamma 2 2) ⊗ cellDiagram (op (zeroIndex 2))) ⋙ tensorRight K ⟶
      Functor.uncurry.obj (planar E) :=
  Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map k₀) ≫
    pairingHom frameKeep frameKeep_natural ≫ fst _ _

/-- Restricted to the change of model, the frames give the structured bordisms. -/
theorem whiskerRight_toFrames_framesAlong :
    Functor.whiskerRight (fst _ (cellDiagram (op (zeroIndex 2))) ≫ toFrames 2) (tensorRight K) ≫
        framesAlong k₀ =
      restrictPairs k₀ ≫ strToFieldBord E := by
  ext d L ⟨⟨x, r⟩, u⟩
  exact toFrames_framePairs (ContinuousMap.id _) d L x (k₀.app L u)

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- The walking cell adds nothing. -/
theorem restrictPairs_pointCell :
    restrictPairs k₀ ≫ symmMonoidalFun.pointCell (planar E) =
      Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map k₀) ≫
        pairingHom frameKeep frameKeep_natural := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _
    fun ⟨⟨x, r⟩, u⟩ ↦ Prod.ext rfl ?_)
  obtain ⟨r⟩ := r
  obtain ⟨r, rfl⟩ := Quot.exists_rep r
  exact congrArg (fun z ↦ ULift.up (Quot.mk _ z)) (hom_zeroIndex_ext _ _)

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- The family of restrictions of one theory along frames is the theory along them. -/
theorem strictHom_restrictFrames {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (S : (symmMonoidalFun (planar E) C).Obj) :
    strictHom (F := (Functor.uncurry.obj (PBordFrGamma 2 2) ⊗ cellDiagram (op (zeroIndex 2))) ⋙
        tensorRight K) (familyTheory (k₀ ≫ PBordStrGamma.restrictFrames S)) =
      restrictPairs k₀ ≫ theoryHom S := by
  refine (strictHom_familyTheory_comp k₀ _).trans
    ((congrArg (_ ≫ ·) (strictHom_familyTheory_restrict _ _ S)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ strictHom S) (restrictPairs_pointCell k₀).symm).trans (Category.assoc _ _ _))

end Pairs

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- Forgetting colours of frames along parameters. -/
theorem restrictPairs_planarForget
    (k₀ : K ⟶ ContinuousMap.yonedaPresheaf extSimplexTop
      (OrthonormalFrameB 2 (colourBundle B E))) :
    restrictPairs k₀ ≫ Functor.uncurry.map (planarForget E B) =
      restrictPairs (k₀ ≫ extSing.map forgetFrame) := by
  ext d L ⟨⟨x, r⟩, u⟩
  exact Subtype.ext (Prod.ext rfl (funext fun β ↦ Set.image_image GraphInf.forgetColour _ _))

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- Forgetting colours of classes along parameters of frames. -/
theorem framesAlong_forgetClasses
    (k₀ : K ⟶ ContinuousMap.yonedaPresheaf extSimplexTop
      (OrthonormalFrameB 2 (colourBundle B E))) :
    framesAlong k₀ ≫ forgetClasses B E = framesAlong (k₀ ≫ extSing.map forgetFrame) := by
  ext d L ⟨x, u⟩
  exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

section Witness

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- Restrictions of one transformation along two pairings agree where the pairings do. -/
theorem pair_precomp_app {D : Type} [SmallCategory D] {F F' F'' G : D ⥤ SSet.{0}}
    {S S' : SSet.{0}} (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f)
    (ι' : ∀ d, F.obj d ⊗ S' ⟶ F''.obj d)
    (hι' : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S' ≫ ι' d' = ι' d ≫ F''.map f)
    (α : F' ⟶ F'') {L : SimplexCategoryᵒᵖ} (w : (coherentNat F'' G).obj L) (s : S.obj L)
    (s' : S'.obj L) (h : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (f : L ⟶ c) (x : (F.obj d).obj c),
      (α.app d).app c ((ι d).app c (x, S.map f s)) = (ι' d).app c (x, S'.map f s')) :
    (coherentNat.pair ι hι G).app L ((coherentNat.precomp α G).app L w, s) =
      (coherentNat.pair ι' hι' G).app L (w, s') := by
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  change pairTwist S Δ[m] (ι σ.left) (SSet.yonedaEquiv.symm s) ≫ α.app σ.left ▷ _ ≫ _ =
    pairTwist S' Δ[m] (ι' σ.left) (SSet.yonedaEquiv.symm s') ≫ _
  rw [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  refine Prod.ext ?_ rfl
  exact h σ.left c (SSet.stdSimplex.objEquiv x.2.2).op x.1

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- A theory without colours, restricted along the frames with colours, is itself restricted along
the frames without them. -/
theorem restrictFrames_colourlessTheory (S : (symmMonoidalFun (planar E) C).Obj) :
    PBordStrGamma.restrictFrames (colourlessTheory B S) =
      extSing.map forgetFrame ≫ PBordStrGamma.restrictFrames S := by
  ext L b
  refine Eq.trans ?_ (pair_precomp_app (G := Functor.uncurry.obj C)
    (frameKeep (E := colourBundle B E)) frameKeep_natural (frameKeep (E := E)) frameKeep_natural
    (Functor.uncurry.map (planarForget E B) ▷ cellDiagram (op (zeroIndex 2)))
    ((coherentNat _ _).map (L.unop.const ⦋0⦌ 0).op S) b ((extSing.map forgetFrame).app L b)
    fun d c f x ↦ Prod.ext (Subtype.ext (Prod.ext rfl
      (funext fun β ↦ Set.image_image GraphInf.forgetColour _ _))) rfl)
  exact congrArg (fun w ↦ (coherentNat.pair _ _ _).app L (w, b))
    (NatTrans.naturality_apply (coherentNat.precomp _ _) (L.unop.const ⦋0⦌ 0).op S).symm

variable (Ψ : C ⟶ C') (T : (symmMonoidalFun (colouredPlanar E B) C).Obj)
  (S : (symmMonoidalFun (planar E) C').Obj)
  (P : SSet.Edge (X := (symmMonoidalFun (colouredPlanar E B) C').core)
    (symmMonoidalFun.postcompObj Ψ T) (colourlessTheory B S))
  (k₀ : K ⟶ ContinuousMap.yonedaPresheaf extSimplexTop
    (OrthonormalFrameB 2 (colourBundle B E)))
  (v : (ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB 2 E) : SSet.{0}) _⦋0⦌)
  (hk : k₀ ≫ extSing.map forgetFrame = SSet.const v)

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- The path, at one end of the interval. -/
theorem path_end (i : Fin 2) {w : coherentNat (Functor.uncurry.obj (colouredPlanar E B) ⊗
      cellDiagram (op (zeroIndex 2))) (Functor.uncurry.obj C') _⦋0⦌}
    {f : (Δ[1] : SSet.{0}) ⟶ (symmMonoidalFun (colouredPlanar E B) C').core}
    (hf : f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) = w) :
    lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
        lift (snd K (Δ[1] : SSet.{0}) ≫ f) (fst _ _ ≫ k₀) =
      lift (SSet.const w) k₀ := by
  rw [comp_lift, lift_snd_assoc, lift_fst_assoc, SSet.const_comp, hf, Category.id_comp]
  rfl

/-- The homotopy of restrictions along frames given by a path. -/
def frameHomotopy : K ⊗ (Δ[1] : SSet.{0}) ⟶ (symmMonoidalFun (PBordFrGamma 2 2) C').core :=
  lift (snd K (Δ[1] : SSet.{0}) ≫ SSet.yonedaEquiv.symm P.edge) (fst _ _ ≫ k₀) ≫
    PBordStrGamma.restrictFramesMap _ C'

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- It starts at the images of the restrictions. -/
theorem ι₀_frameHomotopy : SSet.ι₀ ≫ frameHomotopy Ψ T S P k₀ =
    (k₀ ≫ PBordStrGamma.restrictFrames T) ≫
      coherentNat.postcomp _ (Functor.uncurry.map Ψ) := by
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (path_end k₀ 0 (SSet.Edge.yonedaEquiv_symm_app_zero P)))).trans ?_
  refine Eq.trans ?_ (Eq.trans ((congrArg ((k₀ ≫ lift (SSet.const T) (𝟙 _)) ≫ ·)
    (Colour.pair_postcomp (frameKeep (E := colourBundle B E)) frameKeep_natural
      (Functor.uncurry.map Ψ)).symm).trans (Category.assoc _ _ _)) (Category.assoc _ _ _).symm)
  refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine Eq.trans ?_ ((congrArg (lift (SSet.const T) k₀ ≫ ·) (whiskerRight_fst _ _)).symm.trans
      (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ ((congrArg (· ≫ _) (lift_fst _ _)).symm.trans (Category.assoc _ _ _))
    exact (SSet.const_comp T _).symm
  · rfl

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
include hk in
/-- It ends at the restriction of the theory without colours at the frame. -/
theorem ι₁_frameHomotopy : SSet.ι₁ ≫ frameHomotopy Ψ T S P k₀ =
    SSet.const ((PBordStrGamma.restrictFrames S).app (op ⦋0⦌) v) := by
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (path_end k₀ 1 (SSet.Edge.yonedaEquiv_symm_app_one P)))).trans ?_
  refine Eq.trans ?_ (((congrArg (k₀ ≫ ·) (restrictFrames_colourlessTheory S)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hk))).trans (SSet.const_comp _ _))
  refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
  ext L x <;> rfl

/-- **The restrictions along frames with their homotopy.** -/
def frameWitness : (Δ[0] : SSet.{0}) ⟶ mappingFibre K
    (coherentNat.postcomp (Functor.uncurry.obj (PBordFrGamma 2 2) ⊗ cellDiagram (op (zeroIndex 2)))
      (Functor.uncurry.map Ψ)) ((PBordStrGamma.restrictFrames S).app (op ⦋0⦌) v) :=
  mappingFibre.point (k₀ ≫ PBordStrGamma.restrictFrames T) (frameHomotopy Ψ T S P k₀)
    (ι₀_frameHomotopy Ψ T S P k₀) (ι₁_frameHomotopy Ψ T S P k₀ v hk)

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- The constant family at the restriction of a theory at a frame. -/
theorem proj_strictHom_restrictFrames (S : (symmMonoidalFun (planar E) C).Obj) :
    Canon.mapSpace.proj
        (Functor.uncurry.obj (PBordFrGamma 2 2) ⊗ cellDiagram (op (zeroIndex 2))) K ≫
        strictHom ((PBordStrGamma.restrictFrames S).app (op ⦋0⦌) v) =
      restrictPairs (SSet.const v) ≫ theoryHom S :=
  ((strictHom_familyTheory_const _).symm.trans
    (congrArg (fun φ ↦ strictHom (familyTheory φ)) (SSet.const_comp v _).symm)).trans
    (strictHom_restrictFrames _ S)

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
include hk in
/-- Coloured frames along parameters, with the colours forgotten, are the frame standing still. -/
theorem restrictPairs_forget :
    restrictPairs k₀ ≫ Functor.uncurry.map (planarForget E B) = restrictPairs (SSet.const v) :=
  (restrictPairs_planarForget k₀).trans (congrArg restrictPairs hk)

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
include hk in
/-- **The witness restricted along frames.** -/
theorem pathWitness_restrictPairs
    (h : restrictPairs k₀ ≫ Functor.uncurry.map (planarForget E B) ≫
        symmMonoidalFun.pointCell (planar E) ≫ strictHom S =
      Canon.mapSpace.proj _ K ≫ strictHom ((PBordStrGamma.restrictFrames S).app (op ⦋0⦌) v)) :
    pathWitness Ψ (planarForget E B) T S P ≫ sourceFibre.map (restrictPairs k₀) h =
      frameWitness Ψ T S P k₀ v hk ≫ familyFibre (K := K) (Functor.uncurry.map Ψ)
        ((PBordStrGamma.restrictFrames S).app (op ⦋0⦌) v) := by
  obtain ⟨e₁, e₂⟩ := familyFibre_point (Functor.uncurry.map Ψ)
    (z := (PBordStrGamma.restrictFrames S).app (op ⦋0⦌) v)
    (k₀ ≫ PBordStrGamma.restrictFrames T) (frameHomotopy Ψ T S P k₀)
    (ι₀_frameHomotopy Ψ T S P k₀) (ι₁_frameHomotopy Ψ T S P k₀ v hk)
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine Eq.trans ?_ (e₁.trans (congrArg (fun t ↦ SSet.const (Canon.mapSpace.ofHom t))
      (strictHom_restrictFrames k₀ T))).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sourceFibre.map_fst _ _)).trans
      ((hoPullback.mk_fst_assoc _ _ _ _ _ _).trans ((SSet.const_comp _ _).trans
        (congrArg SSet.const (Canon.mapSpace.precomp_ofHom _ _)))))
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · refine Eq.trans ?_ e₂.symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_path _ _ _ _ _)).trans
      ((hoPullback.mk_path_assoc _ _ _ _ _ _).trans ((ofHom_ihom_map _ _).trans
        (congrArg pathSpace.ofHom ?_))))
    have e : MonoidalClosed.curry (frameHomotopy Ψ T S P k₀) =
        SSet.yonedaEquiv.symm P.edge ≫ pairFamilies (frameKeep (E := colourBundle B E))
          frameKeep_natural k₀ (Functor.uncurry.obj C') := by
      refine Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_natural_left _ _)
      refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
      ext L x <;> rfl
    refine Eq.trans ?_ ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _)).symm
    refine Eq.trans ?_ (congrArg (SSet.yonedaEquiv.symm P.edge ≫ ·)
      (pair_familyMaps (frameKeep (E := colourBundle B E)) frameKeep_natural k₀)).symm
    refine (Category.assoc _ _ _).trans (congrArg (SSet.yonedaEquiv.symm P.edge ≫ ·) ?_)
    refine (congrArg (· ≫ _) (Bridge.precomp_coherentNatIso _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
    exact (Canon.mapSpace.precomp_comp _ _ _).symm.trans
      (congrArg (fun f ↦ Canon.mapSpace.precomp f _) (restrictPairs_pointCell k₀))

variable (hC : IsSymmetricMonoidalComplete C) (hC' : IsSymmetricMonoidalComplete C')
  {s₀ : fieldBord (structureClassType 2 (OrthonormalFrameB 2 E)) ⟶ model C'}
  (γ : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace (Functor.uncurry.obj (planar E)) (model C'))
  (hγ₀ : pathSpace.ofHom γ ≫ pathSpace.ev _ 0 =
    SSet.const (Canon.mapSpace.ofHom (strToFieldBord E ≫ s₀)))
  (hγ₁ : pathSpace.ofHom γ ≫ pathSpace.ev _ 1 =
    SSet.const (Canon.mapSpace.ofHom (theoryHom S)))

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- The path of a map of structured bordisms, along a frame standing still. -/
theorem ev_precomp_restrictPairs {φ : Functor.uncurry.obj (planar E) ⟶ model C'}
    {Q : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace (Functor.uncurry.obj (planar E)) (model C')}
    {i : Fin 2} {φ' : _ ⟶ model C'}
    (hφ : restrictPairs (SSet.const v : K ⟶ _) ≫ φ = φ')
    (h : pathSpace.ofHom Q ≫ pathSpace.ev _ i = SSet.const (Canon.mapSpace.ofHom φ)) :
    pathSpace.ofHom (Q ≫ Canon.mapSpace.precomp (restrictPairs (SSet.const v : K ⟶ _)) _) ≫
        pathSpace.ev _ i =
      SSet.const (Canon.mapSpace.ofHom φ') := by
  rw [pathSpace.ofHom_ev] at h ⊢
  rw [← Category.assoc, h, SSet.const_comp, Canon.mapSpace.precomp_ofHom, hφ]

include hk in
/-- **The witness along frames**: the component of a theory with colours with its path, pulled
back along the frames and moved along the path, is the family of its restrictions. -/
theorem π₀_map_restrictPairs
    (c : SSet.π₀ (sourceFibre (Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ))
      (forgetClasses B E ≫ s₀)))
    (hc : sourceFibre.move (CobordismLow.Local.isInjectivelyFibrant_model
          (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC))
        (CobordismLow.Local.isInjectivelyFibrant_model
          (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC'))
        (γ ≫ Canon.mapSpace.precomp (Functor.uncurry.map (planarForget E B)) _)
        (ev_precomp_forget hγ₀) (ev_precomp_forget hγ₁)
        (SSet.mapπ₀ (sourceFibre.map (strToFieldBord (colourBundle B E))
          (strToFieldBord_forgetClasses_comp s₀)) c) =
      componentOf (pathWitness Ψ (planarForget E B) T S P))
    (hf : (restrictPairs k₀ ≫ strToFieldBord (colourBundle B E)) ≫ forgetClasses B E ≫ s₀ =
      restrictPairs (SSet.const v) ≫ strToFieldBord E ≫ s₀) :
    sourceFibre.move (CobordismLow.Local.isInjectivelyFibrant_model
          (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC))
        (CobordismLow.Local.isInjectivelyFibrant_model
          (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC'))
        (γ ≫ Canon.mapSpace.precomp (restrictPairs (SSet.const v : K ⟶ _)) _)
        (ev_precomp_restrictPairs v rfl hγ₀)
        (ev_precomp_restrictPairs v (proj_strictHom_restrictFrames v S).symm hγ₁)
        (SSet.mapπ₀ (sourceFibre.map (restrictPairs k₀ ≫ strToFieldBord (colourBundle B E)) hf)
          c) =
      componentOf (frameWitness Ψ T S P k₀ v hk ≫ familyFibre (K := K) (Functor.uncurry.map Ψ)
        ((PBordStrGamma.restrictFrames S).app (op ⦋0⦌) v)) := by
  have hf₀ : restrictPairs k₀ ≫ Functor.uncurry.map (planarForget E B) ≫ strToFieldBord E ≫ s₀ =
      restrictPairs (SSet.const v) ≫ strToFieldBord E ≫ s₀ := by
    rw [← Category.assoc, restrictPairs_forget k₀ v hk]
  have hf₁ : restrictPairs k₀ ≫ Functor.uncurry.map (planarForget E B) ≫ theoryHom S =
      Canon.mapSpace.proj _ K ≫
        strictHom ((PBordStrGamma.restrictFrames S).app (op ⦋0⦌) v) := by
    rw [← Category.assoc, restrictPairs_forget k₀ v hk, proj_strictHom_restrictFrames]
  have e : SSet.mapπ₀ (sourceFibre.map (restrictPairs k₀ ≫ strToFieldBord (colourBundle B E)) hf)
      c = SSet.mapπ₀ (sourceFibre.map (restrictPairs k₀) hf₀) (SSet.mapπ₀ (sourceFibre.map
        (strToFieldBord (colourBundle B E)) (strToFieldBord_forgetClasses_comp s₀)) c) :=
    ((congrArg (fun f ↦ SSet.mapπ₀ f c) (sourceFibre.map_comp _ _ _ hf₀)).symm.trans
      (SSet.mapπ₀_comp_apply _ _ c))
  rw [e]
  refine (sourceFibre.move_map _ _ (restrictPairs k₀) hf₀ hf₁
    (γ ≫ Canon.mapSpace.precomp (Functor.uncurry.map (planarForget E B)) _) _ ?_
    (ev_precomp_forget hγ₀) (ev_precomp_forget hγ₁) _ _ _).trans ?_
  · exact (Category.assoc _ _ _).trans (congrArg (γ ≫ ·)
      ((Canon.mapSpace.precomp_comp _ _ _).symm.trans
        (congrArg (fun f ↦ Canon.mapSpace.precomp f _) (restrictPairs_forget k₀ v hk))))
  · refine (congrArg (SSet.mapπ₀ _) hc).trans ?_
    exact (componentOf_comp _ _).symm.trans
      (congrArg componentOf (pathWitness_restrictPairs Ψ T S P k₀ v hk hf₁))

end Witness

end FusionFieldTheory.CircleValue

end
