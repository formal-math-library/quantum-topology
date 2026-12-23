/-
The witness of a theory with colours on coloured curves.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.FramedWitness
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.LoopColours
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ClassesTheory
import Canon.Lemmas.HigherCat.Proofs.MovedFibres

/-!
# The witness on coloured curves

A theory with colours with a path of its image to a theory without colours gives, at a frame and
in a direction, a component of the maps on coloured curves with paths of their images.  Along any
parameters in the colours it is what families of theories on fields, which restrict to the
families of restrictions of the theory with their homotopies, give on curves.  The paths by which
the bases move do not depend on the colours.

## Main definitions

* `FusionFieldTheory.atPoint`: a diagram beside the point.
* `FusionFieldTheory.CircleValue.frameRestriction`: framed bordisms at one frame.

## Main results

* `FusionFieldTheory.familyFibre_source`: families with homotopies along maps of sources.
* `FusionFieldTheory.CircleValue.exists_curveWitness`: **the component on coloured curves.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Canon.Bordism CobordismLow Bundle
open CobordismLow.Local (Index model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast colouredFrameType Directions structuredSuspension)
open FusionFieldTheory.TwoDim (toFrames)
open FusionFieldTheory.RotationSphere (fieldProduct)
open CobordismGeneral.Assembly (framesIso)

noncomputable section

namespace FusionFieldTheory

section Families

variable {J : Type} [SmallCategory J] {F F' G G' : J ⥤ SSet.{0}} {K : SSet.{0}}

variable (F) in
/-- A diagram, beside the point. -/
def atPoint : F ⟶ F ⋙ tensorRight (Δ[0] : SSet.{0}) where
  app _ := lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
  naturality _ _ _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A map out of all parameters through one of them factors through the projection. -/
theorem proj_atPoint {S : SSet.{0}} (s : S _⦋0⦌) :
    Canon.mapSpace.proj F K ≫ atPoint F ≫
        Functor.whiskerLeft F ((tensoringRight SSet.{0}).map
          (SSet.const s : (Δ[0] : SSet.{0}) ⟶ S)) =
      Functor.whiskerLeft F ((tensoringRight SSet.{0}).map (SSet.const s : K ⟶ S)) := by
  ext j L ⟨x, u⟩
  rfl

/-- Beside the point, projecting back gives nothing new. -/
theorem atPoint_proj : atPoint F ≫ Canon.mapSpace.proj F (Δ[0] : SSet.{0}) = 𝟙 F := by
  ext j L x
  rfl

/-- **Families with homotopies of their images, along maps of sources.** -/
theorem familyFibre_source (α : F' ⟶ F) (Ψ : G ⟶ G') {z : coherentNat F G' _⦋0⦌}
    {z' : coherentNat F' G' _⦋0⦌} (hz : (coherentNat.precomp α G').app (op ⦋0⦌) z = z')
    (w : coherentNat.postcomp F Ψ ≫ coherentNat.precomp α G' =
      coherentNat.precomp α G ≫ coherentNat.postcomp F' Ψ)
    (h : Functor.whiskerRight α (tensorRight K) ≫ Canon.mapSpace.proj F K ≫ strictHom z =
      Canon.mapSpace.proj F' K ≫ strictHom z') :
    mappingFibre.map (K := K) (f := coherentNat.postcomp F Ψ) (f' := coherentNat.postcomp F' Ψ)
        (coherentNat.precomp α G) (coherentNat.precomp α G') w hz ≫
        familyFibre (K := K) Ψ z' =
      familyFibre (K := K) Ψ z ≫
        sourceFibre.map (Functor.whiskerRight α (tensorRight K)) h := by
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ (familyMaps_postcomp Ψ)
      ((constMapPoint_familyMaps z').trans (Category.id_comp _).symm)).trans
    (Eq.trans ?_ (hoPullback.map_comp _ _ _ (familyMaps_postcomp Ψ)
      ((constMapPoint_familyMaps z).trans (Category.id_comp _).symm) _ _ _ _ _).symm)
  congr 1
  · exact familyMaps_precomp α
  · exact familyMaps_precomp α

end Families

namespace CircleValue

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {K : SSet.{0}}

/-- The change of model of the framed bordisms, beside the walking cell. -/
abbrev modelChange :
    Functor.uncurry.obj (PBordFrGamma 2 2) ⊗ cellDiagram (op (zeroIndex 2)) ⟶
      fieldBord (frameType 2 2) :=
  fst _ _ ≫ toFrames 2

/-- It is a weak equivalence at each level, also beside parameters. -/
theorem isLevelwiseWeakEquivalence_modelChange :
    Canon.IsLevelwiseWeakEquivalence modelChange := fun d ↦ (Bridge.isWeakEquivalence_iff _).2 <| by
  have : IsIso ((lift (𝟙 (Functor.uncurry.obj (PBordFrGamma 2 2)))
      (symmMonoidalFun.toZeroCell (Functor.uncurry.obj (PBordFrGamma 2 2)))).app d) :=
    CobordismLow.isIso_pointCell_app 2 (PBordFrGamma 2 2) d
  have : IsIso ((fst (Functor.uncurry.obj (PBordFrGamma 2 2))
      (cellDiagram (op (zeroIndex 2)))).app d) :=
    IsIso.of_isIso_fac_left (congrArg (fun t : Functor.uncurry.obj (PBordFrGamma 2 2) ⟶
      Functor.uncurry.obj (PBordFrGamma 2 2) ↦ t.app d) (lift_fst (𝟙 _)
        (symmMonoidalFun.toZeroCell _)))
  exact (isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_toContinuousBord_app 2 d).comp (isWeakEquivalence_of_isIso _))

/-- The vertex of a frame. -/
abbrev frameVertex (e : OrthonormalFrameB 2 E) :
    (ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB 2 E) : SSet.{0}) _⦋0⦌ :=
  (ContinuousMap.const _ e : C(ExtSimplex 0, OrthonormalFrameB 2 E))

/-- Framed bordisms at one frame, as structured bordisms. -/
def frameRestriction (e : OrthonormalFrameB 2 E) :
    Functor.uncurry.obj (PBordFrGamma 2 2) ⊗ cellDiagram (op (zeroIndex 2)) ⟶
      Functor.uncurry.obj (planar E) :=
  atPoint _ ≫ restrictPairs (SSet.const (frameVertex e))

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- At one frame the restrictions along parameters are the restriction at that frame. -/
theorem restrictPairs_const (e : OrthonormalFrameB 2 E) :
    restrictPairs (SSet.const (frameVertex e) : K ⟶ _) =
      Canon.mapSpace.proj _ K ≫ frameRestriction e := by
  ext d L ⟨x, u⟩
  rfl

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- Bordisms with a frame along parameters at one frame. -/
theorem framesAlong_const (e : OrthonormalFrameB 2 E) :
    framesAlong (SSet.const (frameVertex e) : K ⟶ _) =
      Canon.mapSpace.proj _ K ≫ Extension.frameAt e := by
  ext d L ⟨x, u⟩
  rfl

/-- The restriction at a frame is the change of model at that frame. -/
theorem frameRestriction_strToFieldBord (e : OrthonormalFrameB 2 E) :
    frameRestriction e ≫ strToFieldBord E = modelChange ≫ Extension.frameAt e := by
  have e₁ : atPoint _ ≫ Functor.whiskerRight modelChange (tensorRight (Δ[0] : SSet.{0})) ≫
      Canon.mapSpace.proj (fieldBord (frameType 2 2)) _ = modelChange := rfl
  refine (Category.assoc _ _ _).trans ((congrArg (atPoint _ ≫ ·)
    (whiskerRight_toFrames_framesAlong _).symm).trans ?_)
  rw [framesAlong_const, ← Category.assoc (Functor.whiskerRight _ _), ← Category.assoc, e₁]

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- A theory restricted to the framed bordisms at one frame. -/
theorem frameRestriction_theoryHom (e : OrthonormalFrameB 2 E)
    (S : (symmMonoidalFun (planar E) C').Obj) :
    frameRestriction e ≫ theoryHom S =
      strictHom ((PBordStrGamma.restrictFrames S).app (op ⦋0⦌) (frameVertex e)) := by
  have h := proj_strictHom_restrictFrames (K := (Δ[0] : SSet.{0})) (frameVertex e) S
  rw [restrictPairs_const, Category.assoc] at h
  have h' := congrArg (atPoint _ ≫ ·) h
  simp only [← Category.assoc, atPoint_proj, Category.id_comp] at h'
  exact h'.symm

/-- Curves with a constant direction, as bordisms with a frame. -/
abbrev curveDirection (b : Directions) : forgetLast ⋙ curves ⟶ fieldBord (frameType 2 2) :=
  constantDirection b ≫ fieldProduct

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- The products at one frame are those of a constant direction at that frame. -/
theorem curveProducts_eq (e : OrthonormalFrameB 2 E) (b : Directions) :
    curveProducts e b = curveDirection b ≫ Extension.frameAt e := by
  ext d L σ
  refine Eq.trans ?_ (congrArg (fun z ↦ (pointPairing _ d).app L
      (z, (SSet.const (frameVertex e) : (Δ[0] : SSet.{0}) ⟶ _).app L
        ((SSet.stdSimplex.isTerminalObj₀.from _).app L σ)))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Iso.hom_inv_id_app (framesIso 2) d) L)
      (((constantDirection b ≫ Slices.suspension).app d).app L σ))).symm
  exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- **Products of coloured curves along parameters** are those of a constant direction along the
frames with the colours. -/
theorem colourCurves_structuredSuspension [CompactlyGeneratedSpace B]
    (e : OrthonormalFrameB 2 E) (b : Directions) (k : K ⟶ extComplex B) :
    Functor.whiskerLeft forgetLast (colourCurves k) ≫
        structuredSuspension (colourSection (B := B) e) b =
      Functor.whiskerRight (curveDirection b) (tensorRight K) ≫
        framesAlong (k ≫ extSing.map (colourSection e)) := by
  ext d L ⟨x, u⟩
  refine Eq.trans ?_ (congrArg (fun z ↦ (pointPairing _ d).app L
      (z, (k ≫ extSing.map (colourSection e)).app L u))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Iso.hom_inv_id_app (framesIso 2) d) L)
      (((constantDirection b ≫ Slices.suspension).app d).app L x))).symm
  exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

omit [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- The colours over a frame, forgotten, leave the frame standing still. -/
theorem colourSection_forgetFrame [CompactlyGeneratedSpace B] (e : OrthonormalFrameB 2 E)
    (k : K ⟶ extComplex B) :
    (k ≫ extSing.map (colourSection e)) ≫ extSing.map forgetFrame =
      SSet.const (frameVertex e) := by
  ext L u
  exact ContinuousMap.ext fun _ ↦ rfl

variable (hC : IsSymmetricMonoidalComplete C) (hC' : IsSymmetricMonoidalComplete C') (Ψ : C ⟶ C')
  (T : (symmMonoidalFun (colouredPlanar E B) C).Obj)
  (S : (symmMonoidalFun (planar E) C').Obj)
  (P : SSet.Edge (X := (symmMonoidalFun (colouredPlanar E B) C').core)
    (symmMonoidalFun.postcompObj Ψ T) (colourlessTheory B S))

/-- **The component on fields along frames.** After the change of model, and moved along a path
which does not depend on the colours, it is every family on fields which restricts to the
restrictions of the theory with their homotopies. -/
theorem exists_fieldsWitness [CompactlyGeneratedSpace B] (e : OrthonormalFrameB 2 E)
    (z : coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C') _⦋0⦌)
    (Q₂ : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace
      (Functor.uncurry.obj (PBordFrGamma 2 2) ⊗ cellDiagram (op (zeroIndex 2))) (model C'))
    (k₀ : pathSpace.ofHom Q₂ ≫ pathSpace.ev _ 0 = SSet.const (Canon.mapSpace.ofHom
      (strictHom ((PBordStrGamma.restrictFrames S).app (op ⦋0⦌) (frameVertex e)))))
    (k₁ : pathSpace.ofHom Q₂ ≫ pathSpace.ev _ 1 = SSet.const (Canon.mapSpace.ofHom
      (modelChange ≫ strictHom z))) :
    ∃ (t : fieldBord (structureClassType 2 (OrthonormalFrameB 2 (colourBundle B E))) ⟶ model C)
      (s₀ : fieldBord (structureClassType 2 (OrthonormalFrameB 2 E)) ⟶ model C')
      (c₀ : SSet.π₀ (sourceFibre (Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ))
        (forgetClasses B E ≫ s₀)))
      (Q : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace (fieldBord (frameType 2 2)) (model C'))
      (o₀ : pathSpace.ofHom Q ≫ pathSpace.ev _ 0 =
        SSet.const (Canon.mapSpace.ofHom (Extension.frameAt e ≫ s₀)))
      (o₁ : pathSpace.ofHom Q ≫ pathSpace.ev _ 1 =
        SSet.const (Canon.mapSpace.ofHom (strictHom z))),
      SSet.π₀.mk (Canon.mapSpace.ofHom (strToFieldBord (colourBundle B E) ≫ t)) =
          SSet.π₀.mk (Canon.mapSpace.ofHom (theoryHom T)) ∧
      SSet.mapπ₀ (hoPullback.fst _ _) c₀ = SSet.π₀.mk (Canon.mapSpace.ofHom t) ∧
      ∀ {K : SSet.{0}} (k : K ⟶ extComplex B)
        (r : SSet.π₀ (mappingFibre K (coherentNat.postcomp (fieldBord (frameType 2 2))
          (Functor.uncurry.map Ψ)) z))
        (hz : Functor.whiskerRight modelChange (tensorRight K) ≫
            Canon.mapSpace.proj _ K ≫ strictHom z =
          Canon.mapSpace.proj _ K ≫ modelChange ≫ strictHom z)
        (hy : framesAlong (k ≫ extSing.map (colourSection e)) ≫ forgetClasses B E ≫ s₀ =
          Canon.mapSpace.proj _ K ≫ Extension.frameAt e ≫ s₀),
        sourceFibre.move (CobordismLow.Local.isInjectivelyFibrant_model
              (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC))
            (CobordismLow.Local.isInjectivelyFibrant_model
              (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC'))
            (Q₂ ≫ Canon.mapSpace.precomp (Canon.mapSpace.proj _ K) _)
            (sourceFibre.ev_precomp _ k₀ rfl) (sourceFibre.ev_precomp _ k₁ rfl)
            (componentOf (frameWitness Ψ T S P (k ≫ extSing.map (colourSection e))
              (frameVertex e) (colourSection_forgetFrame e k) ≫
              familyFibre (K := K) (Functor.uncurry.map Ψ) _)) =
          SSet.mapπ₀ (sourceFibre.map (Functor.whiskerRight modelChange (tensorRight K)) hz)
            (SSet.mapπ₀ (familyFibre (K := K) (Functor.uncurry.map Ψ) z) r) →
        sourceFibre.move (CobordismLow.Local.isInjectivelyFibrant_model
              (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC))
            (CobordismLow.Local.isInjectivelyFibrant_model
              (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC'))
            (Q ≫ Canon.mapSpace.precomp (Canon.mapSpace.proj _ K) _)
            (sourceFibre.ev_precomp _ o₀ rfl) (sourceFibre.ev_precomp _ o₁ rfl)
            (SSet.mapπ₀ (sourceFibre.map (framesAlong (k ≫ extSing.map (colourSection e))) hy)
              c₀) =
          SSet.mapπ₀ (familyFibre (K := K) (Functor.uncurry.map Ψ) z) r := by
  have hM := CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hN := CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC')
  have := Canon.mapSpace.kanComplex (X := Functor.uncurry.obj (planar E)) hN
  obtain ⟨s₀, hs₀⟩ := exists_structuredFields hC' S
  obtain ⟨γe⟩ := nonempty_edge_of_π₀_mk_eq _ hs₀
  let γ := SSet.yonedaEquiv.symm γe.edge
  have hγ₀ : pathSpace.ofHom γ ≫ pathSpace.ev _ 0 =
      SSet.const (Canon.mapSpace.ofHom (strToFieldBord E ≫ s₀)) := by
    rw [pathSpace.ofHom_ev, SSet.const_comp, SSet.Edge.yonedaEquiv_symm_app_zero]
  have hγ₁ : pathSpace.ofHom γ ≫ pathSpace.ev _ 1 =
      SSet.const (Canon.mapSpace.ofHom (theoryHom S)) := by
    rw [pathSpace.ofHom_ev, SSet.const_comp, SSet.Edge.yonedaEquiv_symm_app_one]
  obtain ⟨t, c₀, ht, hfst, hc₀⟩ := exists_classesWitness hC hC' Ψ T S P γ hγ₀ hγ₁
  -- the path of the theory without colours at the frame, followed by the given one
  let Q₁ := γ ≫ Canon.mapSpace.precomp (frameRestriction e) (model C')
  have m₀ : pathSpace.ofHom Q₁ ≫ pathSpace.ev _ 0 =
      SSet.const (Canon.mapSpace.ofHom (modelChange ≫ Extension.frameAt e ≫ s₀)) := by
    rw [pathSpace.ofHom_ev] at hγ₀ ⊢
    rw [← Category.assoc, hγ₀, SSet.const_comp, Canon.mapSpace.precomp_ofHom, ← Category.assoc,
      frameRestriction_strToFieldBord, Category.assoc]
  have m₁ : pathSpace.ofHom Q₁ ≫ pathSpace.ev _ 1 = SSet.const (Canon.mapSpace.ofHom
      (strictHom ((PBordStrGamma.restrictFrames S).app (op ⦋0⦌) (frameVertex e)))) := by
    rw [pathSpace.ofHom_ev] at hγ₁ ⊢
    rw [← Category.assoc, hγ₁, SSet.const_comp, Canon.mapSpace.precomp_ofHom,
      frameRestriction_theoryHom]
  obtain ⟨Q', n₀, n₁, htrans⟩ := sourceFibre.exists_move_trans
    (Γ := Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ)) hM hN Q₁ Q₂ m₀ m₁ k₀ k₁
  obtain ⟨Q, o₀, o₁, hdown⟩ := sourceFibre.exists_move
    (Γ := Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ)) hM hN modelChange
    isLevelwiseWeakEquivalence_modelChange Q' n₀ n₁
  refine ⟨t, s₀, c₀, Q, o₀, o₁, ht, hfst, fun {K} k r hz hy hr ↦ ?_⟩
  let kf := k ≫ extSing.map (colourSection e)
  let A := Functor.whiskerRight modelChange (tensorRight K)
  let pr := Canon.mapSpace.proj (fieldBord (frameType 2 2)) K
  let pr₁ := Canon.mapSpace.proj
    (Functor.uncurry.obj (PBordFrGamma 2 2) ⊗ cellDiagram (op (zeroIndex 2))) K
  have hA : A ≫ pr = pr₁ ≫ modelChange := by ext d L x; rfl
  have hφ : pr₁ ≫ modelChange ≫ Extension.frameAt e ≫ s₀ =
      restrictPairs (SSet.const (frameVertex e) : K ⟶ _) ≫ strToFieldBord E ≫ s₀ := by
    refine (congrArg (pr₁ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ s₀) (frameRestriction_strToFieldBord e).symm).trans
        (Category.assoc _ _ _)))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (restrictPairs_const e).symm)
  let y := SSet.mapπ₀ (sourceFibre.map
    (Γ := Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ)) (framesAlong kf) hy) c₀
  refine (sourceFibre.bijective_mapπ₀_map hM hN A (fun d ↦ Canon.IsWeakEquivalence.whiskerRight
    (isLevelwiseWeakEquivalence_modelChange d) K) hz).1 ?_
  refine ((hdown pr pr₁ A hA rfl rfl
    (ψ' := restrictPairs (SSet.const (frameVertex e) : K ⟶ _) ≫ strToFieldBord E ≫ s₀)
    (by rw [← Category.assoc, hA, Category.assoc, hφ]) hz
    (sourceFibre.ev_precomp pr o₀ rfl) (sourceFibre.ev_precomp pr o₁ rfl)
    (sourceFibre.ev_precomp pr₁ n₀ hφ) (sourceFibre.ev_precomp pr₁ n₁ rfl) y).symm.trans
      ?_).trans hr
  refine (htrans pr₁ hφ (sourceFibre.ev_precomp pr₁ m₀ hφ) (sourceFibre.ev_precomp pr₁ m₁ rfl)
    (sourceFibre.ev_precomp pr₁ k₀ rfl) (sourceFibre.ev_precomp pr₁ k₁ rfl)
    (sourceFibre.ev_precomp pr₁ n₀ hφ) (sourceFibre.ev_precomp pr₁ n₁ rfl) _).symm.trans
      (congrArg _ ?_)
  have hrho : restrictPairs (SSet.const (frameVertex e) : K ⟶ _) = pr₁ ≫ frameRestriction e :=
    restrictPairs_const e
  have hmove := π₀_map_restrictPairs Ψ T S P kf (frameVertex e)
    (colourSection_forgetFrame e k) hC hC' γ hγ₀ hγ₁ c₀ hc₀ (by
      refine ((Category.assoc _ _ _).trans (congrArg (restrictPairs kf ≫ ·)
        (strToFieldBord_forgetClasses_comp s₀))).trans ?_
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (restrictPairs_forget kf (frameVertex e) (colourSection_forgetFrame e k))))
  refine Eq.trans ?_ hmove
  have hQ : Q₁ ≫ Canon.mapSpace.precomp pr₁ (model C') =
      γ ≫ Canon.mapSpace.precomp (restrictPairs (SSet.const (frameVertex e) : K ⟶ _)) _ :=
    (Category.assoc _ _ _).trans (congrArg (γ ≫ ·)
      ((Canon.mapSpace.precomp_comp _ _ _).symm.trans
        (congrArg (fun f ↦ Canon.mapSpace.precomp f _) hrho.symm)))
  refine Eq.trans ?_ (sourceFibre.move_congr hM hN hQ (sourceFibre.ev_precomp pr₁ m₀ hφ)
    (sourceFibre.ev_precomp pr₁ m₁ rfl) _ _ _)
  refine congrArg _ ((SSet.mapπ₀_comp_apply _ _ c₀).symm.trans ((congrArg
    (fun f ↦ SSet.mapπ₀ f c₀) (sourceFibre.map_comp _ _ _ _)).trans ?_))
  exact sourceFibre.mapπ₀_map_congr (whiskerRight_toFrames_framesAlong kf) _ _ c₀

/-- **The component on coloured curves** of a theory with colours with its path: along all
parameters in the colours it is what every family on fields restricting to the restrictions of
the theory with their homotopies gives on curves. -/
theorem exists_curveWitness [CompactlyGeneratedSpace B] (e : OrthonormalFrameB 2 E)
    (z : coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C') _⦋0⦌)
    (Q₂ : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace
      (Functor.uncurry.obj (PBordFrGamma 2 2) ⊗ cellDiagram (op (zeroIndex 2))) (model C'))
    (k₀ : pathSpace.ofHom Q₂ ≫ pathSpace.ev _ 0 = SSet.const (Canon.mapSpace.ofHom
      (strictHom ((PBordStrGamma.restrictFrames S).app (op ⦋0⦌) (frameVertex e)))))
    (k₁ : pathSpace.ofHom Q₂ ≫ pathSpace.ev _ 1 = SSet.const (Canon.mapSpace.ofHom
      (modelChange ≫ strictHom z))) :
    ∃ t : fieldBord (structureClassType 2 (OrthonormalFrameB 2 (colourBundle B E))) ⟶ model C,
      SSet.π₀.mk (Canon.mapSpace.ofHom (strToFieldBord (colourBundle B E) ≫ t)) =
          SSet.π₀.mk (Canon.mapSpace.ofHom (theoryHom T)) ∧
      ∀ b : Directions, ∃ c : SSet.π₀ (imageFibre (F := fieldBord (colouredFrameType B))
          (Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ))
          (Functor.whiskerLeft forgetLast (Extension.forgetColour B) ≫
            curveDirection b ≫ strictHom z)),
        SSet.mapπ₀ (hoPullback.fst _ _) c = SSet.π₀.mk (Canon.mapSpace.ofHom
            (structuredSuspension (colourSection e) b ≫ t)) ∧
        ∀ {K : SSet.{0}} (k : K ⟶ extComplex B)
          (r : SSet.π₀ (mappingFibre K (coherentNat.postcomp (fieldBord (frameType 2 2))
            (Functor.uncurry.map Ψ)) z))
          (hz : Functor.whiskerRight modelChange (tensorRight K) ≫
              Canon.mapSpace.proj _ K ≫ strictHom z =
            Canon.mapSpace.proj _ K ≫ modelChange ≫ strictHom z),
          sourceFibre.move (CobordismLow.Local.isInjectivelyFibrant_model
                (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC))
              (CobordismLow.Local.isInjectivelyFibrant_model
                (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC'))
              (Q₂ ≫ Canon.mapSpace.precomp (Canon.mapSpace.proj _ K) _)
              (sourceFibre.ev_precomp _ k₀ rfl) (sourceFibre.ev_precomp _ k₁ rfl)
              (componentOf (frameWitness Ψ T S P (k ≫ extSing.map (colourSection e))
                (frameVertex e) (colourSection_forgetFrame e k) ≫
                familyFibre (K := K) (Functor.uncurry.map Ψ) _)) =
            SSet.mapπ₀ (sourceFibre.map (Functor.whiskerRight modelChange (tensorRight K)) hz)
              (SSet.mapπ₀ (familyFibre (K := K) (Functor.uncurry.map Ψ) z) r) →
          ∀ (hk : Functor.whiskerLeft forgetLast (colourCurves k) ≫
              Functor.whiskerLeft forgetLast (Extension.forgetColour B) ≫
                curveDirection b ≫ strictHom z =
              Functor.whiskerRight (curveDirection b) (tensorRight K) ≫
                Canon.mapSpace.proj _ K ≫ strictHom z),
            SSet.mapπ₀ (sourceFibre.map (Functor.whiskerLeft forgetLast (colourCurves k)) hk) c =
              SSet.mapπ₀ (sourceFibre.map (Functor.whiskerRight (curveDirection b) (tensorRight K))
                rfl) (SSet.mapπ₀ (familyFibre (K := K) (Functor.uncurry.map Ψ) z) r) := by
  have hM := CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hN := CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC')
  obtain ⟨t, s₀, c₀, Q, o₀, o₁, ht, hfst, hkey⟩ :=
    exists_fieldsWitness hC hC' Ψ T S P e z Q₂ k₀ k₁
  refine ⟨t, ht, fun b ↦ ?_⟩
  let G := Functor.whiskerLeft forgetLast (Extension.forgetColour B) ≫ curveDirection b
  have hsusp : structuredSuspension (colourSection e) b ≫ forgetClasses B E ≫ s₀ =
      G ≫ Extension.frameAt e ≫ s₀ := by
    rw [← Category.assoc, structuredSuspension_forgetClasses, curveProducts_eq]
    simp only [G, Category.assoc]
  refine ⟨sourceFibre.move hM hN (Q ≫ Canon.mapSpace.precomp G _)
    (sourceFibre.ev_precomp G o₀ rfl) (sourceFibre.ev_precomp G o₁ (Category.assoc _ _ _))
    (SSet.mapπ₀ (sourceFibre.map (structuredSuspension (colourSection e) b) hsusp) c₀), ?_, ?_⟩
  · refine (sourceFibre.move_fst hM hN _ _ _ _).trans ?_
    refine (SSet.mapπ₀_comp_apply _ _ c₀).symm.trans ((congrArg (fun f ↦ SSet.mapπ₀ f c₀)
      (sourceFibre.map_fst _ _)).trans ((SSet.mapπ₀_comp_apply _ _ c₀).trans
        ((congrArg (SSet.mapπ₀ _) hfst).trans ?_)))
    exact (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (Canon.mapSpace.precomp_ofHom _ _))
  intro K k r hz hr hk
  let kf := k ≫ extSing.map (colourSection e)
  let pr := Canon.mapSpace.proj (fieldBord (frameType 2 2)) K
  have hy : framesAlong kf ≫ forgetClasses B E ≫ s₀ = pr ≫ Extension.frameAt e ≫ s₀ := by
    rw [← Category.assoc, framesAlong_forgetClasses, colourSection_forgetFrame,
      framesAlong_const, Category.assoc]
  let y := SSet.mapπ₀ (sourceFibre.map
    (Γ := Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ)) (framesAlong kf) hy) c₀
  have key := hkey k r hz hy hr
  -- on coloured curves it is the family on curves
  let D := Functor.whiskerRight (curveDirection b) (tensorRight K)
  have hD : D ≫ pr = Functor.whiskerLeft forgetLast (colourCurves k) ≫ G := by
    ext d L x
    rfl
  have hDy : D ≫ framesAlong kf =
      Functor.whiskerLeft forgetLast (colourCurves k) ≫ structuredSuspension (colourSection e) b :=
    (colourCurves_structuredSuspension e b k).symm
  have hG₁ : (Functor.whiskerLeft forgetLast (colourCurves k) ≫ G) ≫ strictHom z =
      D ≫ pr ≫ strictHom z :=
    (congrArg (· ≫ strictHom z) hD.symm).trans (Category.assoc _ _ _)
  rw [← key]
  refine (sourceFibre.move_map hM hN _ (φ' := Functor.whiskerLeft forgetLast (colourCurves k) ≫
    G ≫ Extension.frameAt e ≫ s₀) rfl hk (Q ≫ Canon.mapSpace.precomp G _)
    (Q ≫ Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast (colourCurves k) ≫ G) _)
    ((Category.assoc _ _ _).trans (congrArg (Q ≫ ·) (Canon.mapSpace.precomp_comp _ _ _).symm))
    _ _ (sourceFibre.ev_precomp _ o₀ (Category.assoc _ _ _))
    (sourceFibre.ev_precomp _ o₁ hG₁) _).symm.trans ?_
  have e₁ : (Q ≫ Canon.mapSpace.precomp pr (model C')) ≫ Canon.mapSpace.precomp D _ =
      Q ≫ Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast (colourCurves k) ≫ G) _ :=
    (Category.assoc _ _ _).trans (congrArg (Q ≫ ·) ((Canon.mapSpace.precomp_comp _ _ _).symm.trans
      (congrArg (fun f ↦ Canon.mapSpace.precomp f _) hD)))
  refine Eq.trans ?_ (sourceFibre.move_map hM hN D (φ' := Functor.whiskerLeft forgetLast
    (colourCurves k) ≫ G ≫ Extension.frameAt e ≫ s₀)
    (by rw [← Category.assoc, hD, Category.assoc]) rfl (Q ≫ Canon.mapSpace.precomp pr _) _ e₁
    (sourceFibre.ev_precomp pr o₀ rfl) (sourceFibre.ev_precomp pr o₁ rfl)
    (sourceFibre.ev_precomp _ o₀ (Category.assoc _ _ _)) (sourceFibre.ev_precomp _ o₁ hG₁) y)
  refine congrArg _ ?_
  refine (SSet.mapπ₀_comp_apply _ _ c₀).symm.trans (Eq.trans ?_ (SSet.mapπ₀_comp_apply _ _ c₀))
  refine (congrArg (fun f ↦ SSet.mapπ₀ f c₀) (sourceFibre.map_comp _ _ _ _)).trans (Eq.trans ?_
    (congrArg (fun f ↦ SSet.mapπ₀ f c₀) (sourceFibre.map_comp _ _ _ _)).symm)
  exact sourceFibre.mapπ₀_map_congr hDy.symm _ _ c₀

end CircleValue

end FusionFieldTheory

end
