/-
A theory with colours and its path to a theory without colours, on fields of classes.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ForgetFrameColours
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.StillJoined
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.TheoryWitness

/-!
# The witness of a theory with colours

A theory with colours with a path from its image to a theory without colours is, on the bordisms
with fields of classes of coloured frames, a component of the maps with paths of their images to
the map of the theory without colours after the colours are forgotten: the one which on structured
bordisms is the theory with the path.

## Main results

* `FusionFieldTheory.CircleValue.exists_classesWitness`: **the component on fields of classes.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Canon.Bordism Bundle
open CobordismLow (cellDiagram strToFieldBord isWeakEquivalence_strToFieldBord)
open CobordismLow.Local (Index model)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

variable (B) in
/-- A theory without colours, on the bordisms with colours. -/
abbrev colourlessTheory (S : (symmMonoidalFun (planar E) C).Obj) :
    (symmMonoidalFun (colouredPlanar E B) C).Obj :=
  (coherentNat.precomp (Functor.uncurry.map (planarForget E B) ▷ cellDiagram (op (zeroIndex 2)))
    (Functor.uncurry.obj C)).app (op ⦋0⦌) S

variable (hC : IsSymmetricMonoidalComplete C) (hC' : IsSymmetricMonoidalComplete C') (Ψ : C ⟶ C')
  (T : (symmMonoidalFun (colouredPlanar E B) C).Obj)
  (S : (symmMonoidalFun (planar E) C').Obj)
  (P : SSet.Edge (X := (symmMonoidalFun (colouredPlanar E B) C').core)
    (symmMonoidalFun.postcompObj Ψ T) (colourlessTheory B S))
  {s₀ : fieldBord (structureClassType 2 (OrthonormalFrameB 2 E)) ⟶ model C'}
  (γ : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace (Functor.uncurry.obj (planar E)) (model C'))
  (hγ₀ : pathSpace.ofHom γ ≫ pathSpace.ev _ 0 =
    SSet.const (Canon.mapSpace.ofHom (strToFieldBord E ≫ s₀)))
  (hγ₁ : pathSpace.ofHom γ ≫ pathSpace.ev _ 1 =
    SSet.const (Canon.mapSpace.ofHom (theoryHom S)))

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- The path of a map of structured bordisms, after the colours are forgotten. -/
theorem ev_precomp_forget {φ : Functor.uncurry.obj (planar E) ⟶ model C'}
    {Q : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace (Functor.uncurry.obj (planar E)) (model C')}
    {i : Fin 2}
    (h : pathSpace.ofHom Q ≫ pathSpace.ev _ i = SSet.const (Canon.mapSpace.ofHom φ)) :
    pathSpace.ofHom (Q ≫ Canon.mapSpace.precomp (Functor.uncurry.map (planarForget E B)) _) ≫
        pathSpace.ev _ i =
      SSet.const (Canon.mapSpace.ofHom (Functor.uncurry.map (planarForget E B) ≫ φ)) := by
  rw [pathSpace.ofHom_ev] at h ⊢
  rw [← Category.assoc, h, SSet.const_comp, Canon.mapSpace.precomp_ofHom]

/-- Forgetting the colours of structured bordisms, before a map. -/
theorem strToFieldBord_forgetClasses_comp
    {M : CobordismLow.Local.Diagram 2}
    (s : fieldBord (structureClassType 2 (OrthonormalFrameB 2 E)) ⟶ M) :
    strToFieldBord (n := 2) (colourBundle B E) ≫ forgetClasses B E ≫ s =
      Functor.uncurry.map (planarForget E B) ≫ strToFieldBord E ≫ s :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) strToFieldBord_forgetClasses).trans
    (Category.assoc _ _ _))

include hγ₀ hγ₁ in
/-- **The component on fields of classes** of a theory with colours with its path: it is that of
a map which is the theory up to a path, and on structured bordisms, moved along the path of the
theory without colours, it is the theory with the path. -/
theorem exists_classesWitness :
    ∃ (t : fieldBord (structureClassType 2 (OrthonormalFrameB 2 (colourBundle B E))) ⟶ model C)
      (c : SSet.π₀ (sourceFibre (Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ))
        (forgetClasses B E ≫ s₀))),
      SSet.π₀.mk (Canon.mapSpace.ofHom (strToFieldBord (colourBundle B E) ≫ t)) =
          SSet.π₀.mk (Canon.mapSpace.ofHom (theoryHom T)) ∧
      SSet.mapπ₀ (hoPullback.fst _ _) c = SSet.π₀.mk (Canon.mapSpace.ofHom t) ∧
      sourceFibre.move (CobordismLow.Local.isInjectivelyFibrant_model
          (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC))
        (CobordismLow.Local.isInjectivelyFibrant_model
          (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC'))
        (γ ≫ Canon.mapSpace.precomp (Functor.uncurry.map (planarForget E B)) _)
        (ev_precomp_forget hγ₀) (ev_precomp_forget hγ₁)
        (SSet.mapπ₀ (sourceFibre.map (strToFieldBord (colourBundle B E))
          (strToFieldBord_forgetClasses_comp s₀)) c) =
      componentOf (pathWitness Ψ (planarForget E B) T S P) := by
  have hM := CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hN := CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC')
  obtain ⟨c, hc⟩ := (sourceFibre.bijective_mapπ₀_map hM hN (strToFieldBord (colourBundle B E))
    (fun d ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_strToFieldBord d))
    (Γ := Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ))
    (φ := forgetClasses B E ≫ s₀)
    (φ' := Functor.uncurry.map (planarForget E B) ≫ strToFieldBord E ≫ s₀)
    (strToFieldBord_forgetClasses_comp s₀)).2
    ((sourceFibre.move hM hN _ (ev_precomp_forget (B := B) hγ₀) (ev_precomp_forget hγ₁)).symm
      (componentOf (pathWitness Ψ (planarForget E B) T S P)))
  obtain ⟨v, hv⟩ := SSet.π₀.mk_surjective (SSet.mapπ₀ (hoPullback.fst _ _) c)
  obtain ⟨t, rfl⟩ := Canon.mapSpace.ofHom_surjective v
  have e := congrArg (sourceFibre.move hM hN _ (ev_precomp_forget (B := B) hγ₀)
    (ev_precomp_forget hγ₁)) hc
  rw [Equiv.apply_symm_apply] at e
  refine ⟨t, c, ?_, hv.symm, e⟩
  have e₁ := ((sourceFibre.move_fst hM hN _ (ev_precomp_forget (B := B) hγ₀)
    (ev_precomp_forget hγ₁) _).symm.trans (congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) e))
  have e₂ : SSet.mapπ₀ (hoPullback.fst _ _) (SSet.mapπ₀ (sourceFibre.map
      (Γ := Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ))
      (strToFieldBord (colourBundle B E)) (strToFieldBord_forgetClasses_comp s₀)) c) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (strToFieldBord (colourBundle B E) ≫ t)) :=
    (SSet.mapπ₀_comp_apply _ _ c).symm.trans ((congrArg (fun f ↦ SSet.mapπ₀ f c)
      (sourceFibre.map_fst _ _)).trans ((SSet.mapπ₀_comp_apply _ _ c).trans
        ((congrArg (SSet.mapπ₀ _) hv.symm).trans ((SSet.mapπ₀_mk _ _).trans
          (congrArg SSet.π₀.mk (Canon.mapSpace.precomp_ofHom _ _))))))
  refine (e₂.symm.trans e₁).trans ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_))
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  exact congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)

end FusionFieldTheory.CircleValue

end
