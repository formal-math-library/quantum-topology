/-
Families of caps with homotopies of their images, on coloured curves of one direction.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColouredTheory
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Assembly
import Canon.FusionFieldTheory.Proofs.Powers.MovedFibres

/-!
# Caps read on curves

A family of caps after a change of targets, with a homotopy of its image to a constant cap, reads
in one direction as a family of theories of curves with such a homotopy.  Moved along the path of
the constant cap, it is the family of theories of curves of the caps, standing still, moved along
the path of theories of curves of the homotopy.

## Main definitions

* `FusionFieldTheory.CircleValue.capPath`: the paths from the restrictions of caps to their
  theories of curves.
* `FusionFieldTheory.CircleValue.capEdge`: that of one cap.

## Main results

* `FusionFieldTheory.CircleValue.move_capFibre`: **caps read on curves.**
* `FusionFieldTheory.CircleValue.move_capFamilyFibre`: **at a family of fixed caps.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions forgetLast colouredFields)
open FusionFieldTheory.RotationSphere (restrictFields forgetColourTheory forgetColour)
open FusionFieldTheory.TwoDim
open FusionFieldTheory.Colour (capFamiliesMap capFamiliesMap_snd curveTheoriesMap capFamiliesModObj
  isModHom_capFamiliesMap IsFamilyOver)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- In one direction, forgetting the colours changes nothing. -/
theorem forgetColourTheory_constantDirection (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (b : Directions) :
    forgetColourTheory C ≫ coherentNat.precomp (constantDirection b) _ = 𝟙 _ := by
  rw [forgetColourTheory, ← coherentNat.precomp_comp,
    show constantDirection b ≫ forgetColour = 𝟙 _ by
      ext d L z
      exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl]
  exact coherentNat.precomp_id _ _

/-- **The paths of caps**: from their restrictions in one direction to their theories of
curves. -/
def capPath (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (b : Directions) :
    hoPullback (restrictFields C) (forgetColourTheory C) ⟶
      pathSpace (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) :=
  hoPullback.path _ _ ≫ (ihom Δ[1]).map (coherentNat.precomp (constantDirection b) _)

/-- They start at the restrictions. -/
theorem capPath_ev_zero (b : Directions) :
    capPath C b ≫ pathSpace.ev _ 0 = hoPullback.fst _ _ ≫ curveRestriction C b := by
  rw [capPath, Category.assoc, pathSpace.map_ev, ← Category.assoc, ← hoPullback.condition₀,
    Category.assoc, curveRestriction]

/-- They end at the theories of curves. -/
theorem capPath_ev_one (b : Directions) :
    capPath C b ≫ pathSpace.ev _ 1 = hoPullback.snd _ _ := by
  rw [capPath, Category.assoc, pathSpace.map_ev, ← Category.assoc, ← hoPullback.condition₁,
    Category.assoc]
  exact (congrArg (_ ≫ ·) (forgetColourTheory_constantDirection C b)).trans (Category.comp_id _)

/-- They are natural in maps of targets. -/
theorem capFamiliesMap_capPath (Ψ : C ⟶ C') (b : Directions) :
    capFamiliesMap Ψ ≫ capPath C' b = capPath C b ≫ (ihom Δ[1]).map (curveTheoriesMap Ψ) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (hoPullback.map_path _ _ _ _ _)).trans ?_)
  rw [capPath, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun t ↦ hoPullback.path _ _ ≫ (ihom Δ[1]).map t)
    (coherentNat.precomp_postcomp _ _).symm

/-- The square of restrictions in one direction. -/
theorem capFamiliesMap_curveRestriction (Ψ : C ⟶ C') (b : Directions) :
    capFamiliesMap Ψ ≫ hoPullback.fst _ _ ≫ curveRestriction C' b =
      (hoPullback.fst _ _ ≫ curveRestriction C b) ≫ curveTheoriesMap Ψ := by
  rw [← capPath_ev_zero, ← capPath_ev_zero, ← Category.assoc, capFamiliesMap_capPath,
    Category.assoc, Category.assoc, pathSpace.map_ev]

/-- **The path of one cap** in one direction. -/
def capEdge (b : Directions) (z : (hoPullback (restrictFields C) (forgetColourTheory C)) _⦋0⦌) :
    (Δ[1] : SSet.{0}) ⟶ coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C) :=
  lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
    MonoidalClosed.uncurry (SSet.const z ≫ capPath C b)

/-- As a point of the paths it is the value of the paths of caps. -/
theorem ofHom_capEdge (b : Directions)
    (z : (hoPullback (restrictFields C) (forgetColourTheory C)) _⦋0⦌) :
    pathSpace.ofHom (capEdge b z) = SSet.const z ≫ capPath C b := by
  rw [capEdge, pathSpace.ofHom, ← Category.assoc,
    show fst (Δ[1] : SSet.{0}) Δ[0] ≫
        lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) = 𝟙 _ from
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
    Category.id_comp, MonoidalClosed.curry_uncurry]

/-- Its ends. -/
theorem capEdge_app (b : Directions)
    (z : (hoPullback (restrictFields C) (forgetColourTheory C)) _⦋0⦌) (i : Fin 2) :
    (capEdge b z).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
      (capPath C b ≫ pathSpace.ev _ i).app (op ⦋0⦌) z := by
  have h := pathSpace.ofHom_ev (capEdge b z) i
  rw [ofHom_capEdge, Category.assoc, SSet.const_comp, SSet.const_comp] at h
  simpa only [SSet.yonedaEquiv_const, NatTrans.comp_app_apply] using (congrArg SSet.yonedaEquiv h).symm

/-- It starts at the restriction. -/
theorem capEdge_zero (b : Directions)
    (z : (hoPullback (restrictFields C) (forgetColourTheory C)) _⦋0⦌) :
    (capEdge b z).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
      (hoPullback.fst _ _ ≫ curveRestriction C b).app (op ⦋0⦌) z := by
  rw [capEdge_app, capPath_ev_zero]

/-- It ends at the theory of curves. -/
theorem capEdge_one (b : Directions)
    (z : (hoPullback (restrictFields C) (forgetColourTheory C)) _⦋0⦌) :
    (capEdge b z).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      (hoPullback.snd (restrictFields C) (forgetColourTheory C)).app (op ⦋0⦌) z := by
  rw [capEdge_app, capPath_ev_one]

variable {K : SSet.{0}}

/-- A homotopy over a path of theories of curves starts over its start. -/
theorem snd_curveTheoriesMap_eq (Ψ : C ⟶ C')
    {v : K ⟶ hoPullback (restrictFields C) (forgetColourTheory C)}
    {h : K ⊗ (Δ[1] : SSet.{0}) ⟶ hoPullback (restrictFields C') (forgetColourTheory C')}
    (h₀ : SSet.ι₀ ≫ h = v ≫ capFamiliesMap Ψ)
    {γ : (Δ[1] : SSet.{0}) ⟶ coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C')}
    (hγ : h ≫ hoPullback.snd _ _ = snd K Δ[1] ≫ γ) :
    (v ≫ hoPullback.snd _ _) ≫ curveTheoriesMap Ψ =
      SSet.const (γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
  rw [Category.assoc, ← capFamiliesMap_snd, ← Category.assoc, ← h₀, Category.assoc, hγ, SSet.ι₀,
    lift_snd_assoc, SSet.const_comp]

/-- A homotopy over a path of theories of curves ends over its end. -/
theorem app_one_eq_snd (s : K _⦋0⦌)
    {z : (hoPullback (restrictFields C') (forgetColourTheory C')) _⦋0⦌}
    {h : K ⊗ (Δ[1] : SSet.{0}) ⟶ hoPullback (restrictFields C') (forgetColourTheory C')}
    (h₁ : SSet.ι₁ ≫ h = SSet.const z)
    {γ : (Δ[1] : SSet.{0}) ⟶ coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C')}
    (hγ : h ≫ hoPullback.snd _ _ = snd K Δ[1] ≫ γ) :
    γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      (hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) z := by
  have e : (SSet.const (γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) : K ⟶ _) =
      SSet.const ((hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) z) := by
    rw [← SSet.const_comp, ← SSet.const_comp, ← h₁, Category.assoc, hγ, SSet.ι₁, lift_snd_assoc]
  simpa only [const_app_vertex] using congrArg (fun t ↦ t.app (op ⦋0⦌) s) e

variable [SSet.KanComplex (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C))]
  [SSet.KanComplex (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C'))]

/-- **Caps read on curves.**  Caps with a homotopy of their images to a constant one over a path
of theories of curves, restricted in one direction and moved along the path of the constant cap,
are their theories of curves standing still, moved along the path of the homotopy. -/
theorem move_capFibre (Ψ : C ⟶ C') (b : Directions)
    (v : K ⟶ hoPullback (restrictFields C) (forgetColourTheory C))
    {z : (hoPullback (restrictFields C') (forgetColourTheory C')) _⦋0⦌}
    (h : K ⊗ (Δ[1] : SSet.{0}) ⟶ hoPullback (restrictFields C') (forgetColourTheory C'))
    (h₀ : SSet.ι₀ ≫ h = v ≫ capFamiliesMap Ψ) (h₁ : SSet.ι₁ ≫ h = SSet.const z)
    (γ : (Δ[1] : SSet.{0}) ⟶ coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C'))
    (hγ : h ≫ hoPullback.snd _ _ = snd K Δ[1] ≫ γ)
    (hγ₁ : γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      (hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) z) :
    mappingFibre.move (capEdge b z) (capEdge_zero b z) (capEdge_one b z)
        (SSet.mapπ₀ (mappingFibre.map (f' := curveTheoriesMap Ψ)
            (hoPullback.fst _ _ ≫ curveRestriction C b)
            (hoPullback.fst _ _ ≫ curveRestriction C' b)
            (capFamiliesMap_curveRestriction Ψ b) rfl)
          (SSet.π₀.mk (SSet.yonedaEquiv (mappingFibre.point v h h₀ h₁)))) =
      mappingFibre.move γ rfl hγ₁ (SSet.π₀.mk (SSet.yonedaEquiv
        (mappingFibre.point (f := curveTheoriesMap Ψ) (v ≫ hoPullback.snd _ _) (SSet.const _)
          ((SSet.comp_const _ _).trans (snd_curveTheoriesMap_eq Ψ h₀ hγ).symm)
          (SSet.comp_const _ _)))) := by
  rw [move_mapπ₀_map (capPath C b) (capPath C' b) (capFamiliesMap_capPath Ψ b) (capPath_ev_zero b)
      (capPath_ev_one b) (capPath_ev_zero b) (capPath_ev_one b) _ (capFamiliesMap_snd Ψ) rfl rfl
      _ (ofHom_capEdge b z) _ _,
    mappingFibre.move_still _ _ _ _ (snd_curveTheoriesMap_eq Ψ h₀ hγ), SSet.mapπ₀_mk,
    ← SSet.yonedaEquiv_comp, mappingFibre.point_map]
  simp only [hγ]

/-- The underlying families of a family of fixed points lie over its values. -/
theorem forget_comp_eq_of_isFamilyOver {G E B : SSet.{0}} [GrpObj G] [ModObj G E] (p : E ⟶ B)
    {L : SSet.{0}} {φ : L ⟶ B} {H : L ⟶ homotopyFixedPoints G E} (hH : IsFamilyOver p φ H) :
    (H ≫ homotopyFixedPoints.forget G E) ≫ p = φ := by
  ext n a
  exact (hH n a n (𝟙 n) _).trans (congrArg (φ.app n) (Functor.map_id_apply L n a))

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom curveSourceModObj curveSourceIsModHom
  RotationSphere.colouredFieldsModObj RotationSphere.colouredFieldsIsModHom

/-- **At a family of fixed caps** over a constant one, whose homotopy lies over a path of theories
of curves. -/
theorem move_capFamilyFibre (Ψ : C ⟶ C') (b : Directions) (s : K _⦋0⦌)
    (H : letI := capFamiliesModObj C
      K ⟶ homotopyFixedPoints planeRotations
        (hoPullback (restrictFields C) (forgetColourTheory C)))
    (a : letI := capFamiliesModObj C'
      (homotopyFixedPoints planeRotations
        (hoPullback (restrictFields C') (forgetColourTheory C'))) _⦋0⦌)
    (W : letI := capFamiliesModObj C
      letI := capFamiliesModObj C'
      haveI := isModHom_capFamiliesMap Ψ
      SSet.Homotopy (H ≫ mapFixedPoints (capFamiliesMap Ψ)) (SSet.const a))
    (γ : (Δ[1] : SSet.{0}) ⟶ coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C'))
    (hW : letI := capFamiliesModObj C'
      IsFamilyOver (hoPullback.snd _ _) (snd K Δ[1] ≫ γ) W.h)
    {l : K ⟶ coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)}
    (hl : letI := capFamiliesModObj C
      (H ≫ homotopyFixedPoints.forget _ _) ≫ hoPullback.snd _ _ = l) :
    letI := capFamiliesModObj C
    letI := capFamiliesModObj C'
    ∃ (h₀ : SSet.ι₀ ≫ W.h ≫ homotopyFixedPoints.forget _ _ =
        (H ≫ homotopyFixedPoints.forget _ _) ≫ capFamiliesMap Ψ)
      (h₁ : SSet.ι₁ ≫ W.h ≫ homotopyFixedPoints.forget _ _ =
        SSet.const ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) a))
      (hx : l ≫ curveTheoriesMap Ψ =
        SSet.const (γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
      (hγ₁ : γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
        (hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌)
          ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) a)),
      mappingFibre.move (capEdge b _) (capEdge_zero b _) (capEdge_one b _)
          (SSet.mapπ₀ (mappingFibre.map (f' := curveTheoriesMap Ψ)
              (hoPullback.fst _ _ ≫ curveRestriction C b)
              (hoPullback.fst _ _ ≫ curveRestriction C' b)
              (capFamiliesMap_curveRestriction Ψ b) rfl)
            (SSet.π₀.mk (SSet.yonedaEquiv (mappingFibre.point
              (H ≫ homotopyFixedPoints.forget _ _) (W.h ≫ homotopyFixedPoints.forget _ _)
              h₀ h₁)))) =
        mappingFibre.move γ rfl hγ₁ (SSet.π₀.mk (SSet.yonedaEquiv
          (mappingFibre.point (f := curveTheoriesMap Ψ) l (SSet.const _)
            ((SSet.comp_const _ _).trans hx.symm) (SSet.comp_const _ _)))) := by
  let _ := capFamiliesModObj C
  let _ := capFamiliesModObj C'
  have := isModHom_capFamiliesMap Ψ
  subst hl
  have hγ := forget_comp_eq_of_isFamilyOver (hoPullback.snd _ _) hW
  have h₀ : SSet.ι₀ ≫ W.h ≫ homotopyFixedPoints.forget _ _ =
      (H ≫ homotopyFixedPoints.forget _ _) ≫ capFamiliesMap Ψ := by
    rw [← Category.assoc, W.h₀, Category.assoc, mapFixedPoints_forget, Category.assoc]
  have h₁ : SSet.ι₁ ≫ W.h ≫ homotopyFixedPoints.forget _ _ =
      SSet.const ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) a) := by
    rw [← Category.assoc, W.h₁, SSet.const_comp]
  exact ⟨h₀, h₁, snd_curveTheoriesMap_eq Ψ h₀ hγ, app_one_eq_snd s h₁ hγ,
    move_capFibre Ψ b _ _ h₀ h₁ γ hγ (app_one_eq_snd s h₁ hγ)⟩

end FusionFieldTheory.CircleValue

end
