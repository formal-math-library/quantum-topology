/-
The family of fixed caps over a constant one.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FamilyTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.FixedPoints
import Canon.Lemmas.FusionFieldTheory.FixedPoints.RelativeLift

/-!
# Families of fixed caps over a fixed cap

Let a map of targets `Ψ : C ⟶ C'` carry a family over the nerve of a group of theories of curves
to one with a null homotopy at a theory with a fixed cap, and let a cap over its member with null
turn go to that cap. When the loops of curves lift to loops of caps compatibly with the null
homotopy, the family gives a family of fixed theories in `C` whose image is homotopic to the
constant one, over a path of theories of curves when the null homotopy does not depend on the
parameters.

## Main results

* `FusionFieldTheory.Colour.exists_family_fixedTheories_over`: **the family of fixed theories.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions forgetLast colouredFields)
open FusionFieldTheory.RotationSphere (restrictFields forgetColourTheory fieldsFibre
  fieldsFibreModObj fieldTheoryModObj fibreComparison smoothTheory IsNullTurn
  colouredFieldsModObj colouredFieldsIsModHom)
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory.Colour

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom curveSourceModObj curveSourceIsModHom colouredFieldsModObj
  colouredFieldsIsModHom

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (Ψ : C ⟶ C')

/-- A map of targets on the theories of curves. -/
abbrev curveTheoriesMap :
    coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C) ⟶
      coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C') :=
  coherentNat.postcomp _ (Functor.uncurry.map Ψ)

/-- The map of caps lies over the map of theories of curves. -/
theorem capFamiliesMap_snd :
    capFamiliesMap Ψ ≫ hoPullback.snd (restrictFields C') (forgetColourTheory C') =
      hoPullback.snd (restrictFields C) (forgetColourTheory C) ≫ curveTheoriesMap Ψ :=
  hoPullback.map_snd _ _ _ _ _

/-- **The family of fixed theories over a constant one.** A family of theories of curves with a
null homotopy of its image along one path, whose loops lift to loops of caps over the null
homotopy, gives a family of fixed caps whose image is homotopic to a constant one over a path of
theories of curves, the same for all parameters, with fixed theory that of the given cap. -/
theorem exists_family_fixedTheories_over (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hObj : ∀ n, 5 ≤ n → ∀ F : (∂Δ[n] : SSet.{0}) ⟶
        (Functor.uncurry.obj C).obj (CobordismLow.objectIndex 2),
      ∃ s, ∂Δ[n].ι ≫ s = F)
    (hC' : IsSymmetricMonoidalComplete C') (hD' : HasDuals C')
    (hObj' : ∀ n, 5 ≤ n → ∀ F : (∂Δ[n] : SSet.{0}) ⟶
        (Functor.uncurry.obj C').obj (CobordismLow.objectIndex 2),
      ∃ s, ∂Δ[n].ι ≫ s = F)
    {K : SSet.{0}} (s : K _⦋0⦌) (hK : ∀ x : K _⦋0⦌, x = s)
    (x₁ : (hoPullback (restrictFields C') (forgetColourTheory C')) _⦋0⦌)
    (φ : K ⟶ hoPullback (curveTheoriesMap Ψ) (SSet.const
      ((hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁) :
        Δ[0] ⟶ _))
    (z : (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋0⦌)
    (hz : (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app (op ⦋0⦌) z = φ.app (op ⦋0⦌) s)
    (hedge : ∀ e : K _⦋1⦌, ∃ a : (hoPullback (capFamiliesMap Ψ)
        (SSet.const x₁ : Δ[0] ⟶ _)) _⦋1⦌,
      (∀ i, (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)).δ i a = z) ∧
        (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app (op ⦋1⦌) a = φ.app (op ⦋1⦌) e)
    (htri : ∀ (f : (∂Δ[2] : SSet.{0}) ⟶ hoPullback (restrictFields C) (forgetColourTheory C))
        (g : Δ[2] ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
          (Functor.uncurry.obj C)),
      f ≫ hoPullback.snd _ _ = ∂Δ[2].ι ≫ g →
      (∀ x : (∂Δ[2] : SSet.{0}) _⦋0⦌, f.app (op ⦋0⦌) x =
        (hoPullback.fst (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)).app (op ⦋0⦌) z) →
      (∃ τ₁, ∂Δ[2].ι ≫ τ₁ = f ≫ capFamiliesMap Ψ ∧
        τ₁ ≫ hoPullback.snd _ _ = g ≫ curveTheoriesMap Ψ) →
      ∃ τ, ∂Δ[2].ι ≫ τ = f ∧ τ ≫ hoPullback.snd _ _ = g)
    (hθ : ∀ (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
        (Functor.uncurry.obj C)) _⦋0⦌) (v : (fieldsFibre C u) _⦋0⦌),
      (fibreInclusion C u).app (op ⦋0⦌) v =
        (hoPullback.fst (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)).app (op ⦋0⦌) z →
      letI := fieldsFibreModObj C u
      IsNullTurn (orbitAt planeRotations v))
    (u' : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj C')) _⦋0⦌)
    (v' : (fieldsFibre C' u') _⦋0⦌)
    (hv' : SSet.π₀.mk x₁ = SSet.π₀.mk ((fibreInclusion C' u').app (op ⦋0⦌) v'))
    (q : (pathSpace (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj C'))) _⦋0⦌)
    (hq : φ ≫ hoPullback.path _ _ = SSet.const q)
    (h' : letI := constantFibreModObj C' ((smoothTheory C').app (op ⦋0⦌) u')
      (homotopyFixedPoints planeRotations
        (constantFibre C' ((smoothTheory C').app (op ⦋0⦌) u'))) _⦋0⦌)
    (hh' : letI := constantFibreModObj C' ((smoothTheory C').app (op ⦋0⦌) u')
      SSet.π₀.mk ((homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) h') =
        SSet.π₀.mk ((fibreComparison C' u').app (op ⦋0⦌) v')) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C' (Matrix.rotationGroup.inclusion 2)
    letI := constantFibreModObj C' ((smoothTheory C').app (op ⦋0⦌) u')
    letI := capFamiliesModObj C
    letI := capFamiliesModObj C'
    haveI := isModHom_capFamiliesMap Ψ
    ∃ (H : K ⟶ homotopyFixedPoints planeRotations
        (hoPullback (restrictFields C) (forgetColourTheory C)))
      (a : (homotopyFixedPoints planeRotations
        (hoPullback (restrictFields C') (forgetColourTheory C'))) _⦋0⦌)
      (W : SSet.Homotopy (H ≫ mapFixedPoints (capFamiliesMap Ψ)) (SSet.const a))
      (γ : Δ[1] ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
        (Functor.uncurry.obj C')),
      (H ≫ homotopyFixedPoints.forget _ _) ≫ hoPullback.snd _ _ = φ ≫ hoPullback.fst _ _ ∧
      (H ≫ homotopyFixedPoints.forget _ _).app (op ⦋0⦌) s =
        (hoPullback.fst (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)).app (op ⦋0⦌) z ∧
      IsFamilyOver (hoPullback.snd _ _) (snd _ _ ≫ γ) W.h ∧
      SSet.π₀.mk ((planeTheories C').app (op ⦋0⦌) a) =
        SSet.π₀.mk ((fixedTheories C' ((smoothTheory C').app (op ⦋0⦌) u')).app (op ⦋0⦌) h') := by
  have hKan' : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C').obj d) :=
    fun d => (hC'.2 d.1).2.1 d.2.unop
  have := Bridge.kanComplex_coherentNat (fieldBord (frameType 2 2)) hKan'
  have := Bridge.kanComplex_coherentNat (colouredFields Directions) hKan'
  have := Bridge.kanComplex_coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) hKan'
  have : Fibration (hoPullback.snd (restrictFields C') (forgetColourTheory C')) :=
    fibration_hoPullback_snd _ _
  obtain ⟨w, hw, hws⟩ := exists_lift_map_hoFibre (capFamiliesMap_snd Ψ) x₁
    (liftsFrom_hoPullback_snd_forgetColourTheory hC' hD' hObj')
    (liftsFrom_hoPullback_snd_forgetColourTheory hC hD hObj) φ hK z hz hedge htri
  let x : (hoPullback (restrictFields C) (forgetColourTheory C)) _⦋0⦌ :=
    (hoPullback.fst (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)).app (op ⦋0⦌) z
  let r : Δ[0] ⟶ hoPullback (restrictFields C) (forgetColourTheory C) := SSet.const x
  let u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌ :=
    (hoPullback.snd (restrictFields C) (forgetColourTheory C)).app (op ⦋0⦌) x
  let v₀ : Δ[0] ⟶ fieldsFibre C u :=
    hoPullback.mk (r ≫ hoPullback.fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)
      (r ≫ hoPullback.path _ _)
      (by rw [Category.assoc, hoPullback.condition₀, Category.assoc])
      (by
        rw [Category.assoc, ← hoPullback.condition₁, ← Category.assoc r,
          SSet.comp_const, SSet.const_comp, SSet.const_comp])
  have hv₀ : v₀ ≫ fibreInclusion C u = r := hoPullback.hom_ext
    (by simp [v₀, fibreInclusion])
    (by
      rw [Category.assoc, fibreInclusion, hoPullback.map_snd, SSet.comp_const, SSet.comp_const,
        SSet.const_comp])
    (by simp [v₀, fibreInclusion])
  have hv : (fibreInclusion C u).app (op ⦋0⦌) (SSet.yonedaEquiv v₀) = x := by
    rw [← SSet.yonedaEquiv_comp, hv₀, SSet.yonedaEquiv_const]
  let _ := capFamiliesModObj C
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C' (Matrix.rotationGroup.inclusion 2)
  let _ := constantFibreModObj C' ((smoothTheory C').app (op ⦋0⦌) u')
  obtain ⟨H, h, hH, hHp, -, -⟩ := exists_family_fixedTheories hC hD hObj s hK
    (w ≫ hoPullback.fst _ _) u (SSet.yonedaEquiv v₀)
    (hv.trans (congrArg ((hoPullback.fst _ _).app (op ⦋0⦌)) hws).symm) (hθ u _ hv)
  let _ := capFamiliesModObj C'
  have := isModHom_capFamiliesMap Ψ
  let p' := hoPullback.snd (restrictFields C') (forgetColourTheory C')
  let w₀ : SSet.Homotopy ((H ≫ homotopyFixedPoints.forget _ _) ≫ capFamiliesMap Ψ)
      (SSet.const x₁) :=
    { h := (β_ K (Δ[1] : SSet.{0})).hom ≫ MonoidalClosed.uncurry (w ≫ hoPullback.path _ _)
      h₀ := by
        have hι : SSet.ι₀ ≫ (β_ K (Δ[1] : SSet.{0})).hom = pathSpace.incl K 0 := by
          simp [pathSpace.incl, SSet.ι₀]
        rw [hH, ← Category.assoc, hι, ← pathSpace.comp_ev, Category.assoc,
          ← hoPullback.condition₀, Category.assoc]
        rfl
      h₁ := by
        have hι : SSet.ι₁ ≫ (β_ K (Δ[1] : SSet.{0})).hom = pathSpace.incl K 1 := by
          simp [pathSpace.incl, SSet.ι₁]
        rw [← Category.assoc, hι, ← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁,
          ← Category.assoc, SSet.comp_const]
        rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }
  let γ : Δ[1] ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj C') :=
    lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
      MonoidalClosed.uncurry (SSet.const q : Δ[0] ⟶ _)
  have hw₀ : w₀.h ≫ p' = snd K Δ[1] ≫ γ := by
    have e : (w ≫ hoPullback.path _ _) ≫ (ihom (Δ[1] : SSet.{0})).map p' =
        SSet.stdSimplex.isTerminalObj₀.from K ≫ SSet.const q := by
      rw [SSet.comp_const, ← hq, ← hw, Category.assoc, Category.assoc, hoPullback.map_path]
    rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, e,
      MonoidalClosed.uncurry_natural_left]
    simp only [γ, ← Category.assoc]
    refine congrArg (· ≫ MonoidalClosed.uncurry (SSet.const q : Δ[0] ⟶ _)) ?_
    ext : 1
    · simp
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hH' : IsFamilyOver (hoPullback.snd _ _)
      ((H ≫ homotopyFixedPoints.forget _ _) ≫ hoPullback.snd _ _) H := fun n a c b e => by
    rw [hH]
    exact hHp n a c b e
  obtain ⟨a, W, γ', hW, ha⟩ :=
    exists_homotopy_const_fixedCap Ψ hC' hD' hObj' s u' v' h' hh' x₁ hv' H hH' w₀ γ hw₀
  refine ⟨H, a, W, γ', ?_, ?_, hW, ha⟩
  · rw [hH]
    exact (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) (hoPullback.map_fst _ _ _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hoPullback.fst _ _) hw)))
  · rw [hH]
    exact congrArg ((hoPullback.fst _ _).app (op ⦋0⦌)) hws

end FusionFieldTheory.Colour
