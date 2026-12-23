/-
Loops of caps from loops of squares over their boundary values.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Assembly
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscPairs
import Canon.FusionFieldTheory.Proofs.FixedPoints.GapFillers
import Canon.FusionFieldTheory.Proofs.FixedPoints.HoFibreMono
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# Loops of caps from loops of squares

A cap over a theory of curves is the theory of curves with a square on the standard disc and a
path from its boundary to the values of the curves there, up to homotopy fibres which are empty or
contractible, naturally in the target. So in the homotopy fibre of a map of targets a loop of
theories of curves lifts to a loop at a cap as soon as it lifts to a loop of squares over their
boundary values at the square of that cap.

## Main definitions

* `FusionFieldTheory.Colour.RimSquares`: squares over the boundary values of theories of curves.
* `FusionFieldTheory.Colour.capRimValue`: the square of a cap.

## Main results

* `FusionFieldTheory.Colour.liftsFrom_capRimValue`: caps as squares over their boundary values.
* `FusionFieldTheory.Colour.exists_loop_of_rimSquares`: **the loop of caps.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (unitIndex part boundary)
open CobordismLow.Slices (Directions forgetLast colouredFields)
open FusionFieldTheory.RotationSphere

noncomputable section

namespace FusionFieldTheory.Colour

/-- Pairings with parameters are natural in the target. -/
theorem pair_postcomp {D : Type} [SmallCategory D] {F F' C C' : D ⥤ SSet.{0}} {S : SSet.{0}}
    (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f) (β : C ⟶ C') :
    coherentNat.pair ι hι C ≫ coherentNat.postcomp F β =
      coherentNat.postcomp F' β ▷ S ≫ coherentNat.pair ι hι C' := by
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  exact Subtype.ext (funext fun _ => funext fun _ => Category.assoc _ _ _)

/-- Paths of values are natural in the target. -/
theorem rimPath_comp {W S Y Y' : SSet.{0}} (h : W ⊗ (S ⊗ Δ[1]) ⟶ Y) (g : Y ⟶ Y') :
    rimPath h ≫ (ihom (Δ[1] : SSet.{0})).map g = rimPath (h ≫ g) := by
  rw [rimPath, rimPath, ← MonoidalClosed.curry_natural_right, Category.assoc]

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

variable (C) in
/-- The boundary values of theories of curves on the standard disc. -/
abbrev rimBoundary : coherentNat (colouredFields Directions) (Functor.uncurry.obj C) ⟶
    coherentNat (part (boundary 1 unitIndex)).toDiagram (Functor.uncurry.obj C) :=
  baseBoundary discRim standardDiscVertex

variable (C) in
/-- Squares with paths from their boundaries to the boundary values of theories of curves. -/
abbrev RimSquares : SSet.{0} :=
  hoPullback (hoPullback.snd (coherentNat.precomp (part (boundary 1 unitIndex)).ι
    (Functor.uncurry.obj C)) (𝟙 _)) (forgetColourTheory C ≫ rimBoundary C)

variable (C) in
/-- The square of a cap on the standard disc, over the values of its curves. -/
def capRimValue : hoPullback (restrictFields C) (forgetColourTheory C) ⟶ RimSquares C :=
  hoPullback.map (discValue (rimBoundary C) (regularRimPath discRim standardDiscVertex)
      (regularRimPath_ev_zero discRim standardDiscVertex rfl)
      (regularRimPath_ev_one discRim standardDiscVertex))
    (𝟙 _) (rimBoundary C) (restrictFields_comp _ _ _ _) (Category.id_comp _).symm

/-- The square of a cap lies over its theory of curves. -/
theorem capRimValue_snd :
    capRimValue C ≫ hoPullback.snd _ _ =
      hoPullback.snd (restrictFields C) (forgetColourTheory C) :=
  (hoPullback.map_snd _ _ _ _ _).trans (Category.comp_id _)

/-- **Caps are squares over their boundary values**, up to homotopy fibres which are empty or
contractible. -/
theorem liftsFrom_capRimValue (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    LiftsFrom (hoPullback.snd (capRimValue C) (𝟙 (RimSquares C))) 1 := by
  have : SSet.KanComplex
      (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) :=
    Bridge.kanComplex_coherentNat _ fun d => (hC.2 d.1).2.1 d.2.unop
  exact liftsFrom_discFibre _ _ _ _ hC hD (forgetColourTheory C)

variable (Ψ : C ⟶ C')

/-- A map of targets commutes with the boundary values. -/
theorem postcomp_rimBoundary :
    coherentNat.postcomp (colouredFields Directions) (Functor.uncurry.map Ψ) ≫ rimBoundary C' =
      rimBoundary C ≫
        coherentNat.postcomp (part (boundary 1 unitIndex)).toDiagram (Functor.uncurry.map Ψ) := by
  rw [rimBoundary, rimBoundary, baseBoundary, baseBoundary, Category.assoc, pair_postcomp,
    comp_lift_assoc, Category.comp_id, SSet.comp_const, lift_whiskerRight_assoc, Category.id_comp]

/-- A map of targets commutes with the paths of boundaries. -/
theorem postcomp_regularRimPath :
    coherentNat.postcomp (CobordismLow.Slices.regularSub
        (fieldStructure (frameType 2 2))).toDiagram (Functor.uncurry.map Ψ) ≫
      regularRimPath discRim standardDiscVertex =
    regularRimPath discRim standardDiscVertex ≫ (ihom (Δ[1] : SSet.{0})).map
      (coherentNat.postcomp (part (boundary 1 unitIndex)).toDiagram
        (Functor.uncurry.map Ψ)) := by
  rw [regularRimPath, regularRimPath, Category.assoc, rimPath_comp, pair_postcomp,
    rimPath_precomp, comp_lift_assoc, Category.comp_id, SSet.comp_const,
    lift_whiskerRight_assoc, Category.id_comp]

/-- A map of targets on the squares over boundary values. -/
def rimSquaresMap : RimSquares C ⟶ RimSquares C' :=
  hoPullback.map
    (hoPullback.map
      (coherentNat.postcomp _ (Functor.uncurry.map Ψ))
      (coherentNat.postcomp _ (Functor.uncurry.map Ψ))
      (coherentNat.postcomp _ (Functor.uncurry.map Ψ))
      (coherentNat.precomp_postcomp _ _).symm (by simp))
    (coherentNat.postcomp _ (Functor.uncurry.map Ψ))
    (coherentNat.postcomp _ (Functor.uncurry.map Ψ))
    (hoPullback.map_snd _ _ _ _ _).symm
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (postcomp_rimBoundary Ψ).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (coherentNat.precomp_postcomp forgetColour (Functor.uncurry.map Ψ))).trans
          (Category.assoc _ _ _)))))

/-- It lies over the map of theories of curves. -/
theorem rimSquaresMap_snd :
    rimSquaresMap Ψ ≫ hoPullback.snd _ _ =
      hoPullback.snd _ _ ≫
        coherentNat.postcomp (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.map Ψ) :=
  hoPullback.map_snd _ _ _ _ _

/-- The squares of caps are natural in the target. -/
theorem capFamiliesMap_capRimValue :
    capFamiliesMap Ψ ≫ capRimValue C' = capRimValue C ≫ rimSquaresMap Ψ := by
  have hb := postcomp_rimBoundary Ψ
  have hp := postcomp_regularRimPath Ψ
  have hr := coherentNat.precomp_postcomp regularFields (Functor.uncurry.map Ψ)
  have hc := coherentNat.precomp_postcomp discCell (Functor.uncurry.map Ψ)
  have hi := coherentNat.precomp_postcomp
    (CobordismLow.Slices.regularSub (fieldStructure (frameType 2 2))).ι (Functor.uncurry.map Ψ)
  have h₁ : capFamiliesMap Ψ ≫ hoPullback.fst (restrictFields C') (forgetColourTheory C') =
      hoPullback.fst _ _ ≫ coherentNat.postcomp _ (Functor.uncurry.map Ψ) :=
    hoPullback.map_fst _ _ _ _ _
  have h₂ : capFamiliesMap Ψ ≫ hoPullback.path (restrictFields C') (forgetColourTheory C') =
      hoPullback.path _ _ ≫ (ihom (Δ[1] : SSet.{0})).map
        (coherentNat.postcomp _ (Functor.uncurry.map Ψ)) :=
    hoPullback.map_path _ _ _ _ _
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp only [capRimValue, rimSquaresMap, Category.assoc, hoPullback.map_fst,
      hoPullback.map_fst_assoc]
    rw [reassoc_of% h₁]
    congr 1
    simp only [discValue, movedEnd]
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp only [Category.assoc, hoPullback.mk_fst, hoPullback.map_fst,
        hoPullback.mk_fst_assoc, hc]
    · simp only [Category.assoc, hoPullback.mk_snd, hoPullback.map_snd, hoPullback.mk_snd_assoc]
      rw [reassoc_of% hi, reassoc_of% hr, hb]
    · simp only [Category.assoc, hoPullback.mk_path, hoPullback.map_path, hoPullback.mk_path_assoc]
      rw [reassoc_of% hi, hp]
  · simp only [capRimValue, rimSquaresMap, Category.assoc, hoPullback.map_snd,
      hoPullback.map_snd_assoc, Category.comp_id, Category.id_comp]
    exact capFamiliesMap_snd Ψ
  · simp only [capRimValue, rimSquaresMap, Category.assoc, hoPullback.map_path,
      hoPullback.map_path_assoc, ← Functor.map_comp]
    rw [reassoc_of% h₂, ← Functor.map_comp, hb]

/-- **The loop of caps.** In the homotopy fibre of a map of targets, a loop of theories of curves
lifts to a loop at a cap when it lifts to a loop of squares over their boundary values at the
square of the cap. -/
theorem exists_loop_of_rimSquares (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hC' : IsSymmetricMonoidalComplete C') (hD' : HasDuals C')
    (x₁ : (hoPullback (restrictFields C') (forgetColourTheory C')) _⦋0⦌)
    (z : (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋0⦌)
    (e : (hoPullback (curveTheoriesMap Ψ) (SSet.const
      ((hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁) :
        Δ[0] ⟶ _)) _⦋1⦌)
    (σ : (hoPullback (rimSquaresMap Ψ)
      (SSet.const ((capRimValue C').app (op ⦋0⦌) x₁) : Δ[0] ⟶ _)) _⦋1⦌)
    (hσ : ∀ i, (hoPullback (rimSquaresMap Ψ)
        (SSet.const ((capRimValue C').app (op ⦋0⦌) x₁) : Δ[0] ⟶ _)).δ i σ =
      (hoFibreMap (capFamiliesMap_capRimValue Ψ) x₁).app (op ⦋0⦌) z)
    (hσe : (hoPullback.map (hoPullback.snd _ _) (𝟙 _) (hoPullback.snd _ _) (rimSquaresMap_snd Ψ)
        (by rw [Category.id_comp, SSet.const_comp, ← NatTrans.comp_app_apply, capRimValue_snd]) :
          hoPullback (rimSquaresMap Ψ)
              (SSet.const ((capRimValue C').app (op ⦋0⦌) x₁) : Δ[0] ⟶ _) ⟶
            hoPullback (curveTheoriesMap Ψ) (SSet.const
                ((hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁) :
                  Δ[0] ⟶ _)).app (op ⦋1⦌) σ = e) :
    ∃ a : (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋1⦌,
      (∀ i, (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)).δ i a = z) ∧
        (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app (op ⦋1⦌) a = e := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  have hK' : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C').obj d) :=
    fun d => (hC'.2 d.1).2.1 d.2.unop
  have (X : CobordismLow.Local.Diagram 2) :
      SSet.KanComplex (coherentNat X (Functor.uncurry.obj C)) :=
    Bridge.kanComplex_coherentNat X hK
  have (X : CobordismLow.Local.Diagram 2) :
      SSet.KanComplex (coherentNat X (Functor.uncurry.obj C')) :=
    Bridge.kanComplex_coherentNat X hK'
  have := kanComplex_stdSimplex_zero.{0}
  have := kanComplex_hoPullback (restrictFields C) (forgetColourTheory C)
  have := kanComplex_hoPullback (restrictFields C') (forgetColourTheory C')
  have := kanComplex_hoPullback (coherentNat.precomp (part (boundary 1 unitIndex)).ι
    (Functor.uncurry.obj C)) (𝟙 _)
  have := kanComplex_hoPullback (coherentNat.precomp (part (boundary 1 unitIndex)).ι
    (Functor.uncurry.obj C')) (𝟙 _)
  have : SSet.KanComplex (RimSquares C) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (RimSquares C') := kanComplex_hoPullback _ _
  have : Fibration (hoPullback.snd (restrictFields C) (forgetColourTheory C)) :=
    fibration_hoPullback_snd _ _
  have : Fibration (hoPullback.snd (restrictFields C') (forgetColourTheory C')) :=
    fibration_hoPullback_snd _ _
  let q := hoFibreMap (capFamiliesMap_snd Ψ) x₁
  have : Fibration q := fibration_hoPullback_map _ _ _ _ _
  let θ := hoFibreMap (capFamiliesMap_capRimValue Ψ) x₁
  have hθ := liftsFrom_hoPullback_snd_hoFibreMap (capFamiliesMap_capRimValue Ψ)
    (liftsFrom_capRimValue hC hD) (liftsFrom_capRimValue hC' hD') x₁
  have := kanComplex_hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)
  have := kanComplex_hoPullback (rimSquaresMap Ψ)
    (SSet.const ((capRimValue C').app (op ⦋0⦌) x₁) : Δ[0] ⟶ _)
  obtain ⟨c, hc⟩ := SSet.boundary.exists_desc₁
    (X := hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _))
    ![SSet.const z, SSet.const z]
  obtain ⟨τ, hτ, hτe⟩ := exists_filler_over_of_map (p := q) (θ := θ)
    (p' := hoPullback.map (hoPullback.snd _ _) (𝟙 _) (hoPullback.snd _ _) (rimSquaresMap_snd Ψ)
      (by rw [Category.id_comp, SSet.const_comp, ← NatTrans.comp_app_apply, capRimValue_snd]))
    (hoFibreMap_comp_map _ _ _ _ _ _ capRimValue_snd capRimValue_snd)
    hθ le_rfl c (SSet.yonedaEquiv.symm e) (SSet.yonedaEquiv.symm σ)
    (SSet.boundary.hom_ext fun j => by
      rw [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hσ,
        SSet.yonedaEquiv_symm_zero, reassoc_of% (hc j)]
      fin_cases j <;> exact (SSet.const_comp _ _).symm)
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hσe))
  refine ⟨SSet.yonedaEquiv τ, fun i => ?_, ?_⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι i, Category.assoc, hτ, hc i]
    fin_cases i <;> exact SSet.yonedaEquiv_const _
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hτe).trans (Equiv.apply_symm_apply _ _))

end FusionFieldTheory.Colour
