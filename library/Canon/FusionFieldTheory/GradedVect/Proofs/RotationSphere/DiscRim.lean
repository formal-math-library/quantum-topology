import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.BoundaryCircle
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.Rim
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.RimOrbit

/-!
# The orbit loop on discs with their circles as boundary

The discs and their boundary circles are squares with empty bottom and side faces and straight
top face.  So their boundaries are joined to products of curves with the interval, and the orbit
of a point of the fibre of a theory without colours, read at the standard disc, is homotopic to a
constant through discs whose boundary follows the deformation of the turned discs.

## Main definitions

* `FusionFieldTheory.RotationSphere.discRim`: the discs with their circles.
* `FusionFieldTheory.RotationSphere.discFibreEvaluation`: the fibre at the standard disc.

## Main results

* `FusionFieldTheory.RotationSphere.total_discMap_map_of_side`: the side faces are empty.
* `FusionFieldTheory.RotationSphere.boundaryCurves_forgetColour_congr`: without
  colours the boundary curves follow the circles.
* `FusionFieldTheory.RotationSphere.exists_homotopy_orbit_discRim`: **the orbit loop on discs.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  Canon.Bordism CobordismLow
open CobordismLow.Local (unitIndex Index vertexMap part boundary face)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions colouredFields forgetLast)
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory.RotationSphere

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom colouredFieldsModObj colouredFieldsIsModHom

/-- **The side faces of discs carry no point.** -/
theorem total_discMap_map_of_side {d : Index 2} (z : discIndex ⟶ d) {i : Fin 2}
    (hz : ∀ j, vertexMap z 0 j = i) {L : SimplexCategoryᵒᵖ} (σ : discSimplices.obj L) :
    (StructuredFamily.family (((fieldBord (frameType 2 2)).map z).app L (discMap.app L σ) :
      StructuredFamily (fieldStructure (frameType 2 2)) _ _ L.unop)).total = ∅ := by
  rw [CobordismLow.Opens.fieldBord_map_apply]
  refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨β, hbox, β', -, hp'⟩ := Set.mem_iUnion.1 hp
  obtain ⟨h₁, h₂⟩ := abs_le.1 (times_of_mem_framedDiscs ((TopCat.of Discs).toSSetObjEquiv L σ)
    (show (p.1, Canon.TopologicalSimplex.map (𝟙 L.unop) p.2) ∈
      (framedDiscs ((TopCat.of Discs).toSSetObjEquiv L σ)).family.part β' from hp')).1
  have hI : p.1.2 0 ∈ Set.Ioo (-4 + ![6, 4] (0 : Fin 2) * ((vertexMap z 0 0 : Fin 2) : ℕ) : ℝ)
      (![-2, -3] (0 : Fin 2) +
        ![6, 4] (0 : Fin 2) * ((vertexMap z 0 (Fin.last _) : Fin 2) : ℕ)) := hbox 0
  rw [hz 0, hz (Fin.last _)] at hI
  obtain ⟨e₁, e₂⟩ := hI
  fin_cases i <;> simp at e₁ e₂ <;> linarith

/-- **The discs with their circles.** -/
def discRim : RimData discSimplices where
  square := discMap
  curve := boundaryCircle
  top f hf := discMap_map_of_top f hf
  bottom f L x h := by
    refine total_discMap_map_eq_empty f (fun e ↦ ?_) (h 0) x
    have h₁ : (1 : Fin 2) ∈ (face f).1 1 := by
      rw [congrArg Prod.fst e]
      exact Finset.mem_univ _
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h₁
    exact absurd ((h j).symm.trans hj) (by decide)
  side f L x i h := total_discMap_map_of_side f h x

/-- **The boundary curves of discs, without colours, only depend on their circles without
colours.** -/
theorem boundaryCurves_forgetColour_congr (d : Index 2) {L : SimplexCategoryᵒᵖ}
    {σ σ' : discSimplices.obj L}
    (h : (boundaryCircle ≫ forgetColour.app discIndex).app L σ =
      (boundaryCircle ≫ forgetColour.app discIndex).app L σ')
    (f : ((part (boundary 1 unitIndex)).toDiagram.obj d).obj L) :
    (forgetColour.app d).app L ((discRim.boundaryCurves d).app L (f, σ)) =
      (forgetColour.app d).app L ((discRim.boundaryCurves d).app L (f, σ')) := by
  have hn := fun x ↦ ConcreteCategory.congr_hom
    (NatTrans.congr_app (forgetColour.naturality f.1) L) x
  have hc : (forgetColour.app d).app L (discRim.curveValue f.1 σ) =
      (forgetColour.app d).app L (discRim.curveValue f.1 σ') :=
    (hn _).trans ((congrArg (((forgetLast ⋙ fieldBord (frameType 1 1)).map f.1).app L) h).trans
      (hn _).symm)
  change (forgetColour.app d).app L (discRim.boundaryValue f.1 _) =
    (forgetColour.app d).app L (discRim.boundaryValue f.1 _)
  by_cases hf : IsTopFace f.1
  · rw [discRim.boundaryValue_top hf, discRim.boundaryValue_top hf]
    exact hc
  · rw [discRim.boundaryValue_not_top hf, discRim.boundaryValue_not_top hf]
    exact congrArg (fun I ↦ (forgetColour.app d).app L (Rotation.emptyFamily _ I))
      (congrArg (fun σ : StructuredFamily (fieldStructure (frameType 1 1))
        (Bridge.toCanonGamma.obj d.1).card (fun i : Fin 1 ↦ (d.2.unop i.castSucc).len) L.unop ↦
          σ.family.intervals) hc)

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
  (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)

/-- **The fibre evaluated at the standard disc**, with the boundary on curves. -/
def discFibreEvaluation : fieldsFibre C u ⟶
    hoPullback (hoPullback.snd (coherentNat.precomp (part (boundary 1 unitIndex)).ι
      (Functor.uncurry.obj C)) (𝟙 _))
      (SSet.const ((boundaryFamily ((forgetColourTheory C).app (op ⦋0⦌) u)
        (coherentNat.pair discRim.boundaryCurves discRim.boundaryCurves_natural _)).app (op ⦋0⦌)
          standardDiscVertex) : Δ[0] ⟶ _) :=
  baseEvaluation C discMap (part (boundary 1 unitIndex)).ι discRim.boundaryCurves
    discRim.boundaryCurves_natural discRim.rim discRim.rim_natural discRim.ι₀_rim discRim.ι₁_rim
    u standardDiscVertex

/-- **The orbit loop read on discs**: it is homotopic to the constant at its point through discs
whose boundary follows the values of the theory without colours on the circles. -/
theorem exists_homotopy_orbit_discRim (z : (fieldsFibre C u) _⦋0⦌) :
    letI := fieldsFibreModObj C u
    ∃ H : planeRotations ⊗ Δ[1] ⟶
        hoPullback (hoPullback.snd (coherentNat.precomp (part (boundary 1 unitIndex)).ι
          (Functor.uncurry.obj C)) (𝟙 _)) (𝟙 _),
      SSet.ι₀ ≫ H = (orbitAt planeRotations z ≫ discFibreEvaluation C u) ≫ fixedEndIncl _ _ ∧
      SSet.ι₁ ≫ H = SSet.const ((discFibreEvaluation C u).app (op ⦋0⦌) z) ≫ fixedEndIncl _ _ ∧
      H ≫ hoPullback.snd _ (𝟙 _) = spinFamily ≫ boundaryFamily
        ((forgetColourTheory C).app (op ⦋0⦌) u)
        (coherentNat.pair discRim.boundaryCurves discRim.boundaryCurves_natural _) :=
  exists_homotopy_orbit_rim C discMap (part (boundary 1 unitIndex)).ι discRim.boundaryCurves
    discRim.boundaryCurves_natural discRim.rim discRim.rim_natural discRim.ι₀_rim discRim.ι₁_rim
    u standardDiscVertex spinFamily ι₁_spinFamily (fun _ g ↦ invApp_smulApp_discMap g)
    (fun d _ g x ↦ discRim.boundaryCurves_translate _ _ _ (invApp_smulApp_boundaryCircle g) d x)
    (fun d _ g x t ↦ discRim.rim_translate _ _ _ (invApp_smulApp_discMap g)
      (invApp_smulApp_boundaryCircle g) d x t) z

end FusionFieldTheory.RotationSphere
