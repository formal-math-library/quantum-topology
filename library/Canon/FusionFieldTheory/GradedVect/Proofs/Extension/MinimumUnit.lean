/-
The lower edge of the boundary of an oriented theory carries a unit.
-/
import Canon.CobordismGeneral.Values.Proofs.Base.PairCap
import Canon.CobordismGeneral.Values.Proofs.Targets.Truncation
import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.MinimumAttached
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RightSide
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RightValue
import Canon.FusionFieldTheory.Proofs.Extension.BirthAdjunctions

/-!
# The unit on the lower edge

At the first births the square of the corner carries a unit, and it is joined to a square with one
minimum. The lower edge of the boundary of an oriented theory of surfaces has the value of the
theory at such a square. As units move along paths, the square of the lower edge carries a unit.

* `FusionFieldTheory.Extension.exists_isUnitSquare_of_π₀_eq`: units in a component.
* `FusionFieldTheory.Extension.exists_minimum_π₀_mk_birthCorner`: the corner of a first birth is a
  minimum.
* `FusionFieldTheory.Extension.exists_isUnitSquare_lowerEdge`: the lower edge carries a unit.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat.Bridge HomotopicalAlgebra
  SSet.modelCategoryQuillen HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.DimensionTwo.Generation (birthSub saddleSub_le)
open CobordismLow.DimensionTwo.Framed (labelType forgetLabels)
open CobordismLow.Local (part pairRegion pairCorner unitIndex insertParam)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (rotatedFrames stdReading birthZeroOnePair extremumPart directionPoint)
open CobordismLow.Slices (directionSimplices)
open CobordismGeneral.Slices (forgetLast appendLast appendLastAdjunction)
open CobordismGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

section Move

variable {Z : Local.Diagram 2}

/-- In an injectively fibrant diagram monomorphisms of corepresented diagrams give fibrations. -/
theorem fibration_map_of_mono_corepMap (hF : Canon.IsInjectivelyFibrant Z) {d d' : Local.Index 2}
    (g : d ⟶ d') [Mono (Local.corepMap g)] : Fibration (Z.map g) := by
  have := Canon.mapSpace.fibration_precomp (Local.corepMap g) hF
  have h : (valueAt Z d).inv ≫ mapSpace.precomp (Local.corepMap g) Z ≫ (valueAt Z d').hom =
      Z.map g := by rw [precomp_valueAt, Iso.inv_hom_id_assoc]
  rw [← h]
  infer_instance

/-- **Units in a component.** A square in the component of a square carrying a unit carries a unit
over a triangle. -/
theorem exists_isUnitSquare_of_π₀_eq (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {U U' : ((diagramCells Z _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint (diagramCells Z) 2}
    (hU : IsUnitSquare (edgeRows hZ) (edgeColumns hZ) U z)
    (h : SSet.π₀.mk U = SSet.π₀.mk U') :
    ∃ z', IsUnitSquare (edgeRows hZ) (edgeColumns hZ) U' z' := by
  let H := diagramCells Z
  have : SSet.KanComplex ((H _⦋1⦌) _⦋1⦌) := hF.kanComplex_obj _
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq h
  let τU : (Δ[1] : SSet.{0}) ⟶ (H _⦋1⦌) _⦋1⦌ := SSet.yonedaEquiv.symm γ.edge
  let q : (H _⦋2⦌) _⦋0⦌ ⟶ (H _⦋1⦌) _⦋0⦌ := (H.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌)
  have : Fibration q := by
    let g : Local.Index.mk 1 (cellIndex 2 0) ⟶ Local.Index.mk 1 (cellIndex 1 0) :=
      Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
        ((SimplexCategory.δ (1 : Fin 3), 𝟙 ⦋0⦌) :
          ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌)))
    have : Mono (Local.corepMap g) := (NatTrans.mono_iff_mono_app _).2 fun d =>
      (NatTrans.mono_iff_mono_app _).2 fun l => (mono_iff_injective _).2 (by
        intro u u' e
        have e' : g ≫ u = g ≫ u' := e
        refine Prod.ext ((Category.id_comp _).symm.trans
          ((congrArg Prod.fst e').trans (Category.id_comp _))) (Quiver.Hom.unop_inj (funext
            fun i => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))))
        have e'' := congrArg (fun v => Local.vertexMap v i x) e'
        fin_cases i
        · exact Fin.succAbove_right_injective (p := (1 : Fin 3)) e''
        · exact e'')
    exact fibration_map_of_mono_corepMap hF g
  have hz : intervalVertex 0 ≫ τU ≫ (H _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      SSet.const z ≫ q := by
    rw [← Category.assoc, intervalVertex_zero_comp_edge γ, SSet.const_comp, SSet.const_comp]
    obtain ⟨L, P, k, w, -, -, -, -, -, -, -, -, rfl, rfl, hw, -⟩ := hU
    refine congrArg SSet.const ?_
    refine (rowAt_imageAt (pinnedι H) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) k).trans ?_
    refine (congrArg (mapPoint (pinnedι H)) (congrArg HoArrow.tgt hw).symm).trans ?_
    refine (IsPinned.mapPoint_edgeOf (pinnedι H) L 0 2).trans ?_
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ (mapPoint (pinnedι H) L)) mkOfLe_long
  obtain ⟨τz, hz₀, hτ⟩ := exists_path_lift q (SSet.const z : Δ[0] ⟶ (H _⦋2⦌) _⦋0⦌)
    (τU ≫ (H _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) hz
  obtain ⟨z', hz₁⟩ : ∃ z', intervalVertex 1 ≫ τz = SSet.const z' := ⟨_, eq_const_yonedaEquiv _⟩
  exact ⟨z', hU.of_path τU τz hτ.symm (intervalVertex_zero_comp_edge γ)
    (intervalVertex_one_comp_edge γ) hz₀ hz₁⟩

end Move

/-- The corner of a first birth in the straight direction, on the unit cell. -/
def birthCorner : ((fieldBord labelType).obj (Local.Index.mk 1 unitIndex)) _⦋0⦌ :=
  ((rotatedFrames.cornerPath (directionPoint planeVertex)).app _).app (op ⦋0⦌)
    (𝟙 (Local.Index.mk 1 unitIndex),
      (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌))

/-- **The corner of a first birth is joined to a square with one minimum.** -/
theorem exists_minimum_π₀_mk_birthCorner :
    ∃ x : (extremumPart 1 Set.univ (cubeCell 1) (0 : Fin 1) cubeSlots : SSet.{0}) _⦋0⦌,
      SSet.π₀.mk birthCorner = SSet.π₀.mk x.1 := by
  let p := directionPoint planeVertex
  refine ⟨⟨rotatedFrames.cornerEnd p, rotatedFrames.isExtremumAt_cornerEnd p⟩, ?_⟩
  refine Eq.trans ?_ (congrArg SSet.π₀.mk (rotatedFrames.cornerPath_end p))
  exact π₀_mk_app_ι₀_eq_ι₁ ((rotatedFrames.cornerPath p).app (Local.Index.mk 1 unitIndex)) (𝟙 _)

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
    (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)

/-- **The lower edge carries a unit.** The square of the lower edge of the boundary of an oriented
theory of surfaces with values in a target with duals carries a unit over a triangle. -/
theorem exists_isUnitSquare_lowerEdge (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D) :
    ∃ z, IsUnitSquare (edgeRows (isSymmetricMonoidalComplete_plane_model hD))
      (edgeColumns (isSymmetricMonoidalComplete_plane_model hD))
      (planeEdge (lowerEdge (boundarySlices W))) z := by
  let P : Local.Diagram 2 := appendLast 2 ⋙ lastThree 0 ⋙ Local.model D
  let C := D ⋙ NUpleSimplicialSpace.truncation 2 1
  have hC : IsSymmetricMonoidalComplete C :=
    CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD
  have hF : Canon.IsInjectivelyFibrant P := isInjectivelyFibrant_truncatedTwo (j := 0)
    (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hD))
  let φ : P ⟶ Local.model C :=
    Canon.InjectiveReplacement.reindex (appendLast 2) (Functor.uncurry.obj D)
  obtain ⟨f, hf⟩ := mapSpace.ofHom_surjective (raisedTheory D W)
  let g : fieldBord (structureClassType 2 (Signs 2)) ⟶ P :=
    ((appendLastAdjunction 2).whiskerLeft SSet.{0}).homEquiv _ _ f
  let r : birthSub.toDiagram ⟶ fieldBord (structureClassType 2 (Signs 2)) :=
    birthSub.ι ≫ forgetLabels ≫ frameAt (QuotientGroup.mk 1 : Signs 2)
  let c : (part pairCorner).toDiagram ⟶ birthSub.toDiagram :=
    Local.Sub.homOfLE (Local.part_mono Local.pairCorner_le_old) ≫
      Local.Sub.homOfLE (Local.part_mono (Local.pairOld_le.trans Local.pairCell_le)) ≫
        insertParam (part pairRegion).toDiagram planeVertex ≫
          birthZeroOnePair ≫ Local.Sub.homOfLE saddleSub_le
  have hT := (unitCorner_birthZeroOne hC
    (CobordismGeneral.Slices.hasDuals_truncation one_le_two hd)
    (mapSpace.ofHom (r ≫ g ≫ φ)) planeVertex).2.2.2.2
  have hP : IsUnitCorner (Z := P) (mapSpace.ofHom (c ≫ r ≫ g))
      (isSymmetricMonoidalComplete_plane_model hD) := by
    refine isUnitCorner_of_mem_unitCorners hF _ ?_
    rw [← mapπ₀_preimage_unitCorners φ _ (Local.isSymmetricMonoidalComplete_curry_model hC) hF
      (Bridge.isLevelwiseWeakEquivalence_reindex (appendLast 2) _), Set.mem_preimage,
      SSet.mapπ₀_mk, mapSpace.postcomp_ofHom]
    refine ⟨_, congrArg SSet.π₀.mk ?_, hT⟩
    simp only [oldCorner, oldPart, mapSpace.precomp_ofHom, c, Category.assoc]
  refine exists_isUnitSquare_of_π₀_eq hF (isSymmetricMonoidalComplete_plane_model hD) hP ?_
  obtain ⟨x, hx⟩ := exists_minimum_π₀_mk_birthCorner
  refine Eq.trans ?_ (π₀_mk_planeEdge_lowerEdge W x).symm
  let q : fieldBord labelType ⟶ fieldBord (structureClassType 2 (Signs 2)) :=
    forgetLabels ≫ frameAt (QuotientGroup.mk 1 : Signs 2)
  have hx' := congrArg (SSet.mapπ₀ (q.app (cubeCell 1))) hx
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hx'
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (π₀_mk_memberSquare_eq hx')
  -- the box of the corner is the value at the corner of the birth
  obtain ⟨e, he⟩ := squareFace_id_eq_eqToHom
  obtain ⟨k, k', -, hk, -⟩ := Local.exists_isPushout_pairCorner
  let k₁ := k' ≫ Local.Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
    (Local.pairOld_le.trans Local.pairCell_le)))
  have hpath := rotatedFrames.cornerPath_start (directionPoint planeVertex)
    (stdReading Slices.Directions) k₁ hk planeVertex (Sites.read_eq_directionPoint planeVertex)
  have hstart : birthCorner = (((k₁ ≫ insertParam (part pairRegion).toDiagram planeVertex ≫
      rotatedFrames.pairMap (stdReading Slices.Directions)).app (Local.Index.mk 1 unitIndex)).app
        (op ⦋0⦌)) (𝟙 (Local.Index.mk 1 unitIndex)) := by
    rw [← hpath]
    rfl
  have hsq : (⟨pairFace (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (SimplexCategory.δ (2 : Fin 3)), pairFace_mem_corner (by decide) (by decide)
        (Or.inl (by decide))⟩ : ((part pairCorner).toDiagram.obj
          (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌) =
      ((part pairCorner).toDiagram.map (eqToHom e)).app (op ⦋0⦌)
        ((k'.app _).app (op ⦋0⦌) (𝟙 _)) := by
    refine Subtype.ext ((Local.pairFace_eq_faceHom_comp (v := Local.cornerVertices)
      (fun q ↦ by fin_cases q <;> rfl) (fun q ↦ by fin_cases q <;> rfl)).trans ?_)
    rw [he]
    refine congrArg (· ≫ eqToHom e) ?_
    have h : (((k' ≫ (part pairCorner).ι).app (Local.Index.mk 1 unitIndex)).app (op ⦋0⦌))
        (𝟙 (Local.Index.mk 1 unitIndex)) =
          Local.faceHom Local.cornerVertices (Function.Embedding.refl (Fin 1)) ≫ 𝟙 _ := by
      rw [hk]
      rfl
    exact (Category.comp_id _).symm.trans h.symm
  let τ : ((fieldBord (structureClassType 2 (Signs 2))).obj (cubeCell 1)) _⦋0⦌ :=
    (q.app (cubeCell 1)).app (op ⦋0⦌) birthCorner
  have hbox : cornerBox (Z := P) (mapSpace.ofHom (c ≫ r ≫ g)) =
      (g.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
        (((fieldBord (structureClassType 2 (Signs 2))).map (eqToHom e)).app (op ⦋0⦌) τ) := by
    refine Eq.trans (show _ = ((c ≫ r ≫ g).app _).app (op ⦋0⦌) _ from rfl) ?_
    rw [hsq]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    refine congrArg ((g.app _).app (op ⦋0⦌)) ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((c ≫ r).naturality (eqToHom e))
      (op ⦋0⦌)) _).trans ?_
    refine congrArg (((fieldBord (structureClassType 2 (Signs 2))).map (eqToHom e)).app (op ⦋0⦌)) ?_
    refine congrArg ((q.app (cubeCell 1)).app (op ⦋0⦌)) ?_
    exact hstart.symm
  refine hbox.trans ?_
  obtain ⟨e', he'⟩ := exists_planeValue_ofHom (D := D)
  obtain ⟨e₂, he₂⟩ := CobordismGeneral.Values.appendLastAdjunction_unit_app
    (Local.Index.mk 1 (cellIndex 1 1))
  rw [memberSquare, ← hf, mapSpace.precomp_ofHom, he']
  change (f.app _).app (op ⦋0⦌)
      (((fieldBord (structureClassType 2 (Signs 2))).map
        ((appendLastAdjunction 2).unit.app (Local.Index.mk 1 (cellIndex 1 1)))).app (op ⦋0⦌) _) = _
  refine congrArg ((f.app _).app (op ⦋0⦌)) ?_
  rw [he₂, ← NatTrans.comp_app_apply, ← Functor.map_comp, eqToHom_trans]
  change _ = ((fieldBord (structureClassType 2 (Signs 2))).map (eqToHom e')).app (op ⦋0⦌)
    (((fieldBord (structureClassType 2 (Signs 2))).obj (cubeCell 1)).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op τ)
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

end FusionFieldTheory.Extension
