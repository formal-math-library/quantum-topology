/-
Theories of the cuts which are constant on the bordisms without points.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.EmptyCurves
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SliceTheory
import Canon.FusionFieldTheory.Proofs.Components.UnionLocal

/-!
# Theories of the cuts on bordisms without points

If a theory of curves is a point on the curves without points, some theory of bordisms without
critical points reads the cuts on the bordisms over one level of the last time and is that point
on all bordisms without points, whatever their grids.

* `FusionFieldTheory.TwoDim.emptyPlane`: the bordisms without points.
* `FusionFieldTheory.TwoDim.isLocal_planeUnion`: they add nothing seen by theories.
* `FusionFieldTheory.TwoDim.exists_sliceTheory_empty`: **the theory.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherCat Canon.Bordism CobordismLow
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow.Local (Sub)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions colouredFrameType forgetLast appendLast appendLastAdjunction
  ofRegular)
open CobordismGeneral.Values (planeFrames)
open FusionFieldTheory.RotationSphere (forgetColour)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.TwoDim

attribute [local instance] CobordismGeneral.Values.isIso_planeFrames

/-- The bordisms with a frame of the plane without points, among those without critical points. -/
def emptyPlane : Sub planeRegular.toDiagram :=
  Sub.preimage planeRegular.ι (Rotation.emptyPart (frameType 2 2))

/-- The cuts as curves without colours. -/
def planeCut : forgetLast ⋙ appendLast ⋙ planeRegular.toDiagram ⟶
    forgetLast ⋙ fieldBord (frameType 1 1) :=
  Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour

/-- A bordism over one level is without points when its degeneracy is. -/
theorem mem_emptyPlane_iff {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    (z : ((forgetLast ⋙ appendLast ⋙ planeRegular.toDiagram).obj d).obj L) :
    emptyPlane.Mem ((planeInclusion.app d).app L z) ↔ emptyPlane.Mem
      (d := appendLast.obj (forgetLast.obj d)) z := by
  refine ⟨fun h ↦ ?_, fun h ↦ emptyPlane.mem_app (appendLastAdjunction.counit.app d) h⟩
  obtain ⟨⟨ρ, hρ⟩⟩ := (Extension.isSplitMono_counit d).exists_splitMono
  have e : (planeRegular.toDiagram.map ρ).app L
      ((planeRegular.toDiagram.map (appendLastAdjunction.counit.app d)).app L z) = z := by
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, hρ, planeRegular.toDiagram.map_id]
    rfl
  exact e ▸ emptyPlane.mem_app ρ h

/-- The cut of a bordism without points has no point. -/
theorem planeCut_mem_emptyCurves {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    (z : ((forgetLast ⋙ appendLast ⋙ planeRegular.toDiagram).obj d).obj L)
    (h : emptyPlane.Mem (d := appendLast.obj (forgetLast.obj d)) z) :
    emptyCurves.Mem ((planeCut.app d).app L z) := by
  let x := appendLast.obj (forgetLast.obj d)
  let w := ((inv planeFrames).app x).app L z
  have hw : (planeFrames.app x).app L w = z :=
    congrArg (fun t : planeRegular.toDiagram ⟶ planeRegular.toDiagram ↦ (t.app x).app L z)
      (IsIso.inv_hom_id planeFrames)
  have hfam : (w.1 : StructuredFamily (framingStructure 2) _ _ L.unop).family.total = ∅ := by
    rw [← hw] at h
    exact h
  have hcut : (((ofRegular x).app L w : StructuredFamily (fieldStructure
      (colouredFrameType Directions)) _ _ L.unop)).family.total = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp ↦ ?_
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact hfam.subset (mem_iUnion.2 ⟨β, hβ⟩)
  exact (Rotation.emptyPart (colouredFrameType Directions)).mem_app
    (CobordismLow.Slices.forgetAppendIso.hom.app (forgetLast.obj d)) hcut

/-- The bordisms without points of an index form a contractible space. -/
theorem isContractible_emptyPlane (d : Local.Index 2) :
    Canon.IsContractibleSSet (emptyPlane.toDiagram.obj d) := by
  let j : (Rotation.emptyPart (frameType 2 2)).toDiagram.obj d ⟶ emptyPlane.toDiagram.obj d :=
    { app := fun L ↦ ↾fun z ↦ ⟨⟨z.1, fun q hq ↦ (z.2.subset hq).elim⟩, z.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : ∀ L, IsIso (j.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun a b e ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) e :),
      fun z ↦ ⟨⟨z.1.1, z.2⟩, rfl⟩⟩
  have : IsIso j := NatIso.isIso_of_isIso_app _
  exact Canon.IsContractibleSSet.of_isWeakEquivalence j (.of_isIso j)
    (Rotation.isContractible_emptyPart _ d)

/-- So do those among the bordisms over one level. -/
theorem isContractible_preimage_emptyPlane (d : Local.Index 2) :
    Canon.IsContractibleSSet ((Sub.preimage planeInclusion emptyPlane).toDiagram.obj d) := by
  let j : emptyPlane.toDiagram.obj (appendLast.obj (forgetLast.obj d)) ⟶
      (Sub.preimage planeInclusion emptyPlane).toDiagram.obj d :=
    { app := fun L ↦ ↾fun z ↦ ⟨z.1, (mem_emptyPlane_iff (d := d) z.1).2 z.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : ∀ L, IsIso (j.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun a b e ↦ Subtype.ext (congrArg (fun z ↦ z.1) e :),
      fun z ↦ ⟨⟨z.1, (mem_emptyPlane_iff (d := d) z.1).1 z.2⟩, rfl⟩⟩
  have : IsIso j := NatIso.isIso_of_isIso_app _
  exact Canon.IsContractibleSSet.of_isWeakEquivalence j (.of_isIso j) (isContractible_emptyPlane _)

/-- **The bordisms over one level include locally into their union with those without points.** -/
theorem isLocal_planeUnion :
    Local.IsLocal (Sub.lift planeInclusion (Sub.union emptyPlane (Sub.range planeInclusion))
      fun z ↦ Or.inr ⟨z, rfl⟩) :=
  have := mono_planeInclusion
  isLocal_lift_union _ _ isContractible_emptyPlane isContractible_preimage_emptyPlane

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The theory of the cuts constant on bordisms without points.** -/
theorem exists_sliceTheory_empty (hC : IsSymmetricMonoidalComplete C)
    {x : (mapSpace (forgetLast ⋙ fieldBord (frameType 1 1)) (Local.model C)) _⦋0⦌}
    {p : (mapSpace pointDiagram (Local.model C)) _⦋0⦌}
    (hx : (mapSpace.precomp emptyCurves.ι (Local.model C)).app (op ⦋0⦌) x =
      (mapSpace.precomp (toPoint emptyCurves.toDiagram) (Local.model C)).app (op ⦋0⦌) p) :
    ∃ r : (mapSpace planeRegular.toDiagram (Local.model C)) _⦋0⦌,
      (mapSpace.precomp planeInclusion (Local.model C)).app (op ⦋0⦌) r =
          (mapSpace.precomp (Functor.whiskerLeft forgetLast planeSlice) (Local.model C)).app
            (op ⦋0⦌) ((mapSpace.precomp forgetColour (Local.model C)).app (op ⦋0⦌) x) ∧
        (mapSpace.precomp emptyPlane.ι (Local.model C)).app (op ⦋0⦌) r =
          (mapSpace.precomp (toPoint emptyPlane.toDiagram) (Local.model C)).app (op ⦋0⦌) p := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hZ := Local.isInjectivelyFibrant_model hT
  have (X : Local.Diagram 2) : SSet.KanComplex (mapSpace X (Local.model C)) :=
    Canon.mapSpace.kanComplex hZ
  have := mono_planeInclusion
  let φ := planeInclusion
  let W := Sub.union emptyPlane (Sub.range φ)
  have hVW : emptyPlane ≤ W := fun _ _ _ h ↦ Or.inl h
  have hφ : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
      (z : ((forgetLast ⋙ appendLast ⋙ planeRegular.toDiagram).obj d).obj l),
      W.Mem ((φ.app d).app l z) := fun z ↦ Or.inr ⟨z, rfl⟩
  let Q := Sub.preimage φ emptyPlane
  let t := preimageMap φ emptyPlane
  have hW : Local.IsLocal (Sub.lift φ W hφ) := isLocal_planeUnion
  have hw := ((Bridge.isWeakEquivalence_iff _).1 (hW.isWeakEquivalence hT))
  -- the value on the union
  let S := (mapSpace.precomp (Functor.whiskerLeft forgetLast planeSlice) (Local.model C)).app
    (op ⦋0⦌)
    ((mapSpace.precomp forgetColour (Local.model C)).app (op ⦋0⦌) x)
  let E := (mapSpace.precomp (toPoint emptyPlane.toDiagram) (Local.model C)).app (op ⦋0⦌) p
  let k : Q.toDiagram ⟶ emptyCurves.toDiagram :=
    Sub.lift (Q.ι ≫ planeCut) emptyCurves fun {d L} z ↦
      planeCut_mem_emptyCurves z.1 ((mem_emptyPlane_iff (d := d) z.1).1 z.2)
  have hagree : (mapSpace.precomp t (Local.model C)).app (op ⦋0⦌) E =
      (mapSpace.precomp Q.ι (Local.model C)).app (op ⦋0⦌) S := by
    have hk := congrArg ((mapSpace.precomp k (Local.model C)).app (op ⦋0⦌)) hx
    simp only [← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp] at hk
    rw [show k ≫ emptyCurves.ι = Q.ι ≫ planeCut from rfl,
      show k ≫ toPoint emptyCurves.toDiagram = t ≫ toPoint emptyPlane.toDiagram from
        NatTrans.ext (funext fun d ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)] at hk
    simp only [S, E, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp]
    exact hk.symm
  obtain ⟨g, hgE, hgS⟩ := exists_union_value φ emptyPlane (Local.model C) E S hagree
  -- the extension to all bordisms without critical points
  obtain ⟨r₀, hr₀⟩ := exists_sliceTheory hC x
  let q := mapSpace.precomp W.ι (Local.model C)
  have : Fibration q := Canon.mapSpace.fibration_precomp _ hZ
  have hclass : SSet.π₀.mk (q.app (op ⦋0⦌) r₀) = SSet.π₀.mk g := by
    refine hw.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp]
    refine congrArg SSet.π₀.mk (Eq.trans ?_ hgS.symm)
    exact hr₀
  obtain ⟨r, hr, -⟩ := Canon.exists_vertex_over q r₀ hclass
  refine ⟨r, ?_, ?_⟩
  · refine Eq.trans ?_ hgS
    have h := congrArg ((mapSpace.precomp (Sub.lift φ W hφ) (Local.model C)).app (op ⦋0⦌)) hr
    simp only [q, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp] at h
    exact h
  · refine Eq.trans ?_ hgE
    have h := congrArg ((mapSpace.precomp (Sub.homOfLE hVW) (Local.model C)).app (op ⦋0⦌)) hr
    simp only [q, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp] at h
    exact h

end FusionFieldTheory.TwoDim
