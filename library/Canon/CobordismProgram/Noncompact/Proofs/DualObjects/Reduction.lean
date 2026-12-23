import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CoverPoints
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CurveMap
import Canon.CobordismProgram.Noncompact.Proofs.DualObjects.Values

/-!
# From targets whose objects have duals to all targets

The theories of coloured curves, of the bordisms without critical points of the last time, and of
any bordisms whose objects lie among these up to components, take their values in the part of the
target on the objects with duals.  So they are the theories in that part, whatever the target.

## Main results

* `CobordismProgram.Noncompact.isIso_postcomp_of_isWeakEquivalence_precomp`: descent along a map
  that both targets see as an equivalence.
* `CobordismProgram.Noncompact.isIso_postcomp_noCriticalSub`
* `CobordismProgram.Noncompact.isIso_postcomp_of_objects`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DualLink CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (curveTensor colouredFields colouredCurves toFields curveMap)
open HigherCat.NUpleSimplicialSpace (truncation objMap)

noncomputable section

namespace CobordismProgram.Noncompact

variable {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Coherent transformations into a target are restricted to an equivalence when the maps into
its model are. -/
theorem isWeakEquivalence_coherentNat_precomp_of_mapSpace {X Y : Local.Diagram 2} {α : X ⟶ Y}
    (h : Canon.IsWeakEquivalence (Canon.mapSpace.precomp α (Local.model C))) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp α (Functor.uncurry.obj C)) := by
  rw [← Bridge.isWeakEquivalence_iff, Bridge.precomp_eq,
    Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _),
    Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)]
  exact h

/-- **Theories in a union of components descend along maps seen as equivalences.** If a target
and a union of its components see a map as an equivalence and every theory on its source lands in
the union, so does every theory on its end. -/
theorem isIso_postcomp_of_isWeakEquivalence_precomp {X Y : Local.Diagram 2} {α : X ⟶ Y}
    {ι : D ⟶ C} (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K))
    (hαC : HigherCat.IsWeakEquivalence (coherentNat.precomp α (Functor.uncurry.obj C)))
    (hαD : HigherCat.IsWeakEquivalence (coherentNat.precomp α (Functor.uncurry.obj D)))
    (hX : IsIso (coherentNat.postcomp X (Functor.uncurry.map ι))) :
    IsIso (coherentNat.postcomp Y (Functor.uncurry.map ι)) := by
  refine isIso_postcomp (fun d ↦ hι d.1 d.2) fun Z d y ↦ ?_
  let p := coherentNat.postcomp X (Functor.uncurry.map ι)
  obtain ⟨c, hc⟩ := hαD.bijective_mapπ₀.2
    (.mk ((inv p).app (op ⦋0⦌) ((coherentNat.precomp α _).app (op ⦋0⦌) Z)))
  obtain ⟨W, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  have hW : SSet.π₀.mk ((coherentNat.postcomp Y (Functor.uncurry.map ι)).app (op ⦋0⦌) W) =
      SSet.π₀.mk Z := by
    refine hαC.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    have h := π₀_mk_app_eq p hc
    rw [← NatTrans.comp_app_apply (inv p) p, IsIso.inv_hom_id] at h
    exact (congrArg SSet.π₀.mk (congrArg (fun t ↦ t.app (op ⦋0⦌) W)
      (coherentNat.precomp_postcomp α (Functor.uncurry.map ι)))).symm.trans h
  refine ((hι d.1 d.2).mem_range_of_π₀_eq
    (π₀_mk_app_eq (coherentNat.evalAt d y) hW)).1 ?_
  rw [← NatTrans.comp_app_apply, coherentNat.postcomp_evalAt]
  exact ⟨(coherentNat.evalAt d y).app (op ⦋0⦌) W, rfl⟩

/-- Values at two vertices of one component lie in one component. -/
theorem π₀_mk_evalAt_eq {J : Type} [SmallCategory J] {F G : J ⥤ SSet.{0}} {d : J}
    {x y : F.obj d _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y) (Z : (coherentNat F G) _⦋0⦌) :
    SSet.π₀.mk ((coherentNat.evalAt d x).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((coherentNat.evalAt d y).app (op ⦋0⦌) Z) :=
  congrArg (SSet.π₀.lift
    (fun t ↦ SSet.π₀.mk ((coherentNat.evalAt (G := G) d t).app (op ⦋0⦌) Z)) fun a b e ↦ by
      let H := coherentNat.evalAtHomotopy G d e.edge
      refine (congrArg (fun t ↦ SSet.π₀.mk ((coherentNat.evalAt (G := G) d t).app (op ⦋0⦌) Z))
        e.src_eq).symm.trans (Eq.trans ?_ (congrArg
          (fun t ↦ SSet.π₀.mk ((coherentNat.evalAt (G := G) d t).app (op ⦋0⦌) Z)) e.tgt_eq))
      change SSet.π₀.mk ((coherentNat.evalAt (G := G) d
          ((F.obj d).map (SimplexCategory.δ 1).op e.edge)).app (op ⦋0⦌) Z) =
        SSet.π₀.mk ((coherentNat.evalAt (G := G) d
          ((F.obj d).map (SimplexCategory.δ 0).op e.edge)).app (op ⦋0⦌) Z)
      exact (congrArg (fun k ↦ SSet.π₀.mk (k.app (op ⦋0⦌) Z)) H.h₀).symm.trans
        ((π₀_mk_app_ι₀_eq_ι₁ H.h Z).trans
          (congrArg (fun k ↦ SSet.π₀.mk (k.app (op ⦋0⦌) Z)) H.h₁))) h

variable (hC : IsSymmetricMonoidalComplete C) {ι : D ⟶ C}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
      ∀ v : zeroIndex 2 ⟶ K.unop,
        ((C.obj m).map v.op).app (op ⦋0⦌) z ∈ dualizableObjects hC m)

include hι

/-- **Theories of coloured curves are theories in the part on the objects with duals.** -/
theorem isIso_postcomp_curveTensor (K : SSet.{0}) :
    IsIso (coherentNat.postcomp (curveTensor.obj K) (Functor.uncurry.map ι)) :=
  isIso_postcomp (fun d ↦ (hι d.1 d.2).1) fun Z d x ↦
    ((hι d.1 d.2).2 _).2 (mem_dualizableObjects_evalAt_colouredCurves hC Z d x)

/-- **Theories of curves with coloured framings are theories in the part on the objects with
duals.** -/
theorem isIso_postcomp_colouredFields (hD : IsSymmetricMonoidalComplete D) (X : Type)
    [TopologicalSpace X] [T1Space X] :
    IsIso (coherentNat.postcomp (colouredFields X) (Functor.uncurry.map ι)) :=
  isIso_postcomp_of_isWeakEquivalence_precomp (α := toFields X) (fun m K ↦ (hι m K).1)
    (isWeakEquivalence_coherentNat_precomp_of_mapSpace
      (Slices.isWeakEquivalence_precomp_toFields hC))
    (isWeakEquivalence_coherentNat_precomp_of_mapSpace
      (Slices.isWeakEquivalence_precomp_toFields hD))
    (isIso_postcomp_curveTensor hC hι _)

/-- **Theories of the bordisms without critical points are theories in the part on the objects
with duals.** -/
theorem isIso_postcomp_noCriticalSub (hD : IsSymmetricMonoidalComplete D) :
    IsIso (coherentNat.postcomp Generation.noCriticalSub.toDiagram (Functor.uncurry.map ι)) :=
  isIso_postcomp_of_isWeakEquivalence_precomp (α := curveMap) (fun m K ↦ (hι m K).1)
    (Bridge.isWeakEquivalence_precomp (fun d ↦ (Bridge.isWeakEquivalence_iff _).1
      (Slices.isWeakEquivalence_curveMap_app d)) fun d ↦ (hC.2 d.1).2.1 d.2.unop)
    (Bridge.isWeakEquivalence_precomp (fun d ↦ (Bridge.isWeakEquivalence_iff _).1
      (Slices.isWeakEquivalence_curveMap_app d)) fun d ↦ (hD.2 d.1).2.1 d.2.unop)
    (isIso_postcomp_colouredFields hC hι hD _)

/-- **Theories whose objects come from those without critical points** up to components are
theories in the part on the objects with duals. -/
theorem isIso_postcomp_of_objects (hD : IsSymmetricMonoidalComplete D) {S : Local.Diagram 2}
    (j : Generation.noCriticalSub.toDiagram ⟶ S)
    (hj : ∀ (m : SegalGamma) (y : (S.obj (m, op (zeroIndex 2))) _⦋0⦌),
      ∃ y', SSet.π₀.mk ((j.app (m, op (zeroIndex 2))).app (op ⦋0⦌) y') = SSet.π₀.mk y) :
    IsIso (coherentNat.postcomp S (Functor.uncurry.map ι)) := by
  have := isIso_postcomp_noCriticalSub hC hι hD
  refine isIso_postcomp (fun d ↦ (hι d.1 d.2).1) fun Z d x ↦ ((hι d.1 d.2).2 _).2 fun v ↦ ?_
  refine mem_dualizableObjects_congr hC ((coherentNat.π₀_mk_evalAt_map Z (vertexArrow d v) x).trans
    (congrArg SSet.π₀.mk (uncurry_map_vertexArrow d v _))) ?_
  obtain ⟨y', hy'⟩ := hj d.1 ((S.map (vertexArrow d v)).app (op ⦋0⦌) x)
  let p := coherentNat.postcomp Generation.noCriticalSub.toDiagram (Functor.uncurry.map ι)
  let W := (inv p).app (op ⦋0⦌) ((coherentNat.precomp j _).app (op ⦋0⦌) Z)
  refine mem_dualizableObjects_congr hC
    (π₀_mk_evalAt_eq hy' Z) ?_
  have e : (coherentNat.evalAt (G := Functor.uncurry.obj C) _
      ((j.app _).app (op ⦋0⦌) y')).app (op ⦋0⦌) Z =
        (((ι.app d.1).app (op (zeroIndex 2))).app (op ⦋0⦌))
          ((coherentNat.evalAt (G := Functor.uncurry.obj D) _ y').app (op ⦋0⦌) W) := by
    rw [← coherentNat.precomp_evalAt, NatTrans.comp_app_apply]
    have h : p.app (op ⦋0⦌) W = (coherentNat.precomp j _).app (op ⦋0⦌) Z := by
      rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id]
      rfl
    rw [← h, ← NatTrans.comp_app_apply, coherentNat.postcomp_evalAt]
    rfl
  have hm := ((hι d.1 (op (zeroIndex 2))).2 _).1 ⟨_, e.symm⟩ (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id] at hm
  exact hm

end CobordismProgram.Noncompact
