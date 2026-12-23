/-
Theories of curves constant on the curves without points.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscPairs
import Canon.FusionFieldTheory.Proofs.Rotation.EmptyPart

/-!
# Theories constant on empty curves

The curves without points form a part whose spaces are contractible. So every theory of curves
shares its component with one which is a point, the same at every grid, on the curves without
points.

* `FusionFieldTheory.TwoDim.emptyCurves`, `pointDiagram`: the empty curves and the point.
* `FusionFieldTheory.TwoDim.exists_constant_on_empty`: **constant representatives.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat Canon.Bordism CobordismLow
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.TwoDim

/-- The curves without points, read at the indices of two directions. -/
def emptyCurves : Local.Sub (forgetLast ⋙ fieldBord (frameType 1 1)) :=
  Local.Sub.ofMem (fun z ↦ (Rotation.emptyPart (frameType 1 1)).Mem z)
    (fun f _ h ↦ (Rotation.emptyPart _).mem_map f h) fun a _ _ h ↦
      (Rotation.emptyPart _).mem_app (forgetLast.map a) h

/-- The diagram of one point. -/
abbrev pointDiagram : Local.Diagram 2 := (Functor.const _).obj Δ[0]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Constant representatives**: every theory of curves shares its component with one which on
the curves without points is a point. -/
theorem exists_constant_on_empty (hC : IsSymmetricMonoidalComplete C)
    (x : (mapSpace (forgetLast ⋙ fieldBord (frameType 1 1)) (Local.model C)) _⦋0⦌) :
    ∃ (x' : (mapSpace (forgetLast ⋙ fieldBord (frameType 1 1)) (Local.model C)) _⦋0⦌)
      (p : (mapSpace pointDiagram (Local.model C)) _⦋0⦌),
      (mapSpace.precomp emptyCurves.ι (Local.model C)).app (op ⦋0⦌) x' =
          (mapSpace.precomp (toPoint emptyCurves.toDiagram) (Local.model C)).app (op ⦋0⦌) p ∧
        SSet.π₀.mk x' = SSet.π₀.mk x := by
  have hZ := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have (X : Local.Diagram 2) : SSet.KanComplex (mapSpace X (Local.model C)) :=
    Canon.mapSpace.kanComplex hZ
  let P := mapSpace.precomp emptyCurves.ι (Local.model C)
  let q := mapSpace.precomp (toPoint emptyCurves.toDiagram) (Local.model C)
  have : Fibration P := Canon.mapSpace.fibration_precomp _ hZ
  have hq : HigherCat.IsWeakEquivalence q := (Bridge.isWeakEquivalence_iff _).1
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun d ↦ Rotation.isContractible_emptyPart (frameType 1 1) (forgetLast.obj d)) hZ)
  obtain ⟨c, hc⟩ := hq.bijective_mapπ₀.2 (SSet.π₀.mk (P.app (op ⦋0⦌) x))
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨x', hx', h⟩ := Canon.exists_vertex_over P x hc.symm
  exact ⟨x', p, hx', h⟩

/-- A theory of curves has a representative constant on the curves without points. -/
theorem exists_constantTheory_on_empty (hC : IsSymmetricMonoidalComplete C)
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌) :
    ∃ (u' : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)
      (p : (mapSpace pointDiagram (Local.model C)) _⦋0⦌),
      (mapSpace.precomp emptyCurves.ι (Local.model C)).app (op ⦋0⦌)
            ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) u') =
          (mapSpace.precomp (toPoint emptyCurves.toDiagram) (Local.model C)).app (op ⦋0⦌) p ∧
        SSet.π₀.mk u' = SSet.π₀.mk u := by
  let e := Bridge.coherentNatIso (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)
  obtain ⟨x', p, hp, hx⟩ := exists_constant_on_empty hC (e.hom.app (op ⦋0⦌) u)
  refine ⟨e.inv.app (op ⦋0⦌) x', p, ?_, ?_⟩
  · rw [← hp]
    exact congrArg _ (congrArg (fun f ↦ f.app (op ⦋0⦌) x') e.inv_hom_id)
  · have h := congrArg (SSet.mapπ₀ e.inv) hx
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    exact h.trans (congrArg SSet.π₀.mk (congrArg (fun f ↦ f.app (op ⦋0⦌) u) e.hom_inv_id))

end FusionFieldTheory.TwoDim
