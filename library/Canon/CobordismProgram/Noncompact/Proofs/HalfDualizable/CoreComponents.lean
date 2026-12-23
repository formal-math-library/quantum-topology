import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.ModelCaps
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.PartObjects

/-!
# The half dualizable objects fill path components

In a symmetric monoidal complete 2-fold Segal space, objects in one path component of the space
of objects are isomorphic in the homotopy category, so one is half dualizable when the other is.
Hence the space of half dualizable objects is a union of path components of the space of objects.

## Main results

* `CobordismProgram.Noncompact.isHalfDualizable_iff_of_π₀_eq`
* `CobordismProgram.Noncompact.mem_halfDualizableCore_iff_π₀_mk_mem`
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismGeneral.Values (revTarget isSymmetricMonoidalComplete_revTarget)
open CobordismLow CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismProgram.Noncompact

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)

include hC in
/-- Objects in one path component are isomorphic in the homotopy category of the truncation. -/
theorem nonempty_iso_toTruncObj_of_mem_component {x x' : (C.obj (1 : ℕ)).Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk x') :
    Nonempty ((hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x) : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) ≅
      hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x')) := by
  refine nonempty_iso_of_π₀_eq hC ((congrArg SSet.π₀.mk (cellPoint_toTruncObj x
    (toZero (DimensionTwo.DualPart.cellIndex 0 0)))).trans (Eq.trans ?_ (congrArg SSet.π₀.mk
      (cellPoint_toTruncObj x' (toZero (DimensionTwo.DualPart.cellIndex 0 0)))).symm))
  exact (SSet.mapπ₀_mk _ x).symm.trans ((congrArg (SSet.mapπ₀ _) h).trans (SSet.mapπ₀_mk _ x'))

/-- **Half dualizability only depends on the path component.** -/
theorem isHalfDualizable_iff_of_π₀_eq {x x' : (C.obj (1 : ℕ)).Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk x') :
    IsHalfDualizable hC x ↔ IsHalfDualizable hC x' := by
  obtain ⟨i⟩ := nonempty_iso_toTruncObj_of_mem_component hC h
  have hd : IsDualizable (isSymmetricMonoidal_truncationOne hC.1)
      (toTruncObj (C.obj (1 : ℕ)) x) ↔ IsDualizable (isSymmetricMonoidal_truncationOne hC.1)
        (toTruncObj (C.obj (1 : ℕ)) x') :=
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
    nonempty_hasRightDual_congr (C := hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) i
  refine (isHalfDualizable_iff_isDualizable_and_hasCap hC x).trans (Iff.trans ?_
    (isHalfDualizable_iff_isDualizable_and_hasCap hC x').symm)
  refine and_congr hd ?_
  have key : ∀ z z' : (C.obj (1 : ℕ)).Obj, SSet.π₀.mk z = SSet.π₀.mk z' →
      HasCap (isSymmetricMonoidalComplete_revTarget 1 hC)
        (hoCat.mk (toTruncObj (C.obj (1 : ℕ)) z)) →
      HasCap (isSymmetricMonoidalComplete_revTarget 1 hC)
        (hoCat.mk (toTruncObj (C.obj (1 : ℕ)) z')) := by
    intro z z' hz
    obtain ⟨j⟩ := nonempty_iso_toTruncObj_of_mem_component
      (C := (revTarget (1 : Fin 2)).obj C) (isSymmetricMonoidalComplete_revTarget 1 hC)
      (x := z) (x' := z') hz
    rw [← truncObj_revTarget z, ← truncObj_revTarget z']
    exact HasCap.congr j
  exact ⟨key x x' h, key x' x h.symm⟩

/-- **The space of half dualizable objects is the union of the path components of half
dualizable objects**: a simplex lies in it exactly when some vertex of it is half dualizable. -/
theorem mem_halfDualizableCore_iff_exists {Δ : SimplexCategoryᵒᵖ}
    (s : (C.obj (1 : ℕ)).core.obj Δ) :
    s ∈ (halfDualizableCore hC).obj Δ ↔
      ∃ v : ⦋0⦌ ⟶ Δ.unop, IsHalfDualizable hC ((C.obj (1 : ℕ)).core.map v.op s) := by
  refine ⟨fun h ↦ ⟨_, h (SimplexCategory.const ⦋0⦌ Δ.unop 0)⟩, fun ⟨v, hv⟩ w ↦ ?_⟩
  have hv' : ∀ u : ⦋0⦌ ⟶ Δ.unop,
      (C.obj (1 : ℕ)).core.map u.op s = vertex (K := (C.obj (1 : ℕ)).core) s (u.toOrderHom 0) :=
    fun u ↦ congrArg (fun t ↦ (C.obj (1 : ℕ)).core.map (Quiver.Hom.op t) s)
      (SimplexCategory.eq_const_of_zero u)
  rw [hv'] at hv ⊢
  exact (isHalfDualizable_iff_of_π₀_eq hC (π₀_mk_vertex_eq s _ _)).1 hv

/-- An object lies in the space of half dualizable objects exactly when its path component is
that of a half dualizable object. -/
theorem mem_halfDualizableCore_iff_π₀_mk_mem (x : (C.obj (1 : ℕ)).Obj) :
    x ∈ (halfDualizableCore hC).obj (op ⦋0⦌) ↔
      SSet.π₀.mk x ∈ SSet.π₀.mk '' {x' | IsHalfDualizable hC x'} := by
  refine ⟨fun h ↦ ⟨x, ?_, rfl⟩, fun ⟨x', hx', he⟩ v ↦ ?_⟩
  · exact (congrArg (IsHalfDualizable hC)
      (ConcreteCategory.congr_hom ((C.obj (1 : ℕ)).core.map_id (op ⦋0⦌)) x)).mp (h (𝟙 ⦋0⦌))
  · rw [Subsingleton.elim v (𝟙 ⦋0⦌)]
    exact Eq.mpr (congrArg (IsHalfDualizable hC)
      (ConcreteCategory.congr_hom ((C.obj (1 : ℕ)).core.map_id (op ⦋0⦌)) x))
        ((isHalfDualizable_iff_of_π₀_eq hC he).1 hx' : IsHalfDualizable hC x)

end CobordismProgram.Noncompact
