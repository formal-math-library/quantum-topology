import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualizablePart

/-!
# The part of a 2-fold Segal space on its objects with duals

The points of a symmetric monoidal complete 2-fold Segal space whose vertices have dualizable
images in its truncation form such a space again, in whose truncation every object has a dual.
Unlike in the largest part with duals no adjoint of a 1-morphism is asked, as the theories of
noncompact bordisms need.

## Main results

* `CobordismProgram.Noncompact.mem_dualizableObjects_one`: over one label the objects are those
  dualizable in the truncation.
* `CobordismProgram.Noncompact.exists_dualObjectsPart`: the part on the dualizable objects.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow.DualLink
open CobordismLow CobordismLow.DimensionTwo.DualPart
open HigherCat.NUpleSimplicialSpace (truncation objMap)

namespace CobordismProgram.Noncompact

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Over one label an object is among the dualizable objects when its image in the truncation is
dualizable. -/
theorem mem_dualizableObjects_one (hC : IsSymmetricMonoidalComplete C)
    (t : (C.obj (1 : ℕ)).Obj) :
    t ∈ dualizableObjects hC (1 : ℕ) ↔
      IsDualizable (Slices.isSymmetricMonoidalComplete_truncation hC).1 (truncObj t) := by
  refine ⟨fun h ↦ ?_, fun h g ↦ isDualizable_objMap_of_segalMorphism _ (fun β ↦ ?_) g⟩
  · have h' := h (@CategoryStruct.id SegalGamma _ (1 : ℕ))
    rw [(C ⋙ truncation 1 1).map_id] at h'
    exact h'
  · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) β 0
    rw [show SegalGamma.segalMorphism 1 0 = @CategoryStruct.id SegalGamma _ (1 : ℕ) by
      exact SegalGamma.hom_ext (by decide),
      (C ⋙ truncation 1 1).map_id]
    exact h

/-- The dualizable objects are a union of components. -/
theorem mem_dualizableObjects_congr (hC : IsSymmetricMonoidalComplete C) {m : SegalGamma}
    {x y : (C.obj m).Obj} (h : SSet.π₀.mk x = SSet.π₀.mk y)
    (hx : x ∈ dualizableObjects hC m) : y ∈ dualizableObjects hC m := fun g ↦
  (nonempty_hasRightDual_hoSymmMonoidal_iff (Slices.isSymmetricMonoidalComplete_truncation hC).1
    (π₀_mk_app_eq ((C.map g).app (op truncIndex))
      (π₀_mk_app_eq ((C.obj m).map (toZero truncIndex).op) h))).1 (hx g)

/-- **The part on the objects with duals.** It is symmetric monoidal and complete, every object
of its truncation is dualizable, and its points are those whose vertices are dualizable. -/
theorem exists_dualObjectsPart (hC : IsSymmetricMonoidalComplete C) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (ι : D ⟶ C),
      (∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
        ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
          ∀ v : zeroIndex 2 ⟶ K.unop,
            ((C.obj m).map v.op).app (op ⦋0⦌) z ∈ dualizableObjects hC m) ∧
      IsSymmetricMonoidalComplete D ∧ HasDuals (D ⋙ truncation 1 1) := by
  have hE := Slices.isSymmetricMonoidalComplete_truncation hC
  obtain ⟨D, ι, hι, hD⟩ := exists_objectPart hC (dualizableObjects hC)
    (fun _ _ _ h hx ↦ mem_dualizableObjects_congr hC h hx)
    (fun {m m'} g t ht g' ↦ by
      have h := ht (g ≫ g')
      rw [(C ⋙ truncation 1 1).map_comp] at h
      exact Eq.mp (congrArg (fun x ↦ IsDualizable hE.1
        (objMap ((C ⋙ truncation 1 1).map g') x)) (truncObj_natural (C.map g) t)) h)
    (fun m t ht g ↦ isDualizable_objMap_of_segalMorphism hE.1 (fun β ↦ by
      have h := ht β (𝟙 _)
      rw [(C ⋙ truncation 1 1).map_id] at h
      exact Eq.mpr (congrArg (IsDualizable hE.1)
        (truncObj_natural (C.map (SegalGamma.segalMorphism m β)) t)) h) g)
  refine ⟨D, ι, hι, hD, ?_, fun j hj hj' ↦ absurd hj' (by omega)⟩
  have h := admitsAdjoints_delooping hC hD ι hι
  unfold AdmitsAdjoints at h ⊢
  rwa [Slices.cells_one_truncation]

/-- The objects of the part over one label are those dualizable in the truncation. -/
theorem mem_range_objects_iff (hC : IsSymmetricMonoidalComplete C)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {ι : D ⟶ C}
    (hι : ∀ m K, ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
      ∀ v : zeroIndex 2 ⟶ K.unop,
        ((C.obj m).map v.op).app (op ⦋0⦌) z ∈ dualizableObjects hC m)
    (x : (C.obj (1 : ℕ)).Obj) :
    x ∈ Set.range (((ι.app (1 : ℕ)).app (op (zeroIndex 2))).app (op ⦋0⦌)) ↔
      IsDualizable (Slices.isSymmetricMonoidalComplete_truncation hC).1 (truncObj x) := by
  rw [hι (1 : ℕ) (op (zeroIndex 2)) x, ← mem_dualizableObjects_one hC x]
  refine ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
  · have h' := h (𝟙 _)
    rw [op_id, CategoryTheory.Functor.map_id] at h'
    exact h'
  · rw [show v = 𝟙 (zeroIndex 2) from funext fun _ ↦ Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id]
    exact h

end CobordismProgram.Noncompact
