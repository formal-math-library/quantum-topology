import Canon.DerivedGeometry.DG.ConstantForms
import Canon.DerivedGeometry.DG.HomComplex

/-!
# Semifree modules and their chain maps in the infinity-category of modules

A semifree module over `R` is an object of the infinity-category of modules over `R`, and a chain
map of degree zero between two of them an edge: the map extended to all levels of the forms.

## Main definitions

* `DerivedGeometry.moduleObject R P`: a semifree module as an object of the modules over `R`;
* `DerivedGeometry.chainMapEdge g`: the edge of a chain map of degree zero.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

variable (R) in
/-- A semifree module over `R`, as an object of the infinity-category of modules over `R`.

See more: standard textbooks
Convention: the object is the family of base changes of the module to the polynomial forms. -/
noncomputable def moduleObject (P : SemifreeModule R.1.obj) : (moduleCategory R) _⦋0⦌ :=
  ⟨⟨tupleVertex ⟨R, FinPtd.of 1, fun _ => P⟩,
      (tupleVertex_mem ⟨R, FinPtd.of 1, fun _ => P⟩ rfl).1⟩,
    (tupleVertex_mem ⟨R, FinPtd.of 1, fun _ => P⟩ rfl).2⟩

variable {P Q : SemifreeModule R.1.obj}

/-- A chain map of degree zero, as a map of one-module tuples. -/
noncomputable def chainMapHom (g : DGModule.homCycles P.toDGModule Q.toDGModule 0) :
    (⟨FinPtd.of 1, fun _ => P⟩ : SemifreeOperators R.1) ⟶ ⟨FinPtd.of 1, fun _ => Q⟩ :=
  ⟨{ algHom := 𝟙 R.1
     indexHom := 𝟙 _
     maps := fun j => MultilinearMap.ofSemilinear (𝟙 R.1 : R.1 ⟶ R.1).hom _ j
       (ModuleTuple.fibre_id j) _ g.1
       (fun {n u} h => by
         have := g.2.1.1 h
         rwa [add_zero] at this)
       (fun r (u : P.toDGModule.carrier) => by
         show g.1 (r • u) = r • g.1 u
         induction r using DirectSum.Decomposition.inductionOn R.1.obj.deg with
         | zero => rw [zero_smul, zero_smul, map_zero]
         | add a b ha hb => rw [add_smul, add_smul, map_add, ha, hb]
         | @homogeneous e a => rw [g.2.1.2 a.2 u, zero_mul, Int.negOnePow_zero, Units.val_one,
             one_smul])
       (fun u => by
         have h : Q.toDGModule.d (g.1 u) - ((0 : ℤ).negOnePow : ℤ) • g.1 (P.toDGModule.d u) = 0 :=
           DFunLike.congr_fun g.2.2 u
         rw [Int.negOnePow_zero, Units.val_one, one_smul, sub_eq_zero] at h
         exact h.symm) }, rfl⟩

/-- The edge of a chain map lies over the set with one element. -/
lemma constantForms_chainMapHom_mem (g : DGModule.homCycles P.toDGModule Q.toDGModule 0) :
    (constantForms R).app (op ⦋1⦌) (ComposableArrows.mk₁ (chainMapHom g)) ∈
      (underlying (modProj (algebraVertex R))).obj (op ⦋1⦌) := by
  show (moduleFamilyToNFin k).app (op ⦋1⦌)
      ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (chainMapHom g) ⋙ constantFormsFunctor R)) ∈
    (SSet.Subcomplex.ofSimplex (NFin.pt.{u + 1} 1)).obj (op ⦋1⦌)
  rw [show (moduleFamilyToNFin k).app (op ⦋1⦌)
      ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (chainMapHom g) ⋙ constantFormsFunctor R)) =
      NFin.{u + 1}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (NFin.pt 1) from ?_]
  · exact ⟨(SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op, rfl⟩
  refine (CoherentNerve.toNerveApp_ofOrderFunctor _ 1 _).trans ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact (levelExtension_indexHom (chainMapHom g) _).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A chain map of degree zero between semifree modules, as an edge of the infinity-category of
modules: its extensions to the forms on all simplices.

See more: standard textbooks
Convention: the extensions are those that commute with `m ↦ m ⊗ 1`. -/
noncomputable def chainMapEdge (g : DGModule.homCycles P.toDGModule Q.toDGModule 0) :
    SSet.Edge (moduleObject R P) (moduleObject R Q) :=
  SSet.Edge.mk ⟨(constantForms R).app (op ⦋1⦌) (ComposableArrows.mk₁ (chainMapHom g)),
      constantForms_chainMapHom_mem g⟩
    (Subtype.ext (Subtype.ext (by
      refine (congrArg Subtype.val ((constantForms R).naturality_apply
        (SimplexCategory.δ (1 : Fin 2)).op (ComposableArrows.mk₁ (chainMapHom g))).symm).trans ?_
      exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl))))
    (Subtype.ext (Subtype.ext (by
      refine (congrArg Subtype.val ((constantForms R).naturality_apply
        (SimplexCategory.δ (0 : Fin 2)).op (ComposableArrows.mk₁ (chainMapHom g))).symm).trans ?_
      exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl))))

end DerivedGeometry
