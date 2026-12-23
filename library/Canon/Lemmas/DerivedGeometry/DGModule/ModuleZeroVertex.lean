import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.DGModule.MappingEquiv
import Canon.Lemmas.InfinityCat.CoherentNerveZero
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.StableIso

/-!
# The module without generators and null homotopic maps

Over a semifree algebra the free module on no generators is a zero object of the infinity-category
of modules, and the class of a chain map factors through a zero object exactly when the map is
null homotopic.

## Main results

* `DerivedGeometry.isZeroVertex_moduleObject_of_isEmpty`;
* `DerivedGeometry.exists_factor_zeroVertex_iff`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet InfinityCat

namespace DerivedGeometry

open DGModule (levelMod homClass homCycles comp_mem_homCycles)

/-- A semifree module without generators is a zero object of the modules. -/
theorem isZeroVertex_moduleObject_of_isEmpty {k : Type u} [CommRing k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (Z : SemifreeModule R.1.obj) [IsEmpty Z.basis] :
    IsZeroVertex (moduleCategory R) (moduleObject R Z) := by
  have := quasicategory_moduleCategory R
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    quasicategory_of_iso (moduleNerveIso R).symm
  have h : IsZeroVertex (SimplicialNerve (semifreeModules R).Obj)
      (CoherentNerve.vertexOf (C := (semifreeModules R).Obj) Z) :=
    CoherentNerve.isZeroVertex_of_unique (C := (semifreeModules R).Obj) (m := Z)
      (fun y d => {
        default := (toMapSimplex_surjective 0).choose
        uniq := fun _ => toMapSimplex_injective
          ((levelMod (Z : SemifreeModule R.1.obj) d).hom_ext fun i =>
            isEmptyElim (α := Z.basis) i) })
      (fun y d => {
        default := (toMapSimplex_surjective 0).choose
        uniq := fun _ => toMapSimplex_injective
          ((levelMod (y : SemifreeModule R.1.obj) d).hom_ext fun _ =>
            Finsupp.ext fun i => isEmptyElim (α := Z.basis) i) })
      _ rfl
  exact (toModuleCategory_vertexOf (R := R) Z) ▸ isZeroVertex_app_iso (moduleNerveIso R) h

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The class of a chain map of degree zero factors through a zero object exactly when the map is
null homotopic. -/
theorem exists_factor_zeroVertex_iff (z : (moduleCategory R) _⦋0⦌) (hz : SSet.IsZeroVertex (moduleCategory R) z)
    {P Q : SemifreeModule R.1.obj} (c : homCycles P.toDGModule Q.toDGModule 0) :
    (∃ (a : hoObj (moduleObject R P) ⟶ hoObj z) (b : hoObj z ⟶ hoObj (moduleObject R Q)),
      SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) c).toTruncated = a ≫ b) ↔ homClass c = 0 := by
  have := quasicategory_moduleCategory R
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.sigma fun i : PEmpty.{u + 1} => (i.elim : SemifreeModule R.1.obj)
  have : IsEmpty Z.basis := ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  have hZ : SSet.IsZeroVertex (moduleCategory R) (moduleObject R Z) :=
    isZeroVertex_moduleObject_of_isEmpty Z
  let u := (isZero_hoObj hz).iso (isZero_hoObj hZ)
  have h0 : ∀ (a : hoObj (moduleObject R P) ⟶ hoObj (moduleObject R Z))
      (b : hoObj (moduleObject R Z) ⟶ hoObj (moduleObject R Q)),
      a ≫ b = SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R)
        (0 : homCycles P.toDGModule Q.toDGModule 0)).toTruncated := fun a b => by
    obtain ⟨a, rfl⟩ := exists_homMk_chainMapEdge a
    obtain ⟨b, rfl⟩ := exists_homMk_chainMapEdge b
    refine (homMk_chainMapEdge_comp a b).trans (congrArg (fun d => SSet.Truncated.HomotopyCategory.homMk
      (chainMapEdge (R := R) d).toTruncated) (Subtype.ext (AddMonoidHom.ext fun x => ?_)))
    show b.1 (a.1 x) = 0
    rw [show a.1 x = 0 from Finsupp.ext fun i => isEmptyElim (α := Z.basis) i]
    exact map_zero _
  constructor
  · rintro ⟨a, b, hab⟩
    refine (homMk_chainMapEdge_eq_iff.1 ?_).trans (QuotientAddGroup.mk_zero _)
    rw [hab, ← Category.comp_id a, ← u.hom_inv_id, Category.assoc, Category.assoc,
      ← Category.assoc]
    exact h0 _ _
  · intro hc
    let a : hoObj (moduleObject R P) ⟶ hoObj (moduleObject R Z) :=
      SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) 0).toTruncated
    let b : hoObj (moduleObject R Z) ⟶ hoObj (moduleObject R Q) :=
      SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) 0).toTruncated
    refine ⟨a ≫ u.inv, u.hom ≫ b, ?_⟩
    rw [Category.assoc, ← Category.assoc u.inv, u.inv_hom_id, Category.id_comp, h0]
    exact homMk_chainMapEdge_eq_iff.2 (hc.trans (QuotientAddGroup.mk_zero _).symm)

end DerivedGeometry
