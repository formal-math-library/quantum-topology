import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DegreeSign
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.DerivedGeometry.DGModule.FacelessForms

/-!
# The edges between semifree algebras

Every edge of the infinity-category of semifree algebras between two algebras is the edge of a
map of dg algebras.

## Main results

* `DerivedGeometry.exists_comp_constants_eq`: maps into the forms on the point.
* `DerivedGeometry.exists_algebraEdge_eq`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map into the forms on the point is a map followed by the constants. -/
theorem exists_comp_constants_eq {A B : CommDGAlgCat.{u} k}
    (h : A ⟶ (tensorForms B).obj (op ⦋0⦌)) :
    ∃ ψ : A ⟶ B, ψ ≫ constants B (op ⦋0⦌) = h := by
  let c := constants B (op ⦋0⦌)
  let E : B.obj.carrier ≃ₐ[k] ((tensorForms B).obj (op ⦋0⦌)).obj.carrier :=
    AlgEquiv.ofBijective c.hom.toAlgHom (DGModule.constIncl_zero_bijective (R := B))
  have hE : ∀ y, c.hom.toAlgHom (E.symm y) = y := fun y => E.apply_symm_apply y
  refine ⟨ObjectProperty.homMk
    { toAlgHom := E.symm.toAlgHom.comp h.hom.toAlgHom
      map_mem := fun {j x} hx => ?_
      map_d := fun x => E.injective ?_ }, ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext
        (AlgHom.ext fun a => hE _))⟩
  · have hy : (DirectSum.decompose B.obj.deg (E.symm (h.hom.toAlgHom x)) j).1 =
        E.symm (h.hom.toAlgHom x) := by
      refine E.injective ?_
      show c.hom.toAlgHom _ = c.hom.toAlgHom _
      rw [CommDGAlgCat.map_decompose c, hE,
        DirectSum.decompose_of_mem_same _ (h.hom.map_mem hx)]
    exact hy ▸ (DirectSum.decompose B.obj.deg (E.symm (h.hom.toAlgHom x)) j).2
  · show c.hom.toAlgHom (E.symm (h.hom.toAlgHom (A.obj.d x))) =
      c.hom.toAlgHom (B.obj.d (E.symm (h.hom.toAlgHom x)))
    rw [hE, c.hom.map_d, hE, h.hom.map_d]

/-- An edge between semifree algebras is the edge of a map of dg algebras. -/
theorem exists_algebraEdge_eq {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (e : Edge (algebraVertex R) (algebraVertex S)) :
    ∃ φ : R.1 ⟶ S.1, (algebraEdge φ).edge = e.edge := by
  obtain ⟨X, Y, g, hg⟩ : ∃ (X Y : (semifreeAlgebras k).Obj) (g : X ⟶ Y),
      e.edge = (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ g) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ _⟩
  obtain rfl : X = R := by
    have h := congrArg ((DGAlgebra k).δ 1) hg
    rw [e.src_eq] at h
    exact (congrArg (fun v : (DGAlgebra k) _⦋0⦌ => (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 1))) (semifreeAlgebras k).Obj from v).obj ⟨⟨0⟩⟩) h).symm
  obtain rfl : Y = S := by
    have h := congrArg ((DGAlgebra k).δ 0) hg
    rw [e.tgt_eq] at h
    exact (congrArg (fun v : (DGAlgebra k) _⦋0⦌ => (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 1))) (semifreeAlgebras k).Obj from v).obj ⟨⟨0⟩⟩) h).symm
  obtain ⟨φ, hφ⟩ := exists_comp_constants_eq
    (mapsUnderFormsEquiv X.1 Y.1 (op ⦋0⦌) (homEquiv' X Y g))
  obtain rfl : homOfMap φ = g := (homEquiv' X Y).injective
    ((mapsUnderFormsEquiv X.1 Y.1 (op ⦋0⦌)).injective
      ((mapsUnderFormsEquiv_homOfMap φ).trans hφ))
  exact ⟨φ, hg.symm⟩

end DerivedGeometry
