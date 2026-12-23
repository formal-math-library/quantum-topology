import Canon.DerivedGeometry.DG.CoherentModules
import Canon.Lemmas.DerivedGeometry.DGModule.CoherentVertices
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.DGModule.PartPresheaves
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.PresheafPoints
import Canon.Lemmas.InfinityCat.RestrictedYoneda
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure
import Canon.Lemmas.InfinityCat.UniversalArrowFullPart
import Canon.Lemmas.LanglandsSpectral.SL.FullInclusionUniversal

/-!
# Ind-coherent sheaves represented by coherent modules

The presheaf of maps to a coherent module is an ind-coherent sheaf with the identity as a universal
point.  The maps from coherent modules to such a sheaf are the maps to the module.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.1.

## Main results

* `DerivedGeometry.representedSheaf`: the sheaf of the maps to a coherent module.
* `DerivedGeometry.homMk_comp_coherentEdge_eq_iff`: composites of maps of coherent modules.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open SimplicialCategory InfinityCat SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

open DGModule

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {P Q : SemifreeModule R.1.obj} (hP : P.toDGModule.IsCoherent) (hQ : Q.toDGModule.IsCoherent)

/-- The ind-coherent sheaf of the maps to a coherent module. -/
def representedSheaf : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(partPresheaves R (coherentModuleObjects R)).app _ (moduleObject R P),
    (vertex_mem_fullSubcomplex_iff_pred _ _).2 fun _ h _ =>
      h _ (isRepresentable_partPresheaves fun _ => hP)⟩

/-- **A coherent module represents the sheaf of the maps to it.** -/
theorem exists_isUniversalArrow_representedSheaf :
    ∃ η : SSet.Edge kanComplexNerve.point.{u} ((presheaves.toHom (representedSheaf hP).1).app _
        (opObjEquiv.symm (coherentVertex P hP))),
      IsUniversalArrow (presheaves.toHom (representedSheaf hP).1) η := by
  have := quasicategory_moduleCategory R
  have : Quasicategory (coherentModules R).op := JoyalHorn.quasicategory_op
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj).op := JoyalHorn.quasicategory_op
  have : Quasicategory kanComplexNerve.{u} := quasicategory_infinityCategoryOfSpaces
  let V : (semifreeModules R).Obj := P
  have hV : (moduleNerveIso R).inv.app _ (moduleObject R P) = CoherentNerve.vertexOf V :=
    moduleNerveIso_inv_app_moduleObject P
  have hF : presheaves.toHom (representedSheaf hP).1 = _ :=
    (congrArg (fun v => presheaves.toHom ((CoherentNerve.restrictedYoneda
      (partInclusion R (coherentModuleObjects R))).app _ v)) hV).trans
        (CoherentNerve.toHom_restrictedYoneda _ V)
  obtain ⟨e, he⟩ := CoherentNerve.exists_isUniversalArrow_mapsInto V
  have ha := congrArg opObjEquiv.symm hV
  rw [hF]
  exact ⟨e.ofEq rfl (congrArg _ ha.symm), IsUniversalArrow.comp_fullyFaithful
    (LanglandsSpectral.isFullyFaithful_of_isFullInclusion (isFullInclusion_partInclusion R _).op)
    (he.of_endpoints_eq rfl ha.symm _ rfl)⟩

/-- Every map of coherent modules is given by a chain map. -/
theorem exists_homMk_coherentEdge_eq (a : SSet.Edge (coherentVertex P hP) (coherentVertex Q hQ)) :
    ∃ c : homCycles P.toDGModule Q.toDGModule 0,
      HomotopyCategory.homMk (coherentEdge (x := coherentVertex P hP) (y := coherentVertex Q hQ)
        (chainMapEdge c)).toTruncated = HomotopyCategory.homMk a.toTruncated := by
  have := quasicategory_moduleCategory R
  have := faithful_mapHomotopyCategory_ι (coherentModuleObjects R)
  let I := mapHomotopyCategory ((truncation 2).map (coherentModulesIncl R))
  obtain ⟨c, hc⟩ := exists_homMk_chainMapEdge (P := P) (Q := Q)
    (I.map (HomotopyCategory.homMk a.toTruncated))
  exact ⟨c, I.map_injective hc⟩

/-- Maps to a coherent module given by chain maps have the same composite with a further chain map
exactly when the classes of the composites agree. -/
theorem homMk_comp_coherentEdge_eq_iff [Algebra ℚ k] {T : SemifreeModule R.1.obj}
    {x : (coherentModules R) _⦋0⦌} {φ φ' : SSet.Edge x (coherentVertex P hP)}
    {g g' : homCycles T.toDGModule P.toDGModule 0} (hφ : φ.edge.1 = (chainMapEdge g).edge)
    (hφ' : φ'.edge.1 = (chainMapEdge g').edge)
    (c : homCycles P.toDGModule Q.toDGModule 0) :
    HomotopyCategory.homMk φ.toTruncated ≫ HomotopyCategory.homMk
        (coherentEdge (x := coherentVertex P hP) (y := coherentVertex Q hQ)
          (chainMapEdge c)).toTruncated =
      HomotopyCategory.homMk φ'.toTruncated ≫ HomotopyCategory.homMk
        (coherentEdge (x := coherentVertex P hP) (y := coherentVertex Q hQ)
          (chainMapEdge c)).toTruncated ↔
      homComp (add_zero 0) (homClass c) (homClass g) =
        homComp (add_zero 0) (homClass c) (homClass g') := by
  have hx : x.1 = moduleObject R T := (congrArg Subtype.val φ.src_eq).symm.trans
    ((congrArg ((moduleCategory R).δ 1) hφ).trans (chainMapEdge (R := R) g).src_eq)
  have hT : T.toDGModule.IsCoherent :=
    (hx ▸ coherentModules_vertex_mem x : moduleObject R T ∈ coherentModuleObjects R) (0 : Fin 1)
  obtain rfl : x = coherentVertex T hT := Subtype.ext hx
  have := quasicategory_moduleCategory R
  have := faithful_mapHomotopyCategory_ι (coherentModuleObjects R)
  let I := mapHomotopyCategory ((truncation 2).map (coherentModulesIncl R))
  rw [homComp_homClass, homComp_homClass, ← homMk_chainMapEdge_eq_iff,
    ← homMk_chainMapEdge_comp, ← homMk_chainMapEdge_comp, ← I.map_injective.eq_iff, I.map_comp,
    I.map_comp,
    ← show φ.map (coherentModulesIncl R) = chainMapEdge (R := R) g from SSet.Edge.ext hφ,
    ← show φ'.map (coherentModulesIncl R) = chainMapEdge (R := R) g' from SSet.Edge.ext hφ']
  exact Iff.rfl

end DerivedGeometry
