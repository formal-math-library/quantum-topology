import Canon.DerivedGeometry.QCoh
import Canon.InfinityCat.UnitAndTensor
import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionSections
import Canon.Lemmas.DerivedGeometry.DeRhamLine.UnitTuple
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylStructureSheaf
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.UnitVertexObject

/-!
# The unit of the sheaves that restrict to connections

The nullary map to `k[x]` with `d/dx` is a coCartesian edge of the sections over the points of
finite type.  So where restriction to these points is an equivalence, a family of sheaves that
restricts to the tuples of connections sends `k[x]` with `d/dx` to a unit vertex, and complexes
over the Weyl algebra that extend it send the structure sheaf to a unit object.

## Main results

* `DerivedGeometry.DeRhamLine.isCoCartesianEdge_connectionSections_unitHom`;
* `DerivedGeometry.DeRhamLine.isUnitVertex_unitTuple`;
* `DerivedGeometry.DeRhamLine.exists_isUnitObject_structureSheaf`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

open DerivedGeometry.Prestack

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] [CharZero k]

/-- **The nullary map is a coCartesian edge of the sections.** -/
theorem isCoCartesianEdge_connectionSections_unitHom :
    IsCoCartesianEdge (coCartesianSectionsProj (moduleFamilyProj k)
        (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
      ((connectionSections k).app (op ⦋1⦌) (ComposableArrows.mk₁ (unitHom k))) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  refine (isCoCartesianFibration_moduleFamilyProj (k := k)).isCoCartesianEdge_familiesProj _
    fun v => ?_
  let v' : ComposableArrows (finitePoints k).FullSubcategory 0 := v
  have h : (familiesMap (moduleFamilyProj k) (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})).app
      (op ⦋1⦌) ((nerve (finitePoints k).FullSubcategory).σ 0 v,
        (connectionSections k).app (op ⦋1⦌) (ComposableArrows.mk₁ (unitHom k))) =
      (connectionFamily k).app (op ⦋1⦌) (ComposableArrows.mk₁
        (X₀ := ((v'.obj 0).obj, emptyTuple k)) (X₁ := ((v'.obj 0).obj, unitTuple k))
        (𝟙 _, unitHom k)) := by
    have e := congrArg (fun φ : nerve (finitePoints k).FullSubcategory ⊗
        nerve (ConnectionTuples (lineDerivation k)) ⟶ moduleFamily k => φ.app (op ⦋1⦌)
          ((nerve (finitePoints k).FullSubcategory).σ 0 v, ComposableArrows.mk₁ (unitHom k)))
      ((MonoidalClosed.uncurry_natural_left (connectionSections k) _).symm.trans
        (uncurry_connectionSections k))
    refine e.trans (congrArg ((connectionFamily k).app (op ⦋1⦌)) ?_)
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Prod.ext (congrArg (finitePoints k).ι.map (v'.map_id 0)) rfl
  rw [h]
  exact isCoCartesianEdge_connectionFamily_unitHom _

/-- **`k[x]` with `d/dx` goes to a unit vertex.** -/
theorem isUnitVertex_unitTuple {Y : Prestack k}
    (res : (QCohTensor Y : SSet.{u + 1}) ⟶
      coCartesianSections (moduleFamilyProj k) (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
    (hresp : res ≫ coCartesianSectionsProj (moduleFamilyProj k)
      (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}) = qcohProj Y)
    (hre : InfinityCat.IsEquivalence res)
    (Λ : nerve (ConnectionTuples (lineDerivation k)) ⟶ QCohTensor Y)
    (hΛ : Λ ≫ qcohProj Y = ConnectionTuples.toNFin (lineDerivation k))
    (hΛres : AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
      (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})) (Λ ≫ res) (connectionSections k)) :
    IsUnitVertex (qcohProj Y) (Λ.app (op ⦋0⦌) (ComposableArrows.mk₀ (unitTuple k))) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  have hfam := hq.isCoCartesianFibration_familiesProj
    (g := finitePointsMap k ▷ InfinityCat.NFin.{u + 1})
  obtain ⟨hQ, hS, -⟩ := id hre
  have hp : IsCoCartesianFibration (qcohProj Y) := hq.isCoCartesianFibration_familiesProj
  have hover := InfinityCat.IsEquivalence.isEquivalenceOver hre hp hfam hresp
  refine ⟨Λ.app (op ⦋1⦌) (ComposableArrows.mk₁ (unitHom k)), ?_, ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΛ _) _).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact hover.isCoCartesianEdge_of_app hp
      ((hΛres.isCoCartesianEdge_app_iff hfam _).2 isCoCartesianEdge_connectionSections_unitHom)
  · refine (SSet.δ_naturality_apply Λ 0 _).symm.trans ?_
    exact congrArg (Λ.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- **The structure sheaf is a unit object.** -/
theorem exists_isUnitObject_structureSheaf {Y : Prestack k}
    (Λ : nerve (ConnectionTuples (lineDerivation k)) ⟶ QCohTensor Y)
    (hΛ : IsUnitVertex (qcohProj Y) (Λ.app (op ⦋0⦌) (ComposableArrows.mk₀ (unitTuple k))))
    (L : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶ QCoh Y)
    (hL : AreNaturallyEquivalentOver (qcohProj Y) (nerveMap (toWeylComplex k) ≫ L ≫ (QCoh Y).ι)
      (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ Λ)) :
    ∃ h, SymmetricMonoidalInfinityCategory.IsUnitObject ⟨_, qcohProj Y, h⟩
      (L.app _ (ComposableArrows.mk₀
        ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
          (AffineDModule.structureSheaf k (Fin 1))))) := by
  let M := ConnectionModule.unit (lineDerivation k)
  have hG : IsUnitVertex (qcohProj Y)
      ((nerveMap (ConnectionModule.single (lineDerivation k)) ≫ Λ).app (op ⦋0⦌)
        (ComposableArrows.mk₀ M)) := by
    refine cast (congrArg (IsUnitVertex (qcohProj Y)) ?_) hΛ
    exact congrArg (Λ.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hF := IsUnitVertex.of_areNaturallyEquivalentOver hL hG
  obtain ⟨i⟩ := nonempty_toWeylComplex_unit_iso k
  have hx : (nerveMap (toWeylComplex k)).app (op ⦋0⦌) (ComposableArrows.mk₀ M) =
      ComposableArrows.mk₀ ((toWeylComplex k).obj M) := ComposableArrows.ext₀ rfl
  have hF' : IsUnitVertex (qcohProj Y)
      (L.app (op ⦋0⦌) (ComposableArrows.mk₀ ((toWeylComplex k).obj M))).1 := by
    rw [← hx]
    exact hF
  have hi : InfinityCat.IsInvertibleEdge (nerve.edgeMk i.inv) :=
    ⟨nerve.edgeMk i.hom, nerve.edgeMk i.hom,
      by rw [← nerve.edgeMk_id]; exact (nerve.nonempty_compStruct_iff _ _ _).2 i.inv_hom_id,
      by rw [← nerve.edgeMk_id]; exact (nerve.nonempty_compStruct_iff _ _ _).2 i.hom_inv_id⟩
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hs := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y
  exact ⟨hs, (hF'.of_isInvertibleEdge hL.1 (hi.map L)).isUnitObject hs⟩

end DerivedGeometry.DeRhamLine
