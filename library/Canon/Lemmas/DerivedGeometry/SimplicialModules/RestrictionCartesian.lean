import Canon.Lemmas.DerivedGeometry.SimplicialModules.FamilyTransport
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.BaseIso
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianLifts
import Canon.Lemmas.InfinityCat.PrLDuality.CocontinuousTerminalArrows
import Canon.Lemmas.InfinityCat.RelativeLocalization.CartesianCounit
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Restriction gives Cartesian edges of the family of modules

Along a map of simplicial algebras the map from the resolution of a restricted complex to the
tuple goes to a Cartesian edge of the family of modules: transport has a derived right adjoint
and this map is a coCartesian arrow followed by the derived counit.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.isCartesianEdge_restrictCounit`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization CobordismGeneral.Localisation SimplicialDifferential

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] {A B : SimplicialObject (CommAlgCat.{u} k)}

/-- **The map from the resolution of a restricted complex gives a Cartesian edge.** -/
theorem isCartesianEdge_restrictCounit (φ : A ⟶ B) (Y : (base k).Fiber (singleBase B)) :
    SSet.IsCartesianEdge (simplicialModuleFamilyProj k)
      ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app _
        (ComposableArrows.mk₁ (restrictCounit φ Y))) := by
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  let hp := fun (X : SimplicialModuleTuple k) {i} (f : (base k).obj X ⟶ i) =>
    X.exists_isStronglyCocartesian f
  have hW := isStableVertical_verticalQuasiIso k
  obtain ⟨hr, -⟩ := exists_toBase_fibre_localizations hp hW (nerveBase k) (proj k)
    (nerveMap_base_comp k) (quasiIsoEdges k) (nerveEdges_verticalQuasiIso_iff k)
  let L := relativeLocalization.unit (proj k) (quasiIsoEdges k)
  let q : simplicialModuleFamily k ⟶
      nerve (SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}) :=
    simplicialModuleFamilyProj k ≫ inv (nerveBase k)
  have hLp : L ≫ simplicialModuleFamilyProj k = proj k :=
    (Category.assoc _ _ _).trans
      ((congrArg _ (relativeLocalizationData (proj k) (quasiIsoEdges k)).fac).trans
        (Limits.pushout.inl_desc _ _ _))
  have hLq : L ≫ q = nerveMap (base k) := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ inv (nerveBase k))
      (hLp.trans (nerveMap_base_comp k).symm)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (IsIso.hom_inv_id (nerveBase k))).trans (Category.comp_id _))))
  have : Quasicategory
      ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1}) :=
    quasicategory_of_iso (asIso (nerveBase k))
  have : InnerFibration (relativeLocalization.toBase (proj k) (quasiIsoEdges k)) := hr.1
  have : Quasicategory (relativeLocalization (proj k) (quasiIsoEdges k)) :=
    quasicategory_of_innerFibration (relativeLocalization.toBase (proj k) (quasiIsoEdges k))
  have : Quasicategory (simplicialModuleFamily k) := this
  have hL : IsLocalizationAt (nerveEdges (verticalQuasiIso k)) L := by
    rw [show nerveEdges (verticalQuasiIso k) = verticalClass (proj k) (quasiIsoEdges k) from
      funext fun x => propext (nerveEdges_verticalQuasiIso_iff k x)]
    exact isLocalizationAt_relativeLocalization_unit (proj k) (quasiIsoEdges k)
  have hq : IsCoCartesianFibration q :=
    (exists_fibre_localization (E := simplicialModuleFamily k) hp hW hLq hL).1
  have := hq.1
  -- a Cartesian edge over the map, from the derived right adjoint of transport
  have he : ∃ e, (simplicialModuleFamily k).δ 0 e = L.app (op ⦋0⦌) (nerveEquiv.symm Y.1) ∧
      q.app (op ⦋1⦌) e =
        (nerve.edgeMk.{u, u + 1} (C := SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1})
          (pushBase φ)).edge ∧ SSet.IsCartesianEdge q e := by
    let s : (nerve (SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}) : SSet.{u + 1}) _⦋0⦌ :=
      nerveEquiv.symm (singleBase A)
    let t : (nerve (SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}) : SSet.{u + 1}) _⦋0⦌ :=
      nerveEquiv.symm (singleBase B)
    let DA : SSet.QCat.{u + 1} := ⟨(fibre q s : SSet.{u + 1}), quasicategory_fibre q s⟩
    let DB : SSet.QCat.{u + 1} := ⟨(fibre q t : SSet.{u + 1}), quasicategory_fibre q t⟩
    have : Quasicategory (fibre q t : SSet.{u + 1}) := DB.property
    let i : nerveQCat ((base k).Fiber (singleBase A)) ⟶ DA :=
      ObjectProperty.homMk (fibreLift hLq (singleBase A))
    let j : nerveQCat ((base k).Fiber (singleBase B)) ⟶ DB :=
      ObjectProperty.homMk (fibreLift hLq (singleBase B))
    have hi := isLocalizationAt_fibreLift hp hW hLq hL (singleBase A)
    have hj := isLocalizationAt_fibreLift hp hW hLq hL (singleBase B)
    let f : Edge s t :=
      nerve.edgeMk.{u, u + 1} (C := SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1})
        (pushBase φ)
    obtain ⟨T, hT⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq f
    let T' : DA ⟶ DB := ObjectProperty.homMk T
    obtain ⟨G, R, hG, -, ⟨adj⟩⟩ := exists_adjunction_pushFunctor φ (i := i) (j := j) hi hj
    have hT' : AreNaturallyEquivalent (i.hom ≫ T) (nerveMap (pushFunctor φ) ≫ j.hom) :=
      IsAssociatedFunctor.areNaturallyEquivalent_nerveMap_comp.{u, u + 1}
        (a := 𝟭 ((base k).Fiber (singleBase A))) (b := pushFunctor φ) (η := pushUnit φ) hq (𝟙 _)
        (hLq.trans (Category.comp_id _).symm)
        (fun θ hθ => isCoCartesianEdge_app_mk₁ hp hW hLq hL θ hθ)
        (fun X => isStronglyCocartesian_pushLift φ X) rfl (fibreLift_ι hLq _) (fibreLift_ι hLq _)
        hT
    have hGT : AreNaturallyEquivalent G.hom T :=
      areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hi DB.property
        (natEquiv_trans (natEquiv_of_areNaturallyEquivalent hG)
          (natEquiv_symm (natEquiv_of_areNaturallyEquivalent hT'))))
    obtain ⟨e⟩ := nonempty_iso_of_areNaturallyEquivalent (f := G) (g := T') hGT
    obtain ⟨b⟩ := (Adjunction.nonempty_iff_bicategory G R).1 ⟨adj⟩
    obtain ⟨adj'⟩ := (Adjunction.nonempty_iff_bicategory T' R).2 (b.nonempty_of_isoLeft e)
    obtain ⟨a, ha₀, haq, ha⟩ := exists_isCartesianEdge_of_hasTerminalArrows hq f hT
      (hasTerminalArrows_of_isStronglyFinal adj'.exists_isStronglyFinal_overObjects)
      (L.app (op ⦋0⦌) (nerveEquiv.symm Y.1))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hLq (op ⦋0⦌)) _).trans
        (ComposableArrows.ext₀ Y.2))
    exact ⟨a, ha₀, haq, ha⟩
  have key := isCartesianEdge_app_mk₁_of_zigzag hp hW hLq hL (φ := pushBase φ) (pushFunctor φ)
    (restrictTuple φ) (pushUnit φ) (fun X => isStronglyCocartesian_pushLift φ X)
    (fun _ _ _ hg => verticalQuasiIso_restrictTuple_map φ hg)
    (R₀ := fibreComplex A ⋙ fibreResolution A)
    { app := tupleCounit, naturality := fun _ _ g => tupleCounit_naturality g }
    (fun X => (verticalQuasiIso_iff_fibreComplex (tupleCounit X)).2 (by
      rw [fibreComplex_map_tupleCounit]
      exact quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit _)))
    (pushResolved φ) (pushCounit φ) (pushFunctor_map_pushResolved_comp φ) Y
    (by
      change verticalQuasiIso k ((pushResolved φ).app ((restrictTuple φ).obj Y) ≫
        (restrictTuple φ).map (pushCounitApp φ Y)).1
      rw [pushResolved_comp_restrictTuple_map]
      exact verticalQuasiIso_fibreResolution_map (quasiIso_le_totalQuasiIsos _
        (quasiIso_resolutionCounit ((restrictComplex φ).obj ((fibreComplex B).obj Y)))))
    he
  have key' := isCartesianEdge_comp_iso (q := q) (nerveBase k) key
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at key'
  rw [← pushLift_comp_pushCounitApp]
  exact key'

end DerivedGeometry.SimplicialModuleTuple
