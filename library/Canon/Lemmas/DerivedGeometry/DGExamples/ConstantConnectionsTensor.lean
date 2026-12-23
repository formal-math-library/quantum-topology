import Canon.DerivedGeometry.DG.LineConnection
import Canon.Lemmas.DerivedGeometry.DG.ConnectionLifts
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeHom
import Canon.Lemmas.SatakeTheory.GroundLinear.TensorTuple

/-!
# Constant connections and tensor products

The functor from complexes over the ground ring to connections is symmetric monoidal: the constant
connection on a tensor product of complexes is the tensor product of the constant connections.

## Main results

* `DerivedGeometry.isStronglyCocartesian_constantConnections_map`.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (δ : DGDerivation R)
  {V W : SemifreeOperators (groundAlgebra k)}

/-- A map of tuples of complexes that sends the tuples of generators bijectively to the generators
becomes strongly coCartesian between the constant connections. -/
theorem isStronglyCocartesian_constantConnections_of_gens (F : V ⟶ W)
    (e : ∀ j, (W.obj j).basis ≃ Gens V.obj (fibre F.1.indexHom j))
    (he : ∀ j b, (F.1.maps j).value (genTuple (e j b)) = (W.obj j).gen b) :
    (ConnectionTuples.positions δ).IsStronglyCocartesian
      ((ConnectionTuples.positions δ).map ((constantConnections δ).map F))
        ((constantConnections δ).map F) := by
  have hα : ((constantConnections δ).map F).1.1.indexHom = F.1.indexHom := constantMap_indexHom F
  have hmaps : ∀ j x, (((constantConnections δ).map F).1.1.maps j).toFun
      (baseChangeElements V.obj (unitMap R).hom x) =
        (W.obj j).toBaseChange (unitMap R).hom ((F.1.maps j).toFun x) := constantMap_maps F
  generalize (constantConnections δ).map F = G at hα hmaps
  obtain ⟨α, f, hf, rfl⟩ := ConnectionTuples.exists_eq_homMk G
  obtain rfl : α = F.1.indexHom := hα
  refine ConnectionTuples.isStronglyCocartesian_of_gens (e := e) (fun j b => ?_) hf
  have hgen := baseChangeElements_genTuple V.obj (unitMap R).hom (e j b)
  refine DGModule.Homog.ext ?_ ?_
  · exact (sum_degree_genTuple (M := fun a => (V.obj a).baseChange (unitMap R).hom) (e j b)).trans
      ((sum_degree_genTuple (M := V.obj) (e j b)).symm.trans
        (congrArg DGModule.Homog.degree (he j b)))
  · refine (congrArg (f j).toFun hgen.symm).trans ((hmaps j _).trans ?_)
    refine (congrArg (fun z => (W.obj j).toBaseChange (unitMap R).hom (DGModule.Homog.val z))
      (he j b)).trans ((W.obj j).toBaseChange_gen _ b)

/-- **The constant connections are symmetric monoidal**: strongly coCartesian maps of tuples of
complexes, which compute tensor products, become strongly coCartesian. -/
theorem isStronglyCocartesian_constantConnections_map (F : V ⟶ W)
    (hF : (SemifreeOperators.toFinPtd (groundAlgebra k)).IsStronglyCocartesian
      ((SemifreeOperators.toFinPtd _).map F) F) :
    (ConnectionTuples.positions δ).IsStronglyCocartesian
      ((ConnectionTuples.positions δ).map ((constantConnections δ).map F))
        ((constantConnections δ).map F) := by
  let α : V.index ⟶ FinPtd.of.{u} W.index.card := F.1.indexHom
  let T : SemifreeOperators (groundAlgebra k) :=
    ⟨FinPtd.of W.index.card, fun j => semifreeTensor (𝟙 _) V.obj (fibre α j)⟩
  let t : V ⟶ T := ⟨SatakeTheory.toTensorTuple V.obj α, rfl⟩
  have ht := isStronglyCocartesian_constantConnections_of_gens δ t (fun _ => Equiv.refl _)
    fun j b => DGModule.Homog.ext (sum_degree_genTuple b) (semifreeTensorMap_genTuple _ _ _ b)
  obtain ⟨G, ⟨hG, hcomp⟩, -⟩ := SatakeTheory.existsUnique_toTensorTuple_comp V.obj α
    (Z := W.toModuleTuple) (𝟙 _) F.1 (Category.comp_id α).symm
  let G' : T ⟶ W := ⟨G, (Category.id_comp _).symm.trans
    ((congrArg ModuleTuple.Hom.algHom hcomp).trans F.2)⟩
  have hG' : t ≫ G' = F := Subtype.ext hcomp
  let P := SemifreeOperators.toFinPtd (groundAlgebra k)
  have : P.IsHomLift (P.map F) t := IsHomLift.map P t
  obtain ⟨H, ⟨hH, hFH⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property P (P.map F) F (𝟙 _)
    (P.map F) (Category.comp_id _).symm t
  have hHP : H.1.indexHom = 𝟙 (FinPtd.of.{u} W.index.card) :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ P W T (𝟙 (P.obj W)) H hH).symm
  have hGH : G' ≫ H = 𝟙 T := Subtype.ext ((SatakeTheory.existsUnique_toTensorTuple_comp V.obj α
    (Z := T.toModuleTuple) (𝟙 (FinPtd.of.{u} W.index.card)) t.1 (Category.comp_id α).symm).unique
      ⟨(congrArg₂ (· ≫ ·) hG hHP).trans (Category.comp_id _),
        congrArg Subtype.val ((Category.assoc t G' H).symm.trans
          ((congrArg (· ≫ H) hG').trans hFH))⟩
      ⟨rfl, Category.comp_id _⟩)
  have hHG : H ≫ G' = 𝟙 W := by
    have h₁ : P.IsHomLift (𝟙 (P.obj W)) (H ≫ G') := by
      have h := IsHomLift.map P (H ≫ G')
      rwa [show P.map (H ≫ G') = 𝟙 (P.obj W) from
        (congrArg₂ (· ≫ ·) hHP hG).trans (Category.comp_id _)] at h
    refine Functor.IsStronglyCocartesian.ext P (P.map F) F (𝟙 (P.obj W)) ?_
    rw [reassoc_of% hFH, hG', Category.comp_id]
  have : IsIso G' := ⟨H, hGH, hHG⟩
  have h : (ConnectionTuples.positions δ).IsStronglyCocartesian
      ((ConnectionTuples.positions δ).map ((constantConnections δ).map t) ≫
        (ConnectionTuples.positions δ).map ((constantConnections δ).map G'))
      ((constantConnections δ).map t ≫ (constantConnections δ).map G') := inferInstance
  rwa [← Functor.map_comp, ← Functor.map_comp, hG'] at h

end DerivedGeometry
