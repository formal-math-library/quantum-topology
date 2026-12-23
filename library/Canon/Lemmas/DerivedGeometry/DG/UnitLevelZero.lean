import Canon.DerivedGeometry.DG.EdgeMap
import Canon.DerivedGeometry.DG.HomologyModule
import Canon.Lemmas.DerivedGeometry.DG.UnitSection
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedFlat
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology

/-!
# An algebra as a module over itself, at level zero of the forms

At level zero the forms are constants, so the unit tuple of an algebra `R` is `R` itself, and the
edge of unit tuples of a map of algebras sends the generator to the generator and a multiple of it
to the multiple by the image.

## Main results

* `DerivedGeometry.UnitLevel.coefficient`: the coefficient in `R` of an element.
* `DerivedGeometry.UnitLevel.gen`: the generator, as a cycle.
* `DerivedGeometry.UnitLevel.exists_smul_gen`, `DerivedGeometry.UnitLevel.mem_boundaries_iff`: its
  cycles and boundaries.
* `DerivedGeometry.UnitLevel.coefficient_map`: the map of unit tuples on coefficients.
* `DerivedGeometry.UnitLevel.moduleEdgeMap_unitSection`: the map of an edge of unit tuples.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial CommDGAlgCat InfinityCat

namespace DerivedGeometry.UnitLevel

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The algebra of forms with coefficients in `R` on the point. -/
abbrev algebraZero : CommDGAlgCat.{u} k := (tensorForms R.1).obj (op ⦋0⦌)

/-- The unit module at level zero. -/
abbrev module : DGModule (algebraZero R).obj :=
  ((SemifreeModule.unit R.1.obj).baseChange ((constIncl R.1).app (op ⦋0⦌)).hom).toDGModule

theorem level_unitTuple (j : Fin (unitTuple R).index.card) :
    ((unitTuple R).level (op ⦋0⦌)).obj j = module R := rfl

/-- An element is the multiple of the generator by its coefficient. -/
theorem eq_single (x : (module R).carrier) :
    x = (Finsupp.single PUnit.unit (DFunLike.coe (F := PUnit.{u + 1} →₀ _) x PUnit.unit) :
      PUnit.{u + 1} →₀ _) := by
  change PUnit.{u + 1} →₀ (algebraZero R).obj.carrier at x
  exact Finsupp.unique_single x

/-- The differential is the one of the algebra. -/
theorem d_single (c : (algebraZero R).obj.carrier) :
    (module R).d (Finsupp.single PUnit.unit c) =
      (Finsupp.single PUnit.unit ((algebraZero R).obj.d c) : PUnit.{u + 1} →₀ _) := by
  refine (SemifreeModule.extendD_single _ PUnit.unit c).trans (add_eq_left.2 ?_)
  show Twist.twist (algebraZero R).obj c • (Finsupp.mapRange _ (map_zero _)
    (0 : PUnit.{u + 1} →₀ R.1.obj.carrier) : PUnit.{u + 1} →₀ (algebraZero R).obj.carrier) = 0
  rw [Finsupp.mapRange_zero, smul_zero]

theorem mem_deg_iff {n : ℤ} {x : (module R).carrier} : x ∈ (module R).deg n ↔
    DFunLike.coe (F := PUnit.{u + 1} →₀ _) x PUnit.unit ∈ (algebraZero R).obj.deg n :=
  ⟨fun h => sub_zero n ▸ h PUnit.unit, fun h _ => (sub_zero n).symm ▸ h⟩

theorem single_mem_deg {n : ℤ} {c : (algebraZero R).obj.carrier}
    (hc : c ∈ (algebraZero R).obj.deg n) :
    (Finsupp.single PUnit.unit c : PUnit.{u + 1} →₀ _) ∈ (module R).deg n :=
  (mem_deg_iff R).2 ((Finsupp.single_eq_same (a := PUnit.unit) (b := c)).symm ▸ hc)

/-- The generator, as a cycle. -/
def gen : (module R).cycles 0 :=
  ⟨(Finsupp.single PUnit.unit 1 : PUnit.{u + 1} →₀ _),
    single_mem_deg R (SetLike.one_mem_graded _),
    (d_single R 1).trans ((congrArg _ (DGAlgCat.d_unit _)).trans (Finsupp.single_zero _))⟩

theorem smul_gen (c : (algebraZero R).obj.carrier) :
    c • (gen R).1 = (Finsupp.single PUnit.unit c : PUnit.{u + 1} →₀ _) := by
  show c • (Finsupp.single PUnit.unit 1 : PUnit.{u + 1} →₀ (algebraZero R).obj.carrier) = _
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Every cycle is a cycle multiple of the generator. -/
theorem exists_smul_gen {n : ℤ} {z : (module R).carrier} (hz : z ∈ (module R).cycles n) :
    ∃ r ∈ (algebraZero R).obj.deg n, (algebraZero R).obj.d r = 0 ∧ r • (gen R).1 = z := by
  refine ⟨_, (mem_deg_iff R).1 hz.1, Finsupp.single_injective PUnit.unit ?_,
    (smul_gen R _).trans (eq_single R z).symm⟩
  refine (d_single R _).symm.trans ((congrArg _ (eq_single R z).symm).trans ?_)
  exact hz.2.trans (Finsupp.single_zero _).symm

/-- A multiple of the generator bounds exactly when its coefficient does. -/
theorem mem_boundaries_iff {n : ℤ} (r : (algebraZero R).obj.carrier) :
    r • (gen R).1 ∈ (module R).boundaries n ↔
      ∃ b ∈ (algebraZero R).obj.deg (n + 1), (algebraZero R).obj.d b = r := by
  constructor
  · rintro ⟨w, hw, hwr⟩
    refine ⟨_, (mem_deg_iff R).1 hw, Finsupp.single_injective PUnit.unit ?_⟩
    exact (d_single R _).symm.trans
      ((congrArg _ (eq_single R w).symm).trans (hwr.trans (smul_gen R r)))
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, single_mem_deg R hb, (d_single R b).trans (smul_gen R _).symm⟩

/-- The coefficient in `R` of an element. -/
def coefficient : (module R).carrier →+ R.1.obj.carrier :=
  (pointValue R.1).hom.toAlgHom.toRingHom.toAddMonoidHom.comp
    (Finsupp.applyAddHom (M := (algebraZero R).obj.carrier) (PUnit.unit : PUnit.{u + 1}))

theorem coefficient_smul (c : (algebraZero R).obj.carrier) (x : (module R).carrier) :
    coefficient R (c • x) = (pointValue R.1).hom.toAlgHom c * coefficient R x :=
  map_mul (pointValue R.1).hom.toAlgHom c _

theorem coefficient_gen : coefficient R (gen R).1 = 1 := by
  show (pointValue R.1).hom.toAlgHom (Finsupp.single PUnit.unit (1 : (algebraZero R).obj.carrier)
    PUnit.unit) = 1
  rw [Finsupp.single_eq_same, map_one]

theorem coefficient_mem {n : ℤ} {x : (module R).carrier} (hx : x ∈ (module R).deg n) :
    coefficient R x ∈ R.1.obj.deg n :=
  (pointValue R.1).hom.map_mem ((mem_deg_iff R).1 hx)

theorem coefficient_d (x : (module R).carrier) :
    coefficient R ((module R).d x) = R.1.obj.d (coefficient R x) := by
  rw [show (module R).d x = _ from (congrArg _ (eq_single R x)).trans (d_single R _)]
  show (pointValue R.1).hom.toAlgHom (Finsupp.single PUnit.unit _ PUnit.unit) = _
  rw [Finsupp.single_eq_same]
  exact (pointValue R.1).hom.map_d _

/-- The coefficient of a cycle of degree zero, as a cycle. -/
def cycleCoefficient (x : (module R).cycles 0) : R.1.zeroCycles :=
  ⟨coefficient R x.1, coefficient_mem R x.2.1,
    ((coefficient_d R x.1).symm.trans (congrArg _ x.2.2)).trans (map_zero _)⟩

/-- A boundary has bounding coefficient. -/
theorem coefficient_mem_boundaries {x : (module R).carrier} (hx : x ∈ (module R).boundaries 0) :
    ∃ b ∈ R.1.obj.deg 1, R.1.obj.d b = coefficient R x := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact ⟨coefficient R w, by simpa using coefficient_mem R hw, (coefficient_d R w).symm⟩

variable {R} {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The map of tuples at level zero of an edge that the section of unit tuples gives is that of
the map of algebras of the edge. -/
theorem moduleEdgeMap_unitSection (e : (DGAlgebra k) _⦋1⦌) :
    let g := (CoherentNerve.underlying (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 2))) (semifreeAlgebras k).Obj from e)).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
    moduleEdgeMap ((unitSection k).app _ e) = unitLevelHom (g.1.app (op ⦋0⦌)) := by
  intro g
  have hmap : ∀ (T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (semifreeAlgebras k).Obj) {X Y : SimplicialThickening (ULift.{u} (Fin 2))} (p : X ⟶ Y),
      (CoherentNerve.underlying (EnrichedFunctor.comp SSet T (unitFunctor k))).map p =
        (CoherentNerve.underlying (unitFunctor k)).map ((CoherentNerve.underlying T).map p) := by
    intro T X Y p
    rw [CoherentNerve.underlying_map, CoherentNerve.underlying_map, CoherentNerve.underlying_map]
    exact (congrArg (fun z => (SimplicialCategory.homEquiv' _ _).symm
      (((unitFunctor k).map _ _).app _ z)) (Equiv.apply_symm_apply _ _)).symm
  refine Eq.trans ?_ (underlying_unitFunctor_app k g (op ⦋0⦌))
  exact congrArg (fun g => g.1.app (op ⦋0⦌)) (hmap _ _)

/-- For the edge of a map of algebras it is the map of unit tuples of that map. -/
theorem moduleEdgeMap_algebraEdge (φ : R.1 ⟶ S.1) :
    moduleEdgeMap ((unitSection k).app _ (algebraEdge φ).edge) =
      unitLevelHom (formsMap φ (op ⦋0⦌)) := by
  refine (moduleEdgeMap_unitSection (algebraEdge φ).edge).trans ?_
  have h : (CoherentNerve.underlying (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 2))) (semifreeAlgebras k).Obj from
        (algebraEdge φ).edge)).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
        algebraMapHom φ :=
    CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _
  rw [h]
  rfl

/-- A map of unit tuples carries the generator to the generator. -/
theorem single_gen (σ : algebraZero R ⟶ algebraZero S)
    (i : Fin ((unitTuple R).level (op ⦋0⦌)).index.card)
    (j : Fin ((unitTuple S).level (op ⦋0⦌)).index.card) :
    ((unitLevelHom σ).maps j).single i 0 (gen R).1 (gen R).2.1 = (gen S).1 := by
  change Fin 1 at i j
  obtain rfl : i = j := Subsingleton.elim _ _
  refine (unitLevelHom_toFun σ i _).trans ?_
  exact (congrArg (fun z : (((unitTuple R).level (op ⦋0⦌)).obj i).Homog =>
    sectionUnitMap ((constIncl R.1).app (op ⦋0⦌)).hom ((constIncl S.1).app (op ⦋0⦌)).hom σ.hom
      z.val) (Function.update_self (β := fun b => (((unitTuple R).level (op ⦋0⦌)).obj b).Homog)
        i ⟨0, (gen R).1, (gen R).2.1⟩ _)).trans (unitMap_gen _ _ _ _)

/-- The map of unit tuples multiplies the image of the generator by the image of the
coefficient. -/
theorem coefficient_map (φ : R.1 ⟶ S.1) (i : Fin ((unitTuple R).level (op ⦋0⦌)).index.card)
    (j : Fin ((unitTuple S).level (op ⦋0⦌)).index.card) (x : (module R).carrier)
    (hx : x ∈ (module R).deg 0) :
    coefficient S (((unitLevelHom (formsMap φ (op ⦋0⦌))).maps j).single i 0 x hx) =
      φ.hom.toAlgHom (coefficient R x) := by
  change Fin 1 at i j
  obtain rfl : i = j := Subsingleton.elim _ _
  refine (congrArg (coefficient S) (unitLevelHom_toFun _ i _)).trans ?_
  have hpv : constants S.1 (op ⦋0⦌) ≫ pointValue S.1 = 𝟙 S.1 :=
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a =>
      (AlgEquiv.ofBijective _ (bijective_constants_zero S.1)).symm_apply_apply a))
  have hp : formsMap φ (op ⦋0⦌) ≫ pointValue S.1 = pointValue R.1 ≫ φ := by
    refine (Category.id_comp _).symm.trans ((congrArg (· ≫ formsMap φ (op ⦋0⦌) ≫ pointValue S.1)
      (pointValue_comp_constants R.1)).symm.trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (pointValue R.1 ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pointValue S.1) (constIncl_formsMap φ (op ⦋0⦌))).trans
        ((Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) hpv).trans (Category.comp_id φ))))
  refine Eq.trans ?_ (congrArg (fun g : algebraZero R ⟶ S.1 => g.hom.toAlgHom
    (DFunLike.coe (F := PUnit.{u + 1} →₀ _) x PUnit.unit)) hp)
  refine congrArg (pointValue S.1).hom.toAlgHom (congrArg (formsMap φ (op ⦋0⦌)).hom.toAlgHom ?_)
  exact congrArg (fun z : (((unitTuple R).level (op ⦋0⦌)).obj i).Homog =>
    DFunLike.coe (F := PUnit.{u + 1} →₀ _) z.val PUnit.unit) (Function.update_self (β := fun b =>
        (((unitTuple R).level (op ⦋0⦌)).obj b).Homog) i ⟨0, x, hx⟩ _)

end DerivedGeometry.UnitLevel

end
