import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.DGModule.RestrictionLifting
import Canon.Lemmas.InfinityCat.NerveLastHorn

/-!
# Semifree models of restrictions of scalars give Cartesian edges

The edge of the family given at every position by an acyclic surjection from a semifree module to
a restriction of scalars is Cartesian over semifree algebras and over semifree algebras times
pointed finite sets.

## Main results

* `DerivedGeometry.isCartesianEdge_restrictionEdge`.
* `DerivedGeometry.exists_cartesianEdge_restriction`: such an edge towards every tuple.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory

namespace DerivedGeometry

/-- An edge Cartesian for `q₁` with an identity as image in a nerve is Cartesian for the pair. -/
private theorem isCartesianEdge_lift_nerve_of_eq_id {D : Type (u + 1)} [Category.{0} D]
    {X S : SSet.{u + 1}} {q₁ : X ⟶ S} (q₂ : X ⟶ nerve D) {e : X _⦋1⦌}
    (he : SSet.IsCartesianEdge q₁ e) {x : D} (hx : q₂.app _ e = ComposableArrows.mk₁ (𝟙 x)) :
    SSet.IsCartesianEdge (lift q₁ q₂) e := by
  refine InfinityCat.isCartesianEdge_lift_nerve he ?_
  rw [hx]
  exact inferInstanceAs (IsIso (𝟙 x))

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {Y : SemifreeTuple k} (φ : R.1 ⟶ Y.alg.1) (M : Fin Y.index.card → SemifreeModule R.1.obj)
  (q : ∀ a, (M a).toDGModule ⟶ (Y.obj a).toDGModule.restrictScalars φ.hom)

/-- The edge of the family from the given modules to `Y`. -/
noncomputable def restrictionEdge : (moduleFamily k) _⦋1⦌ :=
  (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (restrictionHom φ M q))

/-- The edge ends at the tuple `Y`. -/
theorem δ_zero_restrictionEdge : (moduleFamily k).δ 0 (restrictionEdge φ M q) = tupleVertex Y :=
  (δ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) 0 _).symm.trans
    (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl))

/-- The edge lies over `φ`. -/
theorem moduleFamilyToAlgebra_restrictionEdge :
    (moduleFamilyToAlgebra k).app (op ⦋1⦌) (restrictionEdge φ M q) = (algebraEdge φ).edge := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (CoherentNerve.ofNerve_comp_mapOfEnriched.{u, u + 1} (moduleTuplesToAlgebras k)) (op ⦋1⦌))
      (ComposableArrows.mk₁ (restrictionHom φ M q))).trans ?_
  refine congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine (Subtype.ext rfl : (CoherentNerve.underlying (moduleTuplesToAlgebras k)).map
    (restrictionHom φ M q) = algebraMapHom φ).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The edge is sent to an identity of pointed finite sets. -/
theorem moduleFamilyToNFin_restrictionEdge :
    (moduleFamilyToNFin k).app (op ⦋1⦌) (restrictionEdge φ M q) =
      ComposableArrows.mk₁ (𝟙 (InfinityCat.FinPtd.of.{u + 1} Y.index.card)) := by
  refine (CoherentNerve.toNerveApp_ofOrderFunctor _ 1 _).trans (ComposableArrows.ext₁ rfl rfl ?_)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable [Algebra ℚ k] (hq : ∀ a, DGModule.IsAcyclicSurjection (q a))

include hq in
/-- The edge is Cartesian over semifree algebras times pointed finite sets. -/
theorem isCartesianEdge_restrictionEdge :
    SSet.IsCartesianEdge (moduleFamilyProj k) (restrictionEdge φ M q) := by
  have h : SSet.IsCartesianEdge (moduleFamilyToAlgebra k) (restrictionEdge φ M q) :=
    CoherentNerve.isCartesianEdge_mapOfEnriched.{u, u + 1} (moduleTuplesToAlgebras k)
      fibration_moduleTuplesToAlgebras_map (restrictionHom φ M q)
      (isLiftingCoCartesianRel_restrictionHom φ M q hq)
  exact isCartesianEdge_lift_nerve_of_eq_id (D := InfinityCat.FinPtd.{u + 1})
    (show moduleFamily k ⟶ nerve InfinityCat.FinPtd.{u + 1} from moduleFamilyToNFin k) h
    (x := InfinityCat.FinPtd.of.{u + 1} Y.index.card) (moduleFamilyToNFin_restrictionEdge φ M q)

omit [Algebra ℚ k] in
/-- The edge is a quasi-isomorphism. -/
theorem isQuasiIsoEdge_restrictionEdge : IsQuasiIsoEdge (restrictionEdge φ M q) ↔
    ModuleTuple.IsQuasiIso ((restrictionHom φ M q).1.app (op ⦋0⦌)) :=
  iff_of_eq (congrArg (fun f : @Quiver.Hom (moduleTuples k).Obj _ (restrictionTuple M) Y =>
      ModuleTuple.IsQuasiIso (f.1.app (op ⦋0⦌)))
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _))

/-- Every tuple is the target of a Cartesian quasi-isomorphism over a map into its algebra. -/
theorem exists_cartesianEdge_restriction (Y : SemifreeTuple k) (φ : R.1 ⟶ Y.alg.1) :
    ∃ e : (moduleFamily k) _⦋1⦌,
      (moduleFamilyToAlgebra k).app (op ⦋1⦌) e = (algebraEdge φ).edge ∧
      (moduleFamilyToNFin k).app (op ⦋1⦌) e =
        ComposableArrows.mk₁ (𝟙 (InfinityCat.FinPtd.of.{u + 1} Y.index.card)) ∧
      (moduleFamily k).δ 0 e = tupleVertex Y ∧
      SSet.IsCartesianEdge (moduleFamilyProj k) e ∧ IsQuasiIsoEdge e := by
  choose M q hq using fun a => DGModule.exists_semifree_resolution
    ((Y.obj a).toDGModule.restrictScalars φ.hom)
  exact ⟨restrictionEdge φ M q, moduleFamilyToAlgebra_restrictionEdge φ M q,
    moduleFamilyToNFin_restrictionEdge φ M q, δ_zero_restrictionEdge φ M q,
    isCartesianEdge_restrictionEdge φ M q hq,
    (isQuasiIsoEdge_restrictionEdge φ M q).2 (isQuasiIso_restrictionHom φ M q hq)⟩

end DerivedGeometry
