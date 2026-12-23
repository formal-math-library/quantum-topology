import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleSquarePushout
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgeFinal

/-!
# Pointwise pushforward of modules along maps with affine slices

Every module has a Cartesian lift along a map of semifree algebras, a semifree model of its
restriction of scalars, and base change along pushouts commutes with restriction of scalars.  So
along a map `z : Z ⟶ K` over semifree algebras whose triples at every point have a strongly
initial vertex, extensions of coCartesian sections of modules exist at the points and over the
edges of `K`: these are the hypotheses under which pushforward is computed pointwise.

## Main results

* `DerivedGeometry.exists_cartesianEdge_moduleOneProj`: Cartesian lifts of single modules.
* `DerivedGeometry.isCartesianEdge_end_of_isPushoutSquare`: base change along pushout squares.
* `DerivedGeometry.exists_isStronglyFinal_moduleOneProj`: extensions at points.
* `DerivedGeometry.exists_isPointwiseFinal_moduleOneProj`: extensions over edges.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  LocalComma MarkedPair SSet.ArrowRetraction

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Every single module has a Cartesian lift along every edge of semifree algebras into its
algebra**: a semifree model of the restriction of scalars. -/
theorem exists_cartesianEdge_moduleOneProj (e : (DGAlgebra k) _⦋1⦌)
    (x : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋0⦌)
    (hx : (moduleOneProj k).app _ x = (DGAlgebra k).δ 0 e) :
    ∃ g : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋1⦌,
      (moduleOneProj k).app _ g = e ∧
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 0 g = x ∧
      SSet.IsCartesianEdge (moduleOneProj k) g := by
  obtain ⟨X, Y, f, hf⟩ := SemifreePair.exists_edgeOne_eq ((singleModules k : SSet.{u + 1}).σ 0 x)
  have hY : ∀ {W : SemifreePair k} (m : W ⟶ Y),
      (singleModules k : SSet.{u + 1}).δ 0 (SemifreePair.edgeOne m) = x := by
    intro W m
    have h : ∀ {W : SemifreePair k} (m : W ⟶ Y),
        (singleModules k : SSet.{u + 1}).δ 0 (SemifreePair.edgeOne m) =
          (SemifreePair.toSingle k).app (op ⦋0⦌) (ComposableArrows.mk₀ Y) := fun m =>
      (SSet.δ_naturality_apply (SemifreePair.toSingle k) 0 _).symm.trans
        (congrArg ((SemifreePair.toSingle k).app _) (ComposableArrows.ext₀ rfl))
    exact (h m).trans ((h f).symm.trans ((congrArg _ hf).trans (SSet.δ_comp_σ_self_apply 0 x)))
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((DGAlgebra k).δ 1 e)
  have hY₀ : (DGAlgebra k).δ 0 e = algebraVertex Y.alg := by
    rw [← hx, ← hY f, SSet.δ_naturality_apply, SemifreePair.moduleOneProj_edgeOne]
    exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) 0 _).symm.trans
      (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _)
        (ComposableArrows.ext₀ rfl))
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (R := R) (S := Y.alg) (SSet.Edge.mk e hR.symm hY₀)
  obtain ⟨M, q, hq⟩ := DGModule.exists_semifree_resolution
    (Y.module.toDGModule.restrictScalars φ.hom)
  let qp : (⟨R, M⟩ : SemifreePair k) ⟶ Y := ⟨φ.hom, q⟩
  refine ⟨SemifreePair.edgeOne qp, ?_, hY qp,
    (SemifreePair.isCartesianEdge_edgeOne_iff qp).2 hq.quasiIsomorphisms⟩
  refine (SemifreePair.moduleOneProj_edgeOne qp).trans (Eq.trans ?_ hφ)
  refine congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _)
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [SemifreePair.algebraFunctor_map]
  exact Subtype.ext (NatTrans.ext (funext fun _ => rfl))

omit [Algebra ℚ k] in
/-- The sides of a square at the ends of the first coordinate and along it. -/
theorem unitSquareEdge_eq (i : Fin 2) {X : SSet.{u + 1}}
    (z : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) ⟶ X) :
    z.app _ (unitSquareEdge i 0 i 1 le_rfl (Fin.zero_le _)).edge = SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ z) ∧
      z.app _ (unitSquareEdge 0 i 1 i (Fin.zero_le _) le_rfl).edge = SSet.yonedaEquiv
        (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ z) := by
  constructor <;>
  · rw [SSet.yonedaEquiv_comp]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      fin_cases l <;> rfl

/-- **Base change along pushout squares preserves Cartesian edges**, in the form of the hypothesis
of pointwise extensions over edges. -/
theorem isCartesianEdge_end_of_isPushoutSquare (hM : IsCoCartesianFibration (moduleFamilyProj k))
    (zz : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}))
    (hzz : IsPushoutSquare ((unitSquareTriangle 0 1).map (zz ≫ moduleOneProj k))
      ((unitSquareTriangle 1 0).map (zz ≫ moduleOneProj k)))
    (hco : ∀ t : Fin 2, IsCoCartesianEdge (moduleOneProj k) (SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ zz)))
    (hcart : SSet.IsCartesianEdge (moduleOneProj k) (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ zz))) :
    SSet.IsCartesianEdge (moduleOneProj k) (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ zz)) := by
  rw [← (unitSquareEdge_eq 1 zz).1]
  refine isCartesianEdge_of_isPushoutSquare hM hzz ?_ ?_ ?_
  · rw [(unitSquareEdge_eq 0 zz).2]
    exact hco 0
  · rw [(unitSquareEdge_eq 1 zz).2]
    exact hco 1
  · rw [(unitSquareEdge_eq 0 zz).1]
    exact hcart

variable {K Z : SSet.{u + 1}} {v : K ⟶ DGAlgebra k} {z : Z ⟶ K}
  (hM : IsCoCartesianFibration (moduleFamilyProj k))
  (d : (sectionsOver (moduleOneProj k) (z ≫ v)) _⦋0⦌) [Quasicategory K]

include hM

/-- **Extensions of sections of modules exist at a point** with a strongly initial triple. -/
theorem exists_isStronglyFinal_moduleOneProj {y : (Δ[0] : SSet.{u + 1}) ⟶ K}
    {c : (arrowTriples y z) _⦋0⦌} (hc : IsStronglyInitial c) :
    ∃ w : (comma (moduleOneProj k) v z d y) _⦋0⦌, IsStronglyFinal w := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  obtain ⟨w, _, _, _, hw⟩ := exists_isStronglyFinal_point d
    (IsCoCartesianFibration.of_isPullback (isPullback_moduleOneProj (k := k)) hM)
    exists_cartesianEdge_moduleOneProj hc
  exact ⟨w, hw⟩

/-- **Extensions of sections of modules exist over every edge**, pointwise final, when `v` and `z`
are left fibrations and the triples at every point have a strongly initial vertex. -/
theorem exists_isPointwiseFinal_moduleOneProj (hv : leftFibrations v) (hz : leftFibrations z)
    (hinit : ∀ y : (Δ[0] : SSet.{u + 1}) ⟶ K, ∃ c : (arrowTriples y z) _⦋0⦌, IsStronglyInitial c)
    (σ : (Δ[1] : SSet.{u + 1}) ⟶ K) :
    ∃ w : (comma (moduleOneProj k) v z d σ) _⦋0⦌, IsPointwiseFinal w := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  exact exists_isPointwiseFinal_edge
    (IsCoCartesianFibration.of_isPullback (isPullback_moduleOneProj (k := k)) hM) hv hz
    exists_cartesianEdge_moduleOneProj (isCartesianEdge_end_of_isPushoutSquare hM) hinit σ

end DerivedGeometry
