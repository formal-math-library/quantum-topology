import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexHomology
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesHomology
import Canon.Lemmas.InfinityCat.AbelianCones.Discrete

/-!
# Cones of modules over a finite product of algebras

Let a coherent diagram of modules on finitely many points with an initial object adjoined have
algebras that exhibit the homology at the initial object as the product of the others.  Its edges
out of the initial object are coCartesian exactly when they identify the homology of the module
there with the product of those at the points, and then the module maps to the cones by a
quasi-isomorphism.

## Main results

* `DerivedGeometry.ModuleDiagram.forall_isCoCartesianEdge_iff_bijective_homologyMap`;
* `DerivedGeometry.ModuleDiagram.isQuasiIsoAtVertices_apexConeMap_of_product`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat CoherentNerve

namespace DerivedGeometry.ModuleDiagram

variable {k : Type u} [CommRing k] {P : Type u} [Category.{u} P] [Finite P]
  (D : ModuleDiagram k (WithInitial P))

/-- The arrow from the initial object to a point. -/
abbrev toPoint (p : P) : (WithInitial.star : WithInitial P) ⟶ WithInitial.of p :=
  WithInitial.starInitial.to _

variable (hφ : ∀ n, Function.Bijective fun c (p : P) =>
  CommDGAlgCat.homologyModuleMap (SemifreePair.algMap (D.arrow (toPoint p))) n c)
include hφ

variable [Algebra ℚ k]

/-- The edges out of the initial object are coCartesian exactly when they identify the homology
of the module there with the product of those at the points. -/
theorem forall_isCoCartesianEdge_iff_bijective_homologyMap :
    (∀ p, IsCoCartesianEdge (moduleFamilyProj k)
        (D.simplex (ComposableArrows.mk₁ (toPoint p)))) ↔
      ∀ e, Function.Bijective fun c (p : P) => D.homologyMap (toPoint p) e c := by
  have := Fintype.ofFinite P
  have hiff : ∀ p, IsCoCartesianEdge (moduleFamilyProj k)
        (D.simplex (ComposableArrows.mk₁ (toPoint p))) ↔
      ∀ e, (DGModule.homologyMapAlong (SemifreePair.algMap (D.arrow (toPoint p)))
        (DGModuleOver.Hom.map (D.arrow (toPoint p))) e).IsSemilinearBaseChange := fun p => by
    rw [← D.edge_arrow]
    exact SemifreePair.isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange _
      (CommDGAlgCat.isFlatMap_of_bijective_pi hφ p)
  simp only [hiff]
  rw [forall_comm]
  exact forall_congr' fun e => DGModule.forall_isSemilinearBaseChange_iff_bijective_pi hφ
    (fun p => DGModuleOver.Hom.map (D.arrow (toPoint p))) e

/-- If the edges out of the initial object are coCartesian, the module there maps to the cones by
a quasi-isomorphism on vertices. -/
theorem isQuasiIsoAtVertices_apexConeMap_of_product (hP : IsDiscreteCategory P)
    (hD : ∀ p, IsCoCartesianEdge (moduleFamilyProj k)
      (D.simplex (ComposableArrows.mk₁ (toPoint p)))) :
    IsQuasiIsoAtVertices D.complex.apexConeMap := by
  have h := (D.forall_isCoCartesianEdge_iff_bijective_homologyMap hφ).1 hD
  refine AbComplex.isQuasiIsoAtVertices_apexConeMap_of_discrete hP (fun e z hz hb => ?_)
    fun e z hz => ?_
  · obtain ⟨c, rfl⟩ := D.exists_vertexCycle_eq .star e z hz
    refine (D.exists_d_eq_vertexCycle_iff .star e c).2 ((h e).1 (funext fun p => ?_))
    obtain ⟨y, hy⟩ := hb p
    show D.homologyMap (toPoint p) e (QuotientAddGroup.mk c) = D.homologyMap (toPoint p) e 0
    rw [map_zero]
    exact (D.exists_d_eq_vertexCycle_iff (.of p) e _).1
      ⟨y, hy.trans (D.edgeAct_vertexCycle (toPoint p) e c)⟩
  · choose c hc using fun p => D.exists_vertexCycle_eq (.of p) e (z p) (hz p)
    obtain ⟨a, ha⟩ := (h e).2 fun p => QuotientAddGroup.mk (c p)
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine ⟨D.vertexCycle .star e a, D.differential_vertexCycle .star e a, fun p => ?_⟩
    obtain ⟨y, hy⟩ := (D.exists_d_eq_vertexCycle_iff (.of p) e
      (c p - DGModule.cyclesMapAlong (SemifreePair.algMap (D.arrow (toPoint p)))
        (DGModuleOver.Hom.map (D.arrow (toPoint p))) e a)).2 (by
          rw [QuotientAddGroup.mk_sub, sub_eq_zero]
          exact (congrFun ha p).symm)
    refine ⟨y, hy.trans ?_⟩
    exact (map_sub (D.vertexCycle (.of p) e) _ _).trans (congrArg₂ (· - ·) (hc p)
      (D.edgeAct_vertexCycle (toPoint p) e a).symm)

end DerivedGeometry.ModuleDiagram
