import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.NegatedSheaves.TensorSigns

/-!
# Tensor products of negated sheaves with complexes

A loop of points acts on the pullback of a complex by the identity.  So if it negates a sheaf it
negates the tensor product of the sheaf with the pullback of a complex.

## Main results

* `DerivedGeometry.Prestack.loopClass_underlyingPullback`
* `DerivedGeometry.Prestack.IsNegatedBy.tensor_complex`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat SSet
  SatakeTheory

noncomputable section

namespace DerivedGeometry.Prestack

open LoopScalars

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- A loop over one algebra acts on the pullback of a complex by the identity. -/
theorem loopClass_underlyingPullback {v : (DGAlgebra k) _⦋0⦌}
    {y : (pointsOver Y v : SSet.{u + 1}) _⦋0⦌} (e : Edge y y)
    (V : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) :
    loopClass v ((underlyingPullback (toPoint Y)).app _ V) e = 𝟙 _ := by
  have hv : (dgPoints.algebra Y).app _ e.edge.1 = (DGAlgebra k).σ 0 v := by
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 e.edge.2
    rw [← hf, Subsingleton.elim f (SimplexCategory.σ 0)]
    rfl
  let w : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌ := ⟨((toAnimated k).app _ v, v), rfl⟩
  have he : (dgPointsMap (toPoint Y)).app _ e.edge.1 =
      (dgPoints (point k) : SSet.{u + 1}).σ 0 w := by
    refine Subtype.ext (Prod.ext ?_ hv)
    refine (e.edge.1.2.trans (congrArg ((toAnimated k).app _) hv)).trans ?_
    exact SSet.σ_naturality_apply (toAnimated k) 0 v
  refine loopClass_eq_id v e (z := (sectionMap (point k) V).app _ w) ?_
  have hs : sectionMap Y ((underlyingPullback (toPoint Y)).app _ V) =
      dgPointsMap (toPoint Y) ≫ sectionMap (point k) V := by
    unfold sectionMap
    rfl
  rw [hs, NatTrans.comp_app_apply, he]
  exact SSet.σ_naturality_apply (sectionMap (point k) V) 0 _

/-- **The tensor product of a complex and a negated sheaf is negated**: `a₀`, `a₁` and `m` go from
a pair of sheaves to its members and to their tensor product. -/
theorem IsNegatedBy.tensor_complex {x : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌}
    {V : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌} {F G : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {a₀ : Edge x ((underlyingPullback (toPoint Y)).app _ V).1} {a₁ : Edge x F.1} {m : Edge x G.1}
    (h₀ : IsCoCartesianEdge (qcohProj Y) a₀.edge) (h₁ : IsCoCartesianEdge (qcohProj Y) a₁.edge)
    (hm : IsCoCartesianEdge (qcohProj Y) m.edge)
    (e₀ : (qcohProj Y).app _ a₀.edge = (NFin.rho 2 0).edge)
    (e₁ : (qcohProj Y).app _ a₁.edge = (NFin.rho 2 1).edge)
    (em : (qcohProj Y).app _ m.edge = (NFin.fold 2).edge)
    {e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌} (hF : IsNegatedBy Y F e)
    (he : (dgPoints Y : SSet.{u + 1}).δ 0 e = (dgPoints Y : SSet.{u + 1}).δ 1 e) :
    IsNegatedBy Y G e := by
  obtain ⟨v, y, l, rfl⟩ := hF.exists_edge he
  let A : Fin 2 → (QCoh Y : SSet.{u + 1}) _⦋0⦌ := ![(underlyingPullback (toPoint Y)).app _ V, F]
  refine (isNegatedBy_iff_scalarMap v G l).2 ((loopClass_of_isCoCartesianEdge v (A := A)
    (Fin.cons a₀ (Fin.cons a₁ fun i => i.elim0)) (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
    (Fin.forall_fin_two.2 ⟨e₀, e₁⟩) m hm em l ![1, -1] (Fin.forall_fin_two.2
      ⟨(loopClass_underlyingPullback l V).trans ((moduleScaling v).scalarMap_one _).symm,
        (isNegatedBy_iff_scalarMap v F l).1 hF⟩)).trans ?_)
  rw [pushScalars_fold]
  simp

end DerivedGeometry.Prestack

end
