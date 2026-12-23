import Canon.Lemmas.DerivedGeometry.DG.EdgeToFree
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.FreeSheaf
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration

/-!
# The shifts of the structure sheaf of the point are invertible

On the point over a field of characteristic zero `O[l]` and `O[-l]` are the members of one pair of
sheaves that has `O` as tensor product.  The edges are lifted from modules over the ground ring
along evaluation there, a trivial fibration.

## Main results

* `InfinityCat.exists_edge_lift_of_rlp`, `InfinityCat.isCoCartesianEdge_of_app_of_rlp`.
* `DerivedGeometry.Prestack.exists_pair_freeSheaf_neg`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory

namespace InfinityCat

/-- An edge lifts along a trivial fibration with prescribed ends. -/
theorem exists_edge_lift_of_rlp {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) {a b : X _⦋0⦌}
    (e : SSet.Edge (p.app _ a) (p.app _ b)) :
    ∃ e' : SSet.Edge a b, p.app _ e'.edge = e.edge := by
  obtain ⟨σ, hσ₀, hσ₁⟩ := exists_boundary_one a b
  have := hp _ (MorphismProperty.monomorphisms.infer_property
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι)
  have sq : CommSq σ ∂Δ[1].ι p (SSet.yonedaEquiv.symm e.edge) := ⟨by
    refine ((boundary_ι_comp_eq_iff _ _).2 fun j => ?_).symm
    rw [Equiv.apply_symm_apply, yonedaEquiv_zero, NatTrans.comp_app, ConcreteCategory.comp_apply,
      NatTrans.comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex]
    fin_cases j
    · exact e.tgt_eq.trans (congrArg (p.app _) hσ₁.symm)
    · exact e.src_eq.trans (congrArg (p.app _) hσ₀.symm)⟩
  have hf := (boundary_ι_comp_eq_iff σ sq.lift).1 sq.fac_left
  refine ⟨SSet.Edge.mk (SSet.yonedaEquiv sq.lift) ?_ ?_, ?_⟩
  · rw [hf 1, yonedaEquiv_zero, NatTrans.comp_app, ConcreteCategory.comp_apply,
      boundary_ι_app_vertex]
    exact hσ₀
  · rw [hf 0, yonedaEquiv_zero, NatTrans.comp_app, ConcreteCategory.comp_apply,
      boundary_ι_app_vertex]
    exact hσ₁
  · exact (SSet.yonedaEquiv_comp sq.lift p).symm.trans
      ((congrArg SSet.yonedaEquiv sq.fac_right).trans (Equiv.apply_symm_apply _ _))

/-- A trivial fibration reflects coCartesian edges. -/
theorem isCoCartesianEdge_of_app_of_rlp {X Y B : SSet.{u}} {p : X ⟶ Y} {q : Y ⟶ B} {r : X ⟶ B}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) (hr : p ≫ q = r) {e : X _⦋1⦌}
    (he : IsCoCartesianEdge q (p.app _ e)) : IsCoCartesianEdge r e := fun n σ₀ τ h h₀ => by
  obtain ⟨σ', hσ', hτ⟩ := he n (σ₀ ≫ p) τ (by rw [Category.assoc, hr, h])
    (congrArg (p.app _) h₀)
  have := hp _ (MorphismProperty.monomorphisms.infer_property Λ[n + 2, 0].ι)
  have sq : CommSq σ₀ Λ[n + 2, 0].ι p σ' := ⟨hσ'.symm⟩
  exact ⟨sq.lift, sq.fac_left, by rw [← hr, ← Category.assoc, sq.fac_right, hτ]⟩

end InfinityCat

namespace DerivedGeometry.Prestack

open Koszul

variable (k : Type u) [Field k] [CharZero k]

/-- A pair of sheaves on the point with members `O[l]` and `O[-l]` has `O` as tensor product. -/
theorem exists_pair_freeSheaf_neg (l : ℤ) :
    ∃ W : (QCohTensor (point k) : SSet.{u + 1}) _⦋0⦌,
      (∀ i : Fin 2, ∃ e : SSet.Edge W
          ((![(freeSheaf (point k) l).1, (freeSheaf (point k) (-l)).1] : Fin 2 → _) i),
        IsCoCartesianEdge (qcohProj (point k)) e.edge ∧
          (qcohProj (point k)).app _ e.edge = (NFin.rho 2 i).edge) ∧
      ∃ e : SSet.Edge W (structureSheaf (point k)).1,
        IsCoCartesianEdge (qcohProj (point k)) e.edge ∧
          (qcohProj (point k)).app _ e.edge = (NFin.fold 2).edge := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensor_NFin (DGAlgebra k)
  let R := groundSemifree k
  let y : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ (algebraVertex R), algebraVertex R), rfl⟩
  have hp := Prestack.rlp_evaluation_of_isStronglyInitial
    (isCoCartesianFibration_moduleFamilyProj k) _
    ((isStronglyInitial_dgPoint_iff (Prestack.point k) trivialFibrations_point y).1
      (isStronglyInitial_groundSemifree k))
  let d : Fin 2 → ℤ := ![l, -l]
  let M : Fin 2 → SemifreeModule R.1.obj := fun a =>
    SemifreeModule.free R.1.obj fun _ : PUnit.{u + 1} => d a
  obtain ⟨W, hW⟩ : ∃ W, (evaluation (Prestack.point k) y).app _ W = operatorsVertex M := by
    have := hp _ (MorphismProperty.monomorphisms.infer_property
      (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι)
    have sq : CommSq ((Subcomplex.isInitialBot).to _) (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι
        (evaluation (Prestack.point k) y) (SSet.yonedaEquiv.symm (operatorsVertex M)) :=
      ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
    exact ⟨SSet.yonedaEquiv sq.lift, by
      rw [← SSet.yonedaEquiv_comp, sq.fac_right]
      exact Equiv.apply_symm_apply _ _⟩
  have hvertex : ∀
      (v : (Mod ((dgPoints.algebra (Prestack.point k)).app _ y) : SSet.{u + 1}) _⦋0⦌)
      (m : ℤ), tupleOf v.1 = (⟨R, FinPtd.of 1, fun _ => SemifreeModule.free R.1.obj
        fun _ : PUnit.{u + 1} => m⟩ : SemifreeTuple k) → v = freeVertex (R := R) m :=
      fun v m h => by
    obtain ⟨X, hX⟩ : ∃ X, v.1 = tupleVertex X := ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
    refine Subtype.ext (hX.trans ((congrArg tupleVertex
      ((congrArg tupleOf hX).symm.trans h)).trans ?_))
    exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  have hfree : ∀ m, (evaluation (Prestack.point k) y).app _
      (freeSheaf (Prestack.point k) m).1 = freeVertex (R := R) m := fun m =>
    hvertex _ m (valueTuple_freeSheaf (Prestack.point k) m y)
  have hunit : (evaluation (Prestack.point k) y).app _
      (structureSheaf (Prestack.point k)).1 = freeVertex (R := R) 0 :=
    hvertex _ 0 ((congrArg tupleOf (evaluation_structureSheaf _ y)).trans (tupleOf_unitSection _))
  have key : ∀ (α : FinPtd.of.{u} 2 ⟶ FinPtd.of 1) (m : ℤ)
      (t : (QCohTensor (Prestack.point k) : SSet.{u + 1}) _⦋0⦌),
      (evaluation (Prestack.point k) y).app _ t = freeVertex (R := R) m →
      (∑ a : fibre α (0 : Fin 1), d a.1) = m →
      ∃ e : SSet.Edge W t, IsCoCartesianEdge (qcohProj (Prestack.point k)) e.edge ∧
        (qcohProj (Prestack.point k)).app _ e.edge =
          ComposableArrows.mk₁ (show FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1 from α) :=
      fun α m t ht hm => by
    obtain ⟨e, hc, he⟩ := exists_edge_to_free M α (fun i j => funext fun a => rfl)
      (fun _ => PUnit.unit) hm
    obtain ⟨e', he'⟩ := exists_edge_lift_of_rlp hp (SSet.Edge.mk e.edge (e.src_eq.trans hW.symm)
      (e.tgt_eq.trans ht.symm))
    refine ⟨e', isCoCartesianEdge_of_app_of_rlp hp (evaluation_proj _ y) (he'.symm ▸ hc), ?_⟩
    rw [← evaluation_proj _ y, NatTrans.comp_app_apply, he']
    exact he
  refine ⟨W, fun i => ?_, key (FinPtd.fold 2) 0 _ hunit ?_⟩
  · fin_cases i
    · exact key (FinPtd.rho 2 0) l _ (hfree l) ((Finset.sum_coe_sort _ d).trans
        ((Finset.sum_congr (show fibre (FinPtd.rho.{u} 2 0) (0 : Fin 1) = ({0} : Finset (Fin 2))
          by decide) fun _ _ => rfl).trans (Finset.sum_singleton _ _)))
    · exact key (FinPtd.rho 2 1) (-l) _ (hfree (-l)) ((Finset.sum_coe_sort _ d).trans
        ((Finset.sum_congr (show fibre (FinPtd.rho.{u} 2 1) (0 : Fin 1) = ({1} : Finset (Fin 2))
          by decide) fun _ _ => rfl).trans (Finset.sum_singleton _ _)))
  · exact (Finset.sum_coe_sort _ d).trans
      ((Finset.sum_congr (show fibre (FinPtd.fold.{u} 2) (0 : Fin 1) =
        (Finset.univ : Finset (Fin 2)) by decide) fun _ _ => rfl).trans
          ((Fin.sum_univ_two _).trans (add_neg_cancel l)))

end DerivedGeometry.Prestack
