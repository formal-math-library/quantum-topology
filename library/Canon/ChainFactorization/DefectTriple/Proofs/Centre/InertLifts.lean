/-
Lifts of inert maps to families of single cubes.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.InertSingleCubes

/-!
# Lifts of inert maps to families of single cubes

An inert map out of the index of a family of single cubes lifts to a coCartesian edge among
families of single cubes (Lurie, *Higher algebra*, 2.1.1.10): each point of the target keeps one
cube.

## Main results

* `FieldTheoryResults.DefectTriple.exists_inert_lift_singleCubes`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {n : ℕ}

/-- **Inert maps lift to families of single cubes.** -/
theorem exists_inert_lift_singleCubes (x : (singleCubes.{u} n : SSet.{u}) _⦋0⦌)
    (f : NFin.{u} _⦋1⦌) (hf : NFin.{u}.δ 1 f = (singleCubesProj n).app _ x)
    (hi : NFin.IsInertEdge f) :
    ∃ e, (singleCubes.{u} n : SSet.{u}).δ 1 e = x ∧ (singleCubesProj n).app _ e = f ∧
      IsCoCartesianEdge (singleCubesProj n) e := by
  obtain ⟨⟨v, hv⟩, hs⟩ := x
  have hp : ∀ j, (FrOp.family v).piece j = Sum.inl 1 := (vertex_mem_fullSubcomplex_iff _).1 hs
  obtain ⟨m, rfl⟩ : ∃ m, v = FrOp.vertex (FrFam.of fun _ : Fin m => (Sum.inl 1 : Piece n)) :=
    ⟨(FrOp.family v).card, (FrOp.vertex_family v).symm.trans
      (congrArg (fun P : Fin (FrOp.family v).card → Piece n => FrOp.vertex (FrFam.of P))
        (funext hp))⟩
  obtain ⟨a, ⟨l⟩, φ, rfl⟩ := ComposableArrows.mk₁_surjective (C := FinPtd.{u}) f
  obtain rfl : a = FinPtd.of.{u} m := (congrArg
    (fun y : ComposableArrows FinPtd.{u} 0 => y.obj 0) (hf.trans (FrOp.proj_app_vertex _)))
  obtain ⟨N, g, hg, hN, hidx, hc⟩ :=
    exists_isCoCartesianEdge_cubeFamilies.{u} (n := n) (fun _ : Fin m => 1) φ
  have hN1 : ∀ j, N j = 1 := fun j => (hN j).trans (by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_eq_one]
    obtain ⟨i, h, hu⟩ := hi j
    exact ⟨i, Finset.ext fun i' => ⟨fun h' =>
        Finset.mem_singleton.2 (hu i' (Finset.mem_filter.1 h').2),
      fun h' => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_singleton.1 h' ▸ h⟩⟩⟩)
  have key : ∀ (w : (FrOp.{u} n) _⦋0⦌) (X : FrFam.{u} n), w = FrOp.vertex X →
      (∀ i, X.piece i = Sum.inl 1) → ∀ i, (FrOp.family w).piece i = Sum.inl 1 := by
    rintro _ X rfl h
    exact h
  have hmem : (⟨_, hg⟩ : (cubeFamilies.{u} n : SSet.{u}) _⦋1⦌) ∈
      (singleCubes.{u} n).obj (op ⦋1⦌) :=
    edge_mem_fullSubcomplex_of_mem (Edge.mk' _) (key _ _ (FrOp.δ_one_ofNerve_app_mk₁ g)
      fun _ => rfl) (key _ _ (FrOp.δ_zero_ofNerve_app_mk₁ g) fun i => congrArg Sum.inl (hN1 i))
  refine ⟨⟨_, hmem⟩, Subtype.ext (Subtype.ext (FrOp.δ_one_ofNerve_app_mk₁ g)), ?_,
    isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ hc⟩
  exact (FrOp.proj_app_edge g).trans
    (congrArg (fun ψ : FinPtd.of.{u} m ⟶ FinPtd.of l => ComposableArrows.mk₁ ψ)
      (hidx : (FrFam.indexFunctor n).map g = φ))

end FieldTheoryResults.DefectTriple

end
