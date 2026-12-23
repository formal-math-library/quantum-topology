import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.FactorizationHomology.SingleCubes
import Canon.Lemmas.InfinityCat.FullPartCoCartesian
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.InertCubeEdges

/-!
# The inert morphisms of the little cubes

The families of unions of cubes are the envelope of the little cubes, the part on single cubes.  A
morphism of the little cubes is inert exactly when it is coCartesian in the envelope.

## Main results

* `FieldTheoryResults.DefectTriple.isInertEdgeOver_singleCubes_iff`.
* `FieldTheoryResults.DefectTriple.isOperadMap_singleCubes`: an algebra over the little cubes, read on single
  cubes.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {n : ℕ}

/-- An edge between families of single cubes is a morphism of these. -/
theorem exists_singleCubes_edge (e : (singleCubes.{u} n : SSet.{u}) _⦋1⦌) :
    ∃ (m l : ℕ) (f : FrFam.of.{u} (fun _ : Fin m => (Sum.inl 1 : Piece n)) ⟶
        FrFam.of fun _ : Fin l => Sum.inl 1) (h : _) (h' : _),
      e = ⟨⟨(FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f), h⟩, h'⟩ := by
  obtain ⟨⟨E, hE⟩, hs⟩ := e
  obtain ⟨⟨⟨m⟩, P⟩, ⟨⟨l⟩, Q⟩, f, rfl⟩ := FrOp.exists_eq_ofNerve_app_mk₁ E
  have hend : ∀ (v : (FrOp.{u} n) _⦋0⦌) (X : FrFam.{u} n), v = FrOp.vertex X →
      (∀ i, (FrOp.family v).piece i = Sum.inl 1) → ∀ i, X.piece i = Sum.inl 1 := by
    rintro _ X rfl h
    exact fun i => (FrOp.family_vertex X ▸ h : ∀ i, X.piece i = Sum.inl 1) i
  obtain rfl : P = fun _ => Sum.inl 1 := funext (hend _ _ (FrOp.δ_one_ofNerve_app_mk₁ f)
    ((vertex_mem_fullSubcomplex_iff _).1 ((singleCubes.{u} n).map (SimplexCategory.δ 1).op hs)))
  obtain rfl : Q = fun _ => Sum.inl 1 := funext (hend _ _ (FrOp.δ_zero_ofNerve_app_mk₁ f)
    ((vertex_mem_fullSubcomplex_iff _).1 ((singleCubes.{u} n).map (SimplexCategory.δ 0).op hs)))
  exact ⟨m, l, f, hE, hs, rfl⟩

/-- A coCartesian edge between families of single cubes lies over an inert map. -/
theorem isInertEdge_singleCubes {e : (singleCubes.{u} n : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (cubeFamilies.proj.{u} n) ((singleCubes.{u} n).ι.app _ e)) :
    NFin.IsInertEdge (((singleCubes.{u} n).ι ≫ cubeFamilies.proj n).app _ e) := by
  obtain ⟨m, l, f, hE, hs, rfl⟩ := exists_singleCubes_edge e
  refine (congrArg (fun e : ComposableArrows FinPtd.{u} 1 => FinPtd.IsInert e.hom)
    (FrOp.proj_app_edge f)).mpr ?_
  exact fun j => isInert_index_of_singles (⟨f, (pieces_of_edge_mem_cubeFamilies f hE).2.2⟩ :
    RectFam.cubes.{u} (n := n) (fun _ : Fin m => 1) ⟶ RectFam.cubes fun _ : Fin l => 1) hE he j

/-- **The inert edges of the little cubes** are those that are coCartesian in their envelope. -/
theorem isInertEdgeOver_singleCubes_iff (e : (singleCubes.{u} n : SSet.{u}) _⦋1⦌) :
    IsInertEdgeOver ((singleCubes.{u} n).ι ≫ cubeFamilies.proj n) e ↔
      IsCoCartesianEdge (cubeFamilies.proj.{u} n) ((singleCubes.{u} n).ι.app _ e) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  refine ⟨fun he => ?_, fun he => ⟨isInertEdge_singleCubes he,
    isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ he⟩⟩
  obtain ⟨m, l, f, hE, hs, rfl⟩ := exists_singleCubes_edge e
  have hi : FinPtd.IsInert (m := FinPtd.of m) (n := FinPtd.of l) (FrFam.Hom.index f) :=
    (congrArg (fun x : ComposableArrows FinPtd.{u} 1 => FinPtd.IsInert x.hom)
      (FrOp.proj_app_edge f)).mp he.1
  obtain ⟨N, g, hg, hN, hgi, hc⟩ := exists_isCoCartesianEdge_cubeFamilies.{u} (n := n)
    (fun _ : Fin m => 1) (FrFam.Hom.index f)
  refine isCoCartesianEdge_of_fullPart (isCoCartesianFibration_cubeFamilies.{u} n).1 he.2
    (e₀ := ⟨_, hg⟩) ?_ ?_ hc ?_
  · exact Subtype.ext ((FrOp.δ_one_ofNerve_app_mk₁ g).trans (FrOp.δ_one_ofNerve_app_mk₁ f).symm)
  · exact (FrOp.proj_app_edge g).trans ((congrArg
      (fun φ : FinPtd.of.{u} m ⟶ FinPtd.of l => ComposableArrows.mk₁ φ) hgi).trans
        (FrOp.proj_app_edge f).symm)
  · have hN1 : ∀ j, N j = 1 := fun j => by
      rw [hN, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_eq_one]
      obtain ⟨i, hij, hu⟩ := hi j
      exact ⟨i, Finset.ext fun i' => by
        rw [Finset.mem_filter_univ, Finset.mem_singleton]
        exact ⟨hu i', fun e => e ▸ hij⟩⟩
    have key : ∀ (v : (FrOp.{u} n) _⦋0⦌) (X : FrFam.{u} n), v = FrOp.vertex X →
        (∀ i, X.piece i = Sum.inl 1) → ∀ i, (FrOp.family v).piece i = Sum.inl 1 := by
      rintro _ X rfl h
      exact h
    exact key _ _ (FrOp.δ_zero_ofNerve_app_mk₁ g) fun i => congrArg Sum.inl (hN1 i)

/-- **A symmetric monoidal functor on families of unions of cubes is an algebra over the little
cubes.** -/
theorem isOperadMap_singleCubes {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (B : (FunTensor (cubeFamilies.proj.{u} n) q : SSet.{u}) _⦋0⦌) :
    IsOperadMap ((singleCubes.{u} n).ι ≫ cubeFamilies.proj n) q
      ((singleCubes.{u} n).ι ≫ (homVertexEquiv _ V).symm B.1) := by
  obtain ⟨hB, hc⟩ := (vertex_mem_fullSubcomplex_iff _).1 B.2.2
  refine ⟨congrArg ((singleCubes.{u} n).ι ≫ ·) hB, fun e he => ⟨?_, hc _
    ((isInertEdgeOver_singleCubes_iff e).1 he)⟩⟩
  exact (congrArg (fun g => NFin.IsInertEdge (g.app (op ⦋1⦌) ((singleCubes.{u} n).ι.app _ e)))
    hB).mpr he.1

end FieldTheoryResults.DefectTriple
