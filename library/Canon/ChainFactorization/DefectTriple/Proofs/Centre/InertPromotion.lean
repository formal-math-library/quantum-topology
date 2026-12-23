/-
Edges among families of single cubes with inert index.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.InertSingleCubes
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitEdge

/-!
# CoCartesian edges with inert index among families of single cubes

A coCartesian edge with inert index among families of single cubes is coCartesian among all
families of cubes: it differs by an invertible edge from one, which lands among single cubes
(Lurie, *Higher algebra*, 2.1.1.20).

## Main results

* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_proj_of_singleCubes`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat ChainFactorization FactorizationHomology
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {n : ℕ}

/-- **CoCartesian edges with inert index among single cubes are coCartesian.** -/
theorem isCoCartesianEdge_proj_of_singleCubes (e : (singleCubes.{u} n : SSet.{u}) _⦋1⦌)
    (he : IsCoCartesianEdge (singleCubesProj n) e)
    (hi : NFin.IsInertEdge ((singleCubesProj n).app _ e)) :
    IsCoCartesianEdge (cubeFamilies.proj.{u} n) ((singleCubes.{u} n).ι.app _ e) := by
  have := quasicategory_cubeFamilies.{u} n
  have : Quasicategory (singleCubes.{u} n : SSet.{u}) := quasicategory_fullSubcomplex _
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
  have hα : ∀ j : Fin l, ∃! i : Fin m, FrFam.Hom.index f i = some j := by
    have h : (singleCubesProj n).app _ (⟨⟨_, hE⟩, hs⟩ : (singleCubes.{u} n : SSet.{u}) _⦋1⦌) =
        ComposableArrows.mk₁ ((FrFam.indexFunctor n).map f) := FrOp.proj_app_edge f
    rw [h] at hi
    exact hi
  obtain ⟨N, g, hg, hN, hgi, hgc⟩ := exists_isCoCartesianEdge_cubeFamilies.{u} (n := n)
    (fun _ : Fin m => 1) (FrFam.Hom.index f)
  obtain rfl : N = fun _ => 1 := funext fun j => (hN j).trans (by
    obtain ⟨i, hi, hu⟩ := hα j
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_eq_one]
    exact ⟨i, Finset.ext fun i' => by simpa using ⟨hu i', fun e => e ▸ hi⟩⟩)
  have key : ∀ (w : (FrOp.{u} n) _⦋0⦌) (X : FrFam.{u} n), w = FrOp.vertex X →
      (∀ i, X.piece i = Sum.inl 1) → ∀ i, (FrOp.family w).piece i = Sum.inl 1 := by
    rintro _ X rfl h
    exact h
  have hgs : (⟨_, hg⟩ : (cubeFamilies.{u} n : SSet.{u}) _⦋1⦌) ∈
      (singleCubes.{u} n).obj (op ⦋1⦌) :=
    edge_mem_fullSubcomplex_of_mem (Edge.mk' _) (key _ _ (FrOp.δ_one_ofNerve_app_mk₁ g)
      fun _ => rfl) (key _ _ (FrOp.δ_zero_ofNerve_app_mk₁ g) fun _ => rfl)
  let S : SSet.{u} := (singleCubes.{u} n : SSet.{u})
  let e₁ : S _⦋1⦌ := ⟨⟨_, hE⟩, hs⟩
  let e₀ : S _⦋1⦌ := ⟨⟨_, hg⟩, hgs⟩
  have hsrc : S.δ 1 e₀ = S.δ 1 e₁ := Subtype.ext (Subtype.ext
    ((FrOp.δ_one_ofNerve_app_mk₁ g).trans (FrOp.δ_one_ofNerve_app_mk₁ f).symm))
  let E₁ : Edge (S.δ 1 e₁) (S.δ 0 e₁) := Edge.mk' e₁
  let E₀ : Edge (S.δ 1 e₁) (S.δ 0 e₀) := Edge.mk e₀ hsrc rfl
  have he₀ : IsCoCartesianEdge (singleCubesProj n) E₀.edge :=
    isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ hgc
  have hbase : (singleCubesProj n).app _ E₀.edge = (singleCubesProj n).app _ E₁.edge :=
    (FrOp.proj_app_edge g).trans ((congrArg (fun φ : FinPtd.of.{u} m ⟶ FinPtd.of l =>
      ComposableArrows.mk₁ φ) (hgi : (FrFam.indexFunctor n).map g =
        (FrFam.indexFunctor n).map f)).trans (FrOp.proj_app_edge f).symm)
  obtain ⟨-, s, -, hs', hiso⟩ :=
    IsCoCartesianEdge.exists_comparison (D := FinPtd.{u}) (p := singleCubesProj n) he₀ (e₁ := E₁)
      he hbase
  obtain ⟨T⟩ := (TwoCells.nonempty_compStruct_iff E₀ s E₁).2 hs'
  let i := (singleCubes.{u} n).ι
  exact IsCoCartesianEdge.comp_of_homMk_eq (isCoCartesianFibration_cubeFamilies.{u} n).1
    (f := E₀.map i) (g := s.map i) (k := E₁.map i)
    (HomotopyCategory.homMk_comp_homMk (T.map i).toTruncated) hgc
    (isCoCartesianEdge_of_isInvertibleEdge (isCoCartesianFibration_cubeFamilies.{u} n).1 (s.map i)
      (LocalizationExistence.isInvertibleEdge_app i ((isInvertibleEdge_iff_isIso_homMk s).2 hiso)))

end FieldTheoryResults.DefectTriple

end
