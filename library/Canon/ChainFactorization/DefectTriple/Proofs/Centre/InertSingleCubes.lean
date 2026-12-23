/-
Inert edges of families of single cubes.
-/
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LittleCubesModules
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.InertLabels

/-!
# Inert edges of families of single cubes

A coCartesian edge between families of single cubes has inert index and is coCartesian in the
part of single cubes, and out of every family of single cubes there is one that keeps any given
members (Lurie, *Higher algebra*, 2.1.1.20).

## Main results

* `FieldTheoryResults.DefectTriple.isInert_baseChain_singleCubes`.
* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_singleCubes`.
* `FieldTheoryResults.DefectTriple.exists_inert_singleCubes`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

open Squares (vertexMap)
open InertSlices (baseChain keptMembers)

variable {n : ℕ}

/-- A coCartesian edge between families of single cubes has inert index. -/
theorem isInert_baseChain_singleCubes (τ : (Δ[1] : SSet.{u}) ⟶ (singleCubes.{u} n : SSet.{u}))
    (hτ : IsCoCartesianEdge (cubeFamilies.proj.{u} n)
      (SSet.yonedaEquiv (τ ≫ (singleCubes.{u} n).ι))) :
    FinPtd.IsInert (baseChain (singleCubesProj n) τ).hom :=
  (congrArg (fun e : ComposableArrows FinPtd.{u} 1 => FinPtd.IsInert e.hom)
    (SSet.yonedaEquiv_comp τ (singleCubesProj n))).mpr (isInertEdge_singleCubes
      ((congrArg (IsCoCartesianEdge _) (SSet.yonedaEquiv_comp _ _)).mp hτ))

/-- A coCartesian edge between families of single cubes is coCartesian among them. -/
theorem isCoCartesianEdge_singleCubes (τ : (Δ[1] : SSet.{u}) ⟶ (singleCubes.{u} n : SSet.{u}))
    (hτ : IsCoCartesianEdge (cubeFamilies.proj.{u} n)
      (SSet.yonedaEquiv (τ ≫ (singleCubes.{u} n).ι))) :
    IsCoCartesianEdge (singleCubesProj n) (SSet.yonedaEquiv τ) :=
  isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _
    ((congrArg (IsCoCartesianEdge _) (SSet.yonedaEquiv_comp _ _)).mp hτ)

/-- Fine arrows that use sets with the same members of the family. -/
theorem fineUsing_congr {D : SSet.{u}} {t : D ⟶ NFin.{u}} {τ : (Δ[1] : SSet.{u}) ⟶ D}
    {S S' : Set ℕ} (h : ∀ i : Fin ((baseChain t τ).obj 0).card, (i : ℕ) ∈ S ↔ (i : ℕ) ∈ S') :
    ArrowLabels.fineUsing t (vertexMap (0 : Fin 2) ≫ τ) S =
      ArrowLabels.fineUsing t (vertexMap (0 : Fin 2) ≫ τ) S' := by
  have key : ∀ c : (Squares.cells (𝟙 D) (vertexMap (0 : Fin 2) ≫ τ)) _⦋0⦌,
      ArrowLabels.UsesOnly t S c ↔ ArrowLabels.UsesOnly t S' c := fun c => by
    obtain ⟨y, f, hf⟩ := InertSlices.exists_chain_eq (t := t) c
    simp only [ArrowLabels.UsesOnly, ArrowLabels.index]
    rw [hf]
    exact forall_congr' fun i => imp_congr (not_congr (h i)) Iff.rfl
  ext d x
  exact forall_congr' fun i => and_congr_right' (key _)

/-- **An inert edge out of a family of single cubes keeps any given members.** -/
theorem exists_inert_singleCubes (σ : (Δ[0] : SSet.{u}) ⟶ (singleCubes.{u} n : SSet.{u}))
    (S : Set ℕ) :
    ∃ τ : (Δ[1] : SSet.{u}) ⟶ (singleCubes.{u} n : SSet.{u}), vertexMap (0 : Fin 2) ≫ τ = σ ∧
      IsCoCartesianEdge (cubeFamilies.proj.{u} n)
        (SSet.yonedaEquiv (τ ≫ (singleCubes.{u} n).ι)) ∧
      ArrowLabels.fineUsing (singleCubesProj n) (vertexMap (0 : Fin 2) ≫ τ)
          (keptMembers (singleCubesProj n) τ) =
        ArrowLabels.fineUsing (singleCubesProj n) (vertexMap (0 : Fin 2) ≫ τ) S ∧
      ((baseChain (singleCubesProj n) τ).obj 1).card =
        Nat.card {i : Fin ((baseChain (singleCubesProj n) τ).obj 0).card // (i : ℕ) ∈ S} := by
  classical
  obtain ⟨o, rfl⟩ : ∃ o, σ = SSet.const o :=
    ⟨σ.app _ (stdSimplex.obj₀Equiv.symm 0), SSet.hom_ext fun d =>
      ConcreteCategory.hom_ext _ _ fun z => by
        obtain ⟨⟨k⟩⟩ := d
        refine Eq.trans ?_ (NatTrans.naturality_apply σ (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op _)
        exact congrArg (σ.app _) (SSet.stdSimplex.ext _ _ fun i =>
          Subsingleton.elim (α := Fin 1) _ _)⟩
  obtain ⟨⟨v, hv⟩, hs⟩ := o
  have hp : ∀ j, (FrOp.family v).piece j = Sum.inl 1 := (vertex_mem_fullSubcomplex_iff _).1 hs
  obtain ⟨m, rfl⟩ : ∃ m, v = FrOp.vertex (FrFam.of fun _ : Fin m => (Sum.inl 1 : Piece n)) :=
    ⟨(FrOp.family v).card, (FrOp.vertex_family v).symm.trans
      (congrArg (fun P : Fin (FrOp.family v).card → Piece n => FrOp.vertex (FrFam.of P))
        (funext hp))⟩
  let ε := Fintype.equivFin {i : Fin m // (i : ℕ) ∈ S}
  let α : Fin m → Option (Fin (Fintype.card {i : Fin m // (i : ℕ) ∈ S})) := fun i =>
    if h : (i : ℕ) ∈ S then some (ε ⟨i, h⟩) else none
  have hα : ∀ i j, α i = some j ↔ i = (ε.symm j).1 := fun i j => by
    simp only [α]
    split_ifs with h
    · rw [Option.some.injEq, ← ε.eq_symm_apply, Subtype.ext_iff]
    · simp only [false_iff]
      exact fun e => h (e ▸ (ε.symm j).2)
  obtain ⟨N, g, hg, hN, hi, hc⟩ := exists_isCoCartesianEdge_cubeFamilies.{u} (n := n)
    (fun _ : Fin m => 1) α
  have hN1 : ∀ j, N j = 1 := fun j => (hN j).trans (by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_eq_one]
    exact ⟨(ε.symm j).1, Finset.ext fun i => by simp [hα]⟩)
  have key : ∀ (w : (FrOp.{u} n) _⦋0⦌) (X : FrFam.{u} n), w = FrOp.vertex X →
      (∀ i, X.piece i = Sum.inl 1) → ∀ i, (FrOp.family w).piece i = Sum.inl 1 := by
    rintro _ X rfl h
    exact h
  have hmem : (⟨_, hg⟩ : (cubeFamilies.{u} n : SSet.{u}) _⦋1⦌) ∈
      (singleCubes.{u} n).obj (op ⦋1⦌) :=
    edge_mem_fullSubcomplex_of_mem (Edge.mk' _) (key _ _ (FrOp.δ_one_ofNerve_app_mk₁ g)
      fun _ => rfl) (key _ _ (FrOp.δ_zero_ofNerve_app_mk₁ g) fun i => congrArg Sum.inl (hN1 i))
  let x : (singleCubes.{u} n : SSet.{u}) _⦋1⦌ := ⟨_, hmem⟩
  have hx : (singleCubes.{u} n).ι.app _ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)) = ⟨_, hg⟩ :=
    congrArg ((singleCubes.{u} n).ι.app _) (Equiv.apply_symm_apply SSet.yonedaEquiv x)
  have hchain : baseChain (singleCubesProj n) (SSet.yonedaEquiv.symm x) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{u} m)
        (X₁ := FinPtd.of.{u} (Fintype.card {i : Fin m // (i : ℕ) ∈ S})) α :=
    (SSet.yonedaEquiv_comp _ _).trans ((congrArg ((cubeFamilies.proj.{u} n).app _) hx).trans
      ((FrOp.proj_app_edge g).trans
        (congrArg (fun φ : FinPtd.of.{u} m ⟶ FinPtd.of _ => ComposableArrows.mk₁ φ)
          (hi : (FrFam.indexFunctor n).map g = α))))
  refine ⟨SSet.yonedaEquiv.symm x, ?_, ?_, ?_, ?_⟩
  · rw [const_comp]
    refine congrArg SSet.const ((SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans ?_)
    exact Subtype.ext (Subtype.ext ((congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => (FrOp.{u} n).map φ.op _)
      (SimplexCategory.Hom.ext_zero_left _ (SimplexCategory.δ (1 : Fin 2)))).trans
        (FrOp.δ_one_ofNerve_app_mk₁ g)))
  · exact (congrArg (IsCoCartesianEdge _) ((SSet.yonedaEquiv_comp _ _).trans hx)).mpr hc
  · refine fineUsing_congr ?_
    simp only [keptMembers]
    rw [hchain]
    intro i
    change (∃ i' : Fin m, (i' : ℕ) = (i : ℕ) ∧ α i' ≠ none) ↔ _
    refine ⟨fun ⟨i', hi', hn⟩ => ?_, fun h => ⟨i, rfl, ?_⟩⟩
    · by_contra h
      exact hn (dif_neg (hi' ▸ h))
    · rw [show α i = some (ε ⟨i, h⟩) from dif_pos h]
      exact Option.some_ne_none _
  · rw [hchain]
    exact (Nat.card_eq_fintype_card (α := {i : Fin m // (i : ℕ) ∈ S})).symm

end FieldTheoryResults.DefectTriple

end
