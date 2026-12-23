/-
Pointed actions on the fine arrows that use no member.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.FinalSlices
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ZeroFinal

/-!
# Fine arrows that use no member

The fine arrows out of a family of single cubes that use none of its members are the arrows out
of the empty family, where the identity is initial.  So every pointed action on them is final,
and there is one: the unit acts.

## Main results

* `FieldTheoryResults.DefectTriple.SliceActions.isStronglyFinal_fineMap_empty`.
* `FieldTheoryResults.DefectTriple.SliceActions.exists_isStronglyFinal_fineMap_empty`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple.SliceActions

open Squares (classSections cells cellsMap vertexMap)
open InertSlices (baseChain keptMembers)

variable {d : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}} {B : (cubeFamilies.{1} d : SSet.{1}) ⟶ V}

/-- In the slice under a vertex some vertex over it has an edge to every vertex. -/
theorem exists_edges_from_identity {X : SSet.{1}} [Quasicategory X]
    (σ : (Δ[0] : SSet.{1}) ⟶ X) :
    ∃ h₀ : (cells (𝟙 X) σ) _⦋0⦌,
      (altSlice.forget (σ ≫ 𝟙 X)).app _ h₀ = σ.app _ (stdSimplex.obj₀Equiv.symm 0) ∧
      ∀ l, Nonempty (Edge h₀ l) := by
  obtain ⟨x, rfl⟩ : ∃ x, σ = SSet.const x :=
    ⟨SSet.yonedaEquiv σ, SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm⟩
  have key : ∀ p : (Δ[0] : SSet.{1}) ⟶ X, p = SSet.const x → ∃ h₀ : (altSlice p) _⦋0⦌,
      (altSlice.forget p).app _ h₀ =
        (SSet.const x : (Δ[0] : SSet.{1}) ⟶ X).app _ (stdSimplex.obj₀Equiv.symm 0) ∧
      ∀ l, Nonempty (Edge h₀ l) := by
    rintro _ rfl
    exact ⟨_, SSet.yonedaEquiv_const x |>.trans (InfinityCat.const_app_vertex x _).symm,
      (HomInitial.isStronglyInitial_identity x).nonempty_edge⟩
  exact key _ (Category.comp_id _)

variable (hq : InfinityCat.IsSymmetricMonoidal q)
  (hB : IsSymMonFunctor (cubeFamilies.proj.{1} d) q B)

include hq hB

/-- Pointed actions on the fine arrows out of the empty family are final. -/
theorem isStronglyFinal_fineMap_of_zero (σ : (Δ[0] : SSet.{1}) ⟶ Targets d)
    (hσ : (singleCubesProj d).app _ (σ.app _ (stdSimplex.obj₀Equiv.symm 0)) = NFin.pt 0)
    (z : (actionsOn q B (fineMap σ Set.univ) : SSet.{1}) _⦋0⦌) : IsStronglyFinal z := by
  have := hq.isCoCartesianFibration.1
  have := quasicategory_cubeFamilies.{1} d
  have : Quasicategory (Targets d) := quasicategory_fullSubcomplex _
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  obtain ⟨h₀, hh₀, he⟩ := exists_edges_from_identity σ
  have h0 : ∀ c : (cells (𝟙 (Targets d)) σ) _⦋0⦌,
      ((ArrowLabels.chain (singleCubesProj d) c).obj 0).card = 0 := fun c =>
    (congrArg FinPtd.card (chain_obj_zero σ c)).trans
      (congrArg (fun v => FinPtd.card (nerveEquiv v)) hσ)
  have hfine : ∀ c : (cells (𝟙 (Targets d)) σ) _⦋0⦌, ArrowLabels.IsFine (singleCubesProj d) c ∧
      ArrowLabels.UsesOnly (singleCubesProj d) Set.univ c := fun c =>
    ⟨fun i => absurd (i.isLt.trans_eq (h0 c)) (Nat.not_lt_zero _), ArrowLabels.usesOnly_univ c⟩
  have hzero : ∀ l : (ArrowLabels.fineUsing (singleCubesProj d) σ Set.univ : SSet.{1}) _⦋0⦌,
      ∃ h, Nonempty (Edge h l) ∧ (cubeFamilies.proj.{1} d).app _
        ((fineMap σ Set.univ ≫ (FactorizationHomology.singleCubes.{1} d).ι).app _ h) =
          NFin.pt 0 := fun l => by
    refine ⟨⟨h₀, fun i => hfine _⟩, ?_, ?_⟩
    · obtain ⟨e⟩ := he l.1
      exact ⟨Edge.mk ⟨e.edge, fun i => hfine _⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)⟩
    · exact (congrArg ((singleCubesProj d).app _) hh₀).trans hσ
  have h := isStronglyFinal_of_zero (N := inertOver (cubeFamilies.proj.{1} d)
    (fineMap σ Set.univ ≫ (FactorizationHomology.singleCubes.{1} d).ι)) B hB.1 (fun l => ?_) hzero
  · rw [pointedActions_comp] at h
    exact h z
  · refine (congrArg (IsCoCartesianEdge _) (σ_naturality_apply _ 0 l)).mpr ?_
    exact isCoCartesianEdge_σ (isCoCartesianFibration_cubeFamilies.{1} d).1 _

/-- **Pointed actions on the fine arrows that use no member are final.** -/
theorem isStronglyFinal_fineMap_empty (σ : (Δ[0] : SSet.{1}) ⟶ Targets d)
    (z : (actionsOn q B (fineMap σ ∅) : SSet.{1}) _⦋0⦌) : IsStronglyFinal z := by
  have := quasicategory_cubeFamilies.{1} d
  have : Quasicategory (Targets d) := quasicategory_fullSubcomplex _
  obtain ⟨τ, hτσ, hτ, hK, hcard⟩ := exists_inert_singleCubes σ ∅
  obtain ⟨r, hr⟩ := exists_section_of_trivialFibrations
    (Squares.trivialFibrations_cellsMap_last (F := 𝟙 (Targets d)) τ)
  obtain ⟨e, -, he, hiff, -⟩ := exists_isStronglyFinal_kept hq hB τ hτ r hr
  subst hτσ
  have h₁ : (singleCubesProj d).app _
      ((vertexMap 1 ≫ τ).app _ (stdSimplex.obj₀Equiv.symm 0)) = NFin.pt 0 := by
    have hc : ((baseChain (singleCubesProj d) τ).obj 1).card = 0 := by
      have : IsEmpty {i : Fin ((baseChain (singleCubesProj d) τ).obj 0).card //
          (i : ℕ) ∈ (∅ : Set ℕ)} := ⟨fun i => i.2⟩
      exact hcard.trans Nat.card_of_isEmpty
    have e : (singleCubesProj d).app _ (τ.app _ (stdSimplex.obj₀Equiv.symm 1)) =
        nerveEquiv.symm ((baseChain (singleCubesProj d) τ).obj 1) := by
      change (τ ≫ (singleCubesProj d : Targets d ⟶ nerve FinPtd.{1})).app _ _ = _
      rw [← SSet.yonedaEquiv.symm_apply_apply
        (τ ≫ (singleCubesProj d : Targets d ⟶ nerve FinPtd.{1}))]
      exact (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans (ComposableArrows.ext₀ rfl)
    rw [Squares.vertexMap, const_comp, InfinityCat.const_app_vertex]
    exact e.trans (ComposableArrows.ext₀ (congrArg FinPtd.of hc))
  have key : ∀ (L : (cells (𝟙 (Targets d)) (vertexMap 0 ≫ τ)).Subcomplex),
      L = ArrowLabels.fineUsing (singleCubesProj d) (vertexMap 0 ≫ τ)
        (keptMembers (singleCubesProj d) τ) →
      ∀ z : (actionsOn q B (L.ι ≫ altSlice.forget ((vertexMap 0 ≫ τ) ≫ 𝟙 _)) : SSet.{1}) _⦋0⦌,
        IsStronglyFinal z := by
    rintro _ rfl z
    exact (hiff z).1 (isStronglyFinal_fineMap_of_zero hq hB _ h₁ _)
  exact key _ hK.symm z

/-- **Some pointed action on the fine arrows that use no member is final.** -/
theorem exists_isStronglyFinal_fineMap_empty (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) :
    ∃ z : (actionsOn q B (fineMap σ ∅) : SSet.{1}) _⦋0⦌, IsStronglyFinal z := by
  obtain ⟨z⟩ := exists_pointedAction
    (t := fineMap σ ∅ ≫ (FactorizationHomology.singleCubes.{1} d).ι)
    (N := inertOver (cubeFamilies.proj.{1} d)
      (fineMap σ ∅ ≫ (FactorizationHomology.singleCubes.{1} d).ι)) (q := q) B hB.1
    fun l hl => hB.2 _ hl
  rw [pointedActions_comp] at z
  exact ⟨z, isStronglyFinal_fineMap_empty hq hB σ z⟩

end FieldTheoryResults.DefectTriple.SliceActions

end
