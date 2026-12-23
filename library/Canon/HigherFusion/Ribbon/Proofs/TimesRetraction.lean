import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.TangleGeneral.Continuous.Proofs.MovedMember

/-!
# Retractions onto families of labelled tangles in the times

The points of a family of labelled tangles form a fibrewise submanifold of the times, and near
each of its points the times retract onto it by a map that is smooth along the fibres.

## Main definitions

* `HigherFusion.timesTotal v`: the times and parameters of the points of a family.

## Main results

* `HigherFusion.isFibrewiseSubmanifold_timesTotal`
* `HigherFusion.exists_retraction_timesTotal`
-/

open Set Canon.Bordism HigherBord
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ} {P : Type} [TopologicalSpace P] {v : P → TangMember π K}

/-- The times of the points of a family, with their parameters. -/
def timesTotal (v : P → TangMember π K) : Set (((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P) :=
  {q | inclLinear (k + n) 0 q.1 ∈ (v q.2).base.union}

/-- The times of a family form a fibrewise submanifold. -/
theorem isFibrewiseSubmanifold_timesTotal (hv : IsTangFamily v) :
    IsFibrewiseSubmanifold n (timesTotal v) := by
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have h := (isParamFamilyIn_part G hG hv).isFibrewiseSubmanifold
  convert h using 1
  ext q
  change _ ↔ paramIncl 0 q ∈ G.part 0
  rw [paramIncl_eq]
  exact (Set.ext_iff.1 (fibre_part_eq_union G hG q.2) _).symm

/-- **Local retractions along fibres.** Near each of its points the times retract onto a family by
a map smooth along fibres. -/
theorem exists_retraction_timesTotal (hv : IsTangFamily v)
    {p : ((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P} (hp : p ∈ timesTotal v) :
    ∃ (W : Set (((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P))
      (R : ((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P → (Fin 0 → ℝ) × (Fin (k + n) → ℝ)),
      IsOpen W ∧ p ∈ W ∧ IsSmoothAlongFibres R W ∧ (∀ q ∈ W, (R q, q.2) ∈ timesTotal v) ∧
        ∀ q ∈ W, q ∈ timesTotal v → R q = q.1 := by
  obtain ⟨T, pr, O, W, σ, -, -, -, hO, hW, hpW, hσ, hval, huniq⟩ :=
    (isFibrewiseSubmanifold_timesTotal hv).exists_graph_preserving_map hp
      (0 : (Fin 0 → ℝ) × (Fin (k + n) → ℝ) →L[ℝ] Fin 0 → ℝ) fun w ↦
        ⟨0, Submodule.zero_mem _, Subsingleton.elim _ _⟩
  refine ⟨W ∩ {q | (pr q.1, q.2) ∈ O}, fun q ↦ σ (pr q.1, q.2),
    hW.inter (hO.preimage ((pr.continuous.comp continuous_fst).prodMk continuous_snd)),
    ⟨hpW, (huniq p hpW hp).1⟩, (hσ.comp_right hO pr).mono inter_subset_right,
    fun q hq ↦ (hval _ hq.2).1, fun q hq hqS ↦ (huniq q hq.1 hqS).2⟩

end HigherFusion

end
