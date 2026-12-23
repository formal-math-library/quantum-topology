/-
Embeddings of open parts of framed Euclidean space.
-/
import Canon.Lemmas.FactorizationHomology.FramedEmbedding
import Canon.Lemmas.FactorizationHomology.FramedManifold
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Embeddings of open parts of `ℝ^n`

An injective smooth map between open parts of `ℝ^n`, with paths of invertible matrices from the
identity to its differentials, is an embedding of the framed manifolds they are.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.openPart hU`: the framed manifold.
* `FieldTheoryResults.DefectTriple.isEmb1_openPart`: the criterion.
-/

open CategoryTheory Topology FactorizationHomology Filter
open scoped unitInterval ContDiff

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {n : ℕ} {U V : Set (Fin n → ℝ)}

/-- An open part of `ℝ^n` as a framed manifold. -/
abbrev openPart (hU : IsOpen U) : FramedManifold n :=
  (FramedManifold.lin (1 : GLn n)).restrict {y | y.2 ∈ U} (hU.preimage continuous_snd)

variable {hU : IsOpen U} {hV : IsOpen V}

/-- The points of an open part. -/
theorem mem_support_openPart {y : Inf n} :
    y ∈ (openPart hU).support ↔ y.1 = 0 ∧ y.2 ∈ U :=
  (FramedManifold.mem_support_restrict_iff _ _ _).trans
    (and_congr_left' FrGraph.mem_support_lin_iff)

/-- The coordinates of a point of an open part. -/
abbrev coord (p : (openPart hU).support) : Fin n → ℝ :=
  (p : Inf n).2

/-- The coordinates lie in the part. -/
theorem coord_mem (p : (openPart hU).support) : coord p ∈ U :=
  (mem_support_openPart.1 p.2).2

/-- The coordinates are continuous. -/
theorem continuous_coord : Continuous (coord : (openPart hU).support → Fin n → ℝ) :=
  continuous_snd.comp continuous_subtype_val

/-- A point is its coordinates. -/
theorem coord_injective : Function.Injective (coord : (openPart hU).support → Fin n → ℝ) :=
  fun p q h => Subtype.ext (Prod.ext
    ((mem_support_openPart.1 p.2).1.trans (mem_support_openPart.1 q.2).1.symm) h)

/-- The point with given coordinates. -/
def partPoint (hU : IsOpen U) (x : U) : (openPart hU).support :=
  ⟨((0 : ℕ → ℝ), x.1), mem_support_openPart.2 ⟨rfl, x.2⟩⟩

/-- The point depends continuously on the coordinates. -/
theorem continuous_partPoint : Continuous (partPoint hU) :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

/-- An open part is homeomorphic to the set of its coordinates. -/
def coordHomeomorph (hU : IsOpen U) : (openPart hU).support ≃ₜ U where
  toFun p := ⟨coord p, coord_mem p⟩
  invFun := partPoint hU
  left_inv _ := coord_injective rfl
  right_inv _ := rfl
  continuous_toFun := continuous_coord.subtype_mk _
  continuous_invFun := continuous_partPoint

/-- The coordinates are an open embedding. -/
theorem isOpenEmbedding_coord :
    IsOpenEmbedding (coord : (openPart hU).support → Fin n → ℝ) :=
  hU.isOpenEmbedding_subtypeVal.comp (coordHomeomorph hU).isOpenEmbedding

/-- **An injective smooth map between open parts, with paths of invertible matrices from the
identity to its differentials, is an embedding.** -/
theorem isEmb1_openPart {j : C((openPart hU).support, (openPart hV).support)}
    {γ : C((openPart hU).support × I, GLn n)} (f : (Fin n → ℝ) → Fin n → ℝ)
    (hj : ∀ p, coord (j p) = f (coord p)) (hinj : Function.Injective j)
    (hs : ∀ p : (openPart hU).support, ContDiffAt ℝ ∞ f (coord p))
    (h₀ : ∀ p, γ (p, 0) = 1)
    (h₁ : ∀ p, HasFDerivAt f ((γ (p, 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (coord p)) :
    IsEmb1 (Sum.inr (openPart hU)) (Sum.inr (openPart hV)) j γ := by
  refine ⟨?_, h₀, fun r W F g hW hF hg => ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap j.continuous hinj
      (isOpenMap_iff_nhds_le.2 fun p => ?_)
    let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofUnit (γ (p, 1))
    have hst : HasStrictFDerivAt f (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (coord p) :=
      (hs p).hasStrictFDerivAt' (h₁ p) (by simp)
    rw [← map_le_map_iff (isOpenEmbedding_coord (hU := hV)).injective, map_map,
      isOpenEmbedding_coord.map_nhds_eq (j p), hj p, ← hst.map_nhds_eq_of_equiv,
      ← isOpenEmbedding_coord.map_nhds_eq p, map_map]
    exact le_of_eq (congrArg (fun φ => map φ (𝓝 p)) (funext fun q => (hj q).symm))
  · have hv : ∀ y : W, (F y).2 = coord (g y) := fun y => (congrArg Prod.snd (hg y)).symm
    refine ⟨0, fun y => (0, f (F y).2), fun y hy => ?_, fun y => ⟨?_, fun v w hw => ?_⟩⟩
    · have he : ContDiffAt ℝ ∞ f ((fun y' => (F y').2) y) := by
        dsimp only
        rw [hv ⟨y, hy⟩]
        exact hs _
      exact ((contDiffAt_const (c := (0 : Fin 0 → ℝ))).prodMk
        (he.comp y (hF.contDiffAt (hW.mem_nhds hy)).snd)).contDiffWithinAt
    · rw [toInf_zero]
      dsimp only
      rw [hv y, ← hj]
      exact Prod.ext (mem_support_openPart.1 (j (g y)).2).1 rfl
    · obtain ⟨⟨-, -, hw⟩, -⟩ := hw
      have he : HasFDerivAt f ((γ (g y, 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
          ((fun y' => (F y').2) (y : Fin n → ℝ)) := by
        dsimp only
        rw [hv y]
        exact h₁ _
      have hd : HasFDerivAt (fun y' => ((0 : Fin 0 → ℝ), f (F y').2))
          ((0 : (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ)).prod
            (((γ (g y, 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).comp
              ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ F y)))) y.1 :=
        (hasFDerivAt_const (0 : Fin 0 → ℝ) y.1).prodMk (HasFDerivAt.comp y.1 he
          ((hF.contDiffAt (hW.mem_nhds y.2)).differentiableAt (by simp)).hasFDerivAt.snd)
      rw [hd.fderiv, toInf_zero]
      exact ⟨⟨(mem_support_openPart.1 (j (g y)).2).1, rfl,
          congrArg ((γ (g y, 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) hw⟩,
        coord_mem (j (g y))⟩

end FieldTheoryResults.DefectTriple

end
