/-
The boundary operator in terms of the faces of configuration spaces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.BoundaryField
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.SplitCollapse
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Term
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.PointKernel

/-!
# The boundary operator and the faces of configuration spaces

The boundary operator of `FieldTheoryResults.BVBFV` is that of `BVBFV`, whose terms are integrals over the
faces of configuration spaces with their boundary fields.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.boundaryOperator_eq`: the two operators agree on the functionals
  that are homogeneous in each entry, for any forms of the residual fields.
* `FieldTheoryResults.BVBFV.ResidualSpace.masterOperator_eq`: so do the operators `ħ² Δ + Ω`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {ι : Type} {inA : Bool}

section Words

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {G : GaugeData n M N} {S : List (G.variables ι).Point}

/-- A list is on a part when its entries are composite fields on this part. -/
theorem isOnPart_iff :
    IsOnPart G inA S ↔ ∀ x ∈ S, ∃ c, x.1 = Sum.inr c ∧ c.1 = inA := by
  refine forall₂_congr fun x _ => ?_
  obtain ⟨z | ⟨b, I, q⟩, α⟩ := x
  · simp [CompositeIndex.block?]
  · exact ⟨fun ⟨_, h⟩ => ⟨_, rfl, congrArg Prod.fst (Option.some.inj h)⟩,
      fun ⟨_, h, h'⟩ => ⟨_, congrArg some (Prod.ext (by rw [← h', ← Sum.inr.inj h]) rfl)⟩⟩

/-- The words of the composite fields of a list. -/
theorem blockWord_eq (hS : IsOnPart G inA S) :
    (⟨boundaryCount G S, blockWord S⟩ : Σ m, Fin m → List ι) =
      ⟨S.length, fun b => fieldWord (S.get b)⟩ := by
  refine List.ofFn_inj'.1 ?_
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  refine (map_boundaryPositions hS fun x =>
    ((CompositeIndex.block? x.1).getD (true, [])).2).trans ?_
  refine (List.map_congr_left fun x hx => ?_).trans
    ((List.map_map ..).symm.trans (congrArg (List.map fieldWord) (List.map_get_finRange S))).symm
  obtain ⟨c, hc, -⟩ := isOnPart_iff.1 hS x hx
  rw [fieldWord, hc]
  rfl

/-- The signed differential as a linear map. -/
theorem signedDeriv_apply {s : Set N} (hs : IsClosed s) (r : ℤ) (q : ℕ) (α : sideForms n N s q) :
    signedDeriv hs r q α = signedDerivative s r q α := by
  refine Subtype.ext (funext fun y => ?_)
  rw [signedDerivative_apply hs]
  exact (Int.cast_smul_eq_zsmul ℝ _ _).symm

end Words

variable {P : PolarisedManifold n} {W : ResidualSpace P} {V : BFLikeTheory n P.M (1 : ι → ℤ)}
  {ρ : Type} [Fintype ρ] {deg : ρ → ℕ}
  {chi : (r : ρ) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (deg r)]→L[ℝ] ℝ}
  {chiDual : (r : ρ) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - deg r)]→L[ℝ] ℝ}
  {F : List ((W.dataWith chi chiDual).variables ι).Point → StateRing}

/-- The part of the perturbation with a given number of bulk vertices. -/
theorem ResidualSpace.collapseTerm_eq [Fintype ι]
    (hF : ∀ rest i (c : ℝ) v, F (⟨i, c • v⟩ :: rest) = c • F (⟨i, v⟩ :: rest)) (k : ℕ)
    (l : List ((W.dataWith chi chiDual).variables ι).Point) :
    W.collapseTerm V k F l = _root_.BVBFV.collapseTerm V.toInteraction (W.dataWith chi chiDual)
      P.boundaryOrientation k F l := by
  classical
  rw [FurtherTheorems.BVBFVGluing.collapseTerm_eq_splitSum_collapsedValue, ← splitSum_finset_sum]
  refine Finset.sum_congr rfl fun inA _ => ?_
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  by_cases hS : IsOnPart (W.dataWith chi chiDual) inA s.1
  · refine (if_pos (isOnPart_iff.1 hS)).trans (Eq.trans ?_
      (congrArg (s.2.2 * ·) ((if_pos hS).trans (sum_collapsingGraph hS _))).symm)
    refine (congrArg (fun J : Σ m, Fin m → List ι => ∑ Γ : CollapsingGraph V inA k J.2,
      hbarPower (((k + 1).factorial : ℂ)⁻¹ * (-Complex.I) ^ Γ.loops *
          ((-1) ^ (n + 1) * Complex.I) ^ Γ.derivatives) (Γ.loops + Γ.derivatives) *
        (s.2.2 * valueAtField P.boundaryOrientation inA Γ.word
          (s.1.foldl timesField (1, W.sideForm Γ)) F s.2.1)) (blockWord_eq hS).symm).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Γ _ => (mul_left_comm _ _ _).trans (congrArg (s.2.2 * ·) ?_)
    exact (collapseScalar_mul_collapsedValue Γ hS (hF _)).symm
  · exact (if_neg fun h => hS (isOnPart_iff.2 h)).trans
      ((congrArg (s.2.2 * ·) (if_neg hS)).trans (mul_zero _)).symm

/-- The images of a vector under the de Rham differential. -/
theorem sumImage_deRhamField {R : Type} [CommRing R]
    (x : ((W.dataWith chi chiDual).variables ι).Point)
    {g : ((W.dataWith chi chiDual).variables ι).Point → R} (hg : ∀ i, g ⟨i, 0⟩ = 0) :
    (deRhamField P ι ρ deg).sumImage x g =
      ((boundaryDifferential (W.dataWith chi chiDual) x).map g).sum := by
  classical
  obtain ⟨z | ⟨inA, I, q⟩, α⟩ := x
  · exact DFinsupp.sum_zero_index
  · refine (DFinsupp.sum_single_index (hg _)).trans (Eq.trans ?_ List.sum_singleton.symm)
    exact congrArg (fun β => g ⟨Sum.inr (inA, I, q + 1), β⟩) (signedDeriv_apply _ _ q α)

/-- The derivation by the de Rham differential. -/
theorem boundaryDeRhamAux_eq
    (hF : ∀ pre rest i, F (pre ++ ⟨i, 0⟩ :: rest) = 0)
    (pre l : List ((W.dataWith chi chiDual).variables ι).Point) :
    boundaryDeRhamAux (W.dataWith chi chiDual) F pre l =
      koszulSign StateRing (-1) (((W.dataWith chi chiDual).variables ι).listDegree pre) *
        (deRhamField P ι ρ deg).derivation (fun k => F (pre ++ k)) l := by
  induction l generalizing pre with
  | nil => exact (mul_zero _).symm
  | cons x l ih =>
    rw [boundaryDeRhamAux, ih, GradedLinearMap.derivation, mul_add,
      sumImage_deRhamField _ fun i => hF pre l i, listDegree_append, koszulSign_add_right,
      mul_assoc]
    simp only [List.append_assoc, List.singleton_append]
    rw [show ((W.dataWith chi chiDual).variables ι).listDegree [x] = _ from List.sum_singleton]

variable [Fintype ι]
  (hF : ∀ pre rest i (c : ℝ) v, F (pre ++ ⟨i, c • v⟩ :: rest) = c • F (pre ++ ⟨i, v⟩ :: rest))

include hF

/-- **The boundary operator in terms of the faces of configuration spaces.** -/
theorem ResidualSpace.boundaryOperator_eq :
    W.boundaryOperator V F = _root_.BVBFV.boundaryOperator V.toInteraction (W.dataWith chi chiDual)
      P.boundaryOrientation F := by
  have h0 : ∀ pre rest i, F (pre ++ ⟨i, 0⟩ :: rest) = 0 := fun pre rest i => by
    have h := hF pre rest i 0 0
    rwa [zero_smul, zero_smul] at h
  refine funext fun l => congrArg₂ (· + ·)
    (congrArg (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 * ·) ?_) ?_
  · refine Eq.symm ((boundaryDeRhamAux_eq h0 [] l).trans ?_)
    rw [show GradedSpace.listDegree _ [] = 0 from rfl, koszulSign_zero_right, one_mul]
    rfl
  · exact congrArg PowerSeries.mk (funext fun K => Finset.sum_congr rfl fun k _ =>
      congrArg _ (W.collapseTerm_eq (hF []) k l))

omit hF in
/-- The operator of the modified quantum master equation in terms of the faces. -/
theorem ResidualSpace.masterOperator_eq
    {chi : (r : W.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ}
    {chiDual : (r : W.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ}
    {F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing}
    (hF : ∀ pre rest i (c : ℝ) v, F (pre ++ ⟨i, c • v⟩ :: rest) = c • F (pre ++ ⟨i, v⟩ :: rest)) :
    W.masterOperator V F = _root_.BVBFV.masterOperator V.toInteraction (W.dataWith chi chiDual)
      P.boundaryOrientation F :=
  congrArg (_ + ·) (W.boundaryOperator_eq hF)

end FieldTheoryResults.BVBFV
