/-
The face where the two points of the product of two forms and a kernel meet.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.BoundaryFaces
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Contraction
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.FormLimit
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace.EdgeLimit

/-!
# The face on the diagonal

Where the two points meet in the interior, the propagator integrates to one over their relative
positions, so that the product of the two forms at this point is left, up to a sign.

## Main results

* `BVBFV.wedgeValue_between`: the product of two forms of a base and one of the fibre between them.
* `BVBFV.interiorClusterFace_kernelFactors`: **the face on the diagonal.**

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

open FieldTheoryResults.BVBFV FieldTheoryResults.BVBFV.BulkFaceExample

variable {n : ℕ} {P : PolarisedManifold n} {η : P.PairForm n} {p q : ℕ}
  {b : P.PointForm q} {a : P.PointForm p}

/-- The product of a form of degree `q` and one of degree `p` in the base, and a form of degree `n`
between them, on a frame of the fibre. -/
theorem wedgeValue_between {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (β : X [⋀^Fin q]→L[ℝ] ℝ) (α : X [⋀^Fin p]→L[ℝ] ℝ) (A : (E × U) [⋀^Fin n]→L[ℝ] ℝ)
    (pr : X →L[ℝ] E) {D N : ℕ} (hD : q + p = D) (hN : n = N) (w : Fin D → X) (f : Fin N → U) :
    wedgeValue ([⟨q, β.compContinuousLinearMap (ContinuousLinearMap.fst ℝ X U)⟩,
        ⟨n, A.compContinuousLinearMap ((pr.comp (ContinuousLinearMap.fst ℝ X U)).prod
          (ContinuousLinearMap.snd ℝ X U))⟩,
        ⟨p, α.compContinuousLinearMap (ContinuousLinearMap.fst ℝ X U)⟩] : List (HomForm (X × U)))
        (Fin.append (fun i => (w i, (0 : U))) fun i => ((0 : X), f i)) =
      (-1) ^ (n * p) * (wedgeValue ([⟨q, β⟩, ⟨p, α⟩] : List (HomForm X)) w *
        A fun i => (0, f (Fin.cast hN i))) := by
  subst hD hN
  let B : List (HomForm X) := [⟨q, β⟩, ⟨p, α⟩]
  have hB : degreeSum B + 0 = q + p := rfl
  refine (wedgeValue_cons_congr _ (l' := [⟨p, α.compContinuousLinearMap
    (ContinuousLinearMap.fst ℝ X U)⟩, ⟨n, A.compContinuousLinearMap
      ((pr.comp (ContinuousLinearMap.fst ℝ X U)).prod (ContinuousLinearMap.snd ℝ X U))⟩])
    (degreeSum_perm (List.Perm.swap _ _ _)) (fun M v => wedgeValue_swap _ _ [] v) _).trans ?_
  refine congrArg (_ * ·) ((wedgeValue_append_frame B [⟨n, A⟩] pr hB w f).trans ?_)
  rw [Manifold.WedgeAlgebra.wedgeAt_comm, Nat.mul_zero, pow_zero, one_smul,
    Manifold.LocalCohomology.wedgeAt_degree_zero, mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [wedgeForm_apply]
    rfl
  · refine (fibreContraction_apply f _ _).trans ?_
    rw [wedgeValue_congr_cast _ (Nat.zero_add n).symm, wedgeValue_singleton_apply,
      Fin.append_left_nil _ _ rfl]
    rfl

/-- The tangent vectors of the face where two points meet, by those of the point and of the relative
positions. -/
abbrev diagonalProjection (n : ℕ) :
    (ConfigurationVector n (0 + 1) 0 × ConfigurationVector n 0 1) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n 0 1 :=
  ((bulkProjection n 0).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)

variable {σ : Fin (0 + 2) ⊕ Fin 0 ≃ Fin 2} (hσ : ∀ i : Fin (0 + 2), σ (Sum.inl i) = i)
  {x' : Fin (0 + 1) → P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint (x' 0))

include hσ in
/-- The points of the collapse. -/
theorem interiorClusterPoints_pair (ε t : ℝ) (u : ConfigurationVector n 0 1) (v : Fin (0 + 2)) :
    interiorClusterPoints σ x' ε t u v = interiorPoints (x' 0) ε t (0, u) v := by
  show Sum.elim _ _ (σ.symm v) = _
  rw [show σ.symm v = Sum.inl v from (Equiv.symm_apply_eq _).2 (hσ v).symm]
  rfl

include hσ in
/-- The velocities of the points of the collapse. -/
theorem bulkProjection_comp_interiorClusterDeriv_pair (x : P.M) (ε t : ℝ)
    (u : ConfigurationVector n 0 1) (v : Fin (0 + 2)) :
    (bulkProjection n (show Fin 2 from v)).comp (interiorClusterDeriv (m := 0) σ x ε t u) =
      (show (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n 0 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n 0 1) (𝓡∂ (n + 1))
          (fun z => interiorPoints x ε t z v) (0, u)).comp (diagonalProjection n) := by
  refine ContinuousLinearMap.ext fun z => ?_
  have hv : σ.symm v = Sum.inl v := (Equiv.symm_apply_eq _).2 (hσ v).symm
  simp only [interiorClusterDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply]
  rw [hv]
  rfl

include hσ hx in
/-- **The face on the diagonal** is a multiple of the product of the two forms. -/
theorem interiorClusterFace_kernelFactors (hη : IsSmoothOnTwoPoints P η)
    (hη1 : IsNormalisedAt η (x' 0)) (hb : Manifold.IsSmoothForm (𝓡∂ (n + 1)) b)
    (ha : Manifold.IsSmoothForm (𝓡∂ (n + 1)) a) (hpq : p + q = n + 1) (y : Fin 0 → P.N)
    (w : Fin ((0 + 1) * (n + 1) + 0 * n) → ConfigurationVector n (0 + 1) 0) :
    interiorClusterFace (m := 0) σ P.orientation (valueList (kernelData P η) (kernelFactors P b a))
        x' y w =
      -(-1) ^ (n * p) * wedgeValue ([⟨q, (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from
          b (x' 0)).compContinuousLinearMap (bulkProjection n 0)⟩,
        ⟨p, (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ from
          a (x' 0)).compContinuousLinearMap (bulkProjection n 0)⟩] :
            List (HomForm (ConfigurationVector n (0 + 1) 0))) w := by
  obtain ⟨A, hA, hA1⟩ := exists_edgeLimit hη hx hη1
  set W := wedgeValue ([⟨q, (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from
          b (x' 0)).compContinuousLinearMap (bulkProjection n 0)⟩,
        ⟨p, (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ from
          a (x' 0)).compContinuousLinearMap (bulkProjection n 0)⟩] :
            List (HomForm (ConfigurationVector n (0 + 1) 0))) w
  have hform : ∀ {r : ℕ} {f : P.PointForm r}, Manifold.IsSmoothForm (𝓡∂ (n + 1)) f →
      ContinuousWithinAt (Manifold.formInChartB (𝓡∂ (n + 1)) (x' 0) f) (range (𝓡∂ (n + 1)))
        (extChartAt (𝓡∂ (n + 1)) (x' 0) (x' 0)) := fun hf =>
    (Manifold.IsSmoothForm.contDiffWithinAt hf _).continuousWithinAt
  have hlim : ∀ ε u, ε ≠ 0 → Tendsto (fun t => wedgeValue (valueList (kernelData P η)
      (kernelFactors P b a) (interiorClusterPoints σ x' ε t u) y)
        (interiorClusterDeriv (m := 0) σ (x' 0) ε t u ∘
          Fin.append (fun i => (w i, 0)) fun i => (0, interiorFrame n 0 i))) (𝓝[>] 0)
      (𝓝 ((-1) ^ (n * p) * (W * A ε u fun i => (0, edgeFrame n i)))) := fun ε u hε => by
    have hp := fun (t : ℝ) (v : Fin (0 + 2)) => interiorClusterPoints_pair hσ (x' := x') ε t u v
    have hd := fun (t : ℝ) (v : Fin (0 + 2)) =>
      bulkProjection_comp_interiorClusterDeriv_pair hσ (x' 0) ε t u v
    have hpt := fun v : Fin (0 + 2) => ((tendstoWithDeriv_interiorPoints hx ε u v).comp
      (diagonalProjection n)).congr (.of_forall fun t => (hp t v).symm)
        (.of_forall fun t => (hd t v).symm)
    have hedge := (tendsto_compContinuousLinearMap ((hA ε u hε).congr'
      ((eventually_pullback_interiorPoints η hx ε u 0 1).mono fun t ht => ht.symm))
        (tendsto_const_nhds (x := diagonalProjection n))).congr
      (f₂ := fun t => (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
          [⋀^Fin n]→L[ℝ] ℝ from η (interiorClusterPoints σ x' ε t u 0,
            interiorClusterPoints σ x' ε t u 1)).compContinuousLinearMap
        (((bulkProjection n 0).comp (interiorClusterDeriv (m := 0) σ (x' 0) ε t u)).prod
          ((bulkProjection n 1).comp (interiorClusterDeriv (m := 0) σ (x' 0) ε t u)))) fun t => by
      rw [hp t 0, hp t 1]
      have h0 := hd t 0
      have h1 := hd t 1
      rw [h0, h1]
      rfl
    have h := tendsto_wedgeValue_three ((hpt 0).tendsto_pullback (hform hb)) hedge
      ((hpt 1).tendsto_pullback (hform ha))
        (Fin.append (fun i => (w i, 0)) fun i => (0, interiorFrame n 0 i))
    have hval := wedgeValue_between (E := EuclideanSpace ℝ (Fin (n + 1)))
      (U := ConfigurationVector n 0 1)
      ((show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from
          b (x' 0)).compContinuousLinearMap (bulkProjection n (0 : Fin (0 + 1))))
      ((show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ from
          a (x' 0)).compContinuousLinearMap (bulkProjection n (0 : Fin (0 + 1)))) (A ε u)
      (bulkProjection n (0 : Fin (0 + 1)))
      (show q + p = (0 + 1) * (n + 1) + 0 * n by omega) (show n = 0 * (n + 1) + 1 * n by omega) w
      (interiorFrame n 0)
    have h' := hval ▸ h
    refine h'.congr fun t => ?_
    rw [← wedgeValue_map_comp]
    rfl
  have hpart : ∀ ε : ℝ, ε ≠ 0 → (∫ u in interiorDomain (n := n) (j := 0) ε,
      limUnder (𝓝[>] 0) fun t => wedgeValue (valueList (kernelData P η) (kernelFactors P b a)
        (interiorClusterPoints σ x' ε t u) y) (interiorClusterDeriv (m := 0) σ (x' 0) ε t u ∘
          Fin.append (fun i => (w i, 0)) fun i => (0, interiorFrame n 0 i))) =
      (-1) ^ (n * p) * (W * ∫ u in interiorDomain (n := n) (j := 0) ε,
        A ε u fun i => (0, edgeFrame n i)) := fun ε hε => by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    exact congrArg _ (funext fun u => (hlim ε u hε).limUnder_eq)
  refine (congrArg₂ (fun r s : ℝ => (-1 : ℝ) ^ (n * 0 + 1) *
    (((sortingSign (interiorClusterOrder (n := n) (m := 0) σ) : ℤˣ) : ℤ) : ℝ) *
      chartSign P (x' 0) ^ (0 + 1) * (r - s)) (hpart 1 one_ne_zero)
        (hpart (-1) (neg_ne_zero.2 one_ne_zero))).trans ?_
  have hsign : (((sortingSign (interiorClusterOrder (n := n) (m := 0) σ) : ℤˣ) : ℤ) : ℝ) =
      (-1) ^ (n + 1) := by
    have h : sortingParity (interiorClusterOrder (n := n) (m := 0) σ) =
        (((n + 1) * (n + 1) : ℕ) : ℤ) := by
      simp [interiorClusterOrder, sortingParity, hσ]
    rw [sortingSign, h, Int.coe_negOnePow_natCast]
    push_cast
    rw [pow_mul]
    rcases neg_one_pow_eq_or ℝ (n + 1) with e | e <;> rw [e]
    · exact one_pow _
    · exact e
  rw [hsign]
  have hsq : (-1 : ℝ) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
  simp only [Nat.mul_zero, Nat.zero_add, pow_one]
  linear_combination (-(-1) ^ (n + 1) * (-1) ^ (n * p) * W) * hA1 - (-1) ^ (n * p) * W * hsq

end BVBFV
