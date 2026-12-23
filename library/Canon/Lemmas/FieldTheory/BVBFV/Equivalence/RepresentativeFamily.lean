/-
Simultaneous changes of representatives along isotropic residual vectors.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Primitive
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Representative
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Transitive

/-!
# Changes along an isotropic family

The change of a representative along a residual vector `z` does not move the derivatives of the
action along the vectors orthogonal to `z`.  So the changes along an isotropic family can be made
one after another, and their total is the sum of the changes of the given action.

## Main results

* `BVBFV.insertion_representativeChange`: the derivatives of a change.
* `BVBFV.IsSolution.add_sum_representativeChange`: changes along an isotropic family.
* `BVBFV.exists_kernel_sum`: sums of kernels.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {ħ : ℝ}
  {S A B : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- A scaled primitive. -/
theorem IsPrimitiveTerm.smul {m : ℤ} (h : IsPrimitiveTerm m A B) (c : ℂ) :
    IsPrimitiveTerm m (c • A) (c • B) := by
  refine ⟨Submodule.smul_mem _ _ h.1, fun l hl => by rw [Pi.smul_apply, h.2.1 l hl, smul_zero],
    h.2.2.1.smul c, fun k v => funext fun l => ?_, h.2.2.2.2.1.smul c, ?_⟩
  · show c • A (leftPoint _ v :: l) = 0
    rw [show A (leftPoint _ v :: l) = 0 from congrFun (h.2.2.2.1 k v) l, smul_zero]
  · rw [derivation_smul, h.2.2.2.2.2]

/-- The derivatives of a change of representative along residual vectors. -/
theorem insertion_representativeChange {g : ℤ} {x : V g}
    (hA : ∀ (k : ℤ) (v : V k), insertion (leftPoint (boundaryFields P) v) A = 0)
    (hB : ∀ (k : ℤ) (v : V k), insertion (leftPoint (boundaryFields P) v)
      (derivation (boundaryDerivative P) A) = 0)
    (hK : ∀ (k : ℤ) (v : V k), insertion (leftPoint (boundaryFields P) v)
      (insertion (leftPoint (boundaryFields P) x) S) = 0) {k : ℤ} (v : V k) :
    insertion (leftPoint (boundaryFields P) v) (representativeChange b ħ x A S) =
      (boundaryCoeff n ħ * koszulSign ℂ 1 (-1 - g) * (b g k x v : ℝ)) •
        derivation (boundaryDerivative P) A := by
  funext l
  show _ * mul A _ (leftPoint _ v :: l) + _ * mul _ _ (leftPoint _ v :: l) = _ * _
  rw [mul_cons, mul_cons, hA, hK, hB, zero_mul', mul_zero', mul_zero',
    insertion_pairingFunctional, smul_mul', one_mul']
  simp [mul_assoc]

/-- A change of representative on two boundary fields. -/
theorem representativeChange_boundary {g : ℤ} (x : V g) (j j' : (boundaryFields P).Index)
    (v : (boundaryFields P).space j) (w : (boundaryFields P).space j') :
    representativeChange b ħ x A S [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] =
      ((ħ : ℂ) ^ 2 * koszulSign ℂ g g) *
        mul A (insertion (leftPoint (boundaryFields P) x) S)
          [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] := by
  simp [representativeChange, mul, splits, pairingFunctional]

variable {ι : Type*} {d : ι → ℤ} {z : ∀ i, V (d i)}
  {a a' : ι → List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- **Changes along an isotropic family** add to a solution with a cohomologous state, and the
derivatives along residual vectors change by the derivatives of the primitives. -/
theorem IsSolution.add_sum_representativeChange (hb : IsOddSymplectic b)
    (h : IsSolution b ħ S) {T : GradedBasis V → ℂ} (hT : IsHalfDensity T)
    (hzz : ∀ i j, b (d i) (d j) (z i) (z j) = 0)
    (hA : ∀ i, IsPrimitiveTerm (d i) (a i) (a' i))
    (hB : ∀ i (k : ℤ) (v : V k), insertion (leftPoint (boundaryFields P) v) (a' i) = 0)
    (hBk : ∀ i, HasKernels (a' i))
    (hK : ∀ i (k : ℤ) (v : V k), insertion (leftPoint (boundaryFields P) v)
      (insertion (leftPoint (boundaryFields P) (z i)) S) = 0)
    (hKd : ∀ i, derivation (boundaryDerivative P)
      (insertion (leftPoint (boundaryFields P) (z i)) S) = 0)
    (s : Finset ι) :
    IsSolution b ħ (S + ∑ i ∈ s, representativeChange b ħ (z i) (a i) S) ∧
      AreCohomologous b ħ (fun e => T e • exp S)
        (fun e => T e • exp (S + ∑ i ∈ s, representativeChange b ħ (z i) (a i) S)) ∧
      ∀ (k : ℤ) (v : V k),
        insertion (leftPoint (boundaryFields P) v)
            (S + ∑ i ∈ s, representativeChange b ħ (z i) (a i) S) =
          insertion (leftPoint (boundaryFields P) v) S + ∑ i ∈ s,
            (boundaryCoeff n ħ * koszulSign ℂ 1 (-1 - d i) * (b (d i) k (z i) v : ℝ)) • a' i := by
  classical
  have hd : ∀ i, derivation (boundaryDerivative P) (a i) = a' i := fun i => (hA i).2.2.2.2.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using h, by simpa using AreCohomologous.refl hb _, by simp⟩
  | insert i s hi ih =>
    obtain ⟨hs, heq, hins⟩ := ih
    set S' := S + ∑ i ∈ s, representativeChange b ħ (z i) (a i) S
    have hzi : insertion (leftPoint (boundaryFields P) (z i)) S' =
        insertion (leftPoint (boundaryFields P) (z i)) S := by
      rw [hins, Finset.sum_eq_zero fun j _ => by rw [hzz j i]; simp, add_zero]
    have hUi : representativeChange b ħ (z i) (a i) S =
        representativeChange b ħ (z i) (a i) S' := by
      simp only [representativeChange, hzi]
    have hsum : S + ∑ j ∈ insert i s, representativeChange b ħ (z j) (a j) S =
        S' + representativeChange b ħ (z i) (a i) S' := by
      rw [Finset.sum_insert hi, ← hUi, add_comm (representativeChange b ħ (z i) (a i) S),
        ← add_assoc]
    obtain ⟨hAm, hA1, hAg, hA0, hAk, -⟩ := hA i
    have hB' : ∀ (k : ℤ) (v : V k), insertion (leftPoint (boundaryFields P) v)
        (derivation (boundaryDerivative P) (a i)) = 0 := by
      rw [hd i]; exact hB i
    rw [hsum]
    refine ⟨hs.add_representativeChange hb hAm hA1 hAg hA0 hAk (hd i ▸ hBk i)
      (by rw [hzi]; exact hK i) (by rw [hzi]; exact hKd i),
      heq.trans hb (hs.areCohomologous_representativeChange hb hAm hA1 hAg hA0 hAk
        (hd i ▸ hBk i) (by rw [hzi]; exact hK i) (by rw [hzi]; exact hKd i) hT), fun k v => ?_⟩
    show insertion _ S' + insertion _ (representativeChange b ħ (z i) (a i) S') = _
    rw [hins, insertion_representativeChange hA0 hB' (by rw [hzi]; exact hK i), hd i,
      Finset.sum_insert hi]
    abel

/-- **Sums of kernels.** -/
theorem exists_kernel_sum (s : Finset ι)
    {k : ι → (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ}
    (hk : ∀ i, Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) (k i))
    (hk0 : ∀ i, ∀ z ∉ P.bPart ×ˢ P.aPart, k i z = 0) :
    ∃ K : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ,
      Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) K ∧ (∀ z ∉ P.bPart ×ˢ P.aPart, K z = 0) ∧
      kernelTermFunctional V K = ∑ i ∈ s, kernelTermFunctional V (k i) ∧
      ∀ (r r' : ℕ) (θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ)
        (φ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r']→L[ℝ] ℝ),
        Manifold.IsSmoothForm (𝓡 n) θ → Manifold.IsSmoothForm (𝓡 n) φ →
        (∀ i ∈ s, pairIntegral (k i) θ φ = 0) → pairIntegral K θ φ = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, Manifold.isSmoothForm_zero, fun _ _ => rfl, by simp [kernelTermFunctional_zero],
      fun r r' θ φ _ _ _ => ?_⟩
    rw [← zero_smul ℝ (0 : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z
      [⋀^Fin n]→L[ℝ] ℝ), pairIntegral_smul, zero_mul]
  | insert i s hi ih =>
    obtain ⟨K, hK, hK0, hKT, hKP⟩ := ih
    refine ⟨k i + K, (hk i).add hK, fun z hz => ?_, ?_, fun r r' θ φ hθ hφ h0 => ?_⟩
    · rw [Pi.add_apply, hk0 i z hz, hK0 z hz, add_zero]
    · rw [Finset.sum_insert hi, kernelTermFunctional_add (hk i) hK, hKT]
    · rw [pairIntegral_add (hk i) hK hθ hφ, h0 i (Finset.mem_insert_self i s),
        hKP r r' θ φ hθ hφ fun j hj => h0 j (Finset.mem_insert_of_mem hj), add_zero]

end BVBFV
