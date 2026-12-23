import Canon.GPPV.Conjecture.Proofs.AffineBijection
import Canon.GPPV.Conjecture.Proofs.PlumbingLabels
import Canon.Lemmas.Checks.Plumbing.SpinCLabels

/-!
# The labels of a plumbed manifold and its spinᶜ structures

The labels of a plumbing tree up to equivalence are the spinᶜ structures of the plumbed manifold,
given as Euler structures.  Conjugation is the sign change of labels, and the class of a combination
of meridians moves a label by twice its coefficients.

## Main results

* `Plumbing.Graph.exists_mulVec_modEq_weight`: modulo two the weights are in the image of the
  linking matrix.
* `Plumbing.Graph.exists_labels_eulerStructure`: the labels of the spinᶜ structures.
-/

open Matrix Metric
open ConjectureProofs.GPPV (H1)
open scoped Manifold ContDiff

namespace Plumbing.Graph

variable {s : ℕ} {Γ : Graph s}

/-- **A characteristic sublink.**  Modulo two the vector of the weights is in the image of the
linking matrix. -/
theorem exists_mulVec_modEq_weight (Γ : Graph s) :
    ∃ x : Fin s → ℤ, ∀ v, (Γ.linkingMatrix *ᵥ x) v ≡ Γ.weight v [ZMOD 2] := by
  let A : Matrix (Fin s) (Fin s) (ZMod 2) := Γ.linkingMatrix.map Int.cast
  have hA (x : Fin s → ℤ) (v : Fin s) :
      ((Γ.linkingMatrix *ᵥ x) v : ZMod 2) = (A *ᵥ fun w => (x w : ZMod 2)) v := by
    simp [A, mulVec, dotProduct]
  suffices h : (fun v => (Γ.weight v : ZMod 2)) ∈ LinearMap.range A.mulVecLin by
    obtain ⟨x, hx⟩ := h
    refine ⟨fun v => (x v).val, fun v => (ZMod.intCast_eq_intCast_iff _ _ 2).1 ?_⟩
    rw [hA]
    simpa using congrFun hx v
  by_contra h
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  -- the functional is the product with a vector in the kernel
  let c : Fin s → ℤ := fun v => (f fun w => if v = w then 1 else 0).val
  have hc (y : Fin s → ZMod 2) : f y = (fun v => (c v : ZMod 2)) ⬝ᵥ y := by
    simp [c, dotProduct, f.pi_apply_eq_sum_univ y, mul_comm]
  have h1 := (ZMod.intCast_eq_intCast_iff _ _ 2).2
    (Checks.SpinCLabels.dotProduct_mulVec_modEq Γ c)
  have h2 : f (A.mulVecLin fun v => (c v : ZMod 2)) = 0 := by
    rw [← Submodule.mem_bot (ZMod 2), ← hf0]
    exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
  apply hf
  rw [hc] at h2 ⊢
  rw [← h2]
  have h3 : (fun v => (c v : ZMod 2)) ⬝ᵥ (fun v => (Γ.weight v : ZMod 2)) =
      ((Γ.weight ⬝ᵥ c : ℤ) : ZMod 2) := by
    simp [dotProduct, mul_comm]
  rw [h3, ← h1]
  simp [dotProduct, ← hA]

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s} {T : Knot.Tube L}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **The labels up to equivalence are the spinᶜ structures of the plumbed manifold.**  Every spinᶜ
structure `σ` of a plumbed rational homology sphere, given as an Euler structure, has a label `b σ`,
and every label is equivalent to exactly one of these.  Conjugation is the sign change, and the
class `μ n` of first homology, which the linking matrix presents, moves a label by `2 n`. -/
theorem exists_labels_eulerStructure [TopologicalSpace.MetrizableSpace M]
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) (h : Γ.IsPlumbingPresentation T o φ) :
    ∃ (μ : (Fin s → ℤ) →+ H1 M) (b : SmoothEulerStructure (𝓡 3) M → Fin s → ℤ),
      Function.Surjective μ ∧ (∀ x, μ x = 0 ↔ ∃ n, Γ.linkingMatrix *ᵥ n = x) ∧
      (∀ σ, Γ.IsSpinCLabel (b σ)) ∧ (∀ a, Γ.IsSpinCLabel a → ∃! σ, Γ.SameSpinCLabel (b σ) a) ∧
      (∀ σ, Γ.SameSpinCLabel (b σ.conj) (-b σ)) ∧
      ∀ n σ τ, SmoothEulerStructure.IsTranslate (μ n) σ τ ↔
        Γ.SameSpinCLabel (b σ + 2 • n) (b τ) := by
  obtain ⟨μ, hμ, hker, -⟩ := exists_presentation_linkingForm hM h
  obtain ⟨ι, hι, hconj⟩ := Supplements.GPPV.exists_equiv_isTranslate_conj hM o
  obtain ⟨x, hx⟩ := exists_mulVec_modEq_weight Γ
  choose ν hν using fun σ => hμ (ι σ)
  -- the label of a spin structure
  obtain ⟨a₀, ha₀, hμ₀⟩ : ∃ a, Γ.IsSpinCLabel a ∧ μ a = 0 := by
    refine ⟨Γ.linkingMatrix *ᵥ (x - 1), fun v => ?_, (hker _).2 ⟨_, rfl⟩⟩
    have h1 := Checks.SpinCLabels.linkingMatrix_mulVec_one Γ v
    have h2 := hx v
    rw [mulVec_sub, Pi.sub_apply, h1]
    simp only [Int.ModEq] at h2 ⊢
    omega
  have hsame (m n : Fin s → ℤ) : Γ.SameSpinCLabel (a₀ + 2 • m) (a₀ + 2 • n) ↔ μ m = μ n := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub, hker]
    refine exists_congr fun k => ?_
    rw [add_sub_add_left_eq_sub, ← smul_sub, eq_comm, smul_right_inj two_ne_zero]
  have hlabel (n : Fin s → ℤ) : Γ.IsSpinCLabel (a₀ + 2 • n) := fun v => by
    simpa [Int.ModEq] using ha₀ v
  refine ⟨μ, fun σ => a₀ + 2 • ν σ, hμ, hker, fun σ => hlabel _, fun a ha => ?_, fun σ => ?_,
    fun n σ τ => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, a = a₀ + 2 • n := by
      choose n hn using fun v => Int.modEq_iff_dvd.1 ((ha₀ v).trans (ha v).symm)
      exact ⟨n, funext fun v => by simpa using (eq_add_of_sub_eq' (hn v))⟩
    simpa only [hsame, hν] using ι.bijective.existsUnique (μ n)
  · rw [show -(a₀ + 2 • ν σ) = a₀ + 2 • (-a₀ - ν σ) by module, hsame, map_sub, map_neg, hμ₀, hν, hν,
      hconj, neg_zero, zero_sub]
  · rw [show a₀ + 2 • ν σ + 2 • n = a₀ + 2 • (ν σ + n) by module, hsame, map_add, hν, hν, hι,
      eq_comm]

end Plumbing.Graph
