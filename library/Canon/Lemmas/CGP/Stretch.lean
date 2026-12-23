/-
A stretch of the line, and the Maslov index of two equal isotropic subspaces.
-/
import Canon.Lemmas.CGP.CylinderGluing

/-!
# A stretch of the line, and the Maslov index of two equal isotropic subspaces
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Set Filter Manifold QuantumGroup.UnrolledSl2

noncomputable section

namespace LinearMap.BilinForm

/-- The Maslov index of three subspaces vanishes when the last two are one subspace on which the
form vanishes, in any dimension: the quadratic form of the triple is then zero. -/
theorem maslovIndexB_eq_zero_of_isotropic_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (L₁ : Submodule ℝ V) {L : Submodule ℝ V}
    (hL : ∀ a ∈ L, ∀ b ∈ L, B a b = 0) : B.maslovIndexB L₁ L L = 0 := by
  have h0 : maslovForm B L₁ L L = 0 := by
    ext x
    obtain ⟨⟨x₁, x₂⟩, hx⟩ := x
    have hx' : x₁ ∈ L₁ ∧ x₂ ∈ L ∧ x₁ + x₂ ∈ L := by
      simpa [maslovDomain, Submodule.mem_prod, and_assoc] using hx
    have h := hL x₂ hx'.2.1 (x₁ + x₂) hx'.2.2
    simpa [maslovForm] using h
  have hneg : -(0 : QuadraticForm ℝ (maslovDomain L₁ L L)) = 0 := by
    ext x
    simp
  have h1 : sigNeg (0 : QuadraticForm ℝ (maslovDomain L₁ L L)) =
      sigPos (0 : QuadraticForm ℝ (maslovDomain L₁ L L)) := by
    rw [← sigPos_neg, hneg]
  rw [maslovIndexB, h0, h1, sub_self]

end LinearMap.BilinForm

namespace CGP

/-- A stretch of the line: a diffeomorphism which is the identity on `(-∞, ε / 4]` and far out
and sends `[ε / 2, ∞)` into `[3, ∞)`. -/
theorem exists_stretch {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono Φ ∧ (∀ t, 0 < deriv Φ t) ∧
      (∀ t, t ≤ ε / 4 → Φ t = t) ∧ (∀ t, ε / 2 ≤ t → 3 ≤ Φ t) ∧
      ∀ t, ε / 2 + 10 ≤ t → Φ t = t := by
  obtain ⟨Φ₁, hm₁, hd₁, hl₁, hr₁, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := ε / 4) (b := ε / 2) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := 3) (by linarith) one_pos
    one_pos (by linarith)
  obtain ⟨Φ₂, hm₂, hd₂, hl₂, hr₂, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := ε / 2 + 3) (b := ε / 2 + 10) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := -3) (by linarith)
    one_pos one_pos (by linarith)
  refine ⟨Φ₁.trans Φ₂, hm₂.comp hm₁, fun t => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : HasDerivAt Φ₁ (deriv Φ₁ t) t :=
      (Φ₁.contMDiff.contDiff.differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt Φ₂ (deriv Φ₂ (Φ₁ t)) (Φ₁ t) :=
      (Φ₂.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt
    have h3 : HasDerivAt (Φ₁.trans Φ₂) (deriv Φ₂ (Φ₁ t) * deriv Φ₁ t) t := h2.comp t h1
    rw [h3.deriv]
    exact mul_pos (hd₂ _) (hd₁ _)
  · show Φ₂ (Φ₁ t) = t
    rw [hl₁ t ht, hl₂ _ (by linarith)]
    ring
  · show 3 ≤ Φ₂ (Φ₁ t)
    rw [hr₁ t ht]
    refine le_trans ?_ (hm₂.monotone (show ε / 2 + 3 ≤ 1 * t + 3 by linarith))
    rw [hl₂ _ le_rfl]
    linarith
  · show Φ₂ (Φ₁ t) = t
    rw [hr₁ t (by linarith), hr₂ _ (by linarith)]
    ring

end CGP
