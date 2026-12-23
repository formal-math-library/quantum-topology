/-
The almost complex structure of an orthonormal frame.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Framed
import Canon.Lemmas.EmbeddedContact.Nearby.Basic
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Ends.Tube
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure.Basic
import Canon.Lemmas.EmbeddedContact.Flat.Linearised.Basic

/-!
# The almost complex structure of a frame

A contact form with an orthonormal frame has an almost complex structure on the product with the
line: left multiplication by the Reeb field.  We show that it is smooth and compute it in
coordinates near a closed orbit.

## Main results

* `EmbeddedContact.Flat.isInvariantStructure_leftMul`: it is an invariant almost complex structure.
* `EmbeddedContact.Flat.tubeStructure_leftMul`: the structure in a framed tube.
-/

open Complex Manifold Manifold3 SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}

/-- **The structure of a frame** is an invariant almost complex structure. -/
theorem isInvariantStructure_leftMul (h : IsReebFrame o he α v) :
    IsInvariantStructure (leftMul he v) :=
  isInvariantStructure_leftMul_of_dotProduct h.contMDiff h.dotProduct_self

/-- **The structure of a frame in a framed tube.** -/
theorem tubeStructure_leftMul (h : IsReebFrame o he α v) {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
    (hΨ : IsFramedTube e α T ρ Ψ H) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ) (a b : ℝ) (w : ℂ) :
    tubeStructure (leftMul he v) Ψ p (a, b, w) =
      (-(b / (reebField H p).1), a * (reebField H p).1,
        a * (reebField H p).2 + I * (w - b / (reebField H p).1 * (reebField H p).2)) := by
  let B : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := he.toBasisAt (mem_univ (Ψ p))
  have hB k : B k = e k (Ψ p) := he.toBasisAt_coe (mem_univ (Ψ p)) k
  let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p
  have h0 : B 0 = D (reebField H p) := (hB 0).trans (hΨ.frame_zero p hp)
  have h1 : B 1 = D (0, 1) := (hB 1).trans (hΨ.frame_one p hp)
  have h2 : B 2 = D (0, I) := (hB 2).trans (hΨ.frame_two p hp)
  have hc : 1 - H p + ⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2 ≠ 0 := by
    intro hc
    refine B.ne_zero 0 ?_
    rw [h0, reebField, hc, inv_zero, zero_smul, map_zero]
  have hv : v (Ψ p) = ![1, 0, 0] := by
    have hR : IsReebVector α (Ψ p) (e 0 (Ψ p)) := by
      rw [hΨ.frame_zero p hp]
      exact hΨ.isReebVector hp rfl hc
    let u : Fin 3 → ℝ := ![1, 0, 0]
    have hu : e 0 (Ψ p) = ∑ k, u k • e k (Ψ p) := by simp [u, Fin.sum_univ_three]
    rw [hu] at hR
    have h3 : v (Ψ p) ⨯₃ u = 0 := by
      have h4 := hR.2 (∑ k, (v (Ψ p) ⨯₃ u) k • e k (Ψ p))
      rw [h.extDeriv_apply, triple_product_permutation, triple_product_permutation] at h4
      exact dotProduct_self_eq_zero.1 h4
    have h4 : u = (v (Ψ p) ⬝ᵥ u) • v (Ψ p) := by
      have h4 := cross_cross_eq_smul_sub_smul' (v (Ψ p)) (v (Ψ p)) u
      rw [h3, map_zero, h.dotProduct_self, one_smul] at h4
      exact (sub_eq_zero.1 h4.symm).symm
    have h5 : v (Ψ p) ⬝ᵥ u = 1 := by
      let A : TangentSpace (𝓡 3) (Ψ p) →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) (Ψ p)) ℝ (0 : Fin 1)).symm (α (Ψ p))
      have h5 : A (∑ k, u k • e k (Ψ p)) = 1 := hR.1
      have h6 : A (∑ k, v (Ψ p) k • e k (Ψ p)) = 1 := h.form_apply (Ψ p)
      have h7 : ∑ k, u k • e k (Ψ p) = (v (Ψ p) ⬝ᵥ u) • ∑ k, v (Ψ p) k • e k (Ψ p) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          rw [smul_smul]
          exact congrArg (· • e k (Ψ p)) (congrFun h4 k)
      rw [← h5, h7, map_smul, h6, smul_eq_mul, mul_one]
    rw [h5, one_smul] at h4
    exact h4.symm
  have hr : (reebField H p).1 ≠ 0 := by
    rw [reebField, Prod.smul_fst, smul_eq_mul, mul_one]
    exact inv_ne_zero hc
  set r := reebField H p
  have hD (c : Fin 3 → ℝ) : B.equivFun.symm c = D (c 0 • r + (0, c 1 + c 2 * I)) := by
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three, h0, h1, h2, ← map_smul, ← map_smul,
      ← map_smul, ← map_add, ← map_add]
    refine congrArg D (Prod.ext ?_ ?_)
    · simp
    · simp [add_assoc]
  have h3 (c : ℝ) (q : ℝ × ℂ) : Ends.tubeDeriv 1 Ψ p (c, q) = (c, D q) :=
    Prod.ext (one_smul ℝ c) rfl
  have hinv : (Ends.tubeDeriv 1 Ψ p).IsInvertible := by
    have h4 : Function.Surjective (Ends.tubeDeriv 1 Ψ p) := fun y =>
      ⟨(y.1, B.equivFun y.2 0 • r + (0, B.equivFun y.2 1 + B.equivFun y.2 2 * I)), by
        rw [h3, ← hD, LinearEquiv.symm_apply_apply]⟩
    have h5 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (Ends.tubeDeriv 1 Ψ p).toLinearMap) (by simp)).2 h4
    exact ⟨(LinearEquiv.ofBijective (Ends.tubeDeriv 1 Ψ p).toLinearMap
      ⟨h5, h4⟩).toContinuousLinearEquiv, rfl⟩
  set u := w - b / r.1 * r.2 with hu
  have h4 : D (b, w) = B.equivFun.symm ![b / r.1, u.re, u.im] := by
    rw [hD]
    refine congrArg D (Prod.ext ?_ ?_)
    · simp [div_mul_cancel₀ b hr]
    · change w = (b / r.1 : ℝ) • r.2 + (u.re + u.im * I)
      rw [re_add_im, real_smul, ofReal_div, hu, add_sub_cancel]
  have h5 : D (a * r.1, a * r.2 + I * u) = B.equivFun.symm ![a, -u.im, u.re] := by
    rw [hD]
    refine congrArg D (Prod.ext (add_zero (a * r.1)).symm ?_)
    change a * r.2 + I * u = a • r.2 + ((-u.im : ℝ) + u.re * I)
    nth_rw 1 [← re_add_im u]
    rw [real_smul, ofReal_neg]
    linear_combination (u.im : ℂ) * I_mul_I
  refine hinv.inverse_apply_eq.2 ((congrArg (leftMul he v (Ψ p)) ((h3 a (b, w)).trans
    (congrArg _ h4))).trans (((h3 _ _).trans (congrArg _ h5)).trans ?_).symm)
  have h6 (c : Fin 3 → ℝ) : leftMul he v (Ψ p) (a, B.equivFun.symm c) =
      (-(v (Ψ p) ⬝ᵥ c), B.equivFun.symm (a • v (Ψ p) + v (Ψ p) ⨯₃ c)) := by
    refine Eq.trans (b := (-(v (Ψ p) ⬝ᵥ B.equivFun (B.equivFun.symm c)),
      B.equivFun.symm (a • v (Ψ p) + v (Ψ p) ⨯₃ B.equivFun (B.equivFun.symm c)))) rfl ?_
    rw [LinearEquiv.apply_symm_apply]
  rw [h6, hv]
  refine Prod.ext ?_ (congrArg _ ?_)
  · simp
  · simp [cross_apply]

end EmbeddedContact.Flat
