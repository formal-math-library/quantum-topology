/-
Continuity of a conformal net on a standard form.
-/
import Canon.ConformalNet.Axioms
import Canon.Lemmas.VonNeumann.NormalHom.Structure
import Canon.Lemmas.VonNeumann.StandardForm.ConeDistance
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Continuity of a conformal net on a standard form

A conformal net depends continuously on embeddings, also for the functionals of a standard form. So
unitaries of the standard form that keep the cone depend continuously on the diffeomorphisms of the
interval that they implement.

## Main results

* `ConformalNet.Net.SatisfiesAxioms.tendsto_inner_rep`: the functionals.
* `ConformalNet.Net.SatisfiesAxioms.tendsto_implementer`: the unitaries.
-/

open Filter Topology VonNeumannAlgebra
open scoped InnerProductSpace

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A : Net} {I J : Interval}

/-- **A conformal net is continuous for the functionals of a standard form**, uniformly on the
elements of norm at most one. -/
theorem Net.SatisfiesAxioms.tendsto_inner_rep (hA : A.SatisfiesAxioms) {k : ℕ → Interval.Emb I J}
    {l : Interval.Emb I J} (hk : Interval.Emb.TendstoSmooth k l) (S : StandardForm (A.alg J).alg)
    (ξ : S.space) {x : ℕ → (A.alg I).Elements} (hx : ∀ n, ‖(x n).1‖ ≤ 1) :
    Tendsto (fun n => ⟪ξ, S.rep (A.map (k n) (x n)) ξ⟫_ℂ - ⟪ξ, S.rep (A.map l (x n)) ξ⟫_ℂ) atTop
      (𝓝 0) := by
  obtain ⟨κ, ζ, hζ⟩ := IsNormalMap.exists_vecSum_eq_inner S.rep S.rep_normal ξ
  have hn : ∀ (e : Interval.Emb I J) n, ‖(A.map e (x n)).1‖ ≤ 1 := fun e n =>
    ((A.map_normal e).1 (x n)).trans (hx n)
  simp_rw [← hζ, ← vecSum_sub, vecSum_eq_tsum]
  rw [show (0 : ℂ) = ∑' _ : κ, 0 from tsum_zero.symm]
  refine tendsto_tsum_of_dominated_convergence (bound := fun i => 2 * ‖ζ i‖ ^ 2)
    (Summable.mul_left 2 (by simpa using (lp.memℓp ζ).summable (by norm_num))) (fun i => ?_)
    (Eventually.of_forall fun n i => ?_)
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hA.continuous k l hk (ζ i) (ζ i) (ε / 2) (half_pos hε)] with n h
    rw [dist_zero_right, sub_apply, inner_sub_right]
    exact (h (x n) (hx n)).trans_lt (half_lt_self hε)
  · have h₁ := ((A.map (k n) (x n)).1 - (A.map l (x n)).1).le_opNorm (ζ i)
    have h₂ := (norm_sub_le (A.map (k n) (x n)).1 (A.map l (x n)).1).trans
      (add_le_add (hn (k n) n) (hn l n))
    refine (norm_inner_le_norm _ _).trans ?_
    nlinarith [norm_nonneg (ζ i), mul_le_mul_of_nonneg_right h₂ (norm_nonneg (ζ i))]

/-- **Unitaries that keep the cone and implement embeddings near the identity are near the
identity.** -/
theorem Net.SatisfiesAxioms.tendsto_implementer (hA : A.SatisfiesAxioms)
    {k : ℕ → Interval.Emb J J} (hk : Interval.Emb.TendstoSmooth k (Interval.Emb.id J))
    {S : StandardForm (A.alg J).alg} {Z : ℕ → S.space ≃ₗᵢ[ℂ] S.space}
    (hZ : ∀ n x v, Z n (S.rep x v) = S.rep (A.map (k n) x) (Z n v))
    (hC : ∀ n v, v ∈ S.cone ↔ Z n v ∈ S.cone) (v : S.space) :
    Tendsto (fun n => Z n v) atTop (𝓝 v) := by
  refine S.cone_induction (P := fun v => Tendsto (fun n => Z n v) atTop (𝓝 v))
    (Equicontinuous.isClosed_setOfPred_tendsto (LipschitzWith.uniformEquicontinuous _ 1 fun n =>
      (Z n).lipschitz).equicontinuous continuous_id)
    (fun v w hv hw => by simpa only [map_add] using hv.add hw)
    (fun c v hv => by simpa only [map_smul] using hv.const_smul c) (fun ξ hξ => ?_) v
  choose x hx h using fun n => S.exists_norm_sub_sq_le (ξ := (Z n).symm ξ)
    ((hC n _).2 (by rwa [(Z n).apply_symm_apply])) hξ
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_)
    (((Real.continuous_sqrt.comp Complex.continuous_re).tendsto' 0 0 (by simp)).comp
      (hA.tendsto_inner_rep hk S ξ hx)))
  have e₁ : ‖Z n ξ - ξ‖ = ‖(Z n).symm ξ - ξ‖ := by
    rw [← (Z n).norm_map ((Z n).symm ξ - ξ), map_sub, (Z n).apply_symm_apply, norm_sub_rev]
  have e₂ : ⟪(Z n).symm ξ, S.rep (x n) ((Z n).symm ξ)⟫_ℂ =
      ⟪ξ, S.rep (A.map (k n) (x n)) ξ⟫_ℂ := by
    rw [← (Z n).inner_map_map, hZ, (Z n).apply_symm_apply]
  rw [e₁, ← abs_norm]
  refine Real.abs_le_sqrt ((h n).trans_eq ?_)
  simp only [e₂, A.map_id]

end ConformalNet
