/-
Collars of the unit sphere along which the strata of the largest functions are products.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Collar
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Cone
import Canon.Lemmas.DefectTQFT.SmoothBord.BallMove.Functions

/-!
# Collars of the sphere

Near the unit sphere the functions of a Pachner move are linear, so that the strata of the largest
ones are products of those in the sphere with the radius.

## Main results

* `DefectTQFT.isTransverseAt_roundSphere`, `DefectTQFT.eventually_isTransverseAt`: the strata of the
  sphere and of Euclidean space.
* `DefectTQFT.isOrientedIsoAt_outerCollar`, `DefectTQFT.isOrientedIsoAt_innerCollar`: the collars.
-/

open Set Filter Topology SignedModel MaximalAtlas OrientedStratified
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

universe v

namespace DefectTQFT

variable {n : ℕ}

/-- The functions `⟪p v, x⟫` on the unit sphere. -/
def sphereFunctions {V : Type v} (p : V → Euc (n + 1)) (x : UnitSphere n) (v : V) : ℝ :=
  ⟪p v, (x : Euc (n + 1))⟫_ℝ

/-- If `n + 3` points of `ℝ^(n + 1)` are in general position, then the largest ones of these
functions are transverse. -/
theorem isTransverseAt_roundSphere {p : Fin (n + 3) → Euc (n + 1)}
    (hp : ∀ v, AffineIndependent ℝ fun w : {w : Fin (n + 3) // w ≠ v} => p w) (x : UnitSphere n) :
    IsTransverseAt (roundSphere n) (sphereFunctions p) x := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ largest (sphereFunctions p x) := by
    by_contra! hall
    exact ne_zero_of_mem_unit_sphere x (eq_zero_of_forall_inner_eq hp fun v w =>
      (mem_largest.1 (hall w) v).antisymm (mem_largest.1 (hall v) w))
  exact isTransverseAt_inner_sphere_of_largest ((hp v).comp_embedding
    (Subtype.impEmbedding (· ∈ largest (sphereFunctions p x)) (· ≠ v) fun w hw h => hv (h ▸ hw)))

theorem eventually_isTransverseAt {p : Fin (n + 2) → Euc n} {c : Fin (n + 2) → ℝ}
    (hp : ∀ v, AffineIndependent ℝ fun w : {w : Fin (n + 2) // w ≠ v} => p w) (hc : c ≠ 0)
    (hc₀ : ∑ v, c v = 0) (hcp : ∑ v, c v • p v = 0) : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ x,
      IsTransverseAt (ofOrientation (Manifold.Orientation.euclidean n)) (raisedFunctions p (s • c))
        x := by
  filter_upwards [eventually_affineIndependent hp hc hc₀ hcp] with s hs x
  refine isTransverseAt_ofOrientation _ (.of_forall fun y => ?_) ?_
  · refine (contDiff_pi.2 fun v => ?_).contMDiff.contMDiffAt
    exact (contDiff_const.inner ℝ contDiff_id).add ((ballBump n).contDiff.mul contDiff_const)
  · simpa only [mfderiv_eq_fderiv] using hs x

variable {V : Type v} {p : V → Euc (n + 1)} {h : V → ℝ} {g : ℝ → ℝ}

/-- Outside the ball of radius `2 / 3` the functions are linear. -/
theorem raisedFunctions_exp_smul {r : UnitSphere n × ℝ} (hr : 2 / 3 < Real.exp (g r.2)) (v : V) :
    raisedFunctions p h (Real.exp (g r.2) • (r.1 : Euc (n + 1))) v =
      Real.exp (g r.2) * sphereFunctions p r.1 v := by
  have h1 : ballBump (n + 1) (Real.exp (g r.2) • (r.1 : Euc (n + 1))) = 0 :=
    (ballBump (n + 1)).zero_of_le_dist <| by
      simpa [norm_smul, Real.abs_exp, norm_eq_of_mem_sphere r.1, ballBump] using hr.le
  rw [raisedFunctions, h1, zero_mul, add_zero, real_inner_smul_right, sphereFunctions]

variable [Fintype V] [LinearOrder V]
  (hS : ∀ x, IsTransverseAt (roundSphere n) (sphereFunctions p) x)
  (hE : ∀ x, IsTransverseAt (ofOrientation (Manifold.Orientation.euclidean (n + 1)))
    (raisedFunctions p h) x)

theorem keepsLargest_exp_smul {q : UnitSphere n × ℝ} (hg : ∀ᶠ t in 𝓝 q.2, ContDiffAt ℝ ∞ g t)
    (hgq : 2 / 3 < Real.exp (g q.2)) :
    KeepsLargest (fun r : UnitSphere n × ℝ => sphereFunctions p r.1) (raisedFunctions p h)
      (fun r => Real.exp (g r.2) • (r.1 : Euc (n + 1))) q := by
  have hc : ∀ᶠ r : UnitSphere n × ℝ in 𝓝 q, ContinuousAt (fun r => Real.exp (g r.2)) r :=
    (continuousAt_snd.eventually hg).mono fun r hr =>
      Real.continuous_exp.continuousAt.comp (hr.continuousAt.comp continuousAt_snd)
  refine ⟨id, strictMono_id.strictMonoOn _, ?_, fun r => Real.exp (g r.2), ?_⟩
  · rw [Finset.image_id, ← largest_mul (Real.exp_pos (g q.2)) (sphereFunctions p q.1)]
    exact congrArg largest (funext (raisedFunctions_exp_smul hgq))
  · filter_upwards [hc, hc.self_of_nhds.eventually (lt_mem_nhds hgq)] with r hr hr'
    exact ⟨hr, Real.exp_pos _, fun v _ w _ => by
      simp only [id, raisedFunctions_exp_smul hr', mul_sub]⟩

/-- Outward collars of the sphere. -/
theorem isOrientedIsoAt_outerCollar {s : ℤˣ} {q : UnitSphere n × (Ici 0 : Set ℝ)}
    (hq : 0 < (q.2 : ℝ))
    (hg : ∀ᶠ t in 𝓝 (q.2 : ℝ), ContDiffAt ℝ ∞ g t) (hd : 0 < deriv g q.2)
    (hgq : 2 / 3 < Real.exp (g q.2)) :
    (Stratification.ofLargest s _ _ hS).prodHalf.IsOrientedIsoAt
      (Stratification.ofLargest s _ _ hE).toHalf (fun r => Real.exp (g r.2) • (r.1 : Euc (n + 1)))
      q := by
  have hd' : deriv (fun t => Real.exp (g t)) q.2 = Real.exp (g q.2) * deriv g q.2 :=
    deriv_exp (differentiableAt_of_deriv_ne_zero hd.ne')
  have hd'' := mul_pos (Real.exp_pos (g q.2)) hd
  exact isOrientedIsoAt_prodHalf_ofLargest hS hE hq
    (isLocalDiffeomorphAt_smul_sphere (q := (q.1, (q.2 : ℝ))) (hg.mono fun t ht => ht.exp)
      (Real.exp_pos _) (hd'.trans_ne hd''.ne'))
    (preservesAt_smul_sphere (g := fun t => Real.exp (g t)) (q := (q.1, (q.2 : ℝ)))
      (Real.exp_pos _) (hd''.trans_eq hd'.symm))
    (keepsLargest_exp_smul hg hgq)

/-- Inward collars of the sphere. -/
theorem isOrientedIsoAt_innerCollar {s : ℤˣ} {q : UnitSphere n × (Ici 0 : Set ℝ)}
    (hq : 0 < (q.2 : ℝ))
    (hg : ∀ᶠ t in 𝓝 (q.2 : ℝ), ContDiffAt ℝ ∞ g t) (hd : deriv g q.2 < 0)
    (hgq : 2 / 3 < Real.exp (g q.2)) :
    (Stratification.ofLargest s _ _ hS).prodHalf.rev.IsOrientedIsoAt
      (Stratification.ofLargest s _ _ hE).toHalf (fun r => Real.exp (g r.2) • (r.1 : Euc (n + 1)))
      q := by
  have hd' : deriv (fun t => Real.exp (g t)) q.2 = Real.exp (g q.2) * deriv g q.2 :=
    deriv_exp (differentiableAt_of_deriv_ne_zero hd.ne)
  have hd'' := mul_neg_of_pos_of_neg (Real.exp_pos (g q.2)) hd
  exact isOrientedIsoAt_rev_prodHalf_ofLargest hS hE hq
    (isLocalDiffeomorphAt_smul_sphere (q := (q.1, (q.2 : ℝ))) (hg.mono fun t ht => ht.exp)
      (Real.exp_pos _) (hd'.trans_ne hd''.ne))
    (preservesAt_neg_smul_sphere (g := fun t => Real.exp (g t)) (q := (q.1, (q.2 : ℝ)))
      (Real.exp_pos _) (hd'.trans_lt hd''))
    (keepsLargest_exp_smul hg hgq)

end DefectTQFT

end
