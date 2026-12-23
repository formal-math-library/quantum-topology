/-
Straightening the rays of a rounded polygon.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.RaySigns
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.RoundedRays
import Canon.Lemmas.LowDimensionalTopology.Tower.RayTube.Chart

/-!
# Straightening the rays of a rounded polygon

Near a vertex the rounded polygon runs forwards through the plane of the rays, and elsewhere along
the edge, so the rays turn forwards about it.  In oriented charts about the components one
homeomorphism takes all short rays onto twisted radii.

## Main results

* `LowDimensionalTopology.Tower.Tube.exists_inner_cross_rayVel_pos`: the rays turn forwards.
* `LowDimensionalTopology.Tower.Tube.exists_straightened_rays`.

This file contains auxiliary lemmas only.
-/

open Set Filter Reidemeister Topology
open Knot (cross)
open scoped Real RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

variable {k n : ℕ} {v : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)}
  {ν : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
  {o : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)}

/-- **The rays turn forwards about the rounded polygon.** -/
theorem exists_inner_cross_rayVel_pos [NeZero n]
    (hfr : IsTubeFrame (cyclicNext (Fin k) n) v ν o)
    (hpos : ∀ a, 0 < ⟪v (cyclicNext (Fin k) n a) - v a, cross (o a 0) (o a 1)⟫) {e : ℝ}
    (he : 0 < e) (he4 : e ≤ 1 / 4) :
    ∃ δ > 0, δ ≤ π ∧ ∀ i θ u β, β ∈ Ioo (0 : ℝ) δ ∨ θ = 0 ∧ β ∈ Ioo (0 : ℝ) π →
      0 < ⟪deriv (fun s => roundedCurve e v i (s * (n / (2 * π)))) θ,
        cross (rayVel o i (Circle.exp θ, u)) (rayVel o i (Circle.exp θ, u * Circle.exp β))⟫ := by
  set next := cyclicNext (Fin k) n with hnext
  obtain ⟨δ, hδ, hedge⟩ := exists_inner_cross_rayDir_pos hfr hpos
  refine ⟨min δ π, lt_min hδ Real.pi_pos, min_le_right _ _, fun i θ u β hβ => ?_⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  set x := θ * (n / (2 * π)) with hx
  have hxθ : θ = x * (2 * π / n) := by rw [hx]; field_simp
  have hd := (hasDerivAt_roundedCurve he he4 v i x).scomp θ
    (by simpa using (hasDerivAt_id θ).mul_const ((n : ℝ) / (2 * π)))
  rw [show deriv (fun s => roundedCurve e v i (s * (n / (2 * π)))) θ = _ from hd.deriv,
    real_inner_smul_left]
  refine mul_pos (by positivity) ?_
  rcases le_or_gt |x - round x| (1 / 4) with h4 | h4
  · -- at the nearest vertex
    have hβ' : β ∈ Ioo 0 π := hβ.elim (fun h => ⟨h.1, h.2.trans_le (min_le_right _ _)⟩) And.right
    set a : Fin k × ZMod n := (i, ((round x : ℤ) : ZMod n)) with ha
    set b : Fin k × ZMod n := (i, ((round x - 1 : ℤ) : ZMod n)) with hb
    have hba : next b = a := by simp [hnext, ha, hb, cyclicNext]
    have hna : next a = (i, ((round x + 1 : ℤ) : ZMod n)) := by simp [hnext, ha, cyclicNext]
    have hglue : ∀ (c : Fin k × ZMod n) (y : Circle),
        rayDir o c 1 y = rayDir o (next c) 0 y := fun c y => by
      rw [rayDir_of_ge o (by norm_num), rayDir_of_le o (by norm_num)]
    obtain ⟨h1, h2⟩ := abs_le.1 h4
    have hvel : ∀ w, rayVel o i (Circle.exp θ, w) = rayDir o a 0 w := fun w => by
      rw [rayVel, hxθ]
      rcases le_total 0 (x - round x) with h | h
      · rw [show x = ((round x : ℤ) : ℝ) + (x - round x) by ring,
          edgewise_exp_of_mem (f := fun a q => rayDir o a q.1 q.2) hglue i (round x)
            ⟨h, by linarith⟩, ← ha, rayDir_of_le o h2, rayDir_of_le o (by norm_num)]
      · rw [show x = ((round x - 1 : ℤ) : ℝ) + (x - round x + 1) by push_cast; ring,
          edgewise_exp_of_mem (f := fun a q => rayDir o a q.1 q.2) hglue i (round x - 1)
            ⟨by linarith, by linarith⟩, ← hb, rayDir_of_ge o (by linarith), ← hnext, hba,
          rayDir_of_le o (by norm_num)]
    rw [hvel, hvel]
    refine inner_cross_rayDir_pos_of_le hfr hpos a (by norm_num) ?_ u hβ'
    have hp := cornerRamp_slope_mem e (x - round x)
    have hin := hfr.into b
    rw [hba] at hin
    have hout := hfr.out a
    rw [hna] at hout
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases hp.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h hout, mul_nonneg (sub_nonneg.2 hp.2) hin.le]
  · -- along an edge
    have hβ' : β ∈ Ioo 0 δ := by
      rcases hβ with h | ⟨h, -⟩
      · exact ⟨h.1, h.2.trans_le (min_le_left _ _)⟩
      · exfalso
        rw [hx, h, zero_mul, round_zero, Int.cast_zero, sub_zero, abs_zero] at h4
        linarith
    have hd2 := (hasDerivAt_roundedCurve_of_le he he4 v i (he4.trans h4.le)).unique
      (hasDerivAt_roundedCurve he he4 v i x)
    rw [← hd2, show rayVel o i (Circle.exp θ, u) = _ from
        edgewise_exp (fun a q => rayDir o a q.1 q.2) i θ u,
      show rayVel o i (Circle.exp θ, u * Circle.exp β) = _ from
        edgewise_exp (fun a q => rayDir o a q.1 q.2) i θ (u * Circle.exp β)]
    have h := hedge (i, ((⌊x⌋ : ℤ) : ZMod n)) (Int.fract x)
      ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ u β hβ'
    simpa [cyclicNext] using h

/-- **The short rays are straightened.**  In oriented charts about the components a homeomorphism
takes them onto twisted radii, and a homotopy off the component joins a ray loop to a twisted
longitude. -/
theorem exists_straightened_rays [NeZero n]
    (hfr : IsTubeFrame (cyclicNext (Fin k) n) v ν o)
    (hpos : ∀ a, 0 < ⟪v (cyclicNext (Fin k) n a) - v a, cross (o a 0) (o a 1)⟫) {e : ℝ}
    (he : 0 < e) (he4 : e ≤ 1 / 4) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hinj : ∀ i, InjOn (tubeRayPoint (roundLoop v e i) (rayVel o i)) (univ ×ˢ Ioc 0 s₀))
    {j : Fin k → Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Fin k → EuclideanSpace ℝ (Fin 3) → ℂ}
    (hj : ∀ i, IsOpenEmbedding (j i))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (j i)))
    (hψ : ∀ i, ContDiffOn ℝ 1 (ψ i) (range (j i))) (hψj : ∀ i p, ψ i (j i p) = p.2)
    (hcore : ∀ i z, j i (z, 0) = roundLoop v e i z)
    (hsign : ∀ i θ a b, 0 < ⟪deriv (fun s => roundedCurve e v i (s * (n / (2 * π)))) θ,
      cross a b⟫ → 0 < planeCross (fderiv ℝ (ψ i) (roundLoop v e i (Circle.exp θ)) a)
        (fderiv ℝ (ψ i) (roundLoop v e i (Circle.exp θ)) b)) :
    ∃ (t : Fin k → ℤ) (r : ℝ), 0 < r ∧ r ≤ s₀ ∧ ∀ ε ∈ Ioc 0 r,
      (∃ Ψ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), ∀ i x, ∀ s ∈ Icc 0 ε,
        Ψ (roundLoop v e i x.1 + s • rayVel o i x) =
          j i (x.1, s • ((x.1 ^ t i * x.2 : Circle) : ℂ))) ∧
      ∀ i, ∃ H : ℝ × Circle → EuclideanSpace ℝ (Fin 3), Continuous H ∧
        (∀ p z, H p ≠ roundLoop v e i z) ∧
        (∀ z, H (0, z) = roundLoop v e i z + ε • rayVel o i (z, 1)) ∧
        ∀ z, H (1, z) = j i (z, ε • ((z ^ t i : Circle) : ℂ)) := by
  obtain ⟨δ, hδ, -, hgo⟩ := exists_inner_cross_rayVel_pos hfr hpos he he4
  choose t r hr hrs hall using fun i => exists_homeomorph_tubeRayPoint (hj i) (hψ i) (hψj i)
    (hcore i) (continuous_rayVel o i) hs₀ (hinj i) hδ
    (fun z u β hβ => by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      exact hsign i θ _ _ (hgo i θ u β (Or.inl hβ)))
    (z₀ := Circle.exp 0)
    fun u β hβ => hsign i 0 _ _ (hgo i 0 u β (Or.inr ⟨rfl, hβ⟩))
  obtain ⟨R, ⟨hR, hRs⟩, hR0⟩ := ((eventually_all.2 fun i =>
    Filter.eventually_of_mem (Ioc_mem_nhdsGT (hr i)) fun x hx => hx.2).and
      (Filter.eventually_of_mem (Ioc_mem_nhdsGT hs₀) fun x hx => hx.2) |>.and
        self_mem_nhdsWithin).exists
  refine ⟨t, R, hR0, hRs, fun ε hε => ?_⟩
  have h := fun i => hall i ε ⟨hε.1, hε.2.trans (hR i)⟩
  choose Ψ hΨb hΨ hΨray using fun i => (h i).1
  obtain ⟨G, hG, -⟩ := exists_homeomorph_forall_apply Ψ (B := fun i => range (j i))
    (fun i x hx => hΨ i x hx) hdisj
  refine ⟨⟨G, fun i x s hs => ?_⟩, fun i => (h i).2⟩
  have hx := hΨray i x s hs
  have hmem : roundLoop v e i x.1 + s • rayVel o i x ∈ range (j i) := by
    by_contra hn
    exact hn ⟨_, (hx.symm.trans (hΨ i _ hn))⟩
  rw [hG i _ hmem]
  exact hx

end LowDimensionalTopology.Tower.Tube
