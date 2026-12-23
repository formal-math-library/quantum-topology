/-
Families of links pushed near a short run of one component.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.FamilyIsotopy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Links pushed near a short run

Where the only points of a family of links in a ball are those of a short run along which a
linear function rises, the run may be pushed along a direction killed by the function, by any
amount that depends on the parameter and the value of the function and keeps it in the ball: the
links stay links and form a family.

## Main results

* `FloerLinks.Sweep.exists_pushedFamily`: **pushed families.**
-/

noncomputable section

open Set Knot Metric
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- **Pushed families.** -/
theorem exists_pushedFamily {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : V → Link (𝓡 3) Space n} (hQ : Link.IsLinkFamily Q) {i : Fin n} {θ₀ θ₁ : ℝ}
    {u : Space →L[ℝ] ℝ} {e : Space} (hue : u e = 0) {ctr : Space} {ρ ρ' K : ℝ}
    (honly : ∀ v j θ, Q v j θ ∈ ball ctr ρ →
      j = i ∧ ∃ k : ℤ, θ - k * (2 * Real.pi) ∈ Ioo θ₀ θ₁)
    (hmono : ∀ v, ∀ θ ∈ Ioo θ₀ θ₁, 0 < u (deriv (Q v i) θ))
    {D : V × ℝ → ℝ} (hD : ContDiff ℝ ∞ D) {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ z, z ∉ closedBall ctr ρ' → χ z = 0)
    (hK : ∀ q, |D q| * ‖e‖ ≤ K) (hρ : ρ' + K < ρ) :
    ∃ Q' : V → Link (𝓡 3) Space n, Link.IsLinkFamily Q' ∧
      ∀ v j θ, Q' v j θ = Q v j θ + (χ (Q v j θ) * D (v, u (Q v j θ))) • e := by
  let F : V → Fin n → ℝ → Space := fun v j θ =>
    Q v j θ + (χ (Q v j θ) * D (v, u (Q v j θ))) • e
  have hFu : ∀ v j θ, u (F v j θ) = u (Q v j θ) := fun v j θ => by
    simp [F, map_add, map_smul, hue]
  have hfam : ∀ j, ContDiff ℝ ∞ fun q : V × ℝ => F q.1 j q.2 := fun j => by
    have h : ContDiff ℝ ∞ fun q : V × ℝ => Q q.1 j q.2 := by
      rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hQ j
    exact h.add (((hχ.comp h).mul (hD.comp (contDiff_fst.prodMk (u.contDiff.comp h)))).smul
      contDiff_const)
  have hone : ∀ v j, ContDiff ℝ ∞ (F v j) := fun v j =>
    (hfam j).comp ((contDiff_const (c := v)).prodMk contDiff_id)
  have hK0 : 0 ≤ K := le_trans (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (hK (0, 0))
  -- a moved point and a point moved onto it are in the ball
  have hball : ∀ v j θ, χ (Q v j θ) ≠ 0 → Q v j θ ∈ ball ctr ρ ∧ F v j θ ∈ ball ctr ρ := by
    intro v j θ hne
    have hz : Q v j θ ∈ closedBall ctr ρ' := by_contra fun h => hne (hχ0 _ h)
    have hd : ‖(χ (Q v j θ) * D (v, u (Q v j θ))) • e‖ ≤ K := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ1 _).1, mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) (hχ1 _).2).trans (hK _)
    rw [mem_closedBall, dist_eq_norm] at hz
    refine ⟨by rw [mem_ball, dist_eq_norm]; exact (le_add_of_le_of_nonneg hz hK0).trans_lt hρ, ?_⟩
    rw [mem_ball, dist_eq_norm]
    calc ‖F v j θ - ctr‖ = ‖(Q v j θ - ctr) + (χ (Q v j θ) * D (v, u (Q v j θ))) • e‖ := by
          simp only [F]; congr 1; abel
      _ ≤ ρ' + K := (norm_add_le _ _).trans (add_le_add hz hd)
      _ < ρ := hρ
  have hshift : ∀ v (l : ℤ) θ, Q v i (θ - l * (2 * Real.pi)) = Q v i θ :=
    fun v l θ => ((Q v).periodic i).sub_int_mul_eq l
  have hinj : ∀ v j k s t, F v j s = F v k t →
      j = k ∧ ∃ l : ℤ, s - t = l * (2 * Real.pi) := by
    intro v j k s t he
    by_cases h0 : χ (Q v j s) = 0 ∧ χ (Q v k t) = 0
    · refine (Q v).injective ?_
      simpa [F, h0.1, h0.2] using he
    have hboth : Q v j s ∈ ball ctr ρ ∧ Q v k t ∈ ball ctr ρ := by
      by_cases hs : χ (Q v j s) = 0
      · have ht : χ (Q v k t) ≠ 0 := fun ht => h0 ⟨hs, ht⟩
        obtain ⟨h₁, h₂⟩ := hball v k t ht
        rw [← he] at h₂
        exact ⟨by simpa [F, hs] using h₂, h₁⟩
      · obtain ⟨h₁, h₂⟩ := hball v j s hs
        refine ⟨h₁, ?_⟩
        by_cases ht : χ (Q v k t) = 0
        · rw [he] at h₂
          simpa [F, ht] using h₂
        · exact (hball v k t ht).1
    obtain ⟨rfl, l, hl⟩ := honly v j s hboth.1
    obtain ⟨rfl, m, hm⟩ := honly v k t hboth.2
    have hmono' : StrictMonoOn (fun x => u (Q v k x)) (Ioo θ₀ θ₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (u.continuous.comp ((Q v).contDiff k).continuous).continuousOn fun x hx => ?_
      rw [interior_Ioo] at hx
      have hd : HasDerivAt (fun x => u (Q v k x)) (u (deriv (Q v k) x)) x :=
        u.hasFDerivAt.comp_hasDerivAt x (((Q v).contDiff k).differentiable (by simp) x).hasDerivAt
      rw [hd.deriv]
      exact hmono v x hx
    have heq := hmono'.injOn hl hm
      (show u (Q v k (s - l * _)) = u (Q v k (t - m * _)) by
        rw [hshift, hshift, ← hFu, ← hFu, he])
    exact ⟨rfl, l - m, by push_cast; linarith⟩
  have hne : ∀ v j θ, deriv (F v j) θ ≠ 0 := by
    intro v j θ
    by_cases hz : Q v j θ ∈ ball ctr ρ
    · obtain ⟨rfl, l, hl⟩ := honly v j θ hz
      intro h0
      have hd : HasDerivAt (F v j) 0 θ :=
        h0 ▸ ((hone v j).differentiable (by simp) θ).hasDerivAt
      have h₁ : HasDerivAt (fun x => u (Q v j x)) 0 θ := by
        have h := u.hasFDerivAt.comp_hasDerivAt θ hd
        rw [show ⇑u ∘ F v j = fun x => u (Q v j x) from funext fun x => hFu v j x,
          map_zero] at h
        exact h
      have h₂ := u.hasFDerivAt.comp_hasDerivAt (θ - l * (2 * Real.pi))
        (((Q v).contDiff j).differentiable (by simp) (θ - l * (2 * Real.pi))).hasDerivAt
      have h₃ : HasDerivAt (fun x => u (Q v j x))
          (u (deriv (Q v j) (θ - l * (2 * Real.pi)))) θ := by
        have hper : (fun x => u (Q v j x)) = fun x => (⇑u ∘ Q v j) (x - l * (2 * Real.pi)) :=
          funext fun x => congrArg u (hshift v l x).symm
        rw [hper]
        exact h₂.comp_sub_const θ _
      exact (hmono v _ hl).ne (h₁.unique h₃)
    · have hout : Q v j θ ∉ closedBall ctr ρ' := fun h =>
        hz (mem_ball.2 ((mem_closedBall.1 h).trans_lt ((le_add_of_nonneg_right hK0).trans_lt hρ)))
      have hev : F v j =ᶠ[𝓝 θ] Q v j := by
        filter_upwards [((Q v).contDiff j).continuous.continuousAt.preimage_mem_nhds
          (isClosed_closedBall.isOpen_compl.mem_nhds hout)] with x hx
        simp [F, hχ0 _ hx]
      rw [hev.deriv_eq]
      intro h0
      refine (Q v).mfderiv_ne_zero' j θ ?_
      rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h0]
      simp only [ContinuousLinearMap.toSpanSingleton_zero]; rfl
  refine ⟨fun v =>
    { toFun := F v
      contMDiff' := fun j => (hone v j).contMDiff
      periodic' := fun j θ => by simp only [F, (Q v).periodic j θ]
      mfderiv_ne_zero' := fun j θ h0 => hne v j θ (by
        rw [mfderiv_eq_fderiv] at h0
        rw [← fderiv_apply_one_eq_deriv, h0]
        rfl)
      injective' := hinj v }, fun j => ?_, fun v j θ => rfl⟩
  exact (hfam j).contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)

end FloerLinks.Sweep

end
