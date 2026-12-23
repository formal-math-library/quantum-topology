/-
A minimum split in two along a circle.
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.PointedMorse.Ball
import Canon.Lemmas.Checks.Manifold3.Proofs.PointedMorse.FlowAgree
import Canon.Lemmas.Checks.Manifold3.Proofs.PointedMorse.Insert
import Canon.Lemmas.Checks.Manifold3.Proofs.PointedMorse.Model

/-!
# A minimum split along a circle

A circle on a level of a function comes from a minimum.  In a small ball about this minimum the
function and its gradient-like field can be changed so that the minimum becomes a saddle of index
one with two minima at its sides, and the circle consists of the points of the level which come
from the saddle.

## Main result

* `Checks.MorseDiagrams.exists_split`: the changed function.
-/

noncomputable section

open Set Function Filter Metric Canon
open Manifold (IsSmoothEmbedding)
open scoped Manifold ContDiff Topology

namespace Checks.MorseDiagrams

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 3)}
  {φ : ℝ → M → M} {p : M} {γ : Circle → M} {r : ℝ}

/-- **A minimum split along a circle.**  A circle `γ` on the level `r` comes from the minimum `p`.
The function and its gradient-like field can be changed in a set `U` below the level, which no orbit
enters, such that `p` becomes a saddle of index one and two new minima arise: then the points of the
level which come from `p` are those of the circle, and all orbits from `p` reach the level. -/
theorem exists_split (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hX : IsGradientLike f X)
    (hφ : IsFlowOf φ X) {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hχ : IsMorseChart f p 0 χ) (hχ' : IsLinearChart X p 0 χ) (hr : f p < r)
    (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ γ) (hγr : ∀ u, f (γ u) = r)
    (hγp : ∀ u, Tendsto (fun t => φ t (γ u)) atBot (𝓝 p)) :
    ∃ (f' : M → ℝ) (X' : M → EuclideanSpace ℝ (Fin 3)) (φ' : ℝ → M → M) (U : Set M) (b b' : M),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' ∧ IsGradientLike f' X' ∧ AgreeOff U φ X φ' X' ∧
      (∀ x ∉ U, f' x = f x) ∧ (∀ x ∈ U, f x < r ∧ f' x < r) ∧
      p ∈ U ∧ (∀ q ∈ U, IsCriticalPoint (𝓡 3) f q → q = p) ∧ b ∈ U ∧ b' ∈ U ∧ b ≠ b' ∧
      (∀ q ∈ U, ∀ i, HasMorseIndex 3 f' q i ↔ q = p ∧ i = 1 ∨ (q = b ∨ q = b') ∧ i = 0) ∧
      range γ = {x | f x = r ∧ Tendsto (fun t => φ' t x) atBot (𝓝 p)} ∧
      ∀ x, x ≠ p → Tendsto (fun t => φ' t x) atBot (𝓝 p) → f' x ≤ r →
        ∃ y, ∃ t ≤ 0, f y = r ∧ φ' t y = x := by
  obtain ⟨F, Y, R, hR, hF, hY, hfar, hY0, hcF, hmin, χs, hχs, hχs', hχs2⟩ := exists_splitMinimum
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    R).exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨e, c, hc, hcδ, he, hinj, he0, hrange, hflow, hXe, hfe, hcirc⟩ := exists_ball hf hX hφ hχ
    hχ' hr hγ hγr hγp (δ := (r - f p) / (2 * (|B| + 1))) hR (by have := sub_pos.2 hr; positivity)
  obtain ⟨f', X', hf', hX', hoff, hX'e, hf'e, hlift⟩ := exists_insert (v := f p) hf hX he hinj hF hY
    (lt_add_one R) hc (fun y hy => by rw [(hfar y hy).2]; exact hXe y hy) fun y hy hy' => by
      rw [(hfar y hy).1]; exact (hfe y hy').2 hy
  obtain ⟨φ', hφ'⟩ := exists_isFlowOf hX'.1
  set U : Set M := e '' closedBall 0 R with hU
  have hUc : IsClosed U := ((isCompact_closedBall 0 R).image he.contMDiff.continuous).isClosed
  have hmem : ∀ y, e y ∈ U ↔ ‖y‖ ≤ R := fun y => by
    rw [hU, hinj.mem_set_image, mem_closedBall_zero_iff]
  -- no orbit enters the ball
  have hag : AgreeOff U φ X φ' X' := by
    refine ⟨hUc, hφ, hφ', hX.1, hX'.1, fun x hx => (hoff x hx).2, fun x hx t ht h => ?_⟩
    obtain ⟨z, hz, hzx⟩ := h
    have h1 := (hrange _).1 ⟨z, hzx⟩
    obtain ⟨y, rfl⟩ := (hrange x).2 ((hφ.tendsto_atBot_iff_flow t).1 h1)
    have hy : R < ‖y‖ := not_le.1 fun h => hx ((hmem y).2 h)
    rw [hflow y hy.le t ht] at hzx
    rw [hinj hzx, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le] at hz
    nlinarith [Real.one_le_exp ht]
  have hlow : ∀ x ∈ U, f x < r ∧ f' x < r := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : ‖y‖ < R + 1 := (mem_closedBall_zero_iff.1 hy).trans_lt (lt_add_one R)
    refine ⟨(hfe y hy').1, ?_⟩
    have h1 := (le_abs_self (F y)).trans ((hB y hy).trans (le_abs_self B))
    have h2 : (r - f p) / (2 * (|B| + 1)) * |B| < r - f p := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg B]
    have h3 := (mul_le_mul_of_nonneg_left h1 hc.le).trans
      (mul_le_mul_of_nonneg_right hcδ (abs_nonneg B))
    linarith [(hf'e y hy').1]
  -- the plane of the new saddle
  have hplane : ∀ y, y 2 = 0 → ∀ t, φ' t (e y) = e (Real.exp t • y) := fun y hy =>
    flow_eq_exp_smul hφ' hX'.1 he fun t => by
      rw [hX'e, hY0 _ (by rw [PiLp.smul_apply, hy, smul_zero])]
  have hunst : ∀ x, Tendsto (fun t => φ' t x) atBot (𝓝 p) ↔ ∃ y, y 2 = 0 ∧ e y = x := by
    refine fun x => ⟨fun hx => ?_, fun ⟨y, hy, hyx⟩ => ?_⟩
    · obtain ⟨ψ, -, hψ, hψs, hψv⟩ := hlift 0 1 χs (by rw [norm_zero]; linarith) hχs hχs'
      rw [he0] at hψ
      obtain ⟨r₀, hr₀, hsub⟩ := exists_coordBox_subset
        (ψ.open_target.mem_nhds (hψ.map_center ▸ ψ.map_source hψ.mem_source))
      obtain ⟨t, h1, -, h3⟩ := (hψ.tendsto_atBot_iff hφ' hX'.1 hr₀ hsub).1 hx
      rw [hψs] at h1
      obtain ⟨z, -, hz⟩ := h1
      have h4 := h3 0 (by simp [morseSign])
      rw [← hz, hψv, PiLp.smul_apply, smul_eq_mul, hχs2] at h4
      have h5 := (mul_eq_zero.1 h4).resolve_left (Real.sqrt_ne_zero'.2 hc)
      exact ⟨Real.exp (-t) • z, by rw [PiLp.smul_apply, h5, smul_zero],
        by rw [← hplane z h5, hz, hφ'.neg_apply]⟩
    · rw [← hyx, ← he0]
      simp only [hplane y hy]
      refine (he.contMDiff.continuous.tendsto 0).comp ?_
      simpa using Real.tendsto_exp_atBot.smul_const y
  -- critical points
  have hfix : ∀ q, IsCriticalPoint (𝓡 3) f q → q ∈ range e → q = p := fun q hq hqe => by
    have h := (hrange q).1 hqe
    simp only [hX.flow_eq_self hφ hq] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  have hcR : ∀ y, IsCriticalPoint (𝓡 3) F y → ‖y‖ < R := fun y hy => by
    by_contra h
    have h1 := (hfar y (not_lt.1 h)).2.symm.trans (hY.field_eq_zero hy)
    rw [h1, norm_zero] at h
    exact h hR
  have hcrit : ∀ z, z = 2 ∨ z = -2 → IsCriticalPoint (𝓡 3) F (EuclideanSpace.single 2 z) :=
    fun z hz => by
      obtain ⟨χ, hχ, -⟩ := hmin z hz
      exact (hχ.isNondegenerateCriticalPoint
        (hF.contMDiff.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).2.2.1
  have hi1 : HasMorseIndex 3 f' p 1 := by
    obtain ⟨ψ, hψ, -⟩ := hlift 0 1 χs (by rw [norm_zero]; linarith) hχs hχs'
    exact ⟨by norm_num, ψ, he0 ▸ hψ⟩
  have hi0 : ∀ z, z = 2 ∨ z = -2 → HasMorseIndex 3 f' (e (EuclideanSpace.single 2 z)) 0 :=
    fun z hz => by
      obtain ⟨χ, hχ, hχ'⟩ := hmin z hz
      obtain ⟨ψ, hψ, -⟩ := hlift _ 0 χ ((hcR _ (hcrit z hz)).trans (lt_add_one R)) hχ hχ'
      exact ⟨by norm_num, ψ, hψ⟩
  have hγe : ∀ u, γ u ∈ range e := fun u => (hrange _).2 (hγp u)
  have hγU : ∀ u, γ u ∉ U := fun u h => (hlow _ h).1.ne (hγr u)
  have hnc : ∀ u, ¬IsCriticalPoint (𝓡 3) f (γ u) := fun u hc =>
    hr.ne (by rw [← hγr u, hfix _ hc (hγe u)])
  have hnear : ∀ x ∉ U, f' =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hUc.isOpen_compl.mem_nhds hx] with y hy using (hoff y hy).1
  refine ⟨f', X', φ', U, e (EuclideanSpace.single 2 2), e (EuclideanSpace.single 2 (-2)), hf', hX',
    hag, fun x hx => (hoff x hx).1, hlow, he0 ▸ (hmem 0).2 (by rw [norm_zero]; exact hR.le),
    fun q hq hqc => hfix q hqc (image_subset_range _ _ hq),
    (hmem _).2 (hcR _ (hcrit 2 (.inl rfl))).le, (hmem _).2 (hcR _ (hcrit (-2) (.inr rfl))).le,
    fun h => ?_, fun q hq i => ⟨fun hi => ?_, ?_⟩, ?_, fun x hx hxp hxr => ?_⟩
  · have := congrArg (· 2) (hinj h)
    norm_num at this
  · obtain ⟨y, hy, rfl⟩ := hq
    have h1 : IsCriticalPoint (𝓡 3) f' (e y) := by
      obtain ⟨-, ψ, hψ⟩ := hi
      exact (hψ.isNondegenerateCriticalPoint
        (hf'.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).2.2.1
    rcases hcF y ((hf'e y ((mem_closedBall_zero_iff.1 hy).trans_lt (lt_add_one R))).2 h1) with
      rfl | rfl | rfl
    · exact .inl ⟨he0, hi.unique (he0 ▸ hi1)⟩
    · exact .inr ⟨.inl rfl, hi.unique (hi0 2 (.inl rfl))⟩
    · exact .inr ⟨.inr rfl, hi.unique (hi0 (-2) (.inr rfl))⟩
  · rintro (⟨h, rfl⟩ | ⟨h | h, rfl⟩)
    · exact h ▸ hi1
    · exact h ▸ hi0 2 (.inl rfl)
    · exact h ▸ hi0 (-2) (.inr rfl)
  · ext x
    refine ⟨?_, fun ⟨hx, hxp⟩ => ?_⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨y, hy⟩ := hγe u
      have hyR : R < ‖y‖ := not_le.1 fun h => hγU u (hy ▸ (hmem y).2 h)
      exact ⟨hγr u, (hunst _).2 ⟨y, (hcirc y hyR.le).2 ⟨0, u, by rw [hφ.map_zero, hy]⟩, hy⟩⟩
    · obtain ⟨y, hy, rfl⟩ := (hunst x).1 hxp
      have hyR : R < ‖y‖ := not_le.1 fun h => (hlow _ ((hmem y).2 h)).1.ne hx
      obtain ⟨t, u, h⟩ := (hcirc y hyR.le).1 hy
      have h1 := (hX.strictMono_height hφ hf (hnc u)).injective
        (show f (φ t (γ u)) = f (φ 0 (γ u)) by rw [h, hx, hφ.map_zero, hγr])
      exact ⟨u, by rw [← h, h1, hφ.map_zero]⟩
  · obtain ⟨y, hy, rfl⟩ := (hunst x).1 hxp
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 fun h => hx (h ▸ he0)
    set s := Real.log ((R + 1) / ‖y‖)
    have hs : ‖Real.exp s • y‖ = R + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le, Real.exp_log (by positivity),
        div_mul_cancel₀ _ hy0.ne']
    have hsU : e (Real.exp s • y) ∉ U := fun h => by linarith [(hmem _).1 h]
    obtain ⟨t, u, h⟩ := (hcirc (Real.exp s • y) (by linarith)).1
      (by rw [PiLp.smul_apply, hy, smul_zero])
    have h1 : φ' t (γ u) = φ' s (e y) := by
      rw [hplane y hy]
      rcases le_total 0 t with ht | ht
      · rw [hag.flow_eq (hγU u) ht, h]
      · have h2 := hag.flow_eq hsU (neg_nonneg.2 ht)
        rw [← h, hφ.neg_apply, h] at h2
        rw [← h2, ← hφ'.map_add, add_neg_cancel, hφ'.map_zero]
    have h2 : φ' (t - s) (γ u) = e y := by
      rw [sub_eq_neg_add, hφ'.map_add, h1, hφ'.neg_apply]
    refine ⟨γ u, t - s, ?_, hγr u, h2⟩
    have hmono := hX'.strictMono_height hφ' hf' (x := γ u) fun hc => hnc u
      ⟨hf.mdifferentiable (by simp) _, (hnear _ (hγU u)).mfderiv_eq.symm.trans hc.2⟩
    refine hmono.le_iff_le.1 (show f' (φ' (t - s) (γ u)) ≤ f' (φ' 0 (γ u)) from ?_)
    rwa [h2, hφ'.map_zero, (hoff _ (hγU u)).1, hγr]

end Checks.MorseDiagrams
