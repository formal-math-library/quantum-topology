import Canon.Bridge.Proofs.Waldhausen.Sweep.Endpoint
import Canon.Bridge.Proofs.Waldhausen.Sweep.Heights
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A closed surface in space with compressing discs on both sides

Let a bounded connected regular zero set in space have four circle-valued maps of which no
non-zero combination lifts, and a compressing disc in each side.  A generic sweep between heights
flat on the two discs gives two disjoint loops of regular levels of one height, each essential in
the surface, that span discs in opposite sides.

## Main results

* `WaldhausenSphere.Sweep.exists_disjoint_loops_of_discs`
-/

open Set Filter Topology Function Metric Module Canon Manifold3.Sweep
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere.Sweep

/-- A height proportional to the flat coordinate of a compressing disc keeps a label after a
small change, if the changed height has finitely many critical values. -/
theorem eventually_hasLabel_endpoint {G : RegularFunction} (hY : IsCompact {x | G.toFun x = 0})
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : {x | G.toFun x = 0} ⊆ S)
    {D : ℂ → EuclideanSpace ℝ (Fin 3)} (hD : IsCompressingDisc G S D)
    {ρ : ℝ} (hρ : 1 < ρ) (hinj : InjOn D (closedBall 0 ρ)) (hc : ContinuousOn D (closedBall 0 ρ))
    {H : (EuclideanSpace ℝ (Fin 3)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 3))}
    (hflat : ∀ w ∈ closedBall (0 : ℂ) ρ, H (D w) 2 = 0) {f : (EuclideanSpace ℝ (Fin 3)) → ℝ} {c : ℝ}
    (hc0 : c ≠ 0) (hf : ∀ x, f x = c * H x 2) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Q : P × (EuclideanSpace ℝ (Fin 3)) → ℝ} (hQ : ContDiff ℝ ∞ Q) (hQ0 : ∀ x, Q (0, x) = 0) :
    ∀ᶠ p : P in 𝓝 0, IsGenericOn G (fun x => f x + Q (p, x)) →
      HasLabel G (fun x => f x + Q (p, x)) S := by
  obtain ⟨ε, hε, hball⟩ := eventually_nhds_iff_ball.1
    (eventually_exists_rim_loop hY hS hD hρ hinj hc hflat hc0 hf hQ hQ0)
  filter_upwards [ball_mem_nhds (0 : P) hε] with p hp hgen
  obtain ⟨a, ha, hav⟩ := ((Ioo_infinite (show -ε < ε by linarith)).sdiff
    (hgen.finite.image fun x => f x.1 + Q (p, x.1))).nonempty
  refine ⟨a, fun x hx hxa => ?_, hball (p, a) ?_⟩
  · by_contra h
    exact hav ⟨⟨x, hx⟩, h, hxa⟩
  · rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hp, by simpa [Real.dist_eq, abs_lt] using ha⟩

/-- Small changes of a family keep the plane levels. -/
theorem eventually_plane_levels {Φ : ℝ × (EuclideanSpace ℝ (Fin 3)) → ℝ} {M R : ℝ}
    (hpl : ∀ s ∈ Icc (0 : ℝ) 1, HasPlaneFibres (fun x => Φ (s, x)) (closedBall 0 R) M)
    {χ : (EuclideanSpace ℝ (Fin 3)) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχR : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, χ x = 0) :
    ∀ᶠ p : Coeff × Coeff in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a,
      ∃ P : ℂ → (EuclideanSpace ℝ (Fin 3)), IsEmbedding P ∧ range P = {x | Φ (s, x) + perturb χ p
          (s, x) = a} := by
  set W : (Coeff × Coeff) × (ℝ × (EuclideanSpace ℝ (Fin 3))) → ℝ := fun q => perturb χ q.1 q.2
  have hW : ContDiff ℝ ∞ W := contDiff_perturb hχ
  set L : (Coeff × Coeff) × (ℝ × (EuclideanSpace ℝ (Fin 3))) → (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ
      := fun q =>
    fderiv ℝ (fun x => perturb χ q.1 (q.2.1, x)) q.2.2
  have hL : Continuous L := by
    have h : L = fun q => (fderiv ℝ W q).comp
        ((ContinuousLinearMap.inr ℝ (Coeff × Coeff) (ℝ × (EuclideanSpace ℝ (Fin 3)))).comp (.inr ℝ
            ℝ (EuclideanSpace ℝ (Fin 3)))) := funext fun q => by
      exact (HasFDerivAt.comp (g := W) q.2.2 ((hW.differentiable (by simp)) q).hasFDerivAt
        ((hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2).comp q.2.2
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.2.1 q.2.2))).fderiv
    rw [h]
    exact (hW.continuous_fderiv (by simp)).clm_comp continuous_const
  have hev : ∀ᶠ p : Coeff × Coeff in 𝓝 0, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 :
      EuclideanSpace ℝ (Fin 3)) R,
      ‖L (p, y)‖ * M < 1 / 2 := by
    refine (isCompact_Icc.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
      fun y _ => ?_
    refine ((hL.norm.mul continuous_const).continuousAt.eventually_lt continuousAt_const ?_)
    simp [L, perturb]
  filter_upwards [hev] with p hp s hs a
  set q : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun x => perturb χ p (s, x)
  have hq : ContDiff ℝ ∞ q :=
    hW.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hq0 : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, q x = 0 := fun x hx => by simp [q,
      perturb, hχR x hx]
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
      R).exists_bound_of_continuousOn
    hq.continuous.continuousOn
  refine (hpl s hs).exists_isEmbedding_level (hq.differentiable (by simp)) (fun x hx => ?_)
    (fun x hx => (hp (s, x) ⟨hs, hx⟩).le) (B := max B 0) (fun x => ?_) a
  · rw [Filter.EventuallyEq.fderiv_eq (eventually_of_mem
      (isClosed_closedBall.isOpen_compl.mem_nhds hx) hq0 : q =ᶠ[𝓝 x] fun _ => 0)]
    exact fderiv_const_apply 0
  · by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R
    · exact (hB x hx).trans (le_max_left _ _)
    · rw [hq0 x hx, abs_zero]
      exact le_max_right _ _

/-- A bounded connected regular zero set with four circle maps without a lifting combination and
compressing discs on both sides has disjoint essential loops spanning discs in opposite sides, on
regular levels of one smooth height. -/
theorem exists_disjoint_loops_of_discs (G : RegularFunction)
    (hb : Bornology.IsBounded {x | G.toFun x = 0}) (hc : IsConnected {x | G.toFun x = 0})
    {e : Fin 4 → G.ZeroSet → Circle} (he : ∀ j, Continuous (e j))
    (hind : ∀ n : Fin 4 → ℤ, n ≠ 0 → ¬HasLift (combination e n) univ)
    {D₀ D₁ : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hD₀ : IsCompressingDisc G {x | G.toFun x ≤ 0} D₀)
    (hD₁ : IsCompressingDisc G {x | 0 ≤ G.toFun x} D₁) :
    ∃ g : (EuclideanSpace ℝ (Fin 3)) → ℝ, ContDiff ℝ ∞ g ∧ ∃ a b, a ≠ b ∧
      HasLabelAt G g a {x | G.toFun x ≤ 0} ∧
      HasLabelAt G g b {x | 0 ≤ G.toFun x} := by
  have := RegularFunction.compactSpace_zeroSet hb
  have : PreconnectedSpace G.ZeroSet := isPreconnected_iff_preconnectedSpace.1 hc.isPreconnected
  have : Nonempty G.ZeroSet := hc.nonempty.to_subtype
  have hY : IsCompact {x | G.toFun x = 0} := Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq G.contDiff.continuous continuous_const) hb
  obtain ⟨U₀, hU₀, hBU₀, hDU₀⟩ := hD₀.exists_contDiffOn
  obtain ⟨U₁, hU₁, hBU₁, hDU₁⟩ := hD₁.exists_contDiffOn
  have flat : ∀ {D : ℂ → (EuclideanSpace ℝ (Fin 3))} {U : Set ℂ}, IsOpen U → closedBall 0 1 ⊆ U →
      ContDiffOn ℝ ∞ D U →
      InjOn D (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ D z)) →
      ∃ ρ, 1 < ρ ∧ InjOn D (closedBall 0 ρ) ∧ ContinuousOn D (closedBall 0 ρ) ∧
        ∃ H : (EuclideanSpace ℝ (Fin 3)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 3)),
          ∀ w ∈ closedBall (0 : ℂ) ρ, H (D w) 2 = 0 := by
    intro D U hU hBU hD hinj hd
    obtain ⟨ρ, hρ, hρU, hρi, hρd⟩ := exists_larger_disc hU hBU hD hinj hd
    have hρ0 : (0 : ℝ) < ρ := zero_lt_one.trans hρ
    have hscale : ∀ z ∈ closedBall (0 : ℂ) 1, ρ • z ∈ closedBall (0 : ℂ) ρ := fun z hz => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]
      exact mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.1 hz)
    have hlin : ContDiff ℝ ∞ fun z : ℂ => ρ • z := contDiff_id.const_smul ρ
    obtain ⟨H, hH⟩ := exists_diffeomorph_disc_flat (D := fun z => D (ρ • z))
      (hU.preimage hlin.continuous) (fun z hz => hρU (hscale z hz))
      (hD.comp hlin.contDiffOn fun _ hz => hz)
      (fun a ha b hb e => smul_right_injective ℂ hρ0.ne' (hρi (hscale a ha) (hscale b hb) e))
      fun z hz => by
        have h1 := ((hD.contDiffAt (hU.mem_nhds (hρU (hscale z hz)))).differentiableAt
          (by simp)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul ρ)
        show Injective (fderiv ℝ (D ∘ fun z : ℂ => ρ • z) z)
        rw [show fderiv ℝ (D ∘ fun z : ℂ => ρ • z) z = _ from h1.fderiv]
        exact (hρd _ (hscale z hz)).comp fun a b e => smul_right_injective ℂ hρ0.ne' e
    refine ⟨ρ, hρ, hρi, hD.continuousOn.mono hρU, H, fun w hw => ?_⟩
    have := hH (ρ⁻¹ • w) (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le,
        inv_mul_le_one₀ hρ0]
      exact mem_closedBall_zero_iff.1 hw)
    rwa [smul_inv_smul₀ hρ0.ne'] at this
  obtain ⟨ρ₀, hρ₀, hi₀, hc₀, H₀, hflat₀⟩ :=
    flat hU₀ hBU₀ hDU₀ hD₀.injOn hD₀.injective_fderiv
  obtain ⟨ρ₁, hρ₁, hi₁, hc₁, H₁, hflat₁⟩ :=
    flat hU₁ hBU₁ hDU₁ hD₁.injOn hD₁.injective_fderiv
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  set χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨|R| + 1, |R| + 2, by positivity, by
      linarith⟩
  have hχ1 : ∀ p, G.toFun p = 0 → χ p = 1 := fun p hp =>
    χ.one_of_mem_closedBall
      (closedBall_subset_closedBall ((le_abs_self R).trans (by linarith)) (hR hp))
  have hχR : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (|R| + 2), χ x = 0 := fun x hx =>
    χ.zero_of_le_dist (not_le.1 hx).le
  obtain ⟨Φ, M, σ, hΦ, hσ, -, hΦ0, hΦ1, hpl⟩ := exists_height_family H₀ H₁ (|R| + 2)
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hQ : ∀ s, ContDiff ℝ ∞ fun q : (Coeff × Coeff) × (EuclideanSpace ℝ (Fin 3)) => perturb χ
      q.1 (s, q.2) := fun s =>
    (contDiff_perturb χ.contDiff).comp
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hzero : ∀ s x, perturb χ (0 : Coeff × Coeff) (s, x) = 0 := fun s x => by simp [perturb]
  have hle : {x | G.toFun x = 0} ⊆ {x | G.toFun x ≤ 0} := fun x (hx : G.toFun x = 0) => hx.le
  have hge : {x | G.toFun x = 0} ⊆ {x | 0 ≤ G.toFun x} := fun x (hx : G.toFun x = 0) => hx.ge
  have h0 := eventually_hasLabel_endpoint hY hle hD₀ hρ₀ hi₀ hc₀ hflat₀
    (f := fun x => Φ (0, x)) one_ne_zero (fun x => by rw [hΦ0, one_mul]) (hQ 0) (hzero 0)
  have h1 := eventually_hasLabel_endpoint hY hge hD₁ hρ₁ hi₁ hc₁ hflat₁
    (f := fun x => Φ (1, x)) hσ0 hΦ1 (hQ 1) (hzero 1)
  obtain ⟨p, hgen, hp⟩ := (dense_setOf_generic (G := G) hΦ χ.contDiff hχ1).exists_mem_open
    isOpen_interior ⟨0, mem_interior_iff_mem_nhds.2
      ((eventually_plane_levels hpl χ.contDiff hχR).and (h0.and h1))⟩
  obtain ⟨hplane, hl₀, hl₁⟩ := interior_subset (s := {p : Coeff × Coeff | _}) hp
  exact exists_disjoint_loops hY (Ψ := fun q => Φ q + perturb χ p q)
    (hΦ.add ((contDiff_perturb χ.contDiff).comp (contDiff_const.prodMk contDiff_id)))
    (fun s _ => hgen s) hplane he hind (hl₀ (hgen 0)) (hl₁ (hgen 1))

end WaldhausenSphere.Sweep
