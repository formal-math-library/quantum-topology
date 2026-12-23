/-
Intersections of small discs with sets that tend to a graph.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LimitPoints
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Positivity

/-!
# Discs across a graph

In holomorphic coordinates a holomorphic function has a graph. If a sequence of sets converges to a
curve which is this graph near a point, with a multiplicity, then a small disc in the fibre through
this point has as many intersections with the sets.

## Main result

* `EmbeddedContact.TendstoCurve.eventually_eq_graph`: the number of intersections.
-/

open Complex FarFloer.Taubes Filter Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}
  {a : ℕ → ℝ} {m : ℝ × M → ℕ} {Φ : ℂ × ℂ → ℝ × M} {W : Set (ℂ × ℂ)} {f : ℂ → ℂ} {b : ℂ} {ε : ℝ}
  {D : ℂ → ℝ × M}

/-- **Discs across a graph** have as many intersections as its multiplicity. -/
theorem TendstoCurve.eventually_eq_graph (h : TendstoCurve α X univ Z c a m)
    (hX : IsTamedStructure α X) (hΦ : IsBox X W Φ fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ))
    (hW : IsOpen W) (hf : ∀ᶠ b in 𝓝 b, DifferentiableAt ℂ f b) (hb : (b, f b) ∈ W)
    (hm : ∀ᶠ p in 𝓝 (b, f b), m (Φ p) ≠ 0 → p.2 = f p.1 ∧ m (Φ p) = m (Φ (b, f b)))
    (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D) (hε : 0 < ε)
    (hD0 : D =ᶠ[𝓝 0] fun ζ => Φ (b, f b + ε * ζ))
    (hD1 : ∀ ζ ∈ closedBall (0 : ℂ) 1, m (D ζ) ≠ 0 ↔ ζ = 0) :
    ∀ᶠ n in atTop, c n (fun ζ => raise (a n) (D ζ)) = m (Φ (b, f b)) := by
  have hb' : ∀ᶠ x in 𝓝 b, (x, f x) ∈ W :=
    (continuousAt_id.prodMk hf.self_of_nhds.continuousAt).preimage_mem_nhds (hW.mem_nhds hb)
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and hb')
  have hδ' : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ.ne'
  have hF : ContDiffOn ℂ ∞ f (ball b δ) :=
    DifferentiableOn.contDiffOn (fun x hx => (h1 x hx).1.differentiableWithinAt) isOpen_ball
  let g (ζ : ℂ) : ℂ × ℂ := (b + δ * ζ, f (b + δ * ζ))
  let φ (ζ : ℂ) : ℝ × M := Φ (g ζ)
  have hg0 : g 0 = (b, f b) := by simp [g]
  have hgb (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : b + δ * ζ ∈ ball b δ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 hζ)
  have hg (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : HasDerivAt g (δ, deriv f (b + δ * ζ) * δ) ζ := by
    have h2 : HasDerivAt (fun ζ : ℂ => b + δ * ζ) δ ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul (δ : ℂ)).const_add b
    exact h2.prodMk ((h1 _ (hgb ζ hζ)).1.hasDerivAt.comp ζ h2)
  have hφ : IsHolomorphicMap X (ball 0 1) φ := by
    refine hΦ.isHolomorphicMap hW (fun q _ u => ?_) isOpen_ball (F := g) ?_
      (fun ζ hζ => (h1 _ (hgb ζ hζ)).2) fun ζ hζ => ?_
    · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul, I_mul_I,
        neg_smul, one_smul]
    · have h2 : ContDiff ℂ ∞ fun ζ : ℂ => b + δ * ζ :=
        contDiff_const.add (contDiff_const.mul contDiff_id)
      exact (h2.contDiffOn.prodMk (hF.comp h2.contDiffOn hgb)).restrict_scalars ℝ
    · have h2 := (hg ζ hζ).hasFDerivAt.restrictScalars ℝ
      rw [h2.fderiv]
      simp
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hW' : W ∈ 𝓝 (g 0) := hW.mem_nhds (hg0 ▸ hb)
  have hφ' (v : ℂ) : pairDeriv φ 0 v = boxDeriv Φ (b, f b) (v • ((δ : ℂ), deriv f b * δ)) := by
    rw [hΦ.pairDeriv_eq hW' ((hg 0 h0).hasFDerivAt.restrictScalars ℝ) .rfl v, hg0]
    simp
  have hD' (v : ℂ) : pairDeriv D 0 v = boxDeriv Φ (b, f b) (0, ε * v) := by
    have h2 : HasFDerivAt (𝕜 := ℝ) (fun ζ : ℂ => (b, f b + ε * ζ)) _ 0 :=
      (hasFDerivAt_const b 0).prodMk (((hasFDerivAt_id (0 : ℂ)).const_mul (ε : ℂ)).const_add (f b))
    have h3 := hΦ.pairDeriv_eq (by simpa using hW.mem_nhds hb) h2 hD0 v
    simpa using h3
  have hs : intersectionSign α φ D 0 0 = 1 := by
    have hB := hΦ.injective_boxDeriv _ hb
    have h2 (u : ℂ × ℂ) : boxDeriv Φ (b, f b) (I • u) = X (Φ (b, f b)).2 (boxDeriv Φ (b, f b) u) :=
      hΦ.boxDeriv_apply _ hb u
    have h3 := hX.volume_pos (Φ (b, f b)).2 (u := boxDeriv Φ (b, f b) ((δ : ℂ), deriv f b * δ))
      (v := boxDeriv Φ (b, f b) (0, ε)) (fun h => ?_) fun x y h => ?_
    · have h4 : (φ 0).2 = (Φ (b, f b)).2 := congrArg (fun p => (Φ p).2) hg0
      rw [intersectionSign, hφ', hφ', hD', hD', h4, h2, one_smul, mul_one]
      rw [← h2 (0, ε)] at h3
      have h5 : I • ((0 : ℂ), (ε : ℂ)) = (0, ε * I) := by simp [mul_comm]
      rw [h5] at h3
      rw [sign_pos h3]
      rfl
    · exact hδ' (congrArg Prod.fst (hB (h.trans (map_zero _).symm)))
    · rw [← h2, ← map_smul, ← map_smul, ← map_add] at h
      have h4 := hB h
      have h5 : (0 : ℂ) = x * δ + y * (I * δ) := by simpa using congrArg Prod.fst h4
      have h6 : (ε : ℂ) = x * (deriv f b * δ) + y * (I * (deriv f b * δ)) := by
        simpa using congrArg Prod.snd h4
      refine hε.ne' (ofReal_eq_zero.1 ?_)
      rw [h6]
      linear_combination -(deriv f b) * h5
  have h2 := h.eventually_eq φ D hφ hD (mapsTo_univ _ _)
    (hD0.self_of_nhds.trans (by simp [φ, g])) (fun U hU => ?_) hD1 (hs ▸ one_ne_zero)
  · have h3 : φ 0 = Φ (b, f b) := congrArg Φ hg0
    rwa [hs, h3, one_mul] at h2
  · have h3 : Tendsto (fun p : ℂ × ℂ => (δ : ℂ)⁻¹ * (p.1 - b)) (𝓝 (b, f b)) (𝓝 0) := by
      have h3 : Continuous fun p : ℂ × ℂ => (δ : ℂ)⁻¹ * (p.1 - b) := by fun_prop
      simpa using h3.tendsto (b, f b)
    have h4 : φ 0 = Φ (b, f b) := congrArg Φ hg0
    rw [h4, ← hΦ.map_nhds hW hb, eventually_map]
    filter_upwards [hm, h3 hU] with p hp hpU hp0
    refine ⟨(hp hp0).2, _, hpU, ?_⟩
    simp only [φ, g, mul_inv_cancel_left₀ hδ', add_sub_cancel, ← (hp hp0).1]

end EmbeddedContact
