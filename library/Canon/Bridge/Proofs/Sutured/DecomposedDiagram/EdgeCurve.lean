/-
The edge of an annulus as a graph over the fibres of a decomposing surface at a corner.
-/
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.SideChart

/-!
# Edges beside a decomposing surface

Where the boundary of a decomposing surface crosses an edge of an annulus the fibres of width one
of the product neighbourhood run in the edge.  A little beyond width one the edge may leave them,
but it is still the graph of a continuous function of the fibre coordinate, and the coordinate
across the annuli has one sign on either side of it.

## Main results

* `Sutured.DecomposingSurface.exists_edgeCurve`: the function.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Sutured

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace DecomposingSurface

variable (S : DecomposingSurface γ)

/-- **The edge next to a side.**  In a parameter `a` along the boundary of the surface about a
point over an edge, and the coordinate `τ` beyond width one, the edge is the graph of a small
continuous function that vanishes for `τ ≤ 0`. -/
theorem exists_edgeCurve (hT : γ.tori = ∅) {R : ℝ} (hR : 0 < R) {U : Set S.Surface}
    (hU : IsOpen U) {κ : S.Surface → ℝ} {line : ℝ → S.Surface}
    (hb : line 0 ∈ U) (hκ0 : κ (line 0) = 0) (hκs : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ κ U)
    (hls : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ line (Ioo (-R) R))
    (hlb : ∀ a ∈ Ioo (-R) R, line a ∈ (𝓡∂ 2).boundary S.Surface)
    (hκ : ∀ x ∈ U, x ∈ (𝓡∂ 2).boundary S.Surface → line (κ x) = x)
    (hedge : |γ.heightAcross (S.tube (line 0, 0))| = 1) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ (ε ρ k : ℝ) (e : ℝ → ℝ), 0 < ε ∧ ε < R ∧ 0 < ρ ∧ Continuous e ∧
      (∀ τ, |e τ| ≤ ε / 2) ∧ (∀ τ ≤ 0, e τ = 0) ∧
      ∀ a τ, |a| ≤ ε → |τ| ≤ ρ →
        |γ.heightAcross (S.tube (line a, s * (1 + τ))) - γ.heightAcross (S.tube (line 0, 0))| < 1 ∧
        (γ.heightAcross (S.tube (line a, s * (1 + τ))) = γ.heightAcross (S.tube (line 0, 0)) ↔
          a = e τ) ∧
        (γ.heightAcross (S.tube (line 0, 0)) < γ.heightAcross (S.tube (line a, s * (1 + τ))) ↔
          0 < k * (a - e τ)) := by
  classical
  set c := γ.heightAcross (S.tube (line 0, 0)) with hc
  set x₁ := S.tube (line 0, s) with hx₁
  have hb0 : line 0 ∈ (𝓡∂ 2).boundary S.Surface := hlb 0 ⟨neg_lt_zero.2 hR, hR⟩
  have hbdt : ∀ t, S.tube (line 0, t) ∈ (𝓡∂ 3).boundary M := fun t =>
    (S.tube_mem_boundary_iff _).2 hb0
  have hval : ∀ t ∈ Icc (-1 : ℝ) 1, γ.heightAcross (S.tube (line 0, t)) = c := fun t ht => by
    obtain ⟨hp, hm, hA⟩ := S.isDecomposingTube.2.2.2.2.2.1 _ hb0 t ht
    obtain ⟨a1, p1, m1⟩ := γ.heightAcross_iff hT (hbdt t)
    obtain ⟨a2, p2, m2⟩ := γ.heightAcross_iff hT (hbdt 0)
    rw [a1, a2] at hA
    rw [p1, p2] at hp
    rw [m1, m2] at hm
    have hle := abs_le.1 (hA.2 hedge.le)
    rcases (abs_eq zero_le_one).1 hedge with h | h
    · exact (le_antisymm hle.2 (hp.2 h.ge)).trans h.symm
    · exact (le_antisymm (hm.2 h.le) hle.1).trans h.symm
  have hs1 : s ∈ Icc (-1 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
  set G : ℝ × ℝ → M := fun v => S.tube (line v.1, s * (1 + v.2)) with hG
  set δ := min R 1
  have hδ : 0 < δ := lt_min hR one_pos
  have hball : ∀ v ∈ Metric.ball (0 : ℝ × ℝ) δ, v.1 ∈ Ioo (-R) R ∧ |v.2| < 1 := fun v hv => by
    rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_min_iff] at hv
    exact ⟨abs_lt.1 ((le_max_left _ _).trans_lt hv.1), (le_max_right _ _).trans_lt hv.2⟩
  have hGs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ G (Metric.ball 0 δ) := by
    refine S.isDecomposingTube.1.comp_contMDiffOn ((hls.comp contDiff_fst.contMDiff.contMDiffOn
      fun v hv => (hball v hv).1).prodMk ?_)
    exact (contDiff_const.mul (contDiff_const.add contDiff_snd)).contMDiff.contMDiffOn
  obtain ⟨ε₀, hε₀, hε₀δ, hcont, hinj⟩ := exists_edgeSlope (γ := γ) hT hδ hGs
    (x := x₁) (fun v hv => (S.tube_mem_boundary_iff _).2 (hlb _ (hball v hv).1))
    (by simp [hG, hx₁])
    (fun v hv hv2 => by
      have ht : s * (1 + v.2) ∈ Icc (-1 : ℝ) 1 := by
        rcases hs with rfl | rfl <;> constructor <;> linarith [hv2.1, hv2.2]
      have hbv := hlb _ (hball v hv).1
      obtain ⟨hp, hm, hA⟩ := S.isDecomposingTube.2.2.2.2.2.1 _ hbv _ ht
      obtain ⟨hp', hm', hA'⟩ := S.isDecomposingTube.2.2.2.2.2.1 _ hbv s hs1
      simp only [hG, mul_one, add_zero]
      exact ⟨hp.trans hp'.symm, hm.trans hm'.symm, hA.trans hA'.symm⟩)
    (fun cu t₀ hcu hct hcb => by
      obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, ((σ : ℤ) : ℝ) = -s := by
        rcases hs with rfl | rfl
        exacts [⟨-1, by simp⟩, ⟨1, by simp⟩]
      have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
      obtain ⟨ξ, h1, h2, h3⟩ := S.exists_sideLift (σ := σ) (ι := fun v => line v.1) hU hb hκ0 hκs
        hκ hs' hσ hcu (by rw [hσ, neg_neg, hct]) hcb
      refine ⟨ξ, h1, h2, ?_⟩
      simpa only [hG, neg_neg] using h3)
    (by rw [hx₁, hval s hs1]; exact hedge)
  set φ : ℝ → ℝ → ℝ := fun a τ => γ.heightAcross (G (a, τ)) with hφ
  have hφc : ContinuousOn (fun v : ℝ × ℝ => φ v.1 v.2) (Metric.ball 0 ε₀) := hcont
  have hφ0 : φ 0 0 = c := by simp [hφ, hG, hval s hs1]
  have hφneg : ∀ τ ∈ Icc (-1 : ℝ) 0, φ 0 τ = c := fun τ hτ =>
    hval _ (by rcases hs with rfl | rfl <;> constructor <;> linarith [hτ.1, hτ.2])
  have hmem : ∀ a τ : ℝ, |a| < ε₀ → |τ| < ε₀ → ((a, τ) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε₀ :=
    fun a τ h1 h2 => by
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt h1 h2
  have hcat : ∀ a τ : ℝ, |a| < ε₀ → |τ| < ε₀ → ContinuousAt (fun v : ℝ × ℝ => φ v.1 v.2) (a, τ) :=
    fun a τ h1 h2 => hφc.continuousAt (Metric.isOpen_ball.mem_nhds (hmem a τ h1 h2))
  have hca : ∀ τ, |τ| < ε₀ → ContinuousOn (fun a => φ a τ) (Ioo (-ε₀) ε₀) := fun τ hτ =>
    hφc.comp (continuous_id.prodMk continuous_const).continuousOn fun a ha =>
      hmem a τ (abs_lt.2 ha) hτ
  -- a square on which the coordinate is within one of its value at the corner
  obtain ⟨η, hη, hnear⟩ := Metric.continuousAt_iff.1
    (hcat 0 0 (by simpa using hε₀) (by simpa using hε₀)) 1 one_pos
  set ε := min (ε₀ / 2) (η / 2) with hε
  have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
  have hεlt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hmono : ∀ τ, |τ| < ε₀ → StrictMonoOn (fun a => φ a τ) (Ioo (-ε₀) ε₀) ∨
      StrictAntiOn (fun a => φ a τ) (Ioo (-ε₀) ε₀) := fun τ hτ =>
    ContinuousOn.strictMonoOn_of_injOn_Ioo (by linarith) (hca τ hτ) (hinj τ hτ)
  have hin : ∀ a, |a| ≤ ε → a ∈ Ioo (-ε₀) ε₀ := fun a ha => abs_lt.1 (ha.trans_lt hεlt)
  -- the direction at the corner
  obtain ⟨k, hk, hkpos⟩ : ∃ k : ℝ, (k = 1 ∨ k = -1) ∧ 0 < k * (φ (ε / 2) 0 - c) ∧
      0 < k * (c - φ (-(ε / 2)) 0) := by
    have h1 := hin (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    have h2 := hin (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    have h0 := hin 0 (by simpa using hεpos.le)
    rcases hmono 0 (by simpa using hε₀) with hm | hm
    · exact ⟨1, Or.inl rfl, by linarith [hm h0 h1 (by linarith)],
        by linarith [hm h2 h0 (by linarith)]⟩
    · exact ⟨-1, Or.inr rfl, by linarith [hm h0 h1 (by linarith)],
        by linarith [hm h2 h0 (by linarith)]⟩
  have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> norm_num
  have habs2 : |ε / 2| ≤ ε := by rw [abs_of_pos (by linarith)]; linarith
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < k * (φ (ε / 2) τ - c) ∧ 0 < k * (c - φ (-(ε / 2)) τ) := by
    have hat : ∀ a, |a| ≤ ε → ContinuousAt (fun τ => φ a τ) 0 := fun a ha =>
      ContinuousAt.comp (g := fun v : ℝ × ℝ => φ v.1 v.2) (f := fun τ : ℝ => (a, τ)) (x := 0)
        (hcat a 0 (ha.trans_lt hεlt) (by simpa using hε₀))
        (continuousAt_const.prodMk continuousAt_id)
    exact ((((hat (ε / 2) habs2).sub continuousAt_const).const_mul k).eventually_const_lt
      hkpos.1).and (((continuousAt_const.sub (hat (-(ε / 2)) (by rwa [abs_neg]))).const_mul
      k).eventually_const_lt hkpos.2)
  obtain ⟨ρ₀, hρ₀, hρ₀ev⟩ := Metric.eventually_nhds_iff.1 hev
  set ρ := min (ρ₀ / 2) (min (ε₀ / 2) (min (η / 2) 1)) with hρ
  have hρpos : 0 < ρ := lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) one_pos))
  have hρ2 : ρ < ρ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρ3 : ρ < ε₀ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hρ4 : ρ < η :=
    lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by linarith)
  have hρ5 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the zero for each fibre coordinate
  have key : ∀ τ, |τ| ≤ ρ → ∃ a, |a| ≤ ε / 2 ∧ φ a τ = c ∧
      ∀ b, |b| ≤ ε → (φ b τ = c ↔ b = a) ∧ (c < φ b τ ↔ 0 < k * (b - a)) := fun τ hτ => by
    have hτε : |τ| < ε₀ := hτ.trans_lt hρ3
    obtain ⟨hp, hn⟩ := hρ₀ev (show dist τ 0 < ρ₀ by rw [Real.dist_0_eq_abs]; linarith)
    have h1 := hin (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    have h2 := hin (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    have hsub : Icc (-(ε / 2)) (ε / 2) ⊆ Ioo (-ε₀) ε₀ := fun a ha =>
      ⟨by linarith [ha.1, h2.1], by linarith [ha.2, h1.2]⟩
    have hc' := (hca τ hτε).mono hsub
    rcases hmono τ hτε with hm | hm
    · have hk1 : k = 1 := by
        rcases hk with h | h
        · exact h
        · exfalso
          rw [h] at hp hn
          linarith [hm h2 h1 (by linarith)]
      subst hk1
      obtain ⟨a, ha, hac⟩ := intermediate_value_Icc (by linarith) hc'
        (show c ∈ Icc (φ (-(ε / 2)) τ) (φ (ε / 2) τ) from ⟨by linarith, by linarith⟩)
      refine ⟨a, abs_le.2 ha, hac, fun b hb => ⟨⟨fun h => hm.injOn (hin b hb) (hsub ha)
        (h.trans hac.symm), fun h => h ▸ hac⟩, ?_⟩⟩
      rw [← hac, one_mul, sub_pos]
      exact hm.lt_iff_lt (hsub ha) (hin b hb)
    · have hk1 : k = -1 := by
        rcases hk with h | h
        · exfalso
          rw [h] at hp hn
          linarith [hm h2 h1 (by linarith)]
        · exact h
      subst hk1
      obtain ⟨a, ha, hac⟩ := intermediate_value_Icc' (by linarith) hc'
        (show c ∈ Icc (φ (ε / 2) τ) (φ (-(ε / 2)) τ) from ⟨by linarith, by linarith⟩)
      refine ⟨a, abs_le.2 ha, hac, fun b hb => ⟨⟨fun h => hm.injOn (hin b hb) (hsub ha)
        (h.trans hac.symm), fun h => h ▸ hac⟩, ?_⟩⟩
      rw [← hac, neg_one_mul, Left.neg_pos_iff, sub_neg]
      exact hm.lt_iff_gt (hsub ha) (hin b hb)
  choose! e₀ he₀ using key
  have hclamp : ∀ τ : ℝ, |max 0 (min ρ τ)| ≤ ρ := fun τ => by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le hρpos.le (min_le_left _ _)
  have hzero : ∀ τ ∈ Icc (-ρ) 0, e₀ τ = 0 := fun τ hτ =>
    (((he₀ τ (abs_le.2 ⟨hτ.1, hτ.2.trans hρpos.le⟩)).2.2 0 (by simpa using hεpos.le)).1.1
      (hφneg τ ⟨by linarith [hτ.1], hτ.2⟩)).symm
  have he₀c : ContinuousOn e₀ (Icc (-ρ) ρ) := by
    intro τ₀ hτ₀
    rw [ContinuousWithinAt, tendsto_order]
    obtain ⟨ha0, hac0, hb0'⟩ := he₀ τ₀ (abs_le.2 hτ₀)
    constructor <;> intro l hl
    · obtain ⟨b, hbl, hbu⟩ : ∃ b, max l (-ε) < b ∧ b < e₀ τ₀ :=
        exists_between (max_lt hl (by linarith [(abs_le.1 ha0).1]))
      have hbε : |b| ≤ ε := abs_le.2 ⟨by linarith [le_max_right l (-ε)],
        by linarith [(abs_le.1 ha0).2]⟩
      obtain ⟨heq, hlt⟩ := hb0' b hbε
      have hsign : 0 < k * (c - φ b τ₀) := by
        have hne : φ b τ₀ ≠ c := fun h => hbu.ne (heq.1 h)
        rcases hk with rfl | rfl
        · have : ¬ c < φ b τ₀ := fun h => by linarith [hlt.1 h]
          linarith [lt_of_le_of_ne (not_lt.1 this) hne]
        · linarith [hlt.2 (by linarith)]
      have hcb : ContinuousAt (fun τ => k * (c - φ b τ)) τ₀ :=
        (continuousAt_const.sub (ContinuousAt.comp (g := fun v : ℝ × ℝ => φ v.1 v.2)
          (f := fun τ : ℝ => (b, τ)) (x := τ₀) (hcat b τ₀ (hbε.trans_lt hεlt)
            ((abs_le.2 hτ₀).trans_lt hρ3))
          (continuousAt_const.prodMk continuousAt_id))).const_mul k
      filter_upwards [hcb.continuousWithinAt.eventually (lt_mem_nhds hsign),
        self_mem_nhdsWithin] with τ hτ hτI
      obtain ⟨-, -, hb'⟩ := he₀ τ (abs_le.2 hτI)
      obtain ⟨heq', hlt'⟩ := hb' b hbε
      by_contra hcon
      push Not at hcon
      have hge : e₀ τ < b := by linarith [le_max_left l (-ε)]
      rcases hk with rfl | rfl
      · linarith [hlt'.2 (by linarith)]
      · have : ¬ c < φ b τ := fun h => by linarith [hlt'.1 h]
        exact this (by linarith)
    · obtain ⟨b, hbl, hbu⟩ : ∃ b, e₀ τ₀ < b ∧ b < min l ε :=
        exists_between (lt_min hl (by linarith [(abs_le.1 ha0).2]))
      have hbε : |b| ≤ ε := abs_le.2 ⟨by linarith [(abs_le.1 ha0).1],
        by linarith [min_le_right l ε]⟩
      obtain ⟨heq, hlt⟩ := hb0' b hbε
      have hsign : 0 < k * (φ b τ₀ - c) := by
        have hne : φ b τ₀ ≠ c := fun h => hbl.ne' (heq.1 h)
        rcases hk with rfl | rfl
        · linarith [hlt.2 (by linarith)]
        · have : ¬ c < φ b τ₀ := fun h => by linarith [hlt.1 h]
          linarith [lt_of_le_of_ne (not_lt.1 this) hne]
      have hcb : ContinuousAt (fun τ => k * (φ b τ - c)) τ₀ :=
        ((ContinuousAt.comp (g := fun v : ℝ × ℝ => φ v.1 v.2)
          (f := fun τ : ℝ => (b, τ)) (x := τ₀) (hcat b τ₀ (hbε.trans_lt hεlt)
            ((abs_le.2 hτ₀).trans_lt hρ3))
          (continuousAt_const.prodMk continuousAt_id)).sub continuousAt_const).const_mul k
      filter_upwards [hcb.continuousWithinAt.eventually (lt_mem_nhds hsign),
        self_mem_nhdsWithin] with τ hτ hτI
      obtain ⟨-, -, hb'⟩ := he₀ τ (abs_le.2 hτI)
      obtain ⟨heq', hlt'⟩ := hb' b hbε
      by_contra hcon
      push Not at hcon
      have hge : b < e₀ τ := by linarith [min_le_left l ε]
      rcases hk with rfl | rfl
      · have : ¬ c < φ b τ := fun h => by linarith [hlt'.1 h]
        exact this (by linarith)
      · linarith [hlt'.2 (by linarith)]
  refine ⟨ε, ρ, k, fun τ => e₀ (max 0 (min ρ τ)), hεpos,
    hεlt.trans_le (hε₀δ.trans (min_le_left _ _)), hρpos,
    he₀c.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun τ => abs_le.1 (hclamp τ)), fun τ => (he₀ _ (hclamp τ)).1, fun τ hτ => ?_,
    fun a τ ha hτ => ?_⟩
  · show e₀ (max 0 (min ρ τ)) = 0
    rw [max_eq_left ((min_le_right _ _).trans hτ)]
    exact hzero 0 ⟨by linarith, le_rfl⟩
  · have hval' : e₀ (max 0 (min ρ τ)) = e₀ τ := by
      rcases le_total τ 0 with h | h
      · rw [max_eq_left ((min_le_right _ _).trans h), hzero 0 ⟨by linarith, le_rfl⟩,
          hzero τ ⟨(abs_le.1 hτ).1, h⟩]
      · rw [min_eq_right (abs_le.1 hτ).2, max_eq_right h]
    obtain ⟨heq, hlt⟩ := (he₀ τ hτ).2.2 a ha
    simp only [hval']
    refine ⟨?_, heq, hlt⟩
    have h := @hnear (a, τ) (by
      rw [Prod.dist_eq]
      exact max_lt (by rw [Real.dist_0_eq_abs]; linarith [min_le_right (ε₀ / 2) (η / 2)])
        (by rw [Real.dist_0_eq_abs]; linarith))
    rw [Real.dist_eq] at h
    simp only [hφ0] at h
    exact h

end DecomposingSurface

end Sutured
