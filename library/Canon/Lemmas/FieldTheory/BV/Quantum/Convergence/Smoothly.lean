/-
Smooth convergence of the values of functionals on smooth families.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.Coordinates

/-!
# Convergence of functionals on smooth families

A pointwise convergent sequence of functionals with supports in one compact set converges on
convergent arrays, smoothly in parameters.

## Main results

* `BVTheory.tendsto_apply_of_tendstoSmoothly`.
* `BVTheory.TendstoSmoothly.apply_family`.
-/

open scoped Manifold ContDiff Topology
open Set Filter SmoothFamily

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {k l : ℕ}
  {K : Set (Fin k → M)}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- A pointwise bounded family of functionals has a common order on a piece in coordinates. -/
theorem exists_bound_piece {ι : Type*} {F : ι → Functional E k}
    {Γ : ((Fin k → EuclideanSpace ℝ (Fin n)) → ℝ) → Kernel E k}
    {ρ : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ ∀ h, Γ (fun a => ρ a • h a) = Γ h)
    (hΓ : ∀ h, ContDiff ℝ ∞ h → IsSmoothKernel (Γ h))
    (hd : ∀ i, IsSmoothDual fun h => F i (Γ h))
    (hb : ∀ s, IsSmoothKernel s → ∃ c, ∀ i, |F i s| ≤ c) :
    ∃ (N : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ i h, ContDiff ℝ ∞ h → ∀ c : ℝ, 0 ≤ c →
      (∀ m ≤ N, ∀ a ∈ tsupport ρ, ‖iteratedFDeriv ℝ m h a‖ ≤ c) → |F i (Γ h)| ≤ K * c :=
  JetBoundedForm.exists_uniform_bound (H := fun i h => F i (Γ h)) hρ.1 hρ.2.1
    (fun i => (hd i).map_add) (fun i => (hd i).map_smul)
    (fun i h _ => congrArg (F i) (hρ.2.2 h)) (fun i => (hd i).exists_bound)
    fun h hh => hb _ (hΓ h hh)

/-- A pointwise convergent sequence converges on a smoothly convergent sequence of arrays. -/
theorem tendsto_apply_of_tendstoSmoothly {F : ℕ → Functional E k} {F₀ : Functional E k}
    (hF : ∀ j, IsDistribution (F j)) (hF₀ : IsDistribution F₀) (hK : IsCompact K)
    (hFK : ∀ j, distSupport (F j) ⊆ K) (hF₀K : distSupport F₀ ⊆ K)
    (hlim : ∀ s, IsSmoothKernel s → Tendsto (fun j => F j s) atTop (𝓝 (F₀ s)))
    {s : ℕ → Kernel E k} {s₀ : Kernel E k} (hs : TendstoSmoothly (powModel n k) s s₀) :
    Tendsto (fun j => F j (s j)) atTop (𝓝 (F₀ s₀)) := by
  obtain ⟨P, g, Γ, ρ, hg, hρ, hΓ, hdec⟩ := exists_localisation (E := E) hK
  simp only [fun j => (hdec (F j) (hF j) (hFK j)).2 _ (hs.1 j), (hdec F₀ hF₀ hF₀K).2 _ hs.2.1]
  refine tendsto_finsetSum P fun p hp => tendsto_finsetSum Finset.univ fun α _ => ?_
  have hsm : ∀ {w : Kernel E k}, IsSmoothKernel w → ContDiff ℝ ∞ fun a => w (g p a) α := fun hw =>
    contMDiff_iff_contDiff.1 ((contMDiff_pi_space.1 hw α).comp (hg p))
  have hd := fun j => (hdec (F j) (hF j) (hFK j)).1 p hp α
  obtain ⟨N, C, hC, hbd⟩ := exists_bound_piece ⟨(hρ p hp).1, (hρ p hp).2.1, (hρ p hp).2.2 α⟩
    (hΓ p hp α) hd fun w hw => by
      obtain ⟨c, hc⟩ := (hlim w hw).abs.bddAbove_range
      exact ⟨c, fun j => hc ⟨j, rfl⟩⟩
  have hjets := hs.tendstoJets_comp (A := Fin k → EuclideanSpace ℝ (Fin n)) (fun x => by
    obtain ⟨e, g, χ, he, hg, hχ, h1, hinv⟩ := exists_pow_coordinates n x
    exact ⟨e, g, χ, he, hg, hχ, h1, fun y hy => hinv y (subset_tsupport _ hy)⟩)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k → Fin E.size => ℝ) α) (hg p)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hη : 0 < ε / (2 * (C + 1)) := by positivity
  filter_upwards [hjets.eventually_norm_sub_lt (hρ p hp).2.1 N hη,
    Metric.tendsto_nhds.1 (hlim _ (hΓ p hp α _ (hsm hs.2.1))) (ε / 2) (by positivity)]
    with j hj hj₀
  have hdiff : |F j (Γ p α fun a => s j (g p a) α) - F j (Γ p α fun a => s₀ (g p a) α)| ≤
      C * (ε / (2 * (C + 1))) := by
    have hm := (hd j).map_add _ _ (hsm hs.2.1) ((hsm (hs.1 j)).sub (hsm hs.2.1))
    rw [show ((fun a => s₀ (g p a) α) + fun a => s j (g p a) α - s₀ (g p a) α) =
      fun a => s j (g p a) α from funext fun a => by simp] at hm
    rw [hm, add_sub_cancel_left]
    refine hbd j _ ((hsm (hs.1 j)).sub (hsm hs.2.1)) _ hη.le fun m hm a ha => ?_
    rw [fun_iteratedFDeriv_sub_apply ((hsm (hs.1 j)).contDiffAt.of_le (by exact_mod_cast le_top))
      ((hsm hs.2.1).contDiffAt.of_le (by exact_mod_cast le_top))]
    exact (hj m hm a ha).le
  have hCle : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [Real.dist_eq] at hj₀ ⊢
  calc |F j (Γ p α fun a => s j (g p a) α) - F₀ (Γ p α fun a => s₀ (g p a) α)|
      ≤ |F j (Γ p α fun a => s j (g p a) α) - F j (Γ p α fun a => s₀ (g p a) α)| +
          |F j (Γ p α fun a => s₀ (g p a) α) - F₀ (Γ p α fun a => s₀ (g p a) α)| :=
        abs_sub_le _ _ _
    _ < ε := by linarith

/-- Families of functionals that converge smoothly on each array converge smoothly on smoothly
convergent families of arrays. -/
theorem TendstoSmoothly.apply_family {H : ℕ → M → Functional E k} {H₀ : M → Functional E k}
    (hH : ∀ j x, IsDistribution (H j x)) (hH₀ : ∀ x, IsDistribution (H₀ x))
    (hK : ∀ C : Set M, IsCompact C → ∃ K : Set (Fin k → M), IsCompact K ∧
      ∀ x ∈ C, (∀ j, distSupport (H j x) ⊆ K) ∧ distSupport (H₀ x) ⊆ K)
    (hlim : ∀ s, IsSmoothKernel s →
      TendstoSmoothly (𝓡 n) (fun j x => H j x s) fun x => H₀ x s)
    (i : Fin l) {σ : ℕ → (Fin l → M) → Kernel E k} {σ₀ : (Fin l → M) → Kernel E k}
    (hσ : TendstoSmoothly ((powModel n l).prod (powModel n k))
      (fun j (q : (Fin l → M) × (Fin k → M)) => σ j q.1 q.2) fun q => σ₀ q.1 q.2) :
    TendstoSmoothly (powModel n l) (fun j y => H j (y i) (σ j y)) fun y => H₀ (y i) (σ₀ y) := by
  -- through a map with values in a compact set
  have core : ∀ (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      (G : T → Fin l → M), ContMDiff 𝓘(ℝ, T) (powModel n l) ∞ G →
      ∀ C : Set M, IsCompact C → (∀ t, G t i ∈ C) →
      (∀ j, ContDiff ℝ ∞ fun t => H j (G t i) (σ j (G t))) ∧
        ContDiff ℝ ∞ (fun t => H₀ (G t i) (σ₀ (G t))) ∧
        TendstoJets (fun j t => H j (G t i) (σ j (G t))) fun t => H₀ (G t i) (σ₀ (G t)) := by
    intro T _ _ _ G hG C hC hGC
    obtain ⟨K, hKc, hKs⟩ := hK C hC
    obtain ⟨P, g, Γ, ρ, hg, hρ, hΓ, hdec⟩ := exists_localisation (E := E) hKc
    have hGi : ContMDiff 𝓘(ℝ, T) (𝓡 n) ∞ fun t => G t i := (contMDiff_pow_apply i).comp hG
    have hslice : ∀ {w : (Fin l → M) × (Fin k → M) → (Fin k → Fin E.size) → ℝ},
        ContMDiff ((powModel n l).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ w →
        ∀ y, IsSmoothKernel (fun x => w (y, x) : Kernel E k) := fun hw y =>
      hw.comp (contMDiff_const.prodMk contMDiff_id)
    have e : ∀ j, (fun t => H j (G t i) (σ j (G t))) = fun t =>
        ∑ q ∈ P ×ˢ Finset.univ, H j (G t i) (Γ q.1 q.2 fun a => σ j (G t) (g q.1 a) q.2) :=
      fun j => funext fun t => by
        rw [Finset.sum_product,
          (hdec _ (hH j _) ((hKs _ (hGC t)).1 j)).2 _ (hslice (hσ.1 j) (G t))]
    have e₀ : (fun t => H₀ (G t i) (σ₀ (G t))) = fun t =>
        ∑ q ∈ P ×ˢ Finset.univ, H₀ (G t i) (Γ q.1 q.2 fun a => σ₀ (G t) (g q.1 a) q.2) :=
      funext fun t => by
        rw [Finset.sum_product, (hdec _ (hH₀ _) (hKs _ (hGC t)).2).2 _ (hslice hσ.2.1 (G t))]
    have hfam : ∀ q ∈ P ×ˢ (Finset.univ : Finset (Fin k → Fin E.size)),
        (∀ j, IsSmoothDualFamily (ρ q.1) fun t h => H j (G t i) (Γ q.1 q.2 h)) ∧
          IsSmoothDualFamily (ρ q.1) fun t h => H₀ (G t i) (Γ q.1 q.2 h) := fun q hq => by
      have hp := (Finset.mem_product.1 hq).1
      exact ⟨fun j => ⟨fun t => (hdec _ (hH j _) ((hKs _ (hGC t)).1 j)).1 q.1 hp q.2,
        fun t h _ => congrArg (H j (G t i)) ((hρ q.1 hp).2.2 q.2 h),
        fun h hh => contMDiff_iff_contDiff.1 (((hlim _ (hΓ q.1 hp q.2 h hh)).1 j).comp hGi)⟩,
        fun t => (hdec _ (hH₀ _) (hKs _ (hGC t)).2).1 q.1 hp q.2,
        fun t h _ => congrArg (H₀ (G t i)) ((hρ q.1 hp).2.2 q.2 h),
        fun h hh => contMDiff_iff_contDiff.1 ((hlim _ (hΓ q.1 hp q.2 h hh)).2.1.comp hGi)⟩
    have hGg : ∀ p, ContMDiff 𝓘(ℝ, T × (Fin k → EuclideanSpace ℝ (Fin n)))
        ((powModel n l).prod (powModel n k)) ∞ fun r : T × (Fin k → EuclideanSpace ℝ (Fin n)) =>
          (G r.1, g p r.2) := fun p =>
      (hG.comp contDiff_fst.contMDiff).prodMk ((hg p).comp contDiff_snd.contMDiff)
    have hS : ∀ p α {w : (Fin l → M) × (Fin k → M) → (Fin k → Fin E.size) → ℝ},
        ContMDiff ((powModel n l).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ w →
        ContDiff ℝ ∞ fun r : T × (Fin k → EuclideanSpace ℝ (Fin n)) => w (G r.1, g p r.2) α :=
      fun p α _ hw => contMDiff_iff_contDiff.1 ((contMDiff_pi_space.1 hw α).comp (hGg p))
    have hsm : ∀ q ∈ P ×ˢ (Finset.univ : Finset (Fin k → Fin E.size)),
        (∀ j, ContDiff ℝ ∞ fun t =>
          H j (G t i) (Γ q.1 q.2 fun a => σ j (G t) (g q.1 a) q.2)) ∧
        ContDiff ℝ ∞ fun t => H₀ (G t i) (Γ q.1 q.2 fun a => σ₀ (G t) (g q.1 a) q.2) :=
      fun q hq => by
        obtain ⟨h₁, h₂⟩ := hfam q hq
        obtain ⟨hr, hrc, -⟩ := hρ q.1 (Finset.mem_product.1 hq).1
        exact ⟨fun j => ((h₁ j).contDiff_apply_family hr hrc (hS q.1 q.2 (hσ.1 j))).comp
          (contDiff_id.prodMk contDiff_id),
          (h₂.contDiff_apply_family hr hrc (hS q.1 q.2 hσ.2.1)).comp
            (contDiff_id.prodMk contDiff_id)⟩
    refine ⟨fun j => e j ▸ ContDiff.sum fun q hq => (hsm q hq).1 j,
      e₀ ▸ ContDiff.sum fun q hq => (hsm q hq).2, ?_⟩
    rw [funext e, e₀]
    refine TendstoJets.sum _ (fun q hq => (hsm q hq).1) (fun q hq => (hsm q hq).2) fun q hq => ?_
    obtain ⟨h₁, h₂⟩ := hfam q hq
    obtain ⟨hr, hrc, -⟩ := hρ q.1 (Finset.mem_product.1 hq).1
    refine tendstoJets_apply_family hr hrc h₁ h₂ (fun h hh => ?_)
      (fun j => hS q.1 q.2 (hσ.1 j)) (hS q.1 q.2 hσ.2.1)
      (hσ.tendstoJets_comp (exists_prod_coordinates n)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k → Fin E.size => ℝ) q.2) (hGg q.1))
    exact (hlim _ (hΓ q.1 (Finset.mem_product.1 hq).1 q.2 h hh)).tendstoJets_comp
      (exists_coordinates n) (ContinuousLinearMap.id ℝ ℝ) hGi
  -- near a parameter the map may be assumed to have values in a compact set
  have hloc : ∀ (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      (G : T → Fin l → M), ContMDiff 𝓘(ℝ, T) (powModel n l) ∞ G →
      (∀ j, ContDiff ℝ ∞ fun t => H j (G t i) (σ j (G t))) ∧
        ContDiff ℝ ∞ (fun t => H₀ (G t i) (σ₀ (G t))) ∧
        TendstoJets (fun j t => H j (G t i) (σ j (G t))) fun t => H₀ (G t i) (σ₀ (G t)) := by
    intro T _ _ _ G hG
    have hat : ∀ t₀ : T, ∃ G' : T → Fin l → M, G' =ᶠ[𝓝 t₀] G ∧
        (∀ j, ContDiff ℝ ∞ fun t => H j (G' t i) (σ j (G' t))) ∧
          ContDiff ℝ ∞ (fun t => H₀ (G' t i) (σ₀ (G' t))) ∧
          TendstoJets (fun j t => H j (G' t i) (σ j (G' t))) fun t => H₀ (G' t i) (σ₀ (G' t)) := by
      intro t₀
      let b : ContDiffBump t₀ := ⟨1, 2, one_pos, one_lt_two⟩
      let q : T → T := fun t => t₀ + b t • (t - t₀)
      have hq : ContDiff ℝ ∞ q :=
        contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
      have hqB : ∀ t, q t ∈ Metric.closedBall t₀ 2 := fun t => by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg b.nonneg]
        rcases lt_or_ge ‖t - t₀‖ 2 with ht | ht
        · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans ht.le
        · rw [b.zero_of_le_dist (by rw [dist_eq_norm]; exact ht), zero_mul]
          exact two_pos.le
      refine ⟨fun t => G (q t), ?_, core T _ (hG.comp hq.contMDiff)
        ((fun y => y i) '' (G '' Metric.closedBall t₀ 2))
        (((isCompact_closedBall t₀ 2).image hG.continuous).image (continuous_apply i))
        fun t => ⟨G (q t), mem_image_of_mem G (hqB t), rfl⟩⟩
      filter_upwards [b.eventuallyEq_one] with t ht
      simp [q, ht]
    refine ⟨fun j => contDiff_iff_contDiffAt.2 fun t₀ => ?_,
      contDiff_iff_contDiffAt.2 fun t₀ => ?_, tendstoJets_iff.2 fun m t₀ ε hε => ?_⟩
    · obtain ⟨G', hG', h, -, -⟩ := hat t₀
      exact (h j).contDiffAt.congr_of_eventuallyEq (hG'.mono fun t ht => by simp only [ht])
    · obtain ⟨G', hG', -, h, -⟩ := hat t₀
      exact h.contDiffAt.congr_of_eventuallyEq (hG'.mono fun t ht => by simp only [ht])
    · obtain ⟨G', hG', -, -, h⟩ := hat t₀
      obtain ⟨O, hOG, hO, htO⟩ := mem_nhds_iff.1 hG'
      obtain ⟨U, hU, hev⟩ := tendstoJets_iff.1 h m t₀ ε hε
      refine ⟨U ∩ O, inter_mem hU (hO.mem_nhds htO), hev.mono fun j hj t ht => ?_⟩
      have he : ∀ f : (Fin l → M) → ℝ, iteratedFDeriv ℝ m (fun t => f (G t)) t =
          iteratedFDeriv ℝ m (fun t => f (G' t)) t := fun f =>
        (Filter.EventuallyEq.iteratedFDeriv ℝ (by
          filter_upwards [hO.mem_nhds ht.2] with z hz
          exact congrArg f (hOG hz).symm) m).self_of_nhds
      rw [he fun y => H j (y i) (σ j y), he fun y => H₀ (y i) (σ₀ y)]
      exact hj t ht.1
  have hsmooth : ∀ f : (Fin l → M) → ℝ, (∀ (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T]
      [FiniteDimensional ℝ T] (G : T → Fin l → M), ContMDiff 𝓘(ℝ, T) (powModel n l) ∞ G →
        ContDiff ℝ ∞ fun t => f (G t)) → ContMDiff (powModel n l) 𝓘(ℝ, ℝ) ∞ f := fun f hf y₀ => by
    obtain ⟨e, g, χ, he, hg, -, hχ1, hinv⟩ := exists_pow_coordinates n y₀
    refine ((hf _ g hg).contMDiff.comp he).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hχ1] with y hy
    simp [hinv y (subset_tsupport _ (by simp [Function.mem_support, hy]))]
  have := boundaryless_powModel n l
  exact tendstoSmoothly_of_tendstoJets
    (fun j => hsmooth _ fun T _ _ _ G hG => (hloc T G hG).1 j)
    (hsmooth _ fun T _ _ _ G hG => (hloc T G hG).2.1)
    fun d ρ hρ => (hloc _ ρ hρ).2.2

end BVTheory
