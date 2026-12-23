import Canon.Bridge.Proofs.Clasper.SlabCommutator.Translate

/-!
# Shifted copies along a family of translatable tangles

Along a smooth family of translatable tangles one bound on the shifts serves all of them, so
close shifted copies of its ends are joined.

## Main results

* `Canon.SlabTangle.exists_gap_family`
* `Canon.SlabTangle.exists_copies_joined`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.SlabTangle

variable {n : ℕ}

/-- Along a family of translatable tangles two points of one tangle on one parallel to the first
axis are uniformly some way apart. -/
theorem exists_gap_family {Ψ : ℝ → SlabTangle n 0}
    (hΨ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2)
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, (Ψ u).IsTranslatable) :
    ∃ η > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (Ψ u).toFun i s 1 = (Ψ u).toFun j t 1 → (Ψ u).toFun i s 2 = (Ψ u).toFun j t 2 →
        |(Ψ u).toFun i s 0 - (Ψ u).toFun j t 0| < η → i = j ∧ s = t := by
  by_contra hcon
  push Not at hcon
  have key : ∀ k : ℕ, ∃ u ∈ Icc (0 : ℝ) 1, ∃ i j, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      (Ψ u).toFun i s 1 = (Ψ u).toFun j t 1 ∧ (Ψ u).toFun i s 2 = (Ψ u).toFun j t 2 ∧
        |(Ψ u).toFun i s 0 - (Ψ u).toFun j t 0| < 1 / (k + 1 : ℝ) ∧ (i = j → s ≠ t) :=
    fun k => hcon (1 / (k + 1 : ℝ)) (by positivity)
  choose u hu i j s hs t ht h1 h2 h0 hne using key
  obtain ⟨⟨i₀, j₀⟩, hij⟩ := Finite.exists_infinite_fiber fun k => (i k, j k)
  obtain ⟨φ, hφ, hφij⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, i (φ k) = i₀ ∧ j (φ k) = j₀ := by
    obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2
      (Set.infinite_coe_iff.1 hij))
    exact ⟨φ, hφ, fun k => Prod.ext_iff.1 (hφ' k)⟩
  obtain ⟨⟨u₀, s₀, t₀⟩, ⟨hu₀, hs₀, ht₀⟩, ψ, hψ, hlim⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq
      (x := fun k => (u (φ k), s (φ k), t (φ k))) (fun k => ⟨hu (φ k), hs (φ k), ht (φ k)⟩)
  have hlu : Tendsto (fun k => u (φ (ψ k))) atTop (𝓝 u₀) := (continuous_fst.tendsto _).comp hlim
  have hls : Tendsto (fun k => s (φ (ψ k))) atTop (𝓝 s₀) :=
    (continuous_snd.fst.tendsto _).comp hlim
  have hlt : Tendsto (fun k => t (φ (ψ k))) atTop (𝓝 t₀) :=
    (continuous_snd.snd.tendsto _).comp hlim
  have hzero : Tendsto (fun k : ℕ => 1 / ((φ (ψ k) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop
  have hc : ∀ (i : Fin n) (c : Fin 3), ContDiff ℝ ∞ fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2 c :=
    fun i c => (EuclideanSpace.proj (𝕜 := ℝ) c).contDiff.comp (hΨ i)
  have hval : ∀ c : Fin 3, Tendsto (fun k => (Ψ (u (φ (ψ k)))).toFun i₀ (s (φ (ψ k))) c -
      (Ψ (u (φ (ψ k)))).toFun j₀ (t (φ (ψ k))) c) atTop
      (𝓝 ((Ψ u₀).toFun i₀ s₀ c - (Ψ u₀).toFun j₀ t₀ c)) := fun c =>
    (((hc i₀ c).continuous.tendsto _).comp (hlu.prodMk_nhds hls)).sub
      (((hc j₀ c).continuous.tendsto _).comp (hlu.prodMk_nhds hlt))
  have heq : (Ψ u₀).toFun i₀ s₀ = (Ψ u₀).toFun j₀ t₀ := by
    ext c
    refine sub_eq_zero.1 (tendsto_nhds_unique (hval c) ?_)
    fin_cases c
    · refine squeeze_zero_norm (fun k => le_of_lt ?_) hzero
      have e := hφij (ψ k)
      simpa [e.1, e.2] using h0 (φ (ψ k))
    · refine Tendsto.congr (fun k => ?_) tendsto_const_nhds
      have e := hφij (ψ k)
      exact (sub_eq_zero.2 (by simpa [e.1, e.2] using h1 (φ (ψ k)))).symm
    · refine Tendsto.congr (fun k => ?_) tendsto_const_nhds
      have e := hφij (ψ k)
      exact (sub_eq_zero.2 (by simpa [e.1, e.2] using h2 (φ (ψ k)))).symm
  obtain ⟨rfl, rfl⟩ := (Ψ u₀).injective i₀ j₀ s₀ hs₀ t₀ ht₀ heq
  -- near the limit one of the last two coordinates is injective in the parameter
  obtain ⟨c, hc12, δ, hδ, hinj⟩ : ∃ c : Fin 3, (c = 1 ∨ c = 2) ∧ ∃ δ > 0,
      ∀ v ∈ Icc (u₀ - δ) (u₀ + δ),
        InjOn (fun w => (Ψ v).toFun i₀ w c) (Icc (s₀ - δ) (s₀ + δ)) := by
    obtain ⟨c, hc12, hd⟩ : ∃ c : Fin 3, (c = 1 ∨ c = 2) ∧
        deriv (fun w => (Ψ u₀).toFun i₀ w c) s₀ ≠ 0 := by
      rcases htr u₀ hu₀ i₀ s₀ hs₀ with hd | hd
      · exact ⟨1, .inl rfl, hd⟩
      · exact ⟨2, .inr rfl, hd⟩
    set G : ℝ × ℝ → ℝ := fun q => (Ψ q.1).toFun i₀ q.2 c
    have hD : ∀ q : ℝ × ℝ, HasDerivAt (fun w => G (q.1, w)) (fderiv ℝ G q (0, 1)) q.2 := fun q =>
      (((hc i₀ c).differentiable (by simp) (q.1, q.2)).hasFDerivAt :
        HasFDerivAt G (fderiv ℝ G q) (q.1, q.2)).comp_hasDerivAt (f := fun w => (q.1, w)) q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
    have hDc : Continuous fun q : ℝ × ℝ => fderiv ℝ G q (0, 1) :=
      ((hc i₀ c).continuous_fderiv (by simp)).clm_apply continuous_const
    have hD₀ : fderiv ℝ G (u₀, s₀) (0, 1) ≠ 0 := by rwa [← (hD (u₀, s₀)).deriv]
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (hDc.continuousAt.eventually_ne hD₀)
    refine ⟨c, hc12, δ / 2, half_pos hδ, fun v hv x hx y hy e => ?_⟩
    by_contra hxy
    wlog hlt' : x < y generalizing x y
    · exact this y hy x hx e.symm (Ne.symm hxy) (lt_of_le_of_ne (not_lt.1 hlt') (Ne.symm hxy))
    obtain ⟨z, hz, hzd⟩ := exists_hasDerivAt_eq_zero hlt'
      (fun w _ => (hD (v, w)).continuousAt.continuousWithinAt) e fun w _ => hD (v, w)
    refine hb ?_ hzd
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hv.1, hv.2, hx.1, hy.2, hz.1, hz.2]
  obtain ⟨k, hk₀, hk₁, hk₂⟩ :=
    ((hlu.eventually (Icc_mem_nhds (by linarith : u₀ - δ < u₀) (by linarith : u₀ < u₀ + δ))).and
      ((hls.eventually (Icc_mem_nhds (by linarith : s₀ - δ < s₀) (by linarith : s₀ < s₀ + δ))).and
        (hlt.eventually
          (Icc_mem_nhds (by linarith : s₀ - δ < s₀) (by linarith : s₀ < s₀ + δ))))).exists
  have e := hφij (ψ k)
  refine hne (φ (ψ k)) (e.1.trans e.2.symm) (hinj _ hk₀ hk₁ hk₂ ?_)
  rcases hc12 with rfl | rfl
  · simpa [e.1, e.2] using h1 (φ (ψ k))
  · simpa [e.1, e.2] using h2 (φ (ψ k))

/-- **Copies along a family.**  Close shifted copies of the ends of a family of translatable
tangles are joined. -/
theorem exists_copies_joined {Ψ : ℝ → SlabTangle n 0}
    (hΨ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2) {δ : ℝ} (hδ : 0 < δ)
    (hv : ∀ u i t, t < δ ∨ 1 - δ < t → (Ψ u).toFun i t = !₂[(i : ℝ) + 1, 0, t])
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, (Ψ u).IsTranslatable) :
    ∃ η > (0 : ℝ), ∀ {M : ℕ} {π : Fin M → Fin n} {o : Fin M → ℝ} {F : ℝ → ℝ}
      (h₀ : IsShift (Ψ 0) π o F) (h₁ : IsShift (Ψ 1) π o F), (∀ m, o m ∈ Icc 0 η) →
        Joined h₀.copies h₁.copies := by
  obtain ⟨η, hη, hgap⟩ := exists_gap_family hΨ htr
  refine ⟨η / 2, half_pos hη, fun {M π o F} h₀ h₁ ho => ?_⟩
  have hσ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hsh : ∀ u, IsShift (Ψ (Real.smoothTransition u)) π o F := fun u =>
    { contDiff := h₀.contDiff
      deriv_pos := h₀.deriv_pos
      apply := h₀.apply
      injective := fun m m' a ha b hb e0 e1 e2 => by
        obtain ⟨hπ, rfl⟩ := hgap _ (hσ u) _ _ a ha b hb e1 e2 (by
          rw [abs_lt]
          constructor <;> linarith [(ho m).1, (ho m).2, (ho m').1, (ho m').2])
        refine ⟨?_, rfl⟩
        have hm : F ((π m : ℝ) + 1 + o m) = F ((π m' : ℝ) + 1 + o m') := by
          rw [hπ, show o m = o m' by rw [hπ] at e0; linarith]
        rw [h₀.apply, h₀.apply] at hm
        exact Fin.ext (by exact_mod_cast show ((m : ℕ) : ℝ) = (m' : ℕ) by linarith) }
  refine ⟨fun u => (hsh u).copies, fun m => ?_, ⟨δ, hδ, fun u m t ht => ?_⟩, fun m t _ => ?_⟩
  · have hq : ∀ c : Fin 3, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        (Ψ (Real.smoothTransition q.1)).toFun (π m) q.2 c := fun c =>
      ((EuclideanSpace.proj (𝕜 := ℝ) c).contDiff.comp (hΨ (π m))).comp
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    refine contDiff_euclidean.2 fun c => ?_
    fin_cases c <;> simp [IsShift.copies_toFun]
    exacts [h₀.contDiff.comp ((hq 0).add contDiff_const), hq 1, hq 2]
  · exact IsShift.copyArc_straight (hsh u) m (hv _ _ t ht)
  · simp [IsShift.copies_toFun]

end Canon.SlabTangle

end
