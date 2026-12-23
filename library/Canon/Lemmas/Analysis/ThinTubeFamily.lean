import Canon.Lemmas.Analysis.ThinTube

/-!
# Thin tubes around a family of closed curves

`Canon.Lemmas.Analysis.ThinTube` shows that a map `ℝ × F → E` which is `2π`-periodic in its first
variable is injective modulo the period and has invertible differential on a thin enough tube
`‖x‖ < ε` around the closed curve `t ↦ (t, 0)`, as soon as this holds along the curve, and that
thin enough tubes around disjoint closed curves are disjoint.  This file proves the same for
finitely many tubes `K u i : ℝ × F → E` depending on a parameter `u ∈ [0, 1]`, with one thickness
`ε` for all values of the parameter (`ThinTube.exists_pos_forall_family`).

The proof applies the statements without parameter, for each `u₀`, to the graph maps
`(t, (v, x)) ↦ (u₀ + v, K (u₀ + v) i (t, x))`, whose differential along the curve is block
triangular (`ThinTube.exists_equiv_fderiv_graph`); this gives a thickness that serves for all
parameters near `u₀` (`ThinTube.exists_pos_forall_family_near`), and `[0, 1]` is compact.
-/

open Set Filter Topology

namespace ThinTube

variable {ι : Type*} [Finite ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- The differential of a slice `q ↦ G (u, q)` of a continuously differentiable map `G` on a
product is the restriction of the differential of `G` to the second factor. -/
theorem fderiv_slice {G : ℝ × ℝ × F → E} (hG : ContDiff ℝ 1 G) (u : ℝ) (q : ℝ × F) :
    fderiv ℝ (fun q => G (u, q)) q =
      (fderiv ℝ G (u, q)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × F)) :=
  ((hG.differentiable (by norm_num) (u, q)).hasFDerivAt.comp q
    (hasFDerivAt_prodMk_right u q)).fderiv

omit [FiniteDimensional ℝ F] in
/-- The differential of the slices `q ↦ G (u, q)` of a continuously differentiable map `G` on a
product depends continuously on the point and on the parameter `u`. -/
theorem continuous_fderiv_slice {G : ℝ × ℝ × F → E} (hG : ContDiff ℝ 1 G) :
    Continuous fun p : ℝ × ℝ × F => fderiv ℝ (fun q => G (p.1, q)) p.2 := by
  have h : (fun p : ℝ × ℝ × F => fderiv ℝ (fun q => G (p.1, q)) p.2) = fun p =>
      (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × F)) :=
    funext fun p => fderiv_slice hG p.1 p.2
  rw [h]
  exact (hG.continuous_fderiv (by norm_num)).clm_comp continuous_const

/-- The change of variables `(t, (v, x)) ↦ (v, (t, x))`, as a continuous linear map. -/
noncomputable def swapCLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ℝ × ℝ × F →L[ℝ] ℝ × ℝ × F :=
  ((ContinuousLinearMap.fst ℝ ℝ F).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × F))).prod
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × F)).prod
      ((ContinuousLinearMap.snd ℝ ℝ F).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × F))))

omit [FiniteDimensional ℝ F] in
@[simp]
theorem swapCLM_apply (p : ℝ × ℝ × F) : swapCLM F p = (p.2.1, (p.1, p.2.2)) := rfl

omit [FiniteDimensional ℝ F] in
/-- The affine change of variables `(t, (v, x)) ↦ (u₀ + v, (t, x))` has differential
`swapCLM`. -/
theorem hasFDerivAt_shiftSwap (u₀ : ℝ) (p : ℝ × ℝ × F) :
    HasFDerivAt (fun p : ℝ × ℝ × F => ((u₀ + p.2.1, (p.1, p.2.2)) : ℝ × ℝ × F)) (swapCLM F) p := by
  have h : (fun p : ℝ × ℝ × F => ((u₀ + p.2.1, (p.1, p.2.2)) : ℝ × ℝ × F)) =
      fun p => ((u₀, 0) : ℝ × ℝ × F) + swapCLM F p := by
    funext p
    ext <;> simp
  rw [h]
  exact (swapCLM F).hasFDerivAt.const_add _

/-- The graph map `(t, (v, x)) ↦ (u₀ + v, G (u₀ + v, (t, x)))` of a family of maps
`G (u, ·) : ℝ × F → E` has invertible differential at a point `(t, 0)` as soon as the member
`G (u₀, ·)` of the family has invertible differential at `(t, 0)`. -/
theorem exists_equiv_fderiv_graph {G : ℝ × ℝ × F → E} (hG : ContDiff ℝ 1 G) (u₀ t : ℝ)
    (h : ∃ e : (ℝ × F) ≃L[ℝ] E, (e : ℝ × F →L[ℝ] E) = fderiv ℝ (fun q => G (u₀, q)) (t, 0)) :
    ∃ e : (ℝ × ℝ × F) ≃L[ℝ] ℝ × E, (e : ℝ × ℝ × F →L[ℝ] ℝ × E) =
      fderiv ℝ (fun p : ℝ × ℝ × F => (u₀ + p.2.1, G (u₀ + p.2.1, (p.1, p.2.2)))) (t, 0) := by
  obtain ⟨e, he⟩ := h
  rw [fderiv_slice hG] at he
  set A := fderiv ℝ G (u₀, (t, 0)) with hA
  have hg := hasFDerivAt_shiftSwap u₀ ((t, 0) : ℝ × ℝ × F)
  have hGd : HasFDerivAt G A
      (u₀ + ((t, 0) : ℝ × ℝ × F).2.1, (((t, 0) : ℝ × ℝ × F).1, ((t, 0) : ℝ × ℝ × F).2.2)) := by
    have h0 := (hG.differentiable (by norm_num) (u₀, (t, 0))).hasFDerivAt
    simpa [hA] using h0
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ × F → ℝ) (ContinuousLinearMap.fst ℝ ℝ (ℝ × F))
      (u₀ + ((t, 0) : ℝ × ℝ × F).2.1, (((t, 0) : ℝ × ℝ × F).1, ((t, 0) : ℝ × ℝ × F).2.2)) :=
    hasFDerivAt_fst
  have hΦ1 : HasFDerivAt (fun p : ℝ × ℝ × F => u₀ + p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × F)).comp (swapCLM F)) (t, 0) :=
    (HasFDerivAt.comp ((t, 0) : ℝ × ℝ × F) hfst hg :)
  have hΦ2 : HasFDerivAt (fun p : ℝ × ℝ × F => G (u₀ + p.2.1, (p.1, p.2.2)))
      (A.comp (swapCLM F)) (t, 0) :=
    (HasFDerivAt.comp ((t, 0) : ℝ × ℝ × F) hGd hg :)
  have hΦ : HasFDerivAt (fun p : ℝ × ℝ × F => (u₀ + p.2.1, G (u₀ + p.2.1, (p.1, p.2.2))))
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × F)).comp (swapCLM F)).prod (A.comp (swapCLM F)))
      (t, 0) :=
    hΦ1.prodMk hΦ2
  rw [hΦ.fderiv]
  set D := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × F)).comp (swapCLM F)).prod (A.comp (swapCLM F))
    with hD
  have hinj : Function.Injective (D : ℝ × ℝ × F →ₗ[ℝ] ℝ × E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have h1 : p.2.1 = 0 := congrArg Prod.fst hp
    have h2 : A (p.2.1, (p.1, p.2.2)) = 0 := congrArg Prod.snd hp
    rw [h1] at h2
    have h3 : e (p.1, p.2.2) = 0 := by
      have h4 := congrArg (fun f : ℝ × F →L[ℝ] E => f (p.1, p.2.2)) he
      exact h4.trans h2
    have h5 : ((p.1, p.2.2) : ℝ × F) = 0 := by simpa using h3
    have h6 : p.1 = 0 := congrArg Prod.fst h5
    have h7 : p.2.2 = 0 := congrArg Prod.snd h5
    exact Prod.ext h6 (Prod.ext h1 h7)
  have : FiniteDimensional ℝ E := e.toLinearEquiv.finiteDimensional
  have hfin : Module.finrank ℝ (ℝ × ℝ × F) = Module.finrank ℝ (ℝ × E) := by
    rw [Module.finrank_prod, Module.finrank_prod (M := ℝ) (M' := E), e.toLinearEquiv.finrank_eq]
  exact ⟨(LinearMap.linearEquivOfInjective (D : ℝ × ℝ × F →ₗ[ℝ] ℝ × E) hinj
    hfin).toContinuousLinearEquiv, ContinuousLinearMap.ext fun p => rfl⟩

/-- **Thin tubes in a family, near one value of the parameter.**  Let `K u i : ℝ × F → E` be
finitely many families of maps, jointly continuously differentiable in the parameter `u` and the
point, and `2π`-periodic in the first variable.  Suppose that for the value `u₀` of the parameter
the closed curves `t ↦ K u₀ i (t, 0)` are injective modulo `2π` and pairwise disjoint, and that
the maps `K u₀ i` have invertible differential along them.  Then there is `ε > 0` such that for
all `u` with `|u - u₀| < ε` the tubes `K u i (t, x)`, `‖x‖ < ε`, are injective modulo `2π`,
pairwise disjoint, and have invertible differential. -/
theorem exists_pos_forall_family_near {K : ℝ → ι → ℝ × F → E}
    (hK : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ × F => K p.1 i p.2)
    (hper : ∀ u i t x, K u i (t + 2 * Real.pi, x) = K u i (t, x)) {u₀ : ℝ}
    (hinv : ∀ i t, ∃ e : (ℝ × F) ≃L[ℝ] E, (e : ℝ × F →L[ℝ] E) = fderiv ℝ (K u₀ i) (t, 0))
    (hcore : ∀ i j s t, K u₀ i (s, 0) = K u₀ j (t, 0) →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ ε > 0, ∀ u, |u - u₀| < ε →
      (∀ i j s t x y, ‖x‖ < ε → ‖y‖ < ε → K u i (s, x) = K u j (t, y) →
        i = j ∧ x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      ∀ i t x, ‖x‖ < ε →
        ∃ e : (ℝ × F) ≃L[ℝ] E, (e : ℝ × F →L[ℝ] E) = fderiv ℝ (K u i) (t, x) := by
  -- the graph maps `(t, (v, x)) ↦ (u₀ + v, K (u₀ + v) i (t, x))` of the families
  set Φ : ι → ℝ × ℝ × F → ℝ × E := fun i p => (u₀ + p.2.1, K (u₀ + p.2.1) i (p.1, p.2.2))
    with hΦdef
  have hg : ContDiff ℝ 1 fun p : ℝ × ℝ × F => ((u₀ + p.2.1, (p.1, p.2.2)) : ℝ × ℝ × F) := by
    fun_prop
  have hΦ : ∀ i, ContDiff ℝ 1 (Φ i) := fun i =>
    (contDiff_fst.comp hg).prodMk ((hK i).comp hg)
  have hΦp : ∀ i t q, Φ i (t + 2 * Real.pi, q) = Φ i (t, q) := fun i t q => by
    simp only [hΦdef, hper]
  have hΦinv : ∀ i t, ∃ e : (ℝ × ℝ × F) ≃L[ℝ] ℝ × E,
      (e : ℝ × ℝ × F →L[ℝ] ℝ × E) = fderiv ℝ (Φ i) (t, 0) := fun i t =>
    exists_equiv_fderiv_graph (hK i) u₀ t (hinv i t)
  have hΦcore : ∀ i j s t, Φ i (s, 0) = Φ j (t, 0) →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun i j s t hst => by
    have h := congrArg Prod.snd hst
    simp only [hΦdef, Prod.snd_zero, Prod.fst_zero, add_zero] at h
    exact hcore i j s t h
  -- each tube is embedded
  have h1 : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s t (p q : ℝ × F), ‖p‖ < ε → ‖q‖ < ε →
      Φ i (s, p) = Φ i (t, q) → p = q ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun i => by
    obtain ⟨ε, hε, h⟩ := exists_pos_forall_eq_imp (hΦ i) (hΦp i) (hΦinv i)
      (fun s t hst => (hΦcore i i s t hst).2)
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ s t p q hp hq
    exact h s t p q (hp.trans hδ.2) (hq.trans hδ.2)
  -- two different tubes are disjoint
  have h2 : ∀ i j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), i ≠ j → ∀ s t (p q : ℝ × F), ‖p‖ < ε → ‖q‖ < ε →
      Φ i (s, p) ≠ Φ j (t, q) := fun i j => by
    by_cases hij : i = j
    · exact Eventually.of_forall fun ε h => absurd hij h
    · obtain ⟨ε, hε, h⟩ := exists_pos_forall_ne (hΦ i).continuous (hΦ j).continuous (hΦp i)
        (hΦp j) (fun s t hst => hij (hΦcore i j s t hst).1)
      filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ _ s t p q hp hq
      exact h s t p q (hp.trans hδ.2) (hq.trans hδ.2)
  -- the differentials are invertible
  have h3 : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t (p : ℝ × F), ‖p‖ < ε →
      ∃ e : (ℝ × F) ≃L[ℝ] E, (e : ℝ × F →L[ℝ] E) = fderiv ℝ (K (u₀ + p.1) i) (t, p.2) :=
    fun i => by
    have hc : Continuous fun p : ℝ × ℝ × F => fderiv ℝ (K (u₀ + p.2.1) i) (p.1, p.2.2) :=
      (continuous_fderiv_slice (hK i)).comp hg.continuous
    have hp : ∀ t (q : ℝ × F), fderiv ℝ (K (u₀ + q.1) i) (t + 2 * Real.pi, q.2) =
        fderiv ℝ (K (u₀ + q.1) i) (t, q.2) := fun t q => by
      simpa using fderiv_add_int_mul (hper (u₀ + q.1) i) t 1 q.2
    obtain ⟨ε, hε, h⟩ := exists_pos_forall_mem hc hp ContinuousLinearEquiv.isOpen
      (fun t => by simpa using hinv i t)
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ t p hp
    exact h t p (hp.trans hδ.2)
  obtain ⟨ε, ⟨⟨h1, h2⟩, h3⟩, hε⟩ := ((((eventually_all.2 h1).and
    (eventually_all.2 fun i => eventually_all.2 (h2 i))).and (eventually_all.2 h3)).and
    self_mem_nhdsWithin).exists
  refine ⟨ε, hε, fun u hu => ?_⟩
  have hv : u₀ + (u - u₀) = u := by ring
  have hnorm : ∀ x : F, ‖x‖ < ε → ‖((u - u₀, x) : ℝ × F)‖ < ε := fun x hx => by
    rw [Prod.norm_def]
    exact max_lt (by simpa [Real.norm_eq_abs] using hu) hx
  refine ⟨fun i j s t x y hx hy hxy => ?_, fun i t x hx => ?_⟩
  · have heq : Φ i (s, (u - u₀, x)) = Φ j (t, (u - u₀, y)) := by
      simp only [hΦdef, hv, hxy]
    by_cases hij : i = j
    · subst hij
      obtain ⟨hpq, hk⟩ := h1 i s t _ _ (hnorm x hx) (hnorm y hy) heq
      exact ⟨rfl, congrArg Prod.snd hpq, hk⟩
    · exact absurd heq (h2 i j hij s t _ _ (hnorm x hx) (hnorm y hy))
  · have h := h3 i t (u - u₀, x) (hnorm x hx)
    simpa only [hv] using h

/-- **Thin tubes in a family.**  Let `K u i : ℝ × F → E` be finitely many families of maps,
jointly continuously differentiable in the parameter `u` and the point, and `2π`-periodic in the
first variable.  Suppose that for every `u ∈ [0, 1]` the closed curves `t ↦ K u i (t, 0)` are
injective modulo `2π` and pairwise disjoint, and that the maps `K u i` have invertible
differential along them.  Then there is one `ε > 0` such that for all `u ∈ [0, 1]` the tubes
`K u i (t, x)`, `‖x‖ < ε`, are injective modulo `2π`, pairwise disjoint, and have invertible
differential. -/
theorem exists_pos_forall_family {K : ℝ → ι → ℝ × F → E}
    (hK : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ × F => K p.1 i p.2)
    (hper : ∀ u i t x, K u i (t + 2 * Real.pi, x) = K u i (t, x))
    (hinv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t,
      ∃ e : (ℝ × F) ≃L[ℝ] E, (e : ℝ × F →L[ℝ] E) = fderiv ℝ (K u i) (t, 0))
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, K u i (s, 0) = K u j (t, 0) →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ i j s t x y, ‖x‖ < ε → ‖y‖ < ε → K u i (s, x) = K u j (t, y) →
        i = j ∧ x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      ∀ i t x, ‖x‖ < ε →
        ∃ e : (ℝ × F) ≃L[ℝ] E, (e : ℝ × F →L[ℝ] E) = fderiv ℝ (K u i) (t, x) := by
  refine isCompact_Icc.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun u hu => absurd hu (Set.notMem_empty u)⟩
  · rintro S T hST ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun u hu => h u (hST hu)⟩
  · rintro S T ⟨ε₁, hε₁, h₁⟩ ⟨ε₂, hε₂, h₂⟩
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
    rintro u (hu | hu)
    · obtain ⟨ha, hb⟩ := h₁ u hu
      exact ⟨fun i j s t x y hx hy => ha i j s t x y (hx.trans_le (min_le_left _ _))
        (hy.trans_le (min_le_left _ _)), fun i t x hx => hb i t x (hx.trans_le (min_le_left _ _))⟩
    · obtain ⟨ha, hb⟩ := h₂ u hu
      exact ⟨fun i j s t x y hx hy => ha i j s t x y (hx.trans_le (min_le_right _ _))
        (hy.trans_le (min_le_right _ _)), fun i t x hx => hb i t x (hx.trans_le (min_le_right _ _))⟩
  · intro u₀ hu₀
    obtain ⟨ε, hε, h⟩ := exists_pos_forall_family_near hK hper (hinv u₀ hu₀) (hcore u₀ hu₀)
    refine ⟨Metric.ball u₀ ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds u₀ hε), ε, hε,
      fun u hu => h u ?_⟩
    rwa [Metric.mem_ball, Real.dist_eq] at hu

end ThinTube
