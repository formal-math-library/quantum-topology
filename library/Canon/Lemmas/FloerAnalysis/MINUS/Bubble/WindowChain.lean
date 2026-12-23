/-
Chains of windows outside of which solutions are near common points of the two boundary sets.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.CompleteWindows
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.GapPoints
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.StripChain

/-!
# Chains of all windows

Let structures over the strip be closed under translation, and let translates of subsequences of
the members of a sequence have subsequences converging to members with index in `Λ`.  Solutions
for members with bounded Dirichlet integral between two common points of the boundary sets have
a subsequence with finitely many windows, drifting apart and in order, in which they converge off
points of concentration; outside the windows every slice is near one common point, the same in
each gap, and these points are the ends of the limits in the windows.  If the gradient is
unbounded, one window has a point of concentration.

## Main result

* `FloerAnalysis.IsStripTarget.exists_window_chain`: the windows.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Pointwise

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T₀ T₁ : Set X} {e : X → W} [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W]

/-- **Chains of all windows.**  A subsequence has ordered windows with limits `g j` that run from
`p j` to `p (j + 1)`; in the gap number `j`, at distance `R` from the centres, it is `ρ`-near
`p j`; the limits are solutions for members with index in `Λ`; unbounded gradient gives a point
of concentration. -/
theorem IsStripTarget.exists_window_chain (T : IsStripTarget (E := E) T₀ T₁ e) {κ : Type*}
    {F : κ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hfam : IsStructureFamily T₀ T₁ F)
    (hshift : ∀ i (a : ℝ), ∃ i', (fun z => F i (z + (0, a))) = F i')
    {r : ℕ → κ} {Λ : Set κ}
    (hsub : ∀ (φ : ℕ → ℕ) (τ : ℕ → ℝ) (r' : ℕ → κ), StrictMono φ →
      (∀ n, (fun z => F (r (φ n)) (z + (0, τ n))) = F (r' n)) →
      ∃ (χ : ℕ → ℕ) (i : κ), StrictMono χ ∧ i ∈ Λ ∧
      ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
        Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (F (r' (χ p.1))) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (F i) (z, y))))
    {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsStripSolution T₀ T₁ (F (r n)) univ (v n))
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A)
    {x y : X} (hx : x ∈ T₀ ∩ T₁) (hy : y ∈ T₀ ∩ T₁)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v n z)) (e x) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v n z)) (e y) < ε)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (q : ℝ) (σ : ℕ → ℕ) (k : ℕ) (c : ℕ → Fin k → ℝ) (B : Fin k → Set (ℝ × ℝ))
      (g : Fin k → ℝ × ℝ → X) (p : Fin (k + 1) → X) (R : ℝ),
      0 < q ∧ StrictMono σ ∧ (∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop) ∧
      (∀ j, (∃ i ∈ Λ, IsStripSolution T₀ T₁ (F i) univ (g j)) ∧
        dirichletIntegral (e ∘ g j) univ ≤ ENNReal.ofReal A ∧
        IsPuncturedLimit (fun n z => e (v (σ n) (z.1, z.2 + c n j))) q (B j) (e ∘ g j)) ∧
      (∀ j, p j ∈ T₀ ∩ T₁) ∧ p 0 = x ∧ p (Fin.last k) = y ∧
      (∀ j, (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
          dist (e (g j z)) (e (p j.castSucc)) < ε) ∧
        ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
          dist (e (g j z)) (e (p j.succ)) < ε) ∧
      (∀ᶠ n in atTop, ∀ (j : Fin (k + 1)) (t : ℝ), (∀ i, i.castSucc < j → c n i + R ≤ t) →
        (∀ i, j ≤ i.castSucc → t ≤ c n i - R) →
          ∀ s ∈ Icc (0 : ℝ) 1, dist (e (v (σ n) (s, t))) (e (p j)) < ρ) ∧
      ∀ P : ℕ → ℝ × ℝ, (∀ n, P n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) →
        Tendsto (fun n => ‖fderivWithin ℝ (e ∘ v (σ n)) (Icc (0 : ℝ) 1 ×ˢ univ) (P n)‖)
          atTop atTop → ∃ j, (B j).Nonempty := by
  classical
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨q, hq, hbd⟩ := exists_quantum_deriv_bound T hfam
  obtain ⟨ρ', hρ', hρρ, hsep⟩ := exists_separation (T.finite_inter.image e) hρ
  obtain ⟨θ, hθ, hquiet⟩ := exists_quiet_window T hq hbd (half_pos hρ')
  set A' := max A 0
  have hA' : ENNReal.ofReal A' = ENNReal.ofReal A := by simp [A']
  obtain ⟨φ, k, c₀, R₀, hφ, hgap₀, hfar⟩ := exists_complete_windows (θ := min θ (q / 2))
    (lt_min hθ (half_pos hq)) (f := fun n => e ∘ v n) hA
  have htrans : ∀ (i : κ) (u : ℝ × ℝ → X) (a : ℝ), IsStripSolution T₀ T₁ (F i) univ u →
      ∃ i', (fun z => F i (z + (0, a))) = F i' ∧
        IsStripSolution T₀ T₁ (F i') univ fun z => u (z.1, z.2 + a) := by
    intro i u a hu
    obtain ⟨i', hi'⟩ := hshift i a
    have h := hu.translate_preimage a
    rw [preimage_univ, hi'] at h
    have hfun : (fun z => u (z + ((0 : ℝ), a))) = fun z : ℝ × ℝ => u (z.1, z.2 + a) :=
      funext fun z => congrArg u (Prod.ext (by simp) rfl)
    exact ⟨i', hi', hfun ▸ h⟩
  have hcd : ∀ {i u}, IsStripSolution T₀ T₁ (F i) univ u → ContDiffOn ℝ ∞ (e ∘ u) S := fun hu =>
    (hu.contDiffOn_embedding T.contMDiff).mono fun z hz => ⟨hz, mem_univ _⟩
  -- punctured limits in all windows
  let c' : ℕ → ℕ → ℝ := fun j n => if h : j < k then c₀ n ⟨j, h⟩ else 0
  obtain ⟨χ, hχ, hwin⟩ : ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ j : ℕ, ∃ B, ∃ i ∈ Λ, ∃ g,
      IsStripSolution T₀ T₁ (F i) univ g ∧
      IsPuncturedLimit (fun n z => e (v (φ (χ n)) (z.1, z.2 + c' j (χ n)))) q B (e ∘ g) := by
    refine exists_subseq_forall (fun j χ hχ => ?_) fun j χ χ' ν hQ hν hev => ?_
    · choose r' hshift' hr' using fun n => htrans _ _ (c' j (χ n)) (hv (φ (χ n)))
      have hAn : ∀ n, dirichletIntegral
          (e ∘ fun z : ℝ × ℝ => v (φ (χ n)) (z.1, z.2 + c' j (χ n))) univ ≤
            ENNReal.ofReal A' := fun n =>
        (dirichletIntegral_shift (e ∘ v (φ (χ n))) (c' j (χ n)) univ).trans_le
          ((lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans
            ((hA _).trans_eq hA'.symm))
      obtain ⟨θ', i, hθ', hi, hlim⟩ :=
        hsub (φ ∘ χ) (fun n => c' j (χ n)) r' (hφ.comp hχ) hshift'
      obtain ⟨ψ, B, w, hψ, hw, hl⟩ := T.exists_subseq_isPuncturedLimit
        (J := fun n => F (r' (θ' n))) (J' := F i) hlim
        (v := fun n z => v (φ (χ (θ' n))) (z.1, z.2 + c' j (χ (θ' n)))) (fun n => hr' (θ' n)) hq
        (fun n => hAn (θ' n))
        fun l s hs => (hbd l s hs).imp fun C hC n => hC (r' (θ' n)) _ (hr' (θ' n))
      have hwE : dirichletIntegral (e ∘ w) univ ≤ ENNReal.ofReal A' :=
        (hl.dirichletIntegral_le_liminf MeasurableSet.univ).trans
          (liminf_le_of_frequently_le' (Frequently.of_forall fun n => hAn (θ' (ψ n))))
      obtain ⟨w', hw', hww⟩ := exists_solution_eqOn_compl
        (fun D z v hD hz hv hE => hv.exists_isStripSolution_update T hfam hD hz isCompact_univ
          (fun _ _ => mem_univ _) one_pos hE) hl.finite hl.subset hw
        (hwE.trans_lt ENNReal.ofReal_lt_top).ne
      exact ⟨θ' ∘ ψ, hθ'.comp hψ, B, i, hi, w', hw',
        hl.congr_off fun z hz => congrArg e (hww hz.2)⟩
    · obtain ⟨B, i, hi, g, hg, hl⟩ := hQ
      exact ⟨B, i, hi, g, hg, hl.of_eventually_eq hν (hev.mono fun n hn => by simp only [hn])⟩
  choose B' i' hi' g' hg' hl' using hwin
  set σ : ℕ → ℕ := φ ∘ χ
  set c : ℕ → Fin k → ℝ := fun n j => c₀ (χ n) j
  let B : Fin k → Set (ℝ × ℝ) := fun j => B' j
  let g : Fin k → ℝ × ℝ → X := fun j => g' j
  have hlim : ∀ j : Fin k,
      IsPuncturedLimit (fun n z => e (v (σ n) (z.1, z.2 + c n j))) q (B j) (e ∘ g j) := fun j =>
    (hl' j).of_eventually_eq tendsto_id (Eventually.of_forall fun n => by simp [c', c, σ])
  have hgA : ∀ j, dirichletIntegral (e ∘ g j) univ ≤ ENNReal.ofReal A := fun j => by
    refine ((hlim j).dirichletIntegral_le_liminf MeasurableSet.univ).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_))
    exact (dirichletIntegral_shift (e ∘ v (σ n)) (c n j) univ).trans_le
      ((lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans (hA _))
  choose a ha b hb hga hgb using fun j => exists_ends_of_finite_energy T hq hbd
    (hg' (j : Fin k).1) ((hgA j).trans_lt ENNReal.ofReal_lt_top).ne
  have hgap : ∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop := fun i j hij =>
    (hgap₀ i j hij).comp hχ.tendsto_atTop
  -- far from the centres every slice is near a common point
  set R := R₀ + 1
  have hnear : ∀ᶠ n in atTop, ∀ (j : Fin (k + 1)) (t : ℝ),
      (∀ i, i.castSucc < j → c n i + R ≤ t) → (∀ i, j ≤ i.castSucc → t ≤ c n i - R) →
        ContinuousAt (fun τ => e (v (σ n) (0, τ))) t ∧ ∃ o ∈ e '' (T₀ ∩ T₁),
          ∀ s ∈ Icc (0 : ℝ) 1, dist (e (v (σ n) (s, t))) o < ρ' / 2 := by
    filter_upwards [hχ.tendsto_atTop.eventually hfar] with n hn j t h1 h2
    refine ⟨(continuousOn_univ.1 ((hcd (hv (σ n))).continuousOn.comp
      (f := fun τ : ℝ => ((0 : ℝ), τ)) (continuous_const.prodMk continuous_id).continuousOn
      fun τ _ => ⟨left_mem_Icc.2 zero_le_one, mem_univ τ⟩)).continuousAt, ?_⟩
    obtain ⟨i₁, -, h₁⟩ := htrans _ _ t (hv (σ n))
    obtain ⟨o, ho, hd⟩ := hquiet i₁ _ h₁ (by
      refine (dirichletIntegral_translate (e ∘ v (σ n)) t (-2) 2).trans_le ?_
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal (min_le_left θ (q / 2)))
      rw [← sub_eq_add_neg]
      refine hn t fun i => ?_
      rcases lt_or_ge i.castSucc j with h | h
      · exact lt_abs.2 (Or.inl (by linarith [h1 i h]))
      · exact lt_abs.2 (Or.inr (by linarith [h2 i h])))
    exact ⟨e o, mem_image_of_mem e ho, fun s hs => by simpa using hd s hs⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨P, hP, hP0, hP1, hPab, hgood⟩ := exists_gap_points hρ' hsep hgap hnear
    (f := fun n z => e (v (σ n) z)) (x := e x) (y := e y) (mem_image_of_mem e hx)
    (mem_image_of_mem e hy) (fun n => hbot (σ n)) (fun n => htop (σ n))
    (g := fun j τ => e (g j (0, τ))) (a := fun j => e (a j)) (b := fun j => e (b j))
    (fun j => mem_image_of_mem e (ha j)) (fun j => mem_image_of_mem e (hb j))
    (fun j => Metric.tendsto_nhds.2 fun ε hε => by
      obtain ⟨R', hR'⟩ := hga j ε hε
      exact mem_of_superset (Iic_mem_atBot (-R')) fun τ hτ => hR' (0, τ) ⟨h00, hτ⟩)
    (fun j => Metric.tendsto_nhds.2 fun ε hε => by
      obtain ⟨R', hR'⟩ := hgb j ε hε
      exact mem_of_superset (Ici_mem_atTop R') fun τ hτ => hR' (0, τ) ⟨h00, hτ⟩)
    (fun j => by
      have hev : ∀ᶠ τ : ℝ in cofinite, ((0 : ℝ), τ) ∉ B j :=
        ((hlim j).finite.preimage (Prod.mk_right_injective _).injOn).eventually_cofinite_notMem
      refine (hev.filter_mono (by rw [sup_le_iff]; exact ⟨atBot_le_cofinite, atTop_le_cofinite⟩)
        ).mono fun τ hτ => ?_
      exact (hlim j).tendsto.tendsto_at (⟨⟨h00, mem_univ _⟩, hτ⟩ :
        ((0 : ℝ), τ) ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B j))
  choose p hpmem hpP using hP
  have hinj := T.isClosedEmbedding.injective
  refine ⟨q, σ, k, c, B, g, p, R, hq, hφ.comp hχ, hgap,
    fun j => ⟨⟨i' j, hi' j, hg' j⟩, hgA j, hlim j⟩, hpmem, hinj ((hpP 0).trans hP0),
    hinj ((hpP _).trans hP1), fun j => ?_, ?_, fun P' hP' hbig => ?_⟩
  · rw [hpP, hpP, ← (hPab j).1, ← (hPab j).2]
    exact ⟨hga j, hgb j⟩
  · filter_upwards [hgood] with n hn j t h1 h2 s hs
    rw [hpP]
    exact (hn j t h1 h2 s hs).trans_le (by linarith)
  -- far from the windows the gradient is bounded
  by_contra! hB
  obtain ⟨G, hG⟩ := hbd 1 1 one_pos
  have hclose : ∀ᶠ n in atTop, ∃ i, |(P' n).2 - c n i| ≤ R₀ := by
    filter_upwards [hχ.tendsto_atTop.eventually hfar, hbig.eventually_gt_atTop G] with n hn hgt
    by_contra! hfar'
    refine hgt.not_ge ?_
    rw [← norm_iteratedFDerivWithin_one _ (uniqueDiffOn_Icc_prod_univ _ (hP' n))]
    refine hG (r (σ n)) _ (hv (σ n)) (P' n) ?_ (P' n) ⟨hP' n, mem_closedBall_self (by norm_num)⟩
    refine ((squareIntegral_le_dirichletIntegral _ le_rfl le_rfl).trans
      (lintegral_mono_set (Set.prod_mono subset_rfl (Icc_subset_Ioc_iff (by linarith) |>.2
        ⟨by linarith, by linarith⟩ : Icc ((P' n).2 - 1) ((P' n).2 + 1) ⊆
          Ioc ((P' n).2 - 2) ((P' n).2 + 2))))).trans_lt
      ((hn (P' n).2 hfar').trans_lt ((ENNReal.ofReal_lt_ofReal_iff hq).2 ?_))
    linarith [min_le_right θ (q / 2)]
  obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ n in atTop, |(P' n).2 - c n i| ≤ R₀ := by
    by_contra h
    push Not at h
    obtain ⟨n, ⟨i, hi⟩, hn⟩ := (hclose.and (eventually_all.2 fun i => h i)).exists
    exact (hn i).not_ge hi
  obtain ⟨τ, hτ, hτ'⟩ := extraction_of_frequently_atTop hi
  refine (((hlim i).of_eventually_eq hτ.tendsto_atTop (Eventually.of_forall fun n =>
    rfl)).nonempty_of_unbounded ((hcd (hg' i.1)).of_le (WithTop.coe_le_coe.2 le_top))
    (P := fun n => ((P' (τ n)).1, (P' (τ n)).2 - c (τ n) i)) (R := R₀)
    (Eventually.of_forall fun n => ⟨(hP' _).1, abs_le.1 (hτ' n)⟩) ?_).ne_empty (hB i)
  refine (hbig.comp hτ.tendsto_atTop).congr fun n => ?_
  have hv' : ((0 : ℝ), c (τ n) i) +ᵥ S = S := by
    ext ⟨s, t⟩
    simp [hS, mem_vadd_set_iff_neg_vadd_mem]
  rw [show (fun z : ℝ × ℝ => e (v (σ (τ n)) (z.1, z.2 + c (τ n) i))) =
    fun z => (e ∘ v (σ (τ n))) (z + ((0 : ℝ), c (τ n) i)) from
    funext fun z => congrArg _ (congrArg _ (Prod.ext (by simp) (by simp))),
    show Icc (0 : ℝ) 1 ×ˢ univ = S from rfl, fderivWithin_comp_add_right, hv']
  simp

end FloerAnalysis
