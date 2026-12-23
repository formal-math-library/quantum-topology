import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Tilt

/-!
# The region of the model of a straight fold

Between a point of the fold over the box and a time before the upper end of the box a straight
fold stays before that end, and likewise for the lower end.  So the region over the box of the model
of either sign is connected: each point moves at a constant last time until it is over the chosen
point of the fold, or onto the fold, and from there along the second coordinate to the fold.

## Main results

* `CobordismLow.Sites.IsStraightFold.bottom_lt_of_mem_uIcc`, `lt_top_of_mem_uIcc`.
* `CobordismLow.Sites.IsStraightFold.isPreconnected_region`.
-/

open Set Filter Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

variable {P : Type} [TopologicalSpace P] {k : Fin 2 → ℕ}

namespace IsStraightFold

variable {D : MovingGrid P k} {μ : ℝ × P → ℝ} {p q : C(P, ℝ)} (h : IsStraightFold D μ p q)
  {s : P} {c X Z : ℝ}
include h

/-- Between a point of the fold over the box and a time above the lower end of the box the fold
stays above it. -/
theorem bottom_lt_of_mem_uIcc (hc : c ∈ spanFold D μ s) (hX₀ : D.lo 0 0 s < X)
    (hX₁ : X < D.hi 0 (Fin.last _) s) (hX : D.lo 1 0 s < μ (X, s)) (hZ : Z ∈ uIcc c X) :
    D.lo 1 0 s < μ (Z, s) := by
  obtain ⟨hpc, hcq⟩ := h.mem_Ioo_of_mem_span hc
  have hpX : p s < X := not_le.1 fun hle ↦ (h.left s X hX₀ hle).1.not_gt hX
  have hcv : D.lo 1 0 s < μ (c, s) := (hc 1).1
  have hbox : D.lo 1 0 s < D.hi 1 (Fin.last _) s :=
    hcv.trans (hc 1).2
  by_contra! hle
  have hZq : Z < q s := not_le.1 fun hq ↦ hle.not_gt <| hbox.trans_le
    (h.right s Z hq ((mem_uIcc.1 hZ).elim (fun e ↦ e.2.trans_lt hX₁)
      fun e ↦ e.2.trans_lt (hcq.trans (h.inside s).2.2))).1
  have hcont : ContinuousOn (fun x ↦ μ (x, s)) (uIcc c (min X (q s))) :=
    ((continuousOn_univ.1 h.smooth.continuousOn).comp (Continuous.prodMk_left s)).continuousOn
  have hZ' : Z ∈ uIcc c (min X (q s)) := by
    rcases mem_uIcc.1 hZ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact mem_uIcc.2 (Or.inl ⟨h₁, le_min h₂ hZq.le⟩)
    · exact mem_uIcc.2 (Or.inr ⟨(min_le_left _ _).trans h₁, h₂⟩)
  have hend : D.lo 1 0 s < μ (min X (q s), s) := by
    rcases le_total X (q s) with e | e
    · rwa [min_eq_left e]
    · rw [min_eq_right e]
      exact hbox.trans_le (h.right s _ le_rfl (h.inside s).2.2).1
  obtain ⟨W, hW, hmin⟩ := isCompact_uIcc.exists_isMinOn ⟨Z, hZ'⟩ hcont
  have hW' : μ (W, s) ≤ D.lo 1 0 s := (hmin hZ').trans hle
  have hne : ∀ e : ℝ, D.lo 1 0 s < μ (e, s) → W ≠ e := by
    rintro e he rfl
    exact hW'.not_gt he
  have hWo : W ∈ Ioo (min c (min X (q s))) (max c (min X (q s))) :=
    ⟨lt_of_le_of_ne hW.1 fun e ↦ by
        rcases min_choice c (min X (q s)) with e' | e' <;> rw [e'] at e
        exacts [hne c hcv e.symm, hne _ hend e.symm],
      lt_of_le_of_ne hW.2 fun e ↦ by
        rcases max_choice c (min X (q s)) with e' | e' <;> rw [e'] at e
        exacts [hne c hcv e, hne _ hend e]⟩
  have hpm : p s < min X (q s) := lt_min hpX (h.lt s)
  have hWI : W ∈ Icc (p s) (q s) :=
    ⟨(le_min hpc.le hpm.le).trans hW.1, hW.2.trans (max_le hcq.le (min_le_right _ _))⟩
  have hd : deriv (fun x ↦ μ (x, s)) W = 0 :=
    (hmin.isLocalMin (Icc_mem_nhds hWo.1 hWo.2)).deriv_eq_zero
  exact hW'.not_gt (h.window s W hWI hd).1

/-- Between a point of the fold over the box and a time below the upper end of the box the fold
stays below it. -/
theorem lt_top_of_mem_uIcc (hc : c ∈ spanFold D μ s) (hX₀ : D.lo 0 0 s < X)
    (hX₁ : X < D.hi 0 (Fin.last _) s) (hX : μ (X, s) < D.hi 1 (Fin.last _) s)
    (hZ : Z ∈ uIcc c X) : μ (Z, s) < D.hi 1 (Fin.last _) s := by
  obtain ⟨hpc, hcq⟩ := h.mem_Ioo_of_mem_span hc
  have hXq : X < q s := not_le.1 fun hle ↦ (h.right s X hle hX₁).1.not_gt hX
  have hcv : μ (c, s) < D.hi 1 (Fin.last _) s := (hc 1).2
  have hbox : D.lo 1 0 s < D.hi 1 (Fin.last _) s :=
    (hc 1).1.trans hcv
  by_contra! hle
  have hpZ : p s < Z := not_le.1 fun hp ↦ hle.not_gt <| ((h.left s Z
    ((mem_uIcc.1 hZ).elim (fun e ↦ ((h.inside s).1.trans hpc).trans_le e.1)
      fun e ↦ hX₀.trans_le e.1) hp).1).trans_lt hbox
  have hcont : ContinuousOn (fun x ↦ μ (x, s)) (uIcc c (max X (p s))) :=
    ((continuousOn_univ.1 h.smooth.continuousOn).comp (Continuous.prodMk_left s)).continuousOn
  have hZ' : Z ∈ uIcc c (max X (p s)) := by
    rcases mem_uIcc.1 hZ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact mem_uIcc.2 (Or.inl ⟨h₁, h₂.trans (le_max_left _ _)⟩)
    · exact mem_uIcc.2 (Or.inr ⟨max_le h₁ hpZ.le, h₂⟩)
  have hend : μ (max X (p s), s) < D.hi 1 (Fin.last _) s := by
    rcases le_total (p s) X with e | e
    · rwa [max_eq_left e]
    · rw [max_eq_right e]
      exact ((h.left s _ (h.inside s).1 le_rfl).1).trans_lt hbox
  obtain ⟨W, hW, hmax⟩ := isCompact_uIcc.exists_isMaxOn ⟨Z, hZ'⟩ hcont
  have hW' : D.hi 1 (Fin.last _) s ≤ μ (W, s) := hle.trans (hmax hZ')
  have hne : ∀ e : ℝ, μ (e, s) < D.hi 1 (Fin.last _) s → W ≠ e := by
    rintro e he rfl
    exact hW'.not_gt he
  have hWo : W ∈ Ioo (min c (max X (p s))) (max c (max X (p s))) :=
    ⟨lt_of_le_of_ne hW.1 fun e ↦ by
        rcases min_choice c (max X (p s)) with e' | e' <;> rw [e'] at e
        exacts [hne c hcv e.symm, hne _ hend e.symm],
      lt_of_le_of_ne hW.2 fun e ↦ by
        rcases max_choice c (max X (p s)) with e' | e' <;> rw [e'] at e
        exacts [hne c hcv e, hne _ hend e]⟩
  have hmq : max X (p s) < q s := max_lt hXq (h.lt s)
  have hWI : W ∈ Icc (p s) (q s) :=
    ⟨(le_min hpc.le (le_max_right _ _)).trans hW.1, hW.2.trans (max_le hcq.le hmq.le)⟩
  have hd : deriv (fun x ↦ μ (x, s)) W = 0 :=
    (hmax.isLocalMax (Icc_mem_nhds hWo.1 hWo.2)).deriv_eq_zero
  exact hW'.not_gt (h.window s W hWI hd).2

/-- A point of the region stays in it while its first time moves over a segment towards a point of
the fold over the box at a constant last time, or on the fold where this time is beyond it. -/
theorem foldTimes_slide_mem_span {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {u : Fin 2 → ℝ}
    (hc : c ∈ spanFold D μ s) (hu : foldTimes ε μ (u, s) ∈ D.span s) {δ : ℝ}
    (hδ : δ ^ 2 = 1) (hZ : Z ∈ uIcc c (u 0)) :
    foldTimes ε μ
      (![Z, δ * √(ε * (μ (u 0, s) - μ (Z, s)) + u 1 ^ 2)], s) ∈ D.span s := by
  have hu₀ : u 0 ∈ Ioo (D.lo 0 0 s) (D.hi 0 (Fin.last _) s) := hu 0
  have hu₁ : μ (u 0, s) + ε * u 1 ^ 2 ∈ Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s) := hu 1
  have hc₀ : c ∈ Ioo (D.lo 0 0 s) (D.hi 0 (Fin.last _) s) := hc 0
  have hsq : (δ * √(ε * (μ (u 0, s) - μ (Z, s)) + u 1 ^ 2)) ^ 2 =
      max 0 (ε * (μ (u 0, s) - μ (Z, s)) + u 1 ^ 2) := by
    rw [mul_pow, hδ, one_mul]
    rcases le_total 0 (ε * (μ (u 0, s) - μ (Z, s)) + u 1 ^ 2) with e | e
    · rw [Real.sq_sqrt e, max_eq_right e]
    · rw [Real.sqrt_eq_zero'.2 e, max_eq_left e]; norm_num
  intro r
  fin_cases r
  · exact ⟨(lt_min hc₀.1 hu₀.1).trans_le hZ.1, hZ.2.trans_lt (max_lt hc₀.2 hu₀.2)⟩
  · show μ (Z, s) + ε * (δ * √(ε * (μ (u 0, s) - μ (Z, s)) + u 1 ^ 2)) ^ 2 ∈
      Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s)
    rw [hsq]
    have hnn := sq_nonneg (u 1)
    rcases hε with rfl | rfl
    · have hZt : μ (Z, s) < D.hi 1 (Fin.last _) s :=
        h.lt_top_of_mem_uIcc hc hu₀.1 hu₀.2 (by linarith [hu₁.2]) hZ
      refine ⟨?_, ?_⟩
      · linarith [hu₁.1, le_max_right (0 : ℝ) (1 * (μ (u 0, s) - μ (Z, s)) + u 1 ^ 2)]
      · rcases max_choice (0 : ℝ) (1 * (μ (u 0, s) - μ (Z, s)) + u 1 ^ 2) with e | e <;> rw [e] <;>
          linarith [hu₁.2]
    · have hZb : D.lo 1 0 s < μ (Z, s) :=
        h.bottom_lt_of_mem_uIcc hc hu₀.1 hu₀.2 (by linarith [hu₁.1]) hZ
      refine ⟨?_, ?_⟩
      · rcases max_choice (0 : ℝ) (-1 * (μ (u 0, s) - μ (Z, s)) + u 1 ^ 2) with e | e <;>
          rw [e] <;> linarith [hu₁.1]
      · linarith [hu₁.2, le_max_right (0 : ℝ) (-1 * (μ (u 0, s) - μ (Z, s)) + u 1 ^ 2)]

/-- **The region of the model over a connected space of parameters is connected.** -/
theorem isPreconnected_region [PreconnectedSpace P] {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (c : C(P, ℝ))
    (hc : ∀ s, c s ∈ spanFold D μ s) :
    IsPreconnected {x : (Fin 2 → ℝ) × P | foldTimes ε μ x ∈ D.span x.2} := by
  have hμ : Continuous μ := continuousOn_univ.1 h.smooth.continuousOn
  rcases isEmpty_or_nonempty P with hP | ⟨⟨s₀⟩⟩
  · exact subsingleton_of_subsingleton.isPreconnected
  set R := {x : (Fin 2 → ℝ) × P | foldTimes ε μ x ∈ D.span x.2}
  have hsec : ∀ t : P, ((![c t, 0] : Fin 2 → ℝ), t) ∈ R := fun t ↦ by
    simpa [R, foldTimes, spanFold] using hc t
  refine isPreconnected_of_forall ((![c s₀, 0] : Fin 2 → ℝ), s₀) fun x hx ↦ ?_
  obtain ⟨u, s⟩ := x
  obtain ⟨δ, hδ, hu₁⟩ : ∃ δ : ℝ, δ ^ 2 = 1 ∧ δ * |u 1| = u 1 := by
    rcases le_total 0 (u 1) with e | e
    · exact ⟨1, one_pow 2, by rw [one_mul, abs_of_nonneg e]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos e]; ring⟩
  set R₀ := ε * (μ (u 0, s) - μ (c s, s)) + u 1 ^ 2
  let slide : ℝ → (Fin 2 → ℝ) × P := fun Z ↦
    (![Z, δ * √(ε * (μ (u 0, s) - μ (Z, s)) + u 1 ^ 2)], s)
  let drop : ℝ → (Fin 2 → ℝ) × P := fun t ↦ (![c s, t * (δ * √R₀)], s)
  have hslide : Continuous slide := by fun_prop
  have hdrop : Continuous drop := by fun_prop
  have hmem : ∀ Z ∈ uIcc (c s) (u 0), slide Z ∈ R := fun Z hZ ↦
    h.foldTimes_slide_mem_span hε (hc s) hx hδ hZ
  have hdmem : ∀ t ∈ Icc (0 : ℝ) 1, drop t ∈ R := fun t ht r ↦ by
    fin_cases r
    · exact hc s 0
    · show μ (c s, s) + ε * (t * (δ * √R₀)) ^ 2 ∈ Ioo _ _
      rw [mul_pow, mul_left_comm]
      exact (convex_Ioo _ _).add_smul_mem (x := μ (c s, s)) (hc s 1)
        (y := ε * (δ * √R₀) ^ 2) (hmem (c s) left_mem_uIcc 1) ⟨sq_nonneg t, pow_le_one₀ ht.1 ht.2⟩
  refine ⟨(range fun t : P ↦ ((![c t, 0] : Fin 2 → ℝ), t)) ∪ (drop '' Icc 0 1) ∪
    (slide '' uIcc (c s) (u 0)), ?_, Or.inl (Or.inl ⟨s₀, rfl⟩), Or.inr ⟨u 0, right_mem_uIcc, ?_⟩,
    ?_⟩
  · rintro y ((⟨t, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨Z, hZ, rfl⟩)
    exacts [hsec t, hdmem t ht, hmem Z hZ]
  · refine Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)) rfl
    simp [slide, Real.sqrt_sq_eq_abs, hu₁]
  · refine IsPreconnected.union (drop 1)
      (Or.inr ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩) ⟨c s, left_mem_uIcc, ?_⟩
      (IsPreconnected.union ((![c s, 0] : Fin 2 → ℝ), s) ⟨s, rfl⟩
        ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩ (isPreconnected_range (by fun_prop))
        (isPreconnected_Icc.image _ hdrop.continuousOn))
      (isPreconnected_uIcc.image _ hslide.continuousOn)
    · simp [slide, drop, R₀]
    · simp [drop]

end IsStraightFold

end CobordismLow.Sites
