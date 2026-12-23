/-
The parameters of a curve along a line of a chart.
-/
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Darboux

/-!
# The interval of a strand

Let a curve with nowhere zero velocity meet an open cube of a chart of space only in two disjoint
lines, each the graph over one of the axes.  About every time at which it is at the middle of the
first line there is an interval of times on which it runs monotonically along the whole line.

## Main result

* `Skein.MarkedBridge.exists_strand_interval`: the interval, with the coordinate along the line.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The interval of a strand.**  The curve `γ` is followed from a time `τ` at which it is at
`φ (L 0)` in both directions until it leaves the image of the cube: `hexit` asks that it leaves
the chart, or is back where it started, by the times `t₁` and `t₂`. -/
theorem exists_strand_interval [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ E]
    {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hemb : Topology.IsOpenEmbedding φ) (hsm : ContMDiff (𝓡 3) I ∞ φ)
    (hbij : ∀ p, Bijective (mfderiv (𝓡 3) I φ p)) {b : ℝ} (hb : 0 < b) {D : Set ℝ} {γ : ℝ → M}
    (hcont : ContinuousOn γ D) (hsmooth : ∀ t ∈ interior D, ContMDiffAt 𝓘(ℝ) I ∞ γ t)
    (hvel : ∀ t ∈ interior D, mfderiv 𝓘(ℝ) I γ t (1 : ℝ) ≠ 0)
    (hint : ∀ t ∈ D, γ t ∈ range φ → t ∈ interior D)
    {L L' : ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin 3} (hL : ContDiff ℝ ∞ L)
    (hLi : ∀ X, L X i = X) (hL' : Continuous L') {i' : Fin 3} (hLi' : ∀ X, L' X i' = X)
    (hLbox : ∀ X, |X| < b → ∀ k, |L X k| < b) (hne : ∀ X Y, L X ≠ L' Y)
    (hlines : ∀ t ∈ D, ∀ p, (∀ k, |p k| < b) → γ t = φ p → ∃ X, p = L X ∨ p = L' X)
    {τ : ℝ} (hτ : τ ∈ D) (hτ0 : γ τ = φ (L 0)) {t₁ t₂ : ℝ} (ht₁ : t₁ < τ) (ht₂ : τ < t₂)
    (hD : Icc t₁ t₂ ⊆ D)
    (hexit : ∀ t ∈ ({t₁, t₂} : Set ℝ), γ t ∉ range φ ∨ γ t = γ τ) :
    ∃ p q, t₁ ≤ p ∧ q ≤ t₂ ∧ τ ∈ Ioo p q ∧ Ioo p q ⊆ interior D ∧
      ContDiffOn ℝ ∞ (fun t => invFun φ (γ t) i) (Ioo p q) ∧
      (∀ t ∈ Ioo p q, deriv (fun t => invFun φ (γ t) i) t ≠ 0) ∧
      (∀ t ∈ Ioo p q, |invFun φ (γ t) i| < b ∧ γ t = φ (L (invFun φ (γ t) i))) ∧
      ∀ A < b, ∀ X ∈ Icc (-A) A, ∃ t ∈ Ioo p q, invFun φ (γ t) i = X := by
  have : Nonempty (EuclideanSpace ℝ (Fin 3)) := inferInstance
  have hinv : ∀ p, invFun φ (φ p) = p := leftInverse_invFun hemb.injective
  set box : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ k, |p k| < b}
  have hbox : IsOpen box := by
    have : box = ⋂ k, {p : EuclideanSpace ℝ (Fin 3) | |p k| < b} := by ext; simp [box]
    rw [this]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs) continuous_const
  -- in the cube the curve runs on the two lines
  set O : Set ℝ := {t | t ∈ D ∧ γ t ∈ φ '' box} with hOdef
  have hOint : O ⊆ interior D := fun t ht => hint t ht.1 (image_subset_range _ _ ht.2)
  have hOopen : IsOpen O := isOpen_iff_mem_nhds.2 fun t ht => by
    filter_upwards [mem_interior_iff_mem_nhds.1 (hOint ht),
      (hsmooth t (hOint ht)).continuousAt.preimage_mem_nhds
        ((hemb.isOpenMap _ hbox).mem_nhds ht.2)] with s h1 h2
    exact ⟨h1, h2⟩
  set g : ℝ → ℝ := fun t => invFun φ (γ t) i with hg
  have hcinv : ∀ t ∈ O, ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ (fun s => invFun φ (γ s)) t := by
    intro t ht
    obtain ⟨p, -, hp⟩ := ht.2
    have h : ContMDiffAt I (𝓡 3) ∞ (invFun φ) (γ t) :=
      hp ▸ Canon.contMDiffAt_invFun hsm hemb (hbij p)
    exact h.comp t (hsmooth t (hOint ht))
  have hdich : ∀ t ∈ O, (invFun φ (γ t) = L (g t)) ∨
      ∃ Y, invFun φ (γ t) = L' Y ∧ Y = invFun φ (γ t) i' := by
    intro t ht
    obtain ⟨p, hp, hpt⟩ := ht.2
    simp only [hg, ← hpt, hinv]
    obtain ⟨X, rfl | rfl⟩ := hlines t ht.1 p hp hpt.symm
    · exact Or.inl (by rw [hLi])
    · exact Or.inr ⟨X, rfl, (hLi' X).symm⟩
  -- the first times of leaving the image of the cube
  have hτO : τ ∈ O := ⟨hτ, L 0, hLbox 0 (by simpa using hb), hτ0.symm⟩
  have honline : ∀ {s₁ s₂ : ℝ}, τ ∈ Icc s₁ s₂ → Icc s₁ s₂ ⊆ O →
      ∀ t ∈ Icc s₁ s₂, invFun φ (γ t) = L (g t) := by
    intro s₁ s₂ hτs hsub t ht
    by_contra hne'
    have hc : ContinuousOn (fun s => invFun φ (γ s)) (Icc s₁ s₂) := fun s hs =>
      (hcinv s (hsub hs)).continuousAt.continuousWithinAt
    -- two closed sets cover the interval
    have hS₁ : IsClosed {q : EuclideanSpace ℝ (Fin 3) | q = L (q i)} :=
      isClosed_eq continuous_id (hL.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)
    have hS₂ : IsClosed {q : EuclideanSpace ℝ (Fin 3) | q = L' (q i')} :=
      isClosed_eq continuous_id (hL'.comp (EuclideanSpace.proj (𝕜 := ℝ) i').continuous)
    have hpre := (isPreconnected_Icc.image _ hc)
    have hcov : (fun s => invFun φ (γ s)) '' Icc s₁ s₂ ⊆
        {q | q = L (q i)} ∪ {q | q = L' (q i')} := by
      rintro _ ⟨s, hs, rfl⟩
      rcases hdich s (hsub hs) with h | ⟨Y, hY, hY'⟩
      exacts [Or.inl h, Or.inr (by simpa [← hY'] using hY)]
    have htS : invFun φ (γ t) ∈ {q : EuclideanSpace ℝ (Fin 3) | q = L' (q i')} :=
      (hcov ⟨t, ht, rfl⟩).resolve_left hne'
    have hτS : invFun φ (γ τ) ∈ {q : EuclideanSpace ℝ (Fin 3) | q = L (q i)} := by
      show _ = L _
      rw [hτ0, hinv, hLi]
    obtain ⟨q, -, h1, h2⟩ := isPreconnected_closed_iff.1 hpre _ _ hS₁ hS₂ hcov
      ⟨_, ⟨τ, hτs, rfl⟩, hτS⟩ ⟨_, ⟨t, ht, rfl⟩, htS⟩
    exact hne _ _ ((show q = L (q i) from h1).symm.trans h2)
  have hderiv : ∀ {s₁ s₂ : ℝ}, τ ∈ Icc s₁ s₂ → Icc s₁ s₂ ⊆ O → ∀ t ∈ Ioo s₁ s₂,
      deriv g t ≠ 0 := by
    intro s₁ s₂ hτs hsub t ht h0
    have htO := hsub (Ioo_subset_Icc_self ht)
    have hev : (fun s => γ s) =ᶠ[𝓝 t] fun s => φ (L (g s)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      obtain ⟨p, -, hp⟩ := (hsub (Ioo_subset_Icc_self hs)).2
      rw [← honline hτs hsub s (Ioo_subset_Icc_self hs), ← hp, hinv]
    have hgd : HasDerivAt g 0 t := by
      have := ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.contMDiffAt.comp t
        (hcinv t htO)).contDiffAt
      exact h0 ▸ (this.differentiableAt (by simp)).hasDerivAt
    have h1 : HasMFDerivAt 𝓘(ℝ) I (fun s => φ (L (g s))) t
        ((mfderiv (𝓡 3) I φ (L (g t))).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight ((0 : ℝ) • deriv L (g t)))) :=
      (hsm.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
        (((hL.differentiable (by simp) (g t)).hasDerivAt.scomp t hgd).hasFDerivAt.hasMFDerivAt)
    have h2 := DFunLike.congr_fun (h1.congr_of_eventuallyEq hev).mfderiv (1 : ℝ)
    refine hvel t (hOint htO) (h2.trans ?_)
    show mfderiv (𝓡 3) I φ (L (g t)) ((1 : ℝ) • (0 : ℝ) • deriv L (g t)) = 0
    rw [zero_smul, smul_zero]
    exact map_zero _
  have hgc : ∀ {s₁ s₂ : ℝ}, Icc s₁ s₂ ⊆ O → ContinuousOn g (Icc s₁ s₂) := fun hsub s hs =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp
      (hcinv s (hsub hs)).continuousAt).continuousWithinAt
  have hmono : ∀ {s₁ s₂ : ℝ}, τ ∈ Icc s₁ s₂ → Icc s₁ s₂ ⊆ O → InjOn g (Icc s₁ s₂) := by
    intro s₁ s₂ hτs hsub
    have hgd : ∀ t ∈ Ioo s₁ s₂, HasDerivWithinAt g (deriv g t) (Ioo s₁ s₂) t := fun t ht =>
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.contMDiffAt.comp t
        (hcinv t (hsub (Ioo_subset_Icc_self ht)))).contDiffAt).differentiableAt
          (by simp)).hasDerivAt.hasDerivWithinAt
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo s₁ s₂) hgd
      (hderiv hτs hsub) with h | h
    · exact (strictAntiOn_of_deriv_neg (convex_Icc _ _) (hgc hsub)
        (by rwa [interior_Icc])).injOn
    · exact (strictMonoOn_of_deriv_pos (convex_Icc _ _) (hgc hsub)
        (by rwa [interior_Icc])).injOn
  have hgτ : g τ = 0 := by simp only [hg, hτ0, hinv, hLi]
  have hout : ∀ t ∈ ({t₁, t₂} : Set ℝ), Icc (min τ t) (max τ t) ⊆ O → False := by
    intro t ht hsub
    rcases hexit t ht with h | h
    · exact h (image_subset_range _ _ (hsub ⟨min_le_right _ _, le_max_right _ _⟩).2)
    · have := hmono ⟨min_le_left _ _, le_max_left _ _⟩ hsub
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
        (by simp only [hg, h])
      rcases ht with rfl | rfl <;> linarith
  obtain ⟨q, hq⟩ : ∃ q, IsLeast (Icc τ t₂ \ O) q := by
    refine (isCompact_Icc.diff hOopen).exists_isLeast ?_
    by_contra he
    refine hout t₂ (Or.inr rfl) ?_
    rw [min_eq_left ht₂.le, max_eq_right ht₂.le]
    exact fun s hs => not_not.1 fun hs' => he ⟨s, hs, hs'⟩
  obtain ⟨p, hp⟩ : ∃ p, IsGreatest (Icc t₁ τ \ O) p := by
    refine (isCompact_Icc.diff hOopen).exists_isGreatest ?_
    by_contra he
    refine hout t₁ (Or.inl rfl) ?_
    rw [min_eq_right ht₁.le, max_eq_left ht₁.le]
    exact fun s hs => not_not.1 fun hs' => he ⟨s, hs, hs'⟩
  have hτq : τ < q := lt_of_le_of_ne hq.1.1.1 fun e => hq.1.2 (e ▸ hτO)
  have hpτ : p < τ := lt_of_le_of_ne hp.1.1.2 fun e => hp.1.2 (e ▸ hτO)
  have hsubO : Ioo p q ⊆ O := fun t ht => by
    by_contra htO
    rcases le_total τ t with h | h
    · exact absurd (hq.2 ⟨⟨h, by linarith [ht.2, hq.1.1.2]⟩, htO⟩) (not_le.2 ht.2)
    · exact absurd (hp.2 ⟨⟨by linarith [ht.1, hp.1.1.1], h⟩, htO⟩) (not_le.2 ht.1)
  have hsub : ∀ t ∈ Ioo p q, ∃ s₁ s₂, τ ∈ Icc s₁ s₂ ∧ t ∈ Ioo s₁ s₂ ∧ Icc s₁ s₂ ⊆ O := by
    intro t ht
    refine ⟨(p + min t τ) / 2, (q + max t τ) / 2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun s hs => hsubO ⟨?_, ?_⟩⟩
    all_goals
      have := lt_min ht.1 hpτ
      have := max_lt ht.2 hτq
      have := min_le_left t τ
      have := min_le_right t τ
      have := le_max_left t τ
      have := le_max_right t τ
    any_goals linarith
    · linarith [hs.1]
    · linarith [hs.2]
  have honI : ∀ t ∈ Ioo p q, |g t| < b ∧ γ t = φ (L (g t)) := by
    intro t ht
    obtain ⟨s₁, s₂, hτs, hts, hs⟩ := hsub t ht
    have e := honline hτs hs t (Ioo_subset_Icc_self hts)
    obtain ⟨x, hx, hxt⟩ := (hsubO ht).2
    refine ⟨?_, ?_⟩
    · have := hx i
      rwa [← hinv x, hxt] at this
    · rw [← e, ← hxt, hinv]
  refine ⟨p, q, hp.1.1.1, hq.1.1.2, ⟨hpτ, hτq⟩, fun t ht => hOint (hsubO ht),
    fun t ht => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.contMDiffAt.comp t
      (hcinv t (hsubO ht))).contDiffAt.contDiffWithinAt,
    fun t ht => ?_, honI, fun A hA X hX => ?_⟩
  · obtain ⟨s₁, s₂, hτs, hts, hs⟩ := hsub t ht
    exact hderiv hτs hs t hts
  -- the coordinate exceeds every bound `A` below the side of the cube on both sides
  have hA0 : 0 ≤ A := by linarith [hX.1, hX.2]
  have hbig : ∀ e ∈ ({p, q} : Set ℝ), ∃ t ∈ Ioo p q, t ∈ uIoo τ e ∧ A < |g t| := by
    intro e he
    by_contra hcon
    push Not at hcon
    have heD : e ∈ D := hD (by
      rcases he with rfl | rfl
      exacts [⟨hp.1.1.1, by linarith⟩, ⟨by linarith, hq.1.1.2⟩])
    have heO : e ∉ O := by
      rcases he with rfl | rfl
      exacts [hp.1.2, hq.1.2]
    refine heO ⟨heD, ?_⟩
    have hmaps : MapsTo γ (uIoo τ e) (φ '' (L '' Icc (-A) A)) := fun t ht => by
      have htI : t ∈ Ioo p q := by
        rcases he with rfl | rfl
        · rw [uIoo_of_ge hpτ.le] at ht; exact ⟨ht.1, by linarith [ht.2]⟩
        · rw [uIoo_of_le hτq.le] at ht; exact ⟨by linarith [ht.1], ht.2⟩
      exact ⟨_, ⟨g t, abs_le.1 (hcon t htI ht), rfl⟩, (honI t htI).2.symm⟩
    have hclosed : IsClosed (φ '' (L '' Icc (-A) A)) :=
      ((isCompact_Icc.image hL.continuous).image hemb.continuous).isClosed
    have hne : τ ≠ e := by rcases he with rfl | rfl <;> linarith
    have hecl : e ∈ closure (uIoo τ e) := by
      rw [closure_uIoo hne]
      exact right_mem_uIcc
    have hemem := ((hcont e heD).mono (show uIoo τ e ⊆ D from fun t ht => hD (by
      rcases he with rfl | rfl
      · rw [uIoo_of_ge hpτ.le] at ht; exact ⟨by linarith [ht.1, hp.1.1.1], by linarith [ht.2]⟩
      · rw [uIoo_of_le hτq.le] at ht; exact ⟨by linarith [ht.1],
          by linarith [ht.2, hq.1.1.2]⟩))).mem_closure hecl hmaps
    rw [hclosed.closure_eq] at hemem
    obtain ⟨_, ⟨Y, hY, rfl⟩, hYe⟩ := hemem
    exact ⟨L Y, hLbox Y (lt_of_le_of_lt (abs_le.2 hY) hA), hYe⟩
  obtain ⟨u, huI, hu, hgu⟩ := hbig p (Or.inl rfl)
  obtain ⟨w, hwI, hw, hgw⟩ := hbig q (Or.inr rfl)
  rw [uIoo_of_ge hpτ.le] at hu
  rw [uIoo_of_le hτq.le] at hw
  have huw : Icc u w ⊆ Ioo p q := fun s hs => ⟨by linarith [hs.1, huI.1], by linarith [hs.2, hwI.2]⟩
  have hsO : Icc u w ⊆ O := fun s hs => hsubO (huw hs)
  have hτuw : τ ∈ Icc u w := ⟨hu.2.le, hw.1.le⟩
  have hcu := hgc hsO
  have hinj := hmono hτuw hsO
  -- opposite signs
  have hsign : g u * g w < 0 := by
    by_contra hneg
    rw [not_lt] at hneg
    have hmid : ∀ y : ℝ, (0 < y ∧ y ≤ g u ∧ y ≤ g w) ∨ (y < 0 ∧ g u ≤ y ∧ g w ≤ y) → False := by
      intro y hy
      have hmem₁ : y ∈ uIcc (g u) (g τ) := by
        rw [hgτ, mem_uIcc]
        rcases hy with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩
        exacts [Or.inr ⟨h0.le, h1⟩, Or.inl ⟨h1, h0.le⟩]
      have hmem₂ : y ∈ uIcc (g τ) (g w) := by
        rw [hgτ, mem_uIcc]
        rcases hy with ⟨h0, -, h1⟩ | ⟨h0, -, h1⟩
        exacts [Or.inl ⟨h0.le, h1⟩, Or.inr ⟨h1, h0.le⟩]
      obtain ⟨s, hs, es⟩ := intermediate_value_uIcc
        (hcu.mono (uIcc_subset_Icc ⟨le_rfl, by linarith [hτuw.1, hτuw.2]⟩ hτuw)) hmem₁
      obtain ⟨s', hs', es'⟩ := intermediate_value_uIcc
        (hcu.mono (uIcc_subset_Icc hτuw ⟨by linarith [hτuw.1, hτuw.2], le_rfl⟩)) hmem₂
      rw [uIcc_of_le hτuw.1] at hs
      rw [uIcc_of_le hτuw.2] at hs'
      have hss : s = s' := hinj ⟨hs.1, hs.2.trans hτuw.2⟩ ⟨hτuw.1.trans hs'.1, hs'.2⟩
        (es.trans es'.symm)
      have hsτ : s = τ := le_antisymm hs.2 (hss ▸ hs'.1)
      rw [hsτ, hgτ] at es
      rcases hy with ⟨h0, -⟩ | ⟨h0, -⟩ <;> linarith
    rcases lt_abs.1 (lt_of_le_of_lt hA0 hgu) with h1 | h1
    · refine hmid (min (g u) (g w)) (Or.inl ⟨lt_min h1 ?_, min_le_left _ _, min_le_right _ _⟩)
      rcases lt_abs.1 (lt_of_le_of_lt hA0 hgw) with h2 | h2
      exacts [h2, by nlinarith]
    · refine hmid (max (g u) (g w)) (Or.inr ⟨max_lt (by linarith) ?_, le_max_left _ _,
        le_max_right _ _⟩)
      rcases lt_abs.1 (lt_of_le_of_lt hA0 hgw) with h2 | h2
      exacts [by nlinarith, by linarith]
  have hXmem : X ∈ uIcc (g u) (g w) := by
    rw [mem_uIcc]
    rcases lt_abs.1 hgu with h1 | h1 <;> rcases lt_abs.1 hgw with h2 | h2
    · nlinarith
    · exact Or.inr ⟨by linarith [hX.1], by linarith [hX.2]⟩
    · exact Or.inl ⟨by linarith [hX.1], by linarith [hX.2]⟩
    · nlinarith
  obtain ⟨s, hs, es⟩ := intermediate_value_uIcc (hcu.mono (by
    rw [uIcc_of_le (hτuw.1.trans hτuw.2)])) hXmem
  rw [uIcc_of_le (hτuw.1.trans hτuw.2)] at hs
  exact ⟨s, huw hs, es⟩

end Skein.MarkedBridge
