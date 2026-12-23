/-
Chains of all windows of solutions on the strip without small squares.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.CompleteWindows
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.GapPoints
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Chain

/-!
# Chains of all windows on domains

Let solutions be given on the strip without boundedly many squares whose sides tend to zero, with
bounded Dirichlet integral there and ends at two common points of the boundary sets.  A
subsequence has ordered windows of time, drifting apart, in which it converges off finitely many
points to solutions on the whole strip; outside the windows there are no squares and every slice
is near one common point, the same in each gap, and these points are the ends of the limits.
So nothing that happens between the windows is lost, as it may be along a chain of exits.

## Main result

* `FloerAnalysis.IsStripTarget.exists_window_chain_on_domains`: the windows.
-/

open Filter Set Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T₀ T₁ : Set X} {e : X → W} [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W]

/-- **Chains of all windows on domains.**  The solutions `v n` live on open sets containing the
strip without the open squares about `Z n i` of half side `δ n → 0`, with Dirichlet integral at
most `A` outside the closed squares and ends at `x` and `y`.  A subsequence has ordered windows
with limits from `p j` to `p (j + 1)`; in the gap number `j`, at distance `R` from the centres,
there are no squares and it is `ρ`-near `p j`. -/
theorem IsStripTarget.exists_window_chain_on_domains (T : IsStripTarget (E := E) T₀ T₁ e)
    {κ : Type*} {F : κ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hfam : IsStructureFamily T₀ T₁ F)
    (hshift : ∀ i (a : ℝ), ∃ i', (fun z => F i (z + (0, a))) = F i')
    (hsub : ∀ r : ℕ → κ, ∃ (χ : ℕ → ℕ) (i : κ), StrictMono χ ∧
      ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
        Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (F (r (χ p.1))) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (F i) (z, y))))
    {ι : Type*} [Finite ι] {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {r : ℕ → κ} {D : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X}
    (hD : ∀ n, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z n i) (δ n)) ⊆ D n)
    (hv : ∀ n, IsStripSolution T₀ T₁ (F (r n)) (D n) (v n)) {A : ℝ}
    (hA : ∀ n, ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ \ ⋃ i, closedBall (Z n i) (δ n),
      ENNReal.ofReal (‖fderiv ℝ (e ∘ v n) z‖ ^ 2) ≤ ENNReal.ofReal A)
    {x y : X} (hx : x ∈ T₀ ∩ T₁) (hy : y ∈ T₀ ∩ T₁)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v n z)) (e x) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v n z)) (e y) < ε)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (c : ℕ → Fin m → ℝ) (B : Fin m → Set (ℝ × ℝ))
      (w : Fin m → ℝ × ℝ → X) (p : Fin (m + 1) → X) (R : ℝ),
      StrictMono ψ ∧ (∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop) ∧
      (∀ j, (∃ i, IsStripSolution T₀ T₁ (F i) univ (w j)) ∧
        dirichletIntegral (e ∘ w j) univ ≤ ENNReal.ofReal A ∧
        IsPuncturedLimit (fun n z => e (v (ψ n) (z.1, z.2 + c n j))) 0 (B j) (e ∘ w j) ∧
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B j, ∃ r > 0, ∀ᶠ n in atTop, ∀ i, Disjoint (closedBall z r)
          (closedBall ((Z (ψ n) i).1, (Z (ψ n) i).2 - c n j) (δ (ψ n)))) ∧
      (∀ i, p i ∈ T₀ ∩ T₁) ∧ p 0 = x ∧ p (Fin.last m) = y ∧
      (∀ j, (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
          dist (e (w j z)) (e (p j.castSucc)) < ε) ∧
        ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (w j z)) (e (p j.succ)) < ε) ∧
      ∀ᶠ n in atTop, ∀ (j : Fin (m + 1)) (t : ℝ), (∀ i, i.castSucc < j → c n i + R ≤ t) →
        (∀ i, j ≤ i.castSucc → t ≤ c n i - R) → ∀ s ∈ Icc (0 : ℝ) 1,
          (∀ i, δ (ψ n) < dist (s, t) (Z (ψ n) i)) ∧
            dist (e (v (ψ n) (s, t))) (e (p j)) < ρ := by
  classical
  have := Fintype.ofFinite ι
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨q, hq, hbd⟩ := exists_quantum_deriv_bound_on T hfam
  obtain ⟨ρ', hρ', hρρ, hsep⟩ := exists_separation (T.finite_inter.image e) hρ
  obtain ⟨θ, hθ, hquiet⟩ := exists_quiet_window_on T hq (dom := fun _ => True) (J := F)
    (fun k s hs => (hbd k s hs).imp fun C hC i D v _ => hC i D v) (half_pos hρ')
  let K : ℕ → Set (ℝ × ℝ) := fun n => ⋃ i, closedBall (Z n i) (δ n)
  choose v' hv'eq hv' hAv' using fun n => exists_eqOn_off_squares e (hD n) (hv n) (hA n) x
  have hfree : ∀ n (z : ℝ × ℝ), (∀ i, δ n < |z.2 - (Z n i).2|) → z ∈ (K n)ᶜ := fun n z hz h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hi
    linarith [hz i, hi.2]
  -- the centres of energy and of squares
  obtain ⟨φ, m, c₀, R₀, hφ, hgap₀, hfar⟩ := exists_complete_centres
    (P := fun n t => ENNReal.ofReal θ ≤ dirichletIntegral (e ∘ v' n) (Ioc (t - 2) (t + 2)) ∨
      ∃ i, |(Z n i).2 - t| ≤ δ n + 3)
    (M := ⌈max A 0 / θ⌉₊ + Fintype.card ι) fun k σ c hσ hgap hc => by
      obtain ⟨n, hn, hδn⟩ := ((eventually_le_abs_sub hgap 9).and
        (hσ.tendsto_atTop.eventually (hδ.eventually_lt_const one_pos))).exists
      let P := fun j => ENNReal.ofReal θ ≤
        dirichletIntegral (e ∘ v' (σ n)) (Ioc (c n j - 2) (c n j + 2))
      have h1 : Fintype.card {j // P j} ≤ ⌈max A 0 / θ⌉₊ :=
        card_centres_le hθ (hAv' (σ n)) (c := fun j : {j // P j} => c n j.1)
          (fun i j hij => le_trans (by norm_num) (hn i.1 j.1 fun h => hij (Subtype.ext h)))
          fun j => j.2
      choose g hg using fun j : {j // ¬ P j} => (hc n j.1).resolve_left j.2
      have h2 : Fintype.card {j // ¬ P j} ≤ Fintype.card ι :=
        Fintype.card_le_of_injective g fun i j hij => by
          by_contra hne
          have h' := hn i.1 j.1 fun h => hne (Subtype.ext h)
          have hi := hg i
          rw [hij] at hi
          linarith [abs_sub_le (c n j.1) (Z (σ n) (g j)).2 (c n i.1),
            abs_sub_comm (c n j.1) (Z (σ n) (g j)).2, hg j]
      rw [Fintype.card_subtype_compl, Fintype.card_fin] at h2
      omega
  -- limits in all windows
  let c' : ℕ → ℕ → ℝ := fun j n => if h : j < m then c₀ n ⟨j, h⟩ else 0
  obtain ⟨χ, hχ, hwin⟩ : ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ j : ℕ, ∃ (B : Set (ℝ × ℝ)) (i : κ)
      (g : ℝ × ℝ → X), IsStripSolution T₀ T₁ (F i) univ g ∧
      dirichletIntegral (e ∘ g) univ ≤ ENNReal.ofReal A ∧
      IsPuncturedLimit (fun n z => e (v' (φ (χ n)) (z.1, z.2 + c' j (χ n)))) 0 B (e ∘ g) ∧
      ∀ z ∈ S \ B, ∃ s > 0, ∀ᶠ n in atTop, ∀ i, Disjoint (closedBall z s)
        (closedBall ((Z (φ (χ n)) i).1, (Z (φ (χ n)) i).2 - c' j (χ n)) (δ (φ (χ n)))) := by
    refine exists_subseq_forall (fun j χ hχ => ?_) fun j χ χ' τ hQ hτ hev => ?_
    · obtain ⟨η, B, i, g, hη, h⟩ := T.exists_subseq_limit_off_squares hfam hshift hsub hδ hv' hAv'
        (φ := fun n => φ (χ n)) (hφ.comp hχ).tendsto_atTop fun n => c' j (χ n)
      exact ⟨η, hη, B, i, g, h⟩
    · obtain ⟨B, i, g, hg, hgE, hl, hav⟩ := hQ
      exact ⟨B, i, g, hg, hgE, hl.of_eventually_eq hτ (hev.mono fun n hn => by simp only [hn]),
        fun z hz => (hav z hz).imp fun s hs => ⟨hs.1,
          ((hτ.eventually hs.2).and hev).mono fun n hn i => by rw [hn.2]; exact hn.1 i⟩⟩
  choose B' i' g' hg' hgA' hl' havoid' using hwin
  set ψ : ℕ → ℕ := φ ∘ χ
  set c : ℕ → Fin m → ℝ := fun n j => c₀ (χ n) j
  have hcc : ∀ (j : Fin m) n, c' j (χ n) = c n j := fun j n => by simp [c', c]
  have havoid : ∀ j : Fin m, ∀ z ∈ S \ B' j, ∃ s > 0, ∀ᶠ n in atTop, ∀ i,
      Disjoint (closedBall z s)
        (closedBall ((Z (ψ n) i).1, (Z (ψ n) i).2 - c n j) (δ (ψ n))) := fun j z hz => by
    obtain ⟨s, hs, hev⟩ := havoid' j z hz
    exact ⟨s, hs, hev.mono fun n hn i => by rw [← hcc]; exact hn i⟩
  have hl : ∀ j : Fin m,
      IsPuncturedLimit (fun n z => e (v' (ψ n) (z.1, z.2 + c n j))) 0 (B' j) (e ∘ g' j) := fun j =>
    (hl' j).of_eventually_eq tendsto_id (Eventually.of_forall fun n => by simp [c', c, ψ])
  have hlim : ∀ j : Fin m,
      IsPuncturedLimit (fun n z => e (v (ψ n) (z.1, z.2 + c n j))) 0 (B' j) (e ∘ g' j) := fun j =>
    (hl j).congr_eventually fun z hz => by
      obtain ⟨s, hs, hev⟩ := havoid j z hz
      refine ⟨s, hs, hev.mono fun n hn p hp => congrArg e (hv'eq _ fun h => ?_)⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      refine disjoint_left.1 (hn i) hp.1 ?_
      rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hi ⊢
      rwa [show p.2 - ((Z (ψ n) i).2 - c n j) = p.2 + c n j - (Z (ψ n) i).2 by ring]
  choose a ha b hb hga hgb using fun j : Fin m => exists_ends_of_finite_energy T hq
    (J := F) (fun k s hs => (hbd k s hs).imp fun C hC i u hu z =>
      hC i univ u hu z (subset_univ _))
    (hg' j) ((hgA' j).trans_lt ENNReal.ofReal_lt_top).ne
  have hgap : ∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop := fun i j hij =>
    (hgap₀ i j hij).comp hχ.tendsto_atTop
  -- in the gaps there are no squares and little energy
  set R := max R₀ 0 + 1
  have hgaps : ∀ᶠ n in atTop, ∀ (j : Fin (m + 1)) (t : ℝ),
      (∀ i, i.castSucc < j → c n i + R ≤ t) → (∀ i, j ≤ i.castSucc → t ≤ c n i - R) →
        (∀ i, δ (ψ n) + 3 < |t - (Z (ψ n) i).2|) ∧
          dirichletIntegral (e ∘ v' (ψ n)) (Ioc (t - 2) (t + 2)) ≤ ENNReal.ofReal θ := by
    filter_upwards [hχ.tendsto_atTop.eventually hfar] with n hn j t h1 h2
    have h := hn t fun i => by
      rcases lt_or_ge i.castSucc j with h | h
      · exact lt_abs.2 (Or.inl (by linarith [h1 i h, le_max_left R₀ 0]))
      · exact lt_abs.2 (Or.inr (by linarith [h2 i h, le_max_left R₀ 0]))
    rw [not_or, not_exists] at h
    exact ⟨fun i => abs_sub_comm t _ ▸ not_le.1 (h.2 i), (not_le.1 h.1).le⟩
  have hδ1 : ∀ᶠ n in atTop, -1 < δ (ψ n) :=
    (hφ.comp hχ).tendsto_atTop.eventually (hδ.eventually_const_lt (by norm_num))
  have hnear : ∀ᶠ n in atTop, ∀ (j : Fin (m + 1)) (t : ℝ),
      (∀ i, i.castSucc < j → c n i + R ≤ t) → (∀ i, j ≤ i.castSucc → t ≤ c n i - R) →
        ContinuousAt (fun τ => e (v' (ψ n) (0, τ))) t ∧ ∃ o ∈ e '' (T₀ ∩ T₁),
          ∀ s ∈ Icc (0 : ℝ) 1, dist (e (v' (ψ n) (s, t))) o < ρ' / 2 := by
    filter_upwards [hgaps, hδ1] with n hn hd j t h1 h2
    obtain ⟨hsq, hen⟩ := hn j t h1 h2
    have hmem : ∀ z : ℝ × ℝ, |z.2 - t| ≤ 2 → z ∈ (K (ψ n))ᶜ := fun z hz =>
      hfree _ _ fun i => by linarith [hsq i, abs_sub_le t z.2 (Z (ψ n) i).2, abs_sub_comm t z.2]
    have hpre : (fun τ : ℝ => ((0 : ℝ), τ)) ⁻¹' (S ∩ (K (ψ n))ᶜ) ∈ 𝓝 t :=
      mem_of_superset (closedBall_mem_nhds t two_pos) fun τ hτ =>
        ⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, hmem _ (Real.dist_eq τ t ▸ hτ)⟩
    refine ⟨((((hv' (ψ n)).contDiffOn_embedding T.contMDiff).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (mapsTo_preimage _ _)).continuousAt
        hpre), ?_⟩
    obtain ⟨i₁, hi₁⟩ := hshift (r (ψ n)) t
    have hu := (hv' (ψ n)).translate_preimage t
    rw [hi₁] at hu
    obtain ⟨o, ho, hd'⟩ := hquiet i₁ _ _ trivial hu
      (fun z hz => hmem _ (by
        simp only [Prod.snd_add]
        exact abs_le.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩))
      (by
        have hfun : (fun z => v' (ψ n) (z + ((0 : ℝ), t))) = fun z => v' (ψ n) (z.1, z.2 + t) :=
          funext fun z => congrArg _ (Prod.ext (by simp) rfl)
        rw [hfun]
        refine (dirichletIntegral_translate (e ∘ v' (ψ n)) t (-2) 2).trans_le ?_
        rwa [← sub_eq_add_neg])
    exact ⟨e o, mem_image_of_mem e ho, fun s hs => by simpa using hd' s hs⟩
  -- far out the maps are as given
  have hout : ∀ n, ∃ R : ℝ, ∀ z : ℝ × ℝ, R ≤ |z.2| → z ∈ (K n)ᶜ := fun n => by
    obtain ⟨M, hM⟩ := Finite.exists_le fun i => |(Z n i).2| + δ n
    exact ⟨M + 1, fun z hz => hfree n z fun i => by
      linarith [hM i, abs_sub_abs_le_abs_sub z.2 (Z n i).2]⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨P, hP, hP0, hP1, hPab, hgood⟩ := exists_gap_points hρ' hsep hgap hnear
    (f := fun n z => e (v' (ψ n) z)) (x := e x) (y := e y) (mem_image_of_mem e hx)
    (mem_image_of_mem e hy)
    (fun n ε hε => by
      obtain ⟨R₁, hR₁⟩ := hbot (ψ n) ε hε
      obtain ⟨R₂, hR₂⟩ := hout (ψ n)
      refine ⟨max R₁ R₂, fun z hz => ?_⟩
      have h2 : z.2 ≤ -max R₁ R₂ := hz.2
      rw [hv'eq _ (hR₂ z (by linarith [le_max_right R₁ R₂, neg_abs_le z.2]))]
      exact hR₁ z ⟨hz.1, show z.2 ≤ -R₁ by linarith [le_max_left R₁ R₂]⟩)
    (fun n ε hε => by
      obtain ⟨R₁, hR₁⟩ := htop (ψ n) ε hε
      obtain ⟨R₂, hR₂⟩ := hout (ψ n)
      refine ⟨max R₁ R₂, fun z hz => ?_⟩
      have h2 : max R₁ R₂ ≤ z.2 := hz.2
      rw [hv'eq _ (hR₂ z (by linarith [le_max_right R₁ R₂, le_abs_self z.2]))]
      exact hR₁ z ⟨hz.1, show R₁ ≤ z.2 by linarith [le_max_left R₁ R₂]⟩)
    (g := fun (j : Fin m) τ => e (g' j (0, τ))) (a := fun j => e (a j)) (b := fun j => e (b j))
    (fun j => mem_image_of_mem e (ha j)) (fun j => mem_image_of_mem e (hb j))
    (fun j => Metric.tendsto_nhds.2 fun ε hε => by
      obtain ⟨R', hR'⟩ := hga j ε hε
      exact mem_of_superset (Iic_mem_atBot (-R')) fun τ hτ => hR' (0, τ) ⟨h00, hτ⟩)
    (fun j => Metric.tendsto_nhds.2 fun ε hε => by
      obtain ⟨R', hR'⟩ := hgb j ε hε
      exact mem_of_superset (Ici_mem_atTop R') fun τ hτ => hR' (0, τ) ⟨h00, hτ⟩)
    (fun j => by
      have hev : ∀ᶠ τ : ℝ in cofinite, ((0 : ℝ), τ) ∉ B' j :=
        ((hl j).finite.preimage (Prod.mk_right_injective _).injOn).eventually_cofinite_notMem
      refine (hev.filter_mono (by rw [sup_le_iff]; exact ⟨atBot_le_cofinite, atTop_le_cofinite⟩)
        ).mono fun τ hτ => ?_
      exact (hl j).tendsto.tendsto_at (⟨⟨h00, mem_univ _⟩, hτ⟩ :
        ((0 : ℝ), τ) ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B' j))
  choose p hpmem hpP using hP
  have hinj := T.isClosedEmbedding.injective
  refine ⟨ψ, m, c, fun j => B' j, fun j => g' j, p, R, hφ.comp hχ, hgap,
    fun j => ⟨⟨i' j, hg' j⟩, hgA' j, hlim j, havoid j⟩, hpmem, hinj ((hpP 0).trans hP0),
    hinj ((hpP _).trans hP1), fun j => ?_, ?_⟩
  · rw [hpP, hpP, ← (hPab j).1, ← (hPab j).2]
    exact ⟨hga j, hgb j⟩
  · filter_upwards [hgood, hgaps] with n hn hsq j t h1 h2 s hs
    have hz : ∀ i, δ (ψ n) < |t - (Z (ψ n) i).2| := fun i => by linarith [(hsq j t h1 h2).1 i]
    refine ⟨fun i => (hz i).trans_le ((Real.dist_eq t _).symm.le.trans (le_max_right _ _)), ?_⟩
    rw [hpP, ← hv'eq _ (hfree _ (s, t) hz)]
    exact (hn j t h1 h2 s hs).trans_le (by linarith)

end FloerAnalysis
