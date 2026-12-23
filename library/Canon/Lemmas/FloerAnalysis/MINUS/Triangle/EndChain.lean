/-
Chains of discs at an end of a sequence of solutions whose gradient may be unbounded.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.BandChain

/-!
# Chains at an end with concentration

Solutions on an end of the strip, which follow one path there, have bounded Dirichlet integral and
a common limit at infinity, and converge on the fixed part of the end.  Then a subsequence has
windows moving to infinity in which it converges, off points of concentration, to solutions of the
path.  Far out and away from the windows little is carried and every slice is near one common point
of the two boundary sets, the same in each gap; these points are the ends of the limits and lead
from the limit of the fixed part to the common limit at infinity.  This is what compactness gives
at a vertex of a triangle when bubbles are allowed.

## Main results

* `FloerAnalysis.IsStripTarget.exists_end_chain`: the chain.
-/

open Filter Set Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The part of the strip where `r ≤ σ t` contains every box about a point far enough out. -/
theorem eventually_forall_le_mul_add {ι : Type*} {l : Filter ι} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {τ : ι → ℝ} (hτ : Tendsto (fun n => σ * τ n) l atTop) (z : ℝ × ℝ) (s r : ℝ) :
    ∀ᶠ n in l, ∀ y ∈ closedBall z s, r ≤ σ * (y.2 + τ n) := by
  filter_upwards [hτ.eventually_ge_atTop (r + s + |z.2|)] with n hn y hy
  have h : |y.2 - z.2| ≤ s := (le_max_right _ _).trans (mem_closedBall.1 hy)
  rw [abs_le] at h
  have := neg_abs_le z.2
  have := le_abs_self z.2
  rcases hσ with rfl | rfl <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace X]
  [FiniteDimensional ℝ W] {T₀ T₁ : Set X} {e : X → W}
  (T : IsStripTarget (E := E) T₀ T₁ e)
  {P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  (hP : IsStructureFamily T₀ T₁ fun (_ : Unit) (z : ℝ × ℝ) => P z.1) {D : Set (ℝ × ℝ)} {σ : ℝ}
  (hσ : σ = 1 ∨ σ = -1) {R : ℝ}
  (hwin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * z.2 → closedBall z 1 ⊆ D)
  {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsStripSolution T₀ T₁ (J n) D (v n))
  (hJ : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * z.2 → J n z = P z.1) {A : ℝ}
  (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A) {q : ℝ} (hq : 0 < q)
  (hbd : ∀ (k : ℕ), ∀ r > 0, ∃ C, ∀ (_ : Unit) D v,
    IsStripSolution T₀ T₁ (fun z : ℝ × ℝ => P z.1) D v →
    ∀ z, closedBall z r ⊆ D → squareIntegral (e ∘ v) z r < ENNReal.ofReal q →
      ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (r / 4),
        ‖iteratedFDerivWithin ℝ k (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C)

include T hP hσ hwin hv hJ hA hq hbd in
/-- **The chain at an end.**  Solutions on an end that follow the path `P` there, with Dirichlet
integral at most `A` and the common limit `x` at infinity, converge beyond `R` to `g`, whose limit
at infinity is `x'`.  Then a subsequence has windows, in order, drifting apart and moving to
infinity, with solutions of `P` as punctured limits, which join `x'` and `x` in the order of time.
Far out, at distance `R₁` from all windows, intervals of length four carry at most `η` and the
slices are `ρ`-near the common end of the limits next to them. -/
theorem IsStripTarget.exists_end_chain {g : ℝ × ℝ → X}
    (hval : TendstoLocallyUniformlyOn (fun n => e ∘ v n) (e ∘ g) atTop
      ({z | R < σ * z.2} ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    {x x' : X} (hx : x ∈ T₀ ∩ T₁) (hx' : x' ∈ T₀ ∩ T₁)
    (hend : ∀ n, ∀ ε > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R',
      dist (e (v n z)) (e x) < ε)
    (hgend : ∀ ε > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R', dist (e (g z)) (e x') < ε)
    {a b : X} (hab : σ = 1 ∧ a = x' ∧ b = x ∨ σ = -1 ∧ a = x ∧ b = x') {ρ η : ℝ} (hρ : 0 < ρ)
    (hη : 0 < η) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (c : ℕ → Fin m → ℝ) (B : Fin m → Set (ℝ × ℝ))
      (w : Fin m → ℝ × ℝ → X) (p : Fin (m + 1) → X) (R₁ : ℝ), StrictMono ψ ∧
      (∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop) ∧
      (∀ i, Tendsto (fun n => σ * c n i) atTop atTop) ∧
      (∀ i, IsStripSolution T₀ T₁ (fun z => P z.1) univ (w i) ∧
        dirichletIntegral (e ∘ w i) univ ≤ ENNReal.ofReal A ∧
        IsPuncturedLimit (fun n z => e (v (ψ n) (z.1, z.2 + c n i))) q (B i) (e ∘ w i)) ∧
      (∀ i, p i ∈ T₀ ∩ T₁) ∧ p 0 = a ∧ p (Fin.last m) = b ∧
      (∀ i, (∀ ε > 0, ∃ R' : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R'),
          dist (e (w i z)) (e (p i.castSucc)) < ε) ∧
        ∀ ε > 0, ∃ R' : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R',
          dist (e (w i z)) (e (p i.succ)) < ε) ∧
      (∀ᶠ n in atTop, ∀ (j : Fin (m + 1)) (t : ℝ), R₁ ≤ σ * t →
        (∀ i, i.castSucc < j → c n i + R₁ ≤ t) → (∀ i, j ≤ i.castSucc → t ≤ c n i - R₁) →
          ∀ s ∈ Icc (0 : ℝ) 1, dist (e (v (ψ n) (s, t))) (e (p j)) < ρ) ∧
      ∀ᶠ n in atTop, ∀ t, R₁ ≤ σ * t → (∀ i, R₁ ≤ |t - c n i|) →
        dirichletIntegral (e ∘ v (ψ n)) (Ioc (t - 2) (t + 2)) ≤ ENNReal.ofReal η := by
  classical
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
  obtain ⟨ρ', hρ', hρρ, hsep⟩ := exists_separation (T.finite_inter.image e) hρ
  have heq : ∀ o ∈ T₀ ∩ T₁, ∀ o' ∈ T₀ ∩ T₁, ∀ y : W, dist y (e o) < ρ' → dist y (e o') < ρ' →
      o = o' := fun o ho o' ho' y h h' => T.isClosedEmbedding.injective
    (hsep _ (mem_image_of_mem e ho) _ (mem_image_of_mem e ho')
      (by linarith [dist_triangle_left (e o) (e o') y]))
  -- beyond some time each map is near `x` and carries little
  have htail : ∀ n, ∃ M : ℝ, R ≤ M ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ M, dist (e (v n z)) (e x) < ρ') ∧
      ∀ t, M ≤ σ * t →
        dirichletIntegral (e ∘ v n) (Ioc (t - 2) (t + 2)) ≤ ENNReal.ofReal η := fun n => by
    obtain ⟨r, hr⟩ := hend n ρ' hρ'
    obtain ⟨S', hS', htail⟩ := exists_dirichletIntegral_tail_lt (f := e ∘ v n) (σ := σ) (R := R)
      (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := A))
        (le_trans (lintegral_mono_set (prod_mono subset_rfl (subset_univ _))) (hA n)))
      (ENNReal.ofReal_pos.2 hη)
    refine ⟨max r (S' + 2), le_trans (by linarith) (le_max_right _ _),
      fun z hz => hr z ⟨hz.1, show r ≤ σ * z.2 from
        (le_max_left r (S' + 2)).trans hz.2⟩, fun t ht => ?_⟩
    refine le_trans (lintegral_mono_set (prod_mono subset_rfl fun τ hτ => ?_)) htail.le
    have := (le_max_right r (S' + 2)).trans ht
    show S' ≤ σ * τ
    rcases hσ with rfl | rfl <;> linarith [hτ.1, hτ.2]
  choose M hMR hMx hMq using htail
  -- bands of growing length that end beyond these times
  set L : ℕ → ℝ := fun n => min (σ * R) (σ * (M n + n)) with hL
  set U : ℕ → ℝ := fun n => max (σ * R) (σ * (M n + n)) with hU
  have hn0 : ∀ n, R ≤ M n + n := fun n => (hMR n).trans (le_add_of_nonneg_right n.cast_nonneg)
  have hband : ∀ n r t, L n + r ≤ t ∧ t ≤ U n - r ↔ R + r ≤ σ * t ∧ σ * t ≤ M n + n - r := by
    intro n r t
    have := hn0 n
    rcases hσ with rfl | rfl
    · simp only [hL, hU, one_mul, min_eq_left this, max_eq_right this]
    · simp only [hL, hU, neg_one_mul, min_eq_right (neg_le_neg this),
        max_eq_left (neg_le_neg this)]
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have hin : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z.2 ∈ Icc (L n) (U n) → R ≤ σ * z.2 :=
    fun n z _ hz => by simpa using ((hband n 0 z.2).1 (by simpa using hz)).1
  have hlen : Tendsto (fun n => U n - L n) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n : ℝ) ≤ _ by
      have := hMR n
      simp only [hL, hU]
      rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul]
      · linarith [le_max_right R (M n + n), min_le_left R (M n + n)]
      · linarith [le_max_left (-R) (-(M n + n)), min_le_right (-R) (-(M n + n))])
      tendsto_natCast_atTop_atTop
  obtain ⟨ψ, m, c, B, w, p, R₀, hψ, hgap, hcL, hcU, hsol, hpT, hpend, hnear, hquiet⟩ :=
    T.exists_band_chain hP (D := fun _ => D) (fun n z hz h => hwin z hz (hin n z hz h)) hv
      (fun n z hz h => hJ n z hz (hin n z hz h)) hA hq hbd hlen (lt_min hρ' hρ) hη
  obtain ⟨Rg, hRg⟩ := hgend (ρ' / 2) (half_pos hρ')
  obtain ⟨R₁, hR₁, hR₁R, hR₁R', hR₁g, hR₁0⟩ :
      ∃ R₁, R₀ ≤ R₁ ∧ R + R₀ ≤ R₁ ∧ R < R₁ ∧ Rg ≤ R₁ ∧ 0 ≤ R₁ :=
    ((eventually_ge_atTop R₀).and ((eventually_ge_atTop (R + R₀)).and
      ((eventually_gt_atTop R).and ((eventually_ge_atTop Rg).and
        (eventually_ge_atTop 0))))).exists
  have hmoves : ∀ i, Tendsto (fun n => σ * c n i) atTop atTop := fun i => by
    have h := tendsto_atTop_add_const_left atTop R
      (show Tendsto (fun n => min (c n i - L (ψ n)) (U (ψ n) - c n i)) atTop atTop from
        tendsto_atTop.2 fun b => ((hcL i).eventually_ge_atTop b).and
          ((hcU i).eventually_ge_atTop b) |>.mono fun n hn => le_min hn.1 hn.2)
    refine tendsto_atTop_mono (fun n => ?_) h
    exact ((hband (ψ n) (min (c n i - L (ψ n)) (U (ψ n) - c n i)) (c n i)).1
      ⟨by linarith [min_le_left (c n i - L (ψ n)) (U (ψ n) - c n i)],
        by linarith [min_le_right (c n i - L (ψ n)) (U (ψ n) - c n i)]⟩).1
  have hhigh : ∀ᶠ n in atTop, ∀ i, σ * c n i + R₁ ≤ M (ψ n) + ψ n - R₁ := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [(hcL i).eventually_ge_atTop (2 * R₁), (hcU i).eventually_ge_atTop (2 * R₁)]
      with n h h'
    have := ((hband (ψ n) (2 * R₁) (c n i)).1 ⟨by linarith, by linarith⟩).2
    linarith
  have hfar : ∀ᶠ n in atTop, R₁ ≤ (ψ n : ℝ) ∧ 2 * R₁ - R ≤ (ψ n : ℝ) ∧
      ∀ i, 2 * R₁ ≤ σ * c n i :=
    ((tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).eventually_ge_atTop R₁).and
      (((tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).eventually_ge_atTop
        (2 * R₁ - R)).and (eventually_all.2 fun i => (hmoves i).eventually_ge_atTop _))
  -- the point beyond the band
  have hfirst : ∀ i : Fin m, ¬ i.castSucc < 0 := fun i => Fin.not_lt_zero _
  have hlst : ∀ i : Fin m, ¬ Fin.last m ≤ i.castSucc := fun i =>
    not_le.2 (Fin.castSucc_lt_last i)
  -- the point of a time near the near end of the band, and of one near the far end
  have hval' : ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
      dist (e (v (ψ n) (s, σ * R₁))) (e x') < ρ' := by
    have hK : IsCompact ((fun s : ℝ => (s, σ * R₁)) '' Icc 0 1) :=
      isCompact_Icc.image (by fun_prop)
    have hsub : (fun s : ℝ => (s, σ * R₁)) '' Icc 0 1 ⊆
        {z | R < σ * z.2} ∩ Icc (0 : ℝ) 1 ×ˢ univ := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨show R < σ * (σ * R₁) by rw [← mul_assoc, hσσ, one_mul]; linarith, hs,
        mem_univ _⟩
    filter_upwards [hψ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (hval.mono hsub))
      (ρ' / 2) (half_pos hρ'))] with n hn s hs
    have h1 := hn _ (mem_image_of_mem _ hs)
    have h2 := hRg (s, σ * R₁) ⟨hs, show Rg ≤ σ * (σ * R₁) by
      rw [← mul_assoc, hσσ, one_mul]; exact hR₁g⟩
    simp only [Function.comp_apply] at h1
    linarith [dist_triangle_left (e (v (ψ n) (s, σ * R₁))) (e x') (e (g (s, σ * R₁)))]
  obtain ⟨hp0, hpm⟩ : p 0 = a ∧ p (Fin.last m) = b := by
    obtain ⟨n, hn, hv', ⟨hn₁, hn₂, hc⟩, hh⟩ :=
      (hnear.and (hval'.and (hfar.and hhigh))).exists
    have hs0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    set t' := σ * (M (ψ n) + ψ n - R₁) with ht'
    have hσt : σ * (σ * R₁) = R₁ ∧ σ * t' = M (ψ n) + ψ n - R₁ :=
      ⟨by rw [← mul_assoc, hσσ, one_mul], by rw [ht', ← mul_assoc, hσσ, one_mul]⟩
    have hmn := hMR (ψ n)
    have hb₁ := (hband (ψ n) R₀ (σ * R₁)).2 ⟨by linarith [hσt.1], by linarith [hσt.1]⟩
    have hb₂ := (hband (ψ n) R₀ t').2 ⟨by linarith [hσt.2], by linarith [hσt.2]⟩
    have hxt : dist (e (v (ψ n) (0, t'))) (e x) < ρ' :=
      hMx _ (0, t') ⟨hs0, show M (ψ n) ≤ σ * t' by linarith [hσt.2]⟩
    have key : ∀ {j : Fin (m + 1)} {t : ℝ} {o : X}, o ∈ T₀ ∩ T₁ →
        dist (e (v (ψ n) (0, t))) (e (p j)) < min ρ' ρ →
        dist (e (v (ψ n) (0, t))) (e o) < ρ' → p j = o := fun ho h h' =>
      heq _ (hpT _) _ ho _ (h.trans_le (min_le_left _ _)) h'
    rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [one_mul] at hσt hc hh
      exact ⟨key hx' (hn 0 _ hb₁.1 hb₁.2 (fun i hi => absurd hi (hfirst i))
          (fun i _ => by linarith [hc i]) 0 hs0) (hv' 0 hs0),
        key hx (hn (Fin.last m) _ hb₂.1 hb₂.2 (fun i _ => by linarith [hh i])
          (fun i hi => absurd hi (hlst i)) 0 hs0) hxt⟩
    · simp only [neg_one_mul, neg_neg] at hσt hc hh
      exact ⟨key hx (hn 0 _ hb₂.1 hb₂.2 (fun i hi => absurd hi (hfirst i))
          (fun i _ => by linarith [hh i]) 0 hs0) hxt,
        key hx' (hn (Fin.last m) _ hb₁.1 hb₁.2 (fun i _ => by linarith [hc i])
          (fun i hi => absurd hi (hlst i)) 0 hs0) (hv' 0 hs0)⟩
  refine ⟨ψ, m, c, B, w, p, R₁, hψ, hgap, hmoves, hsol, hpT, hp0, hpm, hpend, ?_, ?_⟩
  · filter_upwards [hnear, hfar, hhigh] with n hn hf hh j t ht hlo hhi s hs
    rcases le_or_gt (σ * t) (M (ψ n) + ψ n - R₁) with hle | hgt
    · have hb := (hband (ψ n) R₀ t).2 ⟨by linarith, by linarith⟩
      exact (hn j t hb.1 hb.2 (fun i hi => by linarith [hlo i hi])
        (fun i hi => by linarith [hhi i hi]) s hs).trans_le (min_le_right _ _)
    · have hxt : dist (e (v (ψ n) (s, t))) (e x) < ρ' :=
        hMx _ (s, t) ⟨hs, show M (ψ n) ≤ σ * t by linarith [hf.1]⟩
      suffices hj : p j = x by rw [hj]; exact hxt.trans_le hρρ
      rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [show j = Fin.last m from (Fin.le_last j).eq_or_lt.resolve_right fun hj => by
          obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hj.ne
          linarith [hhi i le_rfl, hh i]]
        exact hpm
      · rw [show j = 0 from by
          by_contra hj
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
          linarith [hlo i (Fin.castSucc_lt_succ (i := i)), hh i]]
        exact hp0
  · filter_upwards [hquiet, hfar] with n hn hf t ht hd
    rcases le_or_gt (σ * t) (M (ψ n) + ψ n - R₁) with hle | hgt
    · have hb := (hband (ψ n) R₀ t).2 ⟨by linarith, by linarith⟩
      exact hn t hb.1 hb.2 fun i => hR₁.trans (hd i)
    · exact hMq _ t (by linarith [hf.1])

end FloerAnalysis
