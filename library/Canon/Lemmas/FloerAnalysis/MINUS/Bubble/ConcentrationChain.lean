/-
Chains of punctured limits for maps of the strip with unbounded gradient.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.ExitWindows

/-!
# Chains with concentration

Let maps of the strip have bounded Dirichlet integral and gradients that are not bounded, and let
translates of them have punctured limits.  Then a subsequence has finitely many windows of time,
drifting apart, with punctured limits: some of the limits form a chain from the lower to the
upper end of the maps, and in one of the windows there is a point of concentration.  Nothing is
said about the maps between the windows; for counting intersections with a divisor this is not
needed.

## Main results

* `FloerAnalysis.IsPuncturedLimit.nonempty_of_unbounded`: unbounded gradient means concentration.
* `FloerAnalysis.exists_concentration_chain`: the chain and the windows.
-/

open Filter Set Metric MeasureTheory
open scoped ENNReal Topology Pointwise

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Where the gradient is not bounded in a bounded box, there is concentration. -/
theorem IsPuncturedLimit.nonempty_of_unbounded {f : ℕ → ℝ × ℝ → W} {q : ℝ} {B : Set (ℝ × ℝ)}
    {w : ℝ × ℝ → W} (h : IsPuncturedLimit f q B w)
    (hw : ContDiffOn ℝ 1 w (Icc (0 : ℝ) 1 ×ˢ univ)) {P : ℕ → ℝ × ℝ} {R : ℝ}
    (hP : ∀ᶠ n in atTop, P n ∈ stripBox (-R) R)
    (hbig : Tendsto (fun n => ‖fderivWithin ℝ (f n) (Icc (0 : ℝ) 1 ×ˢ univ) (P n)‖) atTop atTop) :
    B.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hbox : stripBox (-R) R ⊆ S \ B := fun z hz => ⟨⟨hz.1, mem_univ _⟩, hne ▸ notMem_empty z⟩
  have hcpt : IsCompact (stripBox (-R) R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D, hD⟩ := hcpt.exists_bound_of_continuousOn
    ((hw.continuousOn_fderivWithin
      (uniqueDiffOn_Icc_prod_univ) le_rfl).mono
      (hbox.trans sdiff_le))
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := ((Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcpt).1
      (h.tendsto_fderiv.mono hbox)) 1 one_pos).and hP |>.and
        (hbig.eventually_gt_atTop (D + 1))).exists
  have h4 := h1 (P n) h2
  rw [dist_eq_norm'] at h4
  linarith [hD (P n) h2, norm_sub_norm_le (fderivWithin ℝ (f n) S (P n))
    (fderivWithin ℝ w S (P n))]

variable [FiniteDimensional ℝ W]

/-- **Chains with concentration.**  The maps `f n` have Dirichlet integrals at most `A`, values
of norm at most `M` and uniform ends in `Q`; translates of subsequences have punctured limits in
`N`, whose members have uniform ends in `Q`; and where a member carries at most `θ` near the
time zero, the mean over its slice at that time is `ρ`-near a point of `Q`.  If the gradient of
`f n` at `P n` tends to infinity, then a subsequence has windows, drifting apart, with punctured
limits, of which those at the places `ι i` form a chain from the lower to the upper end, and one
has a point of concentration. -/
theorem exists_concentration_chain {f : ℕ → ℝ × ℝ → W} {N : Set (ℝ × ℝ → W)} {Q : Set W}
    {A M q θ ρ : ℝ} (hA0 : 0 ≤ A) (hθ : 0 < θ) (hρ : 0 < ρ) (hQ : Q.Finite)
    (hsep : ∀ x ∈ Q, ∀ x' ∈ Q, dist x x' ≤ 2 * ρ → x = x')
    (hf : ∀ n, ContinuousOn (f n) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hfM : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖f n z‖ ≤ M)
    (hA : ∀ n, dirichletIntegral (f n) univ ≤ ENNReal.ofReal A)
    {x y : ℕ → W} (hx : ∀ n, x n ∈ Q) (hy : ∀ n, y n ∈ Q)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (f n z) (x n) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (f n z) (y n) < ε)
    (hN : ∀ w ∈ N, ContDiffOn ℝ 1 w (Icc (0 : ℝ) 1 ×ˢ univ))
    (hcompact : ∀ (φ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono φ → ∃ (ψ : ℕ → ℕ) (B : Set (ℝ × ℝ)),
      ∃ w ∈ N, StrictMono ψ ∧
        IsPuncturedLimit (fun k z => f (φ (ψ k)) (z.1, z.2 + τ (ψ k))) q B w)
    (hends : ∀ w ∈ N, dirichletIntegral w univ ≤ ENNReal.ofReal A → ∃ p ∈ Q, ∃ p' ∈ Q,
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (w z) p < ε) ∧
        ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (w z) p' < ε)
    (hquiet : ∀ w ∈ N, dirichletIntegral w univ ≤ ENNReal.ofReal A →
      dirichletIntegral w (Ioc (-2) 2) ≤ ENNReal.ofReal θ →
        ∃ p ∈ Q, dist (sliceMean w 0) p < ρ)
    {P : ℕ → ℝ × ℝ} (hP : ∀ n, P n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hbig : Tendsto (fun n => ‖fderivWithin ℝ (f n) (Icc (0 : ℝ) 1 ×ˢ univ) (P n)‖) atTop atTop) :
    ∃ (ψ : ℕ → ℕ) (k m : ℕ) (c : ℕ → Fin k → ℝ) (B : Fin k → Set (ℝ × ℝ))
      (w : Fin k → ℝ × ℝ → W) (ι : Fin m → Fin k) (p : Fin (m + 1) → W),
      StrictMono ψ ∧ Function.Injective ι ∧
      (∀ i j, i ≠ j → Tendsto (fun n => |c n i - c n j|) atTop atTop) ∧
      (∀ j, w j ∈ N ∧ dirichletIntegral (w j) univ ≤ ENNReal.ofReal A ∧
        IsPuncturedLimit (fun n z => f (ψ n) (z.1, z.2 + c n j)) q (B j) (w j)) ∧
      (∃ j, (B j).Nonempty) ∧
      (∀ i, p i ∈ Q) ∧ (∀ n, p 0 = x (ψ n)) ∧ (∀ n, p (Fin.last m) = y (ψ n)) ∧
      ∀ i, (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
          dist (w (ι i) z) (p i.castSucc) < ε) ∧
        (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (w (ι i) z) (p i.succ) < ε) ∧
        ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w (ι i) z ≠ p i.castSucc := by
  classical
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨φ, m, g, c, B, w, hφ, hlast, hgap, hwin, hgQ, hg0, hgm, hchain⟩ :=
    exists_exit_windows (h := f) hA0 hθ hρ hQ hsep hf hfM hA hx hy hbot htop hN
      (fun φ τ hφ => by
        obtain ⟨ψ, B, w, hw, hψ, hl⟩ := hcompact φ τ hφ
        exact ⟨ψ, B, w, hw, hψ, hl, hl⟩) hends hquiet fun n => (P n).2
  have hmem : ∀ i : Fin (m + 1), g i ∈ Q := fun i => hgQ i (Nat.le_of_lt_succ i.2)
  have hconc : ∀ (i : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      (∃ R, ∀ᶠ n in atTop, |(P (φ (σ n))).2 - c i (σ n)| ≤ R) → (B i).Nonempty := by
    rintro i σ hσ ⟨R, hR⟩
    refine ((hwin i).2.2.of_eventually_eq hσ.tendsto_atTop (Eventually.of_forall fun n =>
      rfl)).nonempty_of_unbounded (hN _ (hwin i).1)
      (P := fun n => ((P (φ (σ n))).1, (P (φ (σ n))).2 - c i (σ n))) (R := R)
      (hR.mono fun n hn => ⟨(hP _).1, abs_le.1 hn⟩) ?_
    refine (hbig.comp (hφ.comp hσ).tendsto_atTop).congr fun n => ?_
    have hv : ((0 : ℝ), c i (σ n)) +ᵥ S = S := by
      ext ⟨r, t⟩
      simp [hS, mem_vadd_set_iff_neg_vadd_mem]
    rw [show (fun z : ℝ × ℝ => f (φ (σ n)) (z.1, z.2 + c i (σ n))) =
      fun z => f (φ (σ n)) (z + ((0 : ℝ), c i (σ n))) from
      funext fun z => congrArg _ (Prod.ext (by simp) (by simp)),
      show Icc (0 : ℝ) 1 ×ˢ univ = S from rfl, fderivWithin_comp_add_right, hv]
    simp
  by_cases hbdd : ∃ i : Fin m, ∃ R, ∃ᶠ n in atTop, |(P (φ n)).2 - c i n| ≤ R
  · -- the gradient is large within a window of the chain
    obtain ⟨i₀, R, hR⟩ := hbdd
    obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop hR
    refine ⟨φ ∘ σ, m, m, fun n i => c i (σ n), fun i => B i, fun i => w i, id,
      fun i => g i, hφ.comp hσ, Function.injective_id,
      fun i j hij => (hgap i i.2 j j.2 (Fin.val_ne_of_ne hij)).comp hσ.tendsto_atTop,
      fun j => ⟨(hwin j).1, (hwin j).2.1, ?_⟩, ⟨i₀, hconc i₀ σ hσ ⟨R, ?_⟩⟩, hmem,
      fun n => hg0 _, fun n => hgm _, fun i => ?_⟩
    · exact (hwin j).2.2.of_eventually_eq hσ.tendsto_atTop (Eventually.of_forall fun n => rfl)
    · exact Eventually.of_forall hσ'
    · simpa [hS] using hchain i i.2
  · -- the gradient is large in a window of its own
    simp only [not_exists, not_frequently, not_le] at hbdd
    refine ⟨φ, m + 1, m, fun n i => c i n, fun i => B i, fun i => w i, Fin.castSucc,
      fun i => g i, hφ, Fin.castSucc_injective m, fun i j hij => ?_,
      fun j => hwin j,
      ⟨Fin.last m, hconc m id strictMono_id
        ⟨0, Eventually.of_forall fun n => by simp [hlast m le_rfl n]⟩⟩,
      hmem, fun n => hg0 n, fun n => hgm n, fun i => by simpa [hS] using hchain i i.2⟩
    have hfar : ∀ i : Fin m, Tendsto (fun n => |(P (φ n)).2 - c i n|) atTop atTop :=
      fun i => Filter.tendsto_atTop.2 fun R => (hbdd i R).mono fun n hn => hn.le
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
    · simpa using hgap i i.2 j j.2 fun h => hij (by rw [Fin.ext h])
    · simpa [hlast m le_rfl, abs_sub_comm] using hfar i
    · simpa [hlast m le_rfl] using hfar j
    · exact absurd rfl hij

end FloerAnalysis
