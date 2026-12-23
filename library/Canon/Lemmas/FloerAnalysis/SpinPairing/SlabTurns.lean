/-
The turns of lifts along the edges of a band.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.BandTwist

/-!
# Turns along the edges of a band

A lift of the field on the caps of a band turns against the carried vector by the opposite of the
sign of the side times the orientation (`FloerAnalysis.SpinPairing.winds_edge`).  So two lifts of
one map on the level, one of them over the handlebody, turn along both edges by the turns of
their factor, which are equal, and this sign (`FloerAnalysis.SpinPairing.exists_edge_turns`).
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect ComplexConjugate FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FloerAnalysis.SpinPairing

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : F.Bands L) (i : Fin g)

/-- **The turns along an edge** of a lift of the field on the caps. -/
theorem winds_edge (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q)) {s : M → ℂ × ℂ} (hs : ContinuousOn s (B.caps i))
    (hsp : ∀ q ∈ B.caps i, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) :
    Winds (fun θ => normal (s (B.param i ((σ : ℝ) * B.ε i, θ)))
      (F.levelVector i L (sideLoop (B.R i) ((σ : ℝ) * B.ε i) θ) (sideVel (B.R i) θ)))
      (-(σ * B.o i)) := by
  set δ := (σ : ℝ) * B.ε i
  have hR := B.isRadius i
  have hδ : |δ| = B.ε i := by
    rcases hσ with rfl | rfl <;> simp [δ, abs_of_pos (B.ε_pos i)]
  have hσδ : 0 < (σ : ℝ) * δ := by
    rcases hσ with rfl | rfl <;> simp [δ, B.ε_pos i]
  have hsub : F.capSet i (B.R i) (sideLoop (B.R i) δ) ⊆ B.caps i := by
    rcases hσ with rfl | rfl
    · simp only [δ, Int.cast_one, one_mul]
      exact subset_union_left
    · simp only [δ, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact subset_union_right
  have hk : Winds (fun θ => (sideLoop (B.R i) δ θ).2) 1 := by
    have hc : Winds (fun _ : ℝ => ((B.R i : ℝ) : ℂ)) 0 :=
      ⟨fun _ => Complex.log (B.R i), continuous_const,
        fun _ => Complex.exp_log (Complex.ofReal_ne_zero.2 hR.1.ne'), by simp⟩
    simpa [sideLoop, rim] using hc.mul winds_rim
  have h := winds_cap hR (B.ε_le i) (B.crossing i) L hLc hLi (B.o_eq i) hσ (B.det_pos i)
    (z := sideLoop (B.R i) δ) (U := sideVel (B.R i))
    ((continuous_sideLoop (B.R i)).comp (continuous_const.prodMk continuous_id))
    (continuous_sideVel (B.R i))
    (fun θ => congrArg Prod.fst (periodic_sideLoop (B.R i) δ θ))
    (fun θ => congrArg Prod.snd (periodic_sideLoop (B.R i) δ θ))
    (fun θ => hσδ) (fun θ => hδ.le)
    (fun θ => by simp [sideLoop, abs_of_pos hR.1, Complex.norm_exp_ofReal_mul_I])
    one_ne_zero (fun θ => by
      have e : conj (sideLoop (B.R i) δ θ).2 * (sideVel (B.R i) θ).2 =
          ((B.R i * B.R i : ℝ) : ℂ) * Complex.I := by
        have h : conj (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.norm_exp_ofReal_mul_I]
          simp
        simp only [sideLoop, sideVel, map_mul, Complex.conj_ofReal]
        push_cast
        linear_combination (B.R i : ℂ) * B.R i * Complex.I * h
      rw [e]
      simpa using mul_self_pos.2 hR.1.ne')
    hk (hs.mono hsub) fun q hq => hsp q (hsub hq)
  rw [mul_one] at h
  refine (congrArg (Winds · _) (funext fun θ => ?_)).mp h
  rw [F.exitMap_sideLoop]
  rfl

/-- **The turns along the two edges.**  Of two lifts of one map without zeros, one over the
handlebody and one over a set holding the level, equal to the field on the caps, the second turns
along either edge by minus twice the turns of their factor, less the sign of the side times the
orientation. -/
theorem exists_edge_turns (hC : IsCompact (F.circle i)) (hne : (F.circle i).Nonempty)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {n₀ : M → ℝ × ℂ} (hn₀ : ∀ q, n₀ q ≠ 0) {s₁ s₂ : M → ℂ × ℂ} (hs₁ : ContinuousOn s₁ F.below)
    (hs₁p : ∀ q ∈ F.below, IsSpinor (n₀ q) (s₁ q) ∧ s₁ q ≠ 0) {K : Set M} (hK : F.level ⊆ K)
    (hs₂ : ContinuousOn s₂ K) (hs₂p : ∀ q ∈ K, IsSpinor (n₀ q) (s₂ q) ∧ s₂ q ≠ 0)
    (hcap : ∀ q ∈ B.caps i, n₀ q = L q (w q)) :
    ∃ m : ℤ, Winds (fun θ => spinorFactor (s₂ (B.param i (B.ε i, θ)))
        (s₁ (B.param i (B.ε i, θ)))) m ∧
      ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
        Winds (fun θ => normal (s₂ (B.param i ((σ : ℝ) * B.ε i, θ)))
          (F.levelVector i L (sideLoop (B.R i) ((σ : ℝ) * B.ε i) θ) (sideVel (B.R i) θ)))
          (-2 * m - σ * B.o i) := by
  have hlev : ∀ p ∈ B.strip i, B.param i p ∈ F.level := fun p hp =>
    F.exit_mem_level (B.crossing i _ _ (abs_le.2 hp.1))
  have hlb : F.level ⊆ F.below := fun q hq => F.mem_below_of_level hq
  set μ : ℝ × ℝ → ℂ := fun p => spinorFactor (s₂ (B.param i p)) (s₁ (B.param i p))
  have hμc : ContinuousOn μ (B.strip i) := continuousOn_spinorFactor
    (hs₂.comp (B.continuousOn_param i) fun p hp => hK (hlev p hp))
    (hs₁.comp (B.continuousOn_param i) fun p hp => hlb (hlev p hp))
    fun p hp => (hs₂p _ (hK (hlev p hp))).2
  have hfac : ∀ p ∈ B.strip i, s₁ (B.param i p) =
      (μ p * (s₂ (B.param i p)).1, μ p * (s₂ (B.param i p)).2) := fun p hp =>
    eq_spinorFactor (hn₀ _) (hs₂p _ (hK (hlev p hp))).1 (hs₂p _ (hK (hlev p hp))).2
      (hs₁p _ (hlb (hlev p hp))).1
  have hμ0 : ∀ p ∈ B.strip i, μ p ≠ 0 := fun p hp e =>
    (hs₁p _ (hlb (hlev p hp))).2 (by rw [hfac p hp, e]; simp)
  have hper : ∀ δ, Periodic (fun θ => μ (δ, θ)) (2 * π) := fun δ θ => by
    have e : B.param i (δ, θ + 2 * π) = B.param i (δ, θ) := by
      simpa using B.param_add_int i δ θ 1
    simp only [μ, e]
  have hmem : ∀ δ θ, |δ| ≤ B.ε i → ((δ, θ) : ℝ × ℝ) ∈ B.strip i := fun δ θ h =>
    ⟨abs_le.1 h, mem_univ _⟩
  have hε : |B.ε i| ≤ B.ε i := (abs_of_pos (B.ε_pos i)).le
  obtain ⟨m, hm⟩ := exists_winds (g := fun θ => μ (B.ε i, θ))
    (hμc.comp_continuous (by fun_prop) fun θ => hmem _ θ hε) (fun θ => hμ0 _ (hmem _ θ hε))
    (hper _)
  have hall : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → Winds (fun θ => μ ((σ : ℝ) * B.ε i, θ)) m := fun σ hσ => by
    have hle : ∀ t ∈ Icc (0 : ℝ) 1, |((1 - t) + t * σ) * B.ε i| ≤ B.ε i := fun t ht => by
      rw [abs_mul, abs_of_pos (B.ε_pos i)]
      refine mul_le_of_le_one_left (B.ε_pos i).le ?_
      rcases hσ with rfl | rfl <;> rw [abs_le] <;> constructor <;> push_cast <;>
        nlinarith [ht.1, ht.2]
    have h := winds_of_homotopy (G := fun t θ => μ (((1 - t) + t * σ) * B.ε i, θ))
      (hμc.comp (f := fun q : ℝ × ℝ => (((1 - q.1) + q.1 * σ) * B.ε i, q.2))
        (by fun_prop) fun q hq => hmem _ q.2 (hle q.1 hq.1))
      (fun t ht θ => hμ0 _ (hmem _ θ (hle t ht))) (fun t _ => hper _) (n := m)
      (by simpa using hm)
    simpa using h
  refine ⟨m, hm, fun σ hσ => ?_⟩
  obtain ⟨-, hspec⟩ := B.caps_spec i hC hne
  have hsub : ∀ q ∈ B.caps i, q ∈ F.below := fun q hq => (hspec q hq).1
  have h1 := winds_edge B i hLc hLi (hs₁.mono hsub)
    (fun q hq => hcap q hq ▸ hs₁p q (hsub q hq)) hσ
  have hσε : ∀ θ, (((σ : ℝ) * B.ε i, θ) : ℝ × ℝ) ∈ B.strip i := fun θ => hmem _ θ (by
    rcases hσ with rfl | rfl <;> simp [abs_of_pos (B.ε_pos i)])
  set N : ℝ → ℂ := fun θ => normal (s₂ (B.param i ((σ : ℝ) * B.ε i, θ)))
    (F.levelVector i L (sideLoop (B.R i) ((σ : ℝ) * B.ε i) θ) (sideVel (B.R i) θ))
  have he : ∀ θ, normal (s₁ (B.param i ((σ : ℝ) * B.ε i, θ)))
      (F.levelVector i L (sideLoop (B.R i) ((σ : ℝ) * B.ε i) θ) (sideVel (B.R i) θ)) =
      μ ((σ : ℝ) * B.ε i, θ) ^ 2 * N θ := fun θ => by
    rw [hfac _ (hσε θ), normal_mul]
  have hN : ∀ θ, N θ ≠ 0 := fun θ e => by
    obtain ⟨l, -, hl, -⟩ := h1
    refine Complex.exp_ne_zero (l θ) ?_
    exact (hl θ).trans ((he θ).trans (by rw [e, mul_zero]))
  have hNc : Continuous N := by
    have hs : Continuous fun θ => s₂ (B.param i ((σ : ℝ) * B.ε i, θ)) :=
      hs₂.comp_continuous ((B.continuousOn_param i).comp_continuous (by fun_prop) hσε)
        fun θ => hK (hlev _ (hσε θ))
    have hV : Continuous fun θ =>
        F.levelVector i L (sideLoop (B.R i) ((σ : ℝ) * B.ε i) θ) (sideVel (B.R i) θ) :=
      F.continuous_levelVector i L hLc
        ((continuous_sideLoop (B.R i)).comp (continuous_const.prodMk continuous_id))
        (continuous_sideVel (B.R i)) fun θ => B.sideLoop_mem i (hσε θ)
    exact continuous_normal.comp (f := fun θ =>
      (s₂ (B.param i ((σ : ℝ) * B.ε i, θ)),
        F.levelVector i L (sideLoop (B.R i) ((σ : ℝ) * B.ε i) θ) (sideVel (B.R i) θ))) (hs.prodMk hV)
  obtain ⟨k, hk⟩ := exists_winds hNc hN fun θ => by
    have e : B.param i ((σ : ℝ) * B.ε i, θ + 2 * π) = B.param i ((σ : ℝ) * B.ε i, θ) := by
      simpa using B.param_add_int i ((σ : ℝ) * B.ε i) θ 1
    have e' := B.periodic_levelVector_side i ((σ : ℝ) * B.ε i) θ
    simp only at e'
    simp only [N, e, e']
  have h2 : Winds (fun θ => μ ((σ : ℝ) * B.ε i, θ) ^ 2 * N θ) (m + m + k) := by
    simpa [sq] using ((hall σ hσ).mul (hall σ hσ)).mul hk
  have := h2.unique ((congrArg (Winds · _) (funext he)).mp h1)
  obtain rfl : k = -2 * m - σ * B.o i := by linarith
  exact hk

end FloerAnalysis.SpinPairing
