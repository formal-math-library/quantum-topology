import Canon.Lemmas.Knot.Cobordism.PathTrack
import Canon.Bridge.Proofs.Knot.Movie.Exist.SameFrames
import Canon.Lemmas.Knot.NearPath
import Canon.Lemmas.Knot.Perturbation

/-!
# Tracks of nearby families of links

Over a compact set of times a family of links stays a family of links under changes that are
small together with their velocities. So an isotopy has, up to isotopy relative to the boundary,
the track of every nearby family with the same ends, run through at any speed that stands still
at the ends.

## Main results

* `Knot.exists_pos_forall_close_embedded`: a family of links is stable under small changes.
* `Knot.LinkCobordism.isotopicB_track_comp`: other speeds with the same ends.
* `Knot.LinkCobordism.exists_isotopicB_track`: nearby families have isotopic tracks.
-/

noncomputable section

open scoped Manifold ContDiff InnerProductSpace Topology
open Set Real

namespace Knot

variable {n : ℕ}

/-- Over a compact set of times, closed curves close to the links of a smooth family, together
with their velocities, are immersed and have no double points. -/
theorem exists_pos_forall_close_embedded
    (F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {K : Set ℝ} (hK : IsCompact K) :
    ∃ ε > 0, ∀ u ∈ K, ∀ g : Fin n → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ i, Differentiable ℝ (g i)) → (∀ i, Function.Periodic (g i) (2 * π)) →
      (∀ i t, ‖g i t - F u i t‖ ≤ ε ∧ ‖deriv (g i) t - deriv (F u i) t‖ ≤ ε) →
      (∀ i t, deriv (g i) t ≠ 0) ∧
        ∀ i j s t, g i s = g j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun u hu => absurd hu (notMem_empty _)⟩
  have hd : ∀ i, Continuous fun p : ℝ × ℝ => deriv (F p.1 i) p.2 := fun i => by
    have h := (hF i).continuous_fderiv (by simp)
    have e : (fun p : ℝ × ℝ => deriv (F p.1 i) p.2) =
        fun p => fderiv ℝ (fun q : ℝ × ℝ => F q.1 i q.2) p (0, 1) := by
      funext p
      have h1 : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact (((hF i).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 h1).deriv
    rw [e]
    exact h.clm_apply continuous_const
  have hper : ∀ u i t (k : ℤ), deriv (F u i) (t - k * (2 * π)) = deriv (F u i) t := fun u i t k =>
    (Perturbation.periodic_deriv ((F u).periodic i)).sub_int_mul_eq k
  have hQ : IsCompact (K ×ˢ Icc (-(2 * π)) (4 * π)) := hK.prod isCompact_Icc
  have hm : ∀ i, ∃ m > 0, ∀ u ∈ K, ∀ t, m ≤ ‖deriv (F u i) t‖ := fun i => by
    obtain ⟨q, hq, hmin⟩ := hQ.exists_isMinOn
      (hKne.prod (nonempty_Icc.2 (by linarith [pi_pos]))) (hd i).norm.continuousOn
    refine ⟨_, norm_pos_iff.2 ((F q.1).deriv_ne_zero i q.2), fun u hu t => ?_⟩
    obtain ⟨k, hk⟩ := Perturbation.exists_int_sub_mul_mem_Ico two_pi_pos t
    rw [← hper u i t k]
    exact isMinOn_iff.1 hmin (u, t - k * (2 * π))
      ⟨hu, by linarith [hk.1, pi_pos], by linarith [hk.2, pi_pos]⟩
  choose m hm hmle using hm
  obtain ⟨m₀, hm₀, hm₀le⟩ := Perturbation.exists_pos_le_of_finite m hm
  have hδ : ∀ i, ∃ δ > 0, ∀ u ∈ K, ∀ s t, |s - t| ≤ δ →
      ‖deriv (F u i) s - deriv (F u i) t‖ ≤ m₀ / 4 := fun i => by
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
      (hQ.uniformContinuousOn_of_continuous (hd i).continuousOn) (m₀ / 4) (by positivity)
    refine ⟨min (δ / 2) π, by positivity, fun u hu s t hst => ?_⟩
    obtain ⟨k, hk⟩ := Perturbation.exists_int_sub_mul_mem_Ico two_pi_pos s
    have h1 := abs_le.1 (hst.trans (min_le_right _ _))
    have hd' : dist (u, s - k * (2 * π)) (u, t - k * (2 * π)) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_sub_sub_cancel_right]
      linarith [hst.trans (min_le_left (δ / 2) π)]
    have := h (u, s - k * (2 * π)) ⟨hu, by linarith [hk.1, pi_pos], by linarith [hk.2, pi_pos]⟩
      (u, t - k * (2 * π)) ⟨hu, by linarith [hk.1, pi_pos], by linarith [hk.2, pi_pos]⟩ hd'
    rw [dist_eq_norm, hper u i s k, hper u i t k] at this
    exact this.le
  choose δ hδ hδle using hδ
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := Perturbation.exists_pos_le_of_finite δ hδ
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨c, hc, hsep⟩ := exists_farSep (fun (a : K) i t => F a i t)
    (fun i => (hF i).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (fun a i => (F a).periodic i) (fun a i j s t h => (F a).injective h) hδ₀
  refine ⟨min (c / 3) (m₀ / 4), by positivity, fun u hu g hg hgp hclose => ⟨fun i t h0 => ?_, ?_⟩⟩
  · have h1 := (hm₀le i).trans (hmle i u hu t)
    have h2 := (hclose i t).2.trans (min_le_right _ _)
    rw [h0, zero_sub, norm_neg] at h2
    linarith
  refine eq_of_farSep_of_close (hsep ⟨u, hu⟩) hgp
    (fun i t => ((hclose i t).1.trans (min_le_left _ _)).trans_lt (by linarith))
    fun i s t hst hts => ne_of_inner_deriv_pos (hg i) (w := deriv (F u i) s) hst fun τ hτ => ?_
  have h2 := hδle i u hu τ s ((abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).trans (hδ₀le i))
  have h3 := (hclose i τ).2.trans (min_le_right _ _)
  have h4 : ‖deriv (g i) τ - deriv (F u i) s‖ ≤ m₀ / 2 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (deriv (F u i) τ) _).trans (by linarith)
  have h5 := (hm₀le i).trans (hmle i u hu s)
  have h6 : -(m₀ / 2 * ‖deriv (F u i) s‖) ≤
      ⟪deriv (g i) τ - deriv (F u i) s, deriv (F u i) s⟫_ℝ :=
    (neg_le_neg (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))).trans
      (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at h6
  nlinarith [mul_le_mul_of_nonneg_right h5 (norm_nonneg (deriv (F u i) s)),
    mul_pos hm₀ (hm₀.trans_le h5)]

namespace LinkCobordism

variable {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- A family of links run through at two speeds that agree near the ends has isotopic tracks. -/
theorem isotopicB_track_comp
    {G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) {σ σ' : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hσ' : ContDiff ℝ ∞ σ') {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ t, t < δ ∨ 1 - δ < t → σ t = σ' t)
    (h : IsIsotopyPath L₀ L₁ fun t => G (σ t)) (h' : IsIsotopyPath L₀ L₁ fun t => G (σ' t)) :
    (track (fun t => G (σ t)) h).IsotopicB (track (fun t => G (σ' t)) h') := by
  let f : ℝ → ℝ → ℝ := fun r t => (1 - smoothTransition r) * σ t + smoothTransition r * σ' t
  have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.1 q.2 :=
    ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
      (hσ.comp contDiff_snd)).add
      ((smoothTransition.contDiff.comp contDiff_fst).mul (hσ'.comp contDiff_snd))
  have hend : ∀ r r' t, t < δ ∨ 1 - δ < t → G (f r t) = G (f r' t) := fun r r' t ht => by
    simp only [f, heq t ht]
    ring_nf
  have e₀ : (fun t => G (f 0 t)) = fun t => G (σ t) :=
    funext fun t => by simp [f, smoothTransition.zero]
  have e₁ : (fun t => G (f 1 t)) = fun t => G (σ' t) :=
    funext fun t => by simp [f, smoothTransition.one]
  have key := isotopic_track_of_homotopic (H := fun r t => G (f r t)) (fun i =>
    (hG i).comp (f := fun q : (ℝ × ℝ) × ℝ => (f q.1.1 q.1.2, q.2))
      ((hf.comp contDiff_fst).prodMk contDiff_snd)) hδ hend 0 1 (e₀ ▸ h) (e₁ ▸ h')
  simp only [e₀, e₁] at key
  exact key

/-- An isotopy has the track of every nearby family with the same ends, run through at a speed
that stands still at the ends. -/
theorem exists_isotopicB_track
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hΦ : IsIsotopyPath L₀ L₁ Φ) :
    ∃ ε > 0, ∀ G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) → G 0 = L₀ → G 1 = L₁ →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, ‖G u i t - Φ u i t‖ ≤ ε ∧
        ‖deriv (G u i) t - deriv (Φ u i) t‖ ≤ ε) →
      ∀ (σ : ℝ → ℝ), ContDiff ℝ ∞ σ → (∀ t, σ t ∈ Icc (0 : ℝ) 1) →
        ∀ δ > 0, (∀ t < δ, σ t = 0) → (∀ t > 1 - δ, σ t = 1) →
          ∃ h : IsIsotopyPath L₀ L₁ fun t => G (σ t),
            (track Φ hΦ).IsotopicB (track (fun t => G (σ t)) h) := by
  obtain ⟨ε, hε, hemb⟩ := exists_pos_forall_close_embedded Φ hΦ.1 (isCompact_Icc (a := (0 : ℝ))
    (b := 1))
  refine ⟨ε, hε, fun G hG hG0 hG1 hclose σ hσ hσI δ hδ hσ0 hσ1 => ?_⟩
  obtain ⟨hs, η, hη, hb, he⟩ := id hΦ
  obtain ⟨θ, hθ, hθ0, hθ1, hθf⟩ := exists_timeStop (lt_min hη one_half_pos) (min_le_right _ _)
  have hθΦ : (fun t => Φ (θ t)) = Φ := funext <| hθf Φ L₀ L₁
    (fun t ht => hb t (ht.trans_le (min_le_left _ _)))
    fun t ht => he t (by linarith [min_le_left η (1 / 2)])
  have hq : IsIsotopyPath L₀ L₁ fun t => Φ (σ t) :=
    ⟨fun i => (hs i).comp ((hσ.comp contDiff_fst).prodMk contDiff_snd), δ, hδ,
      fun t ht => (congrArg Φ (hσ0 t ht)).trans (hb 0 hη),
      fun t ht => (congrArg Φ (hσ1 t ht)).trans (he 1 (by linarith))⟩
  have k₁ : (track Φ hΦ).IsotopicB (track (fun t => Φ (σ t)) hq) := by
    have := isotopicB_track_comp hs hθ hσ
      (lt_min hδ (by positivity : 0 < min η (1 / 2) / 3)) (fun t ht => ?_) (hθΦ.symm ▸ hΦ) hq
    · simpa only [hθΦ] using this
    rcases ht with ht | ht
    · rw [hθ0 t (ht.le.trans (min_le_right _ _)), hσ0 t (ht.trans_le (min_le_left _ _))]
    · rw [hθ1 t (by linarith [min_le_right δ (min η (1 / 2) / 3)]),
        hσ1 t (by linarith [min_le_left δ (min η (1 / 2) / 3)])]
  have hρI : ∀ r, smoothTransition r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨smoothTransition.nonneg r, smoothTransition.le_one r⟩
  let γ : ℝ → ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun r t i θ =>
    (1 - smoothTransition r) • Φ (σ t) i θ + smoothTransition r • G (σ t) i θ
  have hγs : ∀ r t i, ContDiff ℝ ∞ (γ r t i) := fun r t i =>
    (((Φ (σ t)).contDiff i).const_smul _).add (((G (σ t)).contDiff i).const_smul _)
  have hγp : ∀ r t i, Function.Periodic (γ r t i) (2 * π) := fun r t i θ => by
    simp only [γ]
    rw [(Φ (σ t)).periodic i θ, (G (σ t)).periodic i θ]
  have hγd : ∀ r t i θ, deriv (γ r t i) θ = (1 - smoothTransition r) • deriv (Φ (σ t) i) θ +
      smoothTransition r • deriv (G (σ t) i) θ :=
    fun r t i θ => Link.deriv_segment (Φ (σ t)) (G (σ t)) _ i θ
  have key : ∀ r (x y : EuclideanSpace ℝ (Fin 3)), ‖y - x‖ ≤ ε →
      ‖(1 - smoothTransition r) • x + smoothTransition r • y - x‖ ≤ ε := fun r x y hxy => by
    rw [show (1 - smoothTransition r) • x + smoothTransition r • y - x =
      smoothTransition r • (y - x) by module, norm_smul, Real.norm_of_nonneg (hρI r).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hρI r).2).trans hxy
  have hγe := fun r t => hemb (σ t) (hσI t) (γ r t)
    (fun i => (hγs r t i).differentiable (by simp)) (hγp r t) fun i θ =>
      ⟨key r _ _ (hclose (σ t) (hσI t) i θ).1, by
        rw [hγd]
        exact key r _ _ (hclose (σ t) (hσI t) i θ).2⟩
  let H : ℝ → ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    fun r t => Link.ofContDiff (γ r t) (hγs r t) (hγp r t) (hγe r t).1 (hγe r t).2
  have hH : ∀ i, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => H q.1.1 q.1.2 i q.2 := fun i => by
    have hρq : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => smoothTransition q.1.1 :=
      smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)
    have hσq : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (σ q.1.2, q.2) :=
      (hσ.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
    exact ((contDiff_const.sub hρq).smul ((hΦ.1 i).comp hσq)).add (hρq.smul ((hG i).comp hσq))
  have hΦ0 : Φ 0 = L₀ := let ⟨_, _, hη, h, _⟩ := hΦ; h 0 hη
  have hΦ1 : Φ 1 = L₁ := let ⟨_, _, hη, _, h⟩ := hΦ; h 1 (by linarith)
  have hlo : ∀ r t, t < δ → H r t = L₀ := fun r t ht => Link.ext fun i θ => by
    show (1 - smoothTransition r) • Φ (σ t) i θ + smoothTransition r • G (σ t) i θ = L₀ i θ
    rw [hσ0 t ht, hG0, hΦ0, ← add_smul, sub_add_cancel, one_smul]
  have hhi : ∀ r t, 1 - δ < t → H r t = L₁ := fun r t ht => Link.ext fun i θ => by
    show (1 - smoothTransition r) • Φ (σ t) i θ + smoothTransition r • G (σ t) i θ = L₁ i θ
    rw [hσ1 t ht, hG1, hΦ1, ← add_smul, sub_add_cancel, one_smul]
  have hp : ∀ r, IsIsotopyPath L₀ L₁ (H r) := fun r =>
    ⟨fun i => (hH i).comp (f := fun p : ℝ × ℝ => ((r, p.1), p.2))
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd), δ, hδ,
      hlo r, hhi r⟩
  have k₂ := isotopic_track_of_homotopic hH hδ (fun r r' t ht => by
    rcases ht with ht | ht
    · rw [hlo r t ht, hlo r' t ht]
    · rw [hhi r t ht, hhi r' t ht]) 0 1 (hp 0) (hp 1)
  have e₁ : H 0 = fun t => Φ (σ t) := funext fun t => Link.ext fun i θ => by
    simp [H, γ, smoothTransition.zero]
  have e₂ : H 1 = fun t => G (σ t) := funext fun t => Link.ext fun i θ => by
    simp [H, γ, smoothTransition.one]
  refine ⟨⟨fun i => (hG i).comp ((hσ.comp contDiff_fst).prodMk contDiff_snd), δ, hδ,
    fun t ht => (congrArg G (hσ0 t ht)).trans hG0,
    fun t ht => (congrArg G (hσ1 t ht)).trans hG1⟩, ?_⟩
  simp only [e₁, e₂] at k₂
  exact k₁.comp k₂

end LinkCobordism

end Knot

end
