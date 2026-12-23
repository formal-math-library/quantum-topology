/-
The steps from a nondegenerate contact form to one whose flow is in normal form near short orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FirstStep
import Canon.Lemmas.EmbeddedContact.Flat.FrameChange
import Canon.Lemmas.EmbeddedContact.Flat.KeptDiscs
import Canon.Lemmas.EmbeddedContact.Flat.QuadraticStep
import Canon.Lemmas.EmbeddedContact.Nearby.SelfChange

/-!
# The steps towards a flat structure

In thin tubes about its short closed orbits, the Reeb flow of a nondegenerate contact form is first
made linear.  Then it is changed in finitely many steps, in thinner and thinner tubes, along a path
of linear flows.  A property of almost complex structures that passes to all small changes in thin
tubes passes to the last structure.

## Main result

* `EmbeddedContact.Flat.exists_isFramedTube_of_forall_eventually`: all steps.
-/

open Complex Filter Topology Set Manifold3 FarFloer.Taubes
open SeibergWitten.VortexSurface
open EmbeddedContact.Ends (modelDeriv)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}
  {ι : Type*} {T : ι → ℝ} {Ψ : ι → ℝ × ℂ → M}

/-- **All steps** along a path of linear flows.  A property of almost complex structures that passes
to all small changes in thin tubes passes to the last structure. -/
theorem exists_isFramedTube_of_forall_eventually [T2Space M] [CompactSpace M] [Finite ι]
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (h : IsReebFrame o he α v)
    (hX : leftMul he v = complexStructure α J) {ρ : ℝ} {H : ι → ℝ × ℂ → ℝ} (hρ : 0 < ρ)
    (hT : ∀ i, 0 < T i) (hΨ : ∀ i, IsContactTube α (T i) ρ (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ}) (Ψ j '' {p | ‖p.2‖ < ρ}))
    (he0 : ∀ i t, e 0 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (1, 0) ∧
      e 1 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, 1) ∧
      e 2 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, I))
    (hlin : ∀ i t w, (fderiv ℝ (tubeStructure (leftMul he v) (Ψ i)) (t, 0) (0, w) (0, 1, 0)).2.2 =
      hessian (H i) t w) {r₀ C₀ : ℝ} (hr₀ : 0 < r₀) {G : ι → ℝ × ℂ → ℝ × ℝ × ℂ}
    (hG : ∀ i, HasNormalDiscs (tubeStructure (leftMul he v) (Ψ i)) (T i) r₀ C₀ (G i)) {L : ℝ}
    (hL : ∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0))
    {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hB0 : ∀ i t, B i (0, t) = hessian (H i) t)
    (hB' : ∀ i τ, IsNondegenerateLoop (T i) fun t => B i (τ, t)) :
    ∃ r ∈ Ioc 0 r₀, ∃ C ≥ C₀, ∀ η > 0, ∃ C', ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ P : (M → ℝ × Space →L[ℝ] ℝ × Space) → Prop, P (leftMul he v) →
        (∀ X, IsInvariantStructure X → P X → ∀ τ ∈ Icc (0 : ℝ) 1,
          (∀ i t w, (fderiv ℝ (tubeStructure X (Ψ i)) (t, 0) (0, w) (0, 1, 0)).2.2 = B i (τ, t) w) →
          ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X', IsInvariantStructure X' → IsTubeChange Ψ C η s X X' → P X') →
        ∃ (e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
          (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
          (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v' : M → Fin 3 → ℝ) (s : ℝ),
          IsReebFrame o he' α' v' ∧ s ≤ ρ ∧
          (∀ i, IsFramedTube e' α' (T i) s (Ψ i) (quadratic fun t => B i (1, t))) ∧
          P (leftMul he' v') ∧ IsTubeChange Ψ C C δ (leftMul he v) (leftMul he' v') ∧
          IsFrameChange Ψ C' δ e e' α α' v v' ∧
          (∀ i, ∃ G', HasNormalDiscs (tubeStructure (leftMul he' v') (Ψ i)) (T i) r C G' ∧
            ∀ p, ‖G' p - G i p‖ ≤ δ) ∧
          ∀ γ T', T' < L → (IsReebOrbit α' γ T' ↔ IsReebOrbit α γ T') := by
  have hα := h.isContactForm
  obtain ⟨r₁, hr₁, C₁, h1⟩ := exists_forall_eventually_isTubeChange h hn hT hΨ hd he0 hr₀ hG hL
  obtain ⟨C₂, h2⟩ := exists_forall_eventually_exists_isFramedTube (o := o) (Ψ := Ψ) hT hB hB' L
  obtain ⟨C₃, δ₃, hδ₃, h3⟩ := exists_isTubeChange_self hα hJ hT hΨ
  obtain ⟨C₄, δ₄, hδ₄, h4⟩ := exists_isFrameChange_self h hT hΨ fun i t k => by
    obtain ⟨h4, h5, h6⟩ := he0 i t
    fin_cases k
    exacts [h4, h5, h6]
  obtain ⟨D, hD⟩ := ({0, C₀, C₁, C₂, C₃} : Finset ℝ).exists_le
  have hD0 : 0 ≤ D := hD _ (by simp)
  have hDC₀ : C₀ ≤ D := hD _ (by simp)
  have hDC₁ : C₁ ≤ D := hD _ (by simp)
  have hDC₂ : C₂ ≤ D := hD _ (by simp)
  have hDC₃ : C₃ ≤ D := hD _ (by simp)
  obtain ⟨r, hrr₀, hrr₁, hrρ, hrD, hr : 0 < r⟩ :=
    ((eventually_lt_of_eq_zero continuous_id rfl hr₀).and
      ((eventually_lt_of_eq_zero continuous_id rfl hr₁).and
        ((eventually_lt_of_eq_zero (f := fun r => 2 * r) (by fun_prop) (by simp) hρ).and
          ((eventually_lt_of_eq_zero (f := fun r => D * r) (by fun_prop) (by simp) one_half_pos).and
            self_mem_nhdsWithin)))).exists
  refine ⟨r, ⟨hr, hrr₀.le⟩, 2 * D, by linarith, fun η hη => ?_⟩
  obtain ⟨κ, hκ, h5⟩ := h2 η hη
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hκ
  refine ⟨C₄ + C₁ + (N + 1 : ℕ) * C₂, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hρ (lt_min hδ₃ hδ₄))] with δ hδ P hP hpass
  have hδ0 : 0 < δ := hδ.1
  have hδρ : δ < ρ := hδ.2.trans_le (min_le_left _ _)
  have hδ₃' : δ ≤ δ₃ := hδ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₄' : δ ≤ δ₄ := hδ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hself : IsTubeChange Ψ D (2 * C₃) δ (leftMul he v) (leftMul he v) :=
    IsTubeChange.mono (hX ▸ h3 δ hδ₃') hDC₃ le_rfl
  have htwo : Tendsto (fun s : ℝ => 2 * s) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero 2)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => mul_pos two_pos hs⟩
  -- the first step
  have h6 := hpass _ (isInvariantStructure_leftMul h) hP 0 ⟨le_rfl, zero_le_one⟩ fun i t w =>
    (hlin i t w).trans (congrArg (· w) (hB0 i t).symm)
  obtain ⟨s₀, ⟨e₁, he₁, α₁, v₁, hR₁, hF₁, hC₁, hfr₁, hG₁, hL₁⟩, hP₁, hs₀⟩ :=
    ((h1 (min η δ) (lt_min hη hδ0)).and ((htwo.eventually h6).and
      (Ioc_mem_nhdsGT (half_pos hδ0)))).exists
  choose G' hG' hGG' hG'0 using hG₁
  have key (j : ℕ) (hj : j ≤ N + 1) : ∃ (e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
      (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v' : M → Fin 3 → ℝ) (s : ℝ),
      IsReebFrame o he' α' v' ∧ s ∈ Ioc 0 s₀ ∧
      (∀ i, IsFramedTube e' α' (T i) s (Ψ i) (quadratic fun t => B i (j / (N + 1 : ℕ), t))) ∧
      P (leftMul he' v') ∧ (∃ η', IsTubeChange Ψ D η' δ (leftMul he v) (leftMul he' v')) ∧
      IsFrameChange Ψ (C₄ + C₁ + j * C₂) δ e e' α α' v v' ∧
      (∀ i, HasNormalDiscs (tubeStructure (leftMul he' v') (Ψ i)) (T i) r D (G' i)) ∧
      ∀ γ T', T' < L → (IsReebOrbit α' γ T' ↔ IsReebOrbit α γ T') := by
    induction j with
    | zero =>
      refine ⟨e₁, he₁, α₁, v₁, s₀, hR₁, ⟨hs₀.1, le_rfl⟩, fun i => by simpa [hB0] using hF₁ i,
        hP₁ _ (isInvariantStructure_leftMul hR₁) (hC₁.mono (by linarith) (min_le_left _ _)), ?_, ?_,
        fun i => (hG' i).mono hrr₁.le hDC₁, hL₁⟩
      · exact hself.trans hΨ hd (isInvariantStructure_leftMul h) (isInvariantStructure_leftMul hR₁)
          (by linarith [hs₀.2]) (fun _ => hδρ) (hC₁.mono hDC₁ le_rfl)
      · simpa using (h4 δ hδ₄').trans hΨ hd he hR₁ (by linarith [hs₀.1]) (by linarith [hs₀.2])
          (fun _ => hδρ.le) hfr₁
    | succ j ih =>
      obtain ⟨e₂, he₂, α₂, v₂, s, hR₂, hs, hF₂, hP₂, ⟨η₂, hC₂⟩, hfr₂, hG₂, hL₂⟩ := ih (by omega)
      have hN0 : (0 : ℝ) < (N + 1 : ℕ) := by positivity
      have hj0 : (j / (N + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast (by omega : j ≤ N + 1))⟩
      have hj1 : ((j + 1 : ℕ) / (N + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hj)⟩
      have hjκ : |((j + 1 : ℕ) / (N + 1 : ℕ) : ℝ) - (j / (N + 1 : ℕ) : ℝ)| ≤ κ := by
        rw [← sub_div]
        push_cast
        rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        exact hN.le
      have hsρ (i : ι) : Ψ i '' {p | ‖p.2‖ < s} ⊆ Ψ i '' {p | ‖p.2‖ < ρ} :=
        image_mono fun p (hp : ‖p.2‖ < s) => hp.trans (by linarith [hs.2, hs₀.2])
      have h7 := h5 _ hj0 _ hj1 hjκ e₂ he₂ α₂ v₂ (fun _ => s) hR₂ hF₂
        (fun i j hij => (hd hij).mono (hsρ i) (hsρ j)) fun γ T' hγ hT' =>
          hL γ T' ((hL₂ γ T' hT').1 hγ) hT'
      have h8 := hpass _ (isInvariantStructure_leftMul hR₂) hP₂ _ hj0 fun i t w =>
        (fderiv_tubeStructure_leftMul hR₂ (hF₂ i) ((hF₂ i).norm_axis_lt t) (0, w)).trans
          (fderiv_tubeData_quadratic (hB' i _).contDiff (hB' i _).inner_right t 0 w)
      have hs4 : 0 < s / 4 := by linarith [hs.1]
      obtain ⟨s', ⟨e₃, he₃, α₃, v₃, hR₃, hF₃, hC₃, hfr₃, hpl, hL₃⟩, hP₃, hs'⟩ :=
        (h7.and ((htwo.eventually h8).and (Ioc_mem_nhdsGT hs4))).exists
      refine ⟨e₃, he₃, α₃, v₃, s', hR₃, ⟨hs'.1, by linarith [hs'.2, hs.2]⟩, hF₃,
        hP₃ _ (isInvariantStructure_leftMul hR₃) (hC₃.mono (by linarith) le_rfl),
        hC₂.trans hΨ hd (isInvariantStructure_leftMul hR₂) (isInvariantStructure_leftMul hR₃)
          (by linarith [hs'.2, hs.2, hs₀.2]) (fun _ => hδρ) (hC₃.mono hDC₂ le_rfl), ?_, fun i => ?_,
        fun γ T' hT' => (hL₃ γ T' hT').trans (hL₂ γ T' hT')⟩
      · have h9 := hfr₂.trans hΨ hd he₂ hR₃ (by linarith [hs'.1]) (by linarith [hs'.2, hs.2, hs₀.2])
          (fun _ => hδρ.le) hfr₃
        rwa [Nat.cast_succ, add_one_mul, ← add_assoc]
      · exact (hG₂ i).of_eq hrD.le (fun p hp => hG'0 i p (hp.trans_le hs.2)) (hpl i) fun p hp hp' =>
          hC₃.tubeStructure_eq hΨ hd (fun _ => by linarith [hs'.2, hs.2, hs₀.2])
            (by linarith [hs'.2]) (hp'.trans hrρ)
  obtain ⟨e', he', α', v', s, hR, hs, hF, hP', ⟨η', hC⟩, hfr, hG'', hL'⟩ := key (N + 1) le_rfl
  refine ⟨e', he', α', v', s, hR, by linarith [hs.2, hs₀.2], fun i => ?_, hP',
    ⟨hC.eq_of_notMem, hC.eq_zero, fun i p hp => (hC.norm_fderiv_le i p hp).trans (by linarith),
      fun i p w hp => ?_⟩, hfr, fun i => ⟨G' i, (hG'' i).mono le_rfl (by linarith), fun p =>
        (hGG' i p).trans (min_le_right _ _)⟩, hL'⟩
  · have h7 := hF i
    rwa [div_self (by positivity)] at h7
  · have h7 := hself.norm_fderiv_le i (p.1, 0) (by simpa using hδ0)
    refine (_root_.norm_sub_le _ _).trans ((add_le_add ((norm_snd_snd_le _ w).trans
      (mul_le_mul_of_nonneg_right (hC.norm_fderiv_le i p hp) (norm_nonneg w)))
        ((norm_snd_snd_le _ w).trans (mul_le_mul_of_nonneg_right h7 (norm_nonneg w)))).trans_eq ?_)
    ring

end EmbeddedContact.Flat
