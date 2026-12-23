/-
Sequences of structures that are changed in thinner and thinner tubes about closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Charts
import Canon.Lemmas.EmbeddedContact.Nearby.ThinConvergence
import Canon.Lemmas.EmbeddedContact.Nearby.TubeAxis

/-!
# Sequences of thin changes

A contact form and an almost complex structure that are changed in thinner and thinner tubes about
closed orbits tend to the first ones, and near these orbits there are charts for all of them.

## Main result

* `EmbeddedContact.IsThinChange.isNearSequence`: the convergence and the charts.
-/

open Complex EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ι : Type*} [Finite ι] {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M}
  {H : ι → ℝ × ℂ → ℝ} {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {G : ι → ℝ × ℂ → ℝ × ℝ × ℂ} {L r C : ℝ}

/-- **Sequences of thin changes** tend to the first structure, and they have charts near the
orbits. -/
theorem IsThinChange.isNearSequence (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hΨγ : ∀ i, IsReebOrbit α (fun t => Ψ i (t, 0)) (T i) ∧ T i < L)
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (hB : ∀ i, ContDiff ℝ ∞ (B i) ∧ ∀ τ, IsNondegenerateLoop (T i) fun t => B i (τ, t))
    (hB0 : ∀ i t, B i (0, t) = hessian (H i) t) (hr : 0 < r)
    (hG : ∀ i, HasNormalDiscs (tubeStructure (complexStructure α J) (Ψ i)) (T i) r C (G i))
    {δ : ℕ → ℝ} (hδ0 : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space}
    (h : ∀ n, IsThinChange o α J L T Ψ B G r C (δ n) (α' n) (X' n)) :
    ∃ n₀ : ℕ, IsNearSequence o α J L (fun n => α' (n + n₀)) (fun n => X' (n + n₀)) ∧ ∀ i,
      HasCharts α J (fun n => α' (n + n₀)) (fun n => X' (n + n₀)) (range fun t => Ψ i (t, 0)) := by
  have hT (i : ι) : 0 < T i := (hΨγ i).1.1
  have hX := isTamedStructure_complexStructure hα hJ
  -- the derivatives of all structures are bounded in tubes of one radius
  obtain ⟨C', δ₀, hδ₀, hC'⟩ := exists_isTubeChange_self hα hJ hT hΨ
  obtain ⟨ε, ⟨hεδ₀, hερ⟩, hε : 0 < ε⟩ := (((eventually_le_nhds hδ₀).and (eventually_all.2 fun i =>
    eventually_lt_nhds (hΨ i).radius_pos)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin |>.exists (f := 𝓝[>] (0 : ℝ))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hδ.eventually (eventually_le_nhds hε))
  have hself : IsTubeChange Ψ (max C C') (2 * C') ε (complexStructure α J) (complexStructure α J) :=
    { hC' ε hεδ₀ with
      norm_fderiv_le := fun i p hp =>
        ((hC' ε hεδ₀).norm_fderiv_le i p hp).trans (le_max_right _ _) }
  have hthin (n : ℕ) : ∃ η, IsTubeChange Ψ (max C C') η ε (complexStructure α J) (X' (n + n₀)) :=
    hself.trans hΨ hd hX.toIsInvariantStructure (h _).isTamedStructure.1 (hn₀ _ (n₀.le_add_left n))
      hερ { (h (n + n₀)).toIsTubeChange with
        norm_fderiv_le := fun i p hp =>
          ((h (n + n₀)).norm_fderiv_le i p hp).trans (le_max_left _ _) }
  have hs : IsNearSequence o α J L (fun n => α' (n + n₀)) (fun n => X' (n + n₀)) :=
    { toTendstoStructure := tendstoStructure_of_isThinChange hα hJ hT hΨ (fun n => hδ0 (n + n₀))
        (hδ.comp (tendsto_add_atTop_nat n₀)) fun n => h (n + n₀)
      isContactForm := fun n => (h (n + n₀)).isContactForm
      isTamedStructure := fun n => (h (n + n₀)).isTamedStructure
      isReebOrbit_iff := fun n => (h (n + n₀)).isReebOrbit_iff }
  refine ⟨n₀, hs, fun i => ?_⟩
  have hdiscs {X : M → ℝ × Space →L[ℝ] ℝ × Space} {G : ℝ × ℂ → ℝ × ℝ × ℂ}
      (h : HasNormalDiscs (tubeStructure X (Ψ i)) (T i) r C G) :
      HasNormalDiscs (tubeStructure X (Ψ i)) (T i) (min r ε) (max C C') G :=
    { h with
      norm_le := fun p hp => (h.norm_le p (hp.trans_le (min_le_left _ _))).trans (le_max_left _ _)
      apply_fderiv := fun p w hp => h.apply_fderiv p w (hp.trans_le (min_le_left _ _)) }
  -- the structure on the axis
  have hΨJ (t : ℝ) (w : ℂ) : J (Ψ i (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, I * w) := by
    have h1 := (hG i).apply_fderiv (t, 0) w (by simpa using hr)
    rw [(hG i).fderiv_zero, (hG i).fderiv_zero, (hG i).apply_zero] at h1
    have h2 : complexStructure α J (Ψ i (t, 0)) (tubeDeriv 1 (Ψ i) (t, 0) (0, 0, w)) =
        tubeDeriv 1 (Ψ i) (t, 0) (0, 0, I * w) :=
      (isInvertible_tubeDeriv_axis hα (hΨ i) t).inverse_apply_eq.1 h1
    rw [tubeDeriv_apply, tubeDeriv_apply, mul_zero] at h2
    exact ((congrArg (· + _) (zero_smul ℝ _)).trans (zero_add _)).symm.trans (congrArg Prod.snd h2)
  have h0 (t a b : ℝ) (w : ℂ) := tubeStructure_axis hα (hΨ i) hJ hΨJ t (a, b, w)
  choose G' hG' hGδ using fun n => (h (n + n₀)).exists_hasNormalDiscs i
  refine hs.hasCharts hα hJ (hΨ i) (hΨγ i).1 (hΨγ i).2 (hB i).1 (hB i).2 (lt_min hr hε)
    (hδ.comp (tendsto_add_atTop_nat n₀)) (hdiscs (hG i)) (fun n => ⟨hdiscs (hG' n), hGδ n⟩) ?_
  rintro _ (rfl | ⟨n, rfl⟩)
  · refine ⟨h0, fun p hp => hself.norm_fderiv_le i p (hp.trans_le (min_le_right _ _)), 0,
      fun t w => ?_⟩
    rw [hB0, ← normalTerm_tubeStructure hα hJ (hΨ i) hΨJ]
    rfl
  · obtain ⟨η, h1⟩ := hthin n
    refine ⟨fun t a b w => Eq.trans ?_ (h0 t a b w), fun p hp =>
      h1.norm_fderiv_le i p (hp.trans_le (min_le_right _ _)), (h (n + n₀)).exists_eq i⟩
    rw [tubeStructure, tubeStructure, ← h1.eq_zero i t]

end EmbeddedContact
