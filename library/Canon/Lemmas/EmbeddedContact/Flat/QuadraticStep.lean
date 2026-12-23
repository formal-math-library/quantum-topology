/-
One step towards the normal form of the Reeb flow, with bounds.
-/
import Canon.Lemmas.EmbeddedContact.Flat.NarrowTubes
import Canon.Lemmas.EmbeddedContact.Flat.StepStructure

/-!
# One step towards the normal form, with bounds

Let the Reeb flow near finitely many closed orbits be linear.  In narrow tubes it can be replaced by
a nearby linear flow, and the frame and the almost complex structure change there with bounds that
do not depend on the width of the tubes.

## Main results

* `EmbeddedContact.Flat.exists_forall_eventually_exists_isFramedTube`: the step.
-/

open Complex Filter Topology Set Manifold3 SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The function of a framed tube may be changed outside a thinner tube. -/
theorem IsFramedTube.congr {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {T ρ r : ℝ} {Ψ : ℝ × ℂ → M}
    {H K : ℝ × ℂ → ℝ} (h : IsFramedTube e α T ρ Ψ H) (hK : ContDiff ℝ ∞ K)
    (hKp : ∀ t z, K (t + T, z) = K (t, z)) (hr : 0 < r) (hrρ : r ≤ ρ)
    (heq : ∀ p : ℝ × ℂ, ‖p.2‖ < r → K p = H p) : IsFramedTube e α T r Ψ K where
  toIsContactTube := (h.toIsContactTube.mono hr hrρ).congr hK hKp heq
  frame_zero p hp := by
    have h1 : K =ᶠ[𝓝 p] H := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
        using heq q hq
    rw [h.frame_zero p (hp.trans_le hrρ), reebField_eq h.contDiff, reebField_eq hK, h1.fderiv_eq,
      heq p hp]
  frame_one p hp := h.frame_one p (hp.trans_le hrρ)
  frame_two p hp := h.frame_two p (hp.trans_le hrρ)

variable {ι : Type*} [Finite ι] {T : ι → ℝ} {Ψ : ι → ℝ × ℂ → M}

/-- **One step towards the normal form, with bounds.** -/
theorem exists_forall_eventually_exists_isFramedTube [T2Space M] (hT : ∀ i, 0 < T i)
    {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (h : ∀ i τ, IsNondegenerateLoop (T i) fun t => B i (τ, t)) (L : ℝ) :
    ∃ C, ∀ η > 0, ∃ κ > 0, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, |τ' - τ| ≤ κ →
      ∀ (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
        (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v : M → Fin 3 → ℝ) (ρ : ι → ℝ),
      IsReebFrame o he α v →
      (∀ i, IsFramedTube e α (T i) (ρ i) (Ψ i) (quadratic fun t => B i (τ, t))) →
      (Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j})) →
      (∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0)) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
        (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
        (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v' : M → Fin 3 → ℝ),
        IsReebFrame o he' α' v' ∧
        (∀ i, IsFramedTube e' α' (T i) δ (Ψ i) (quadratic fun t => B i (τ', t))) ∧
        IsTubeChange Ψ C η (2 * δ) (leftMul he v) (leftMul he' v') ∧
        IsFrameChange Ψ C (2 * δ) e e' α α' v v' ∧
        (∀ i (p : ℝ × ℂ) w, ‖p.2‖ < ρ i →
          tubeStructure (leftMul he' v') (Ψ i) p (0, 0, w) = (0, 0, I * w)) ∧
        ∀ γ T', T' < L → (IsReebOrbit α' γ T' ↔ IsReebOrbit α γ T') := by
  obtain ⟨κ₀, hκ₀, h1⟩ := exists_pos_eventually_exists_isReebFrame (o := o) (Ψ := Ψ) hT hB h L
  obtain ⟨C, hC⟩ := exists_forall_isTubeChange (o := o) (Ψ := Ψ) hT hB h
  refine ⟨C, fun η hη => ?_⟩
  obtain ⟨κ, hκ, h2⟩ := hC η hη
  refine ⟨min κ₀ κ, lt_min hκ₀ hκ, fun τ hτ τ' hτ' hττ' e he α v ρ hR hΨ hd hL => ?_⟩
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, 2 * δ < ρ i := eventually_all.2 fun i =>
    eventually_lt_of_eq_zero (by fun_prop) (by simp) (hΨ i).radius_pos
  filter_upwards [h1 τ hτ τ' hτ' (hττ'.trans (min_le_left _ _)) e he α v ρ hR hΨ hd hL,
    h2 τ hτ τ' hτ' (hττ'.trans (min_le_right _ _)), h3, self_mem_nhdsWithin]
    with δ ⟨e', he', α', v', hR', hΨ', hoff, hL'⟩ h4 hδ (hδ0 : 0 < δ)
  obtain ⟨h5, h6⟩ := h4 e e' he he' α α' v v' ρ hR hR' hδ hΨ hΨ' hoff
  refine ⟨e', he', α', v', hR', fun i => (hΨ' i).congr (contDiff_quadratic (h i τ').contDiff)
    (fun t z => ?_) hδ0 (by linarith [hδ i]) fun p hp => (narrowed_eq_of_norm_le hδ0 hp.le).symm,
    h5, h6, fun i p w hp => ?_, hL'⟩
  · simp only [quadratic, (h i τ').periodic t]
  · rw [tubeStructure_leftMul hR' (hΨ' i) hp]
    simp

end EmbeddedContact.Flat
