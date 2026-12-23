/-
From a nondegenerate contact form to one that is flat near its short closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.LinearTubes
import Canon.Lemmas.EmbeddedContact.Flat.Loop
import Canon.Lemmas.EmbeddedContact.Flat.NormalDiscs
import Canon.Lemmas.EmbeddedContact.Flat.NormalPath
import Canon.Lemmas.EmbeddedContact.Flat.Steps
import Canon.Lemmas.EmbeddedContact.Flat.TurnedTubes
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# From a nondegenerate contact form to a flat structure

The Reeb flow of a nondegenerate contact form can be changed in thin tubes about its short closed
orbits until it is there linear and in normal form, and the metric is flat.  The almost complex
structure changes little in each step.

## Main results

* `EmbeddedContact.Flat.exists_isFlatBelow_of_forall_eventually`: the flat structure.
-/

open Complex Filter Topology Set Manifold3 FarFloer.Taubes
open SeibergWitten SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}

/-- **From a nondegenerate contact form to a flat structure.** A property of almost complex
structures that passes to all small changes in thin tubes about the short closed orbits passes to a
structure that is flat near these orbits. -/
theorem exists_isFlatBelow_of_forall_eventually [T2Space M] [CompactSpace M]
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (h : IsReebFrame o he α v)
    (hX : leftMul he v = complexStructure α J) (L : ℝ) :
    ∃ (n : ℕ) (T ρ : Fin n → ℝ) (Ψ : Fin n → ℝ × ℂ → M) (H : Fin n → ℝ × ℂ → ℝ)
      (B : Fin n → ℝ × ℝ → ℂ →L[ℝ] ℂ) (r C : ℝ) (K : ℝ × M → ℍ[ℝ])
      (G : Fin n → ℝ × ℂ → ℝ × ℝ × ℂ), 0 < r ∧
      (∀ i, HasNormalDiscs (tubeStructure (leftMul he v) (Ψ i)) (T i) r C (G i)) ∧
      (∀ i, IsReebOrbit α (fun t => Ψ i (t, 0)) (T i) ∧ T i < L ∧
        IsContactTube α (T i) (ρ i) (Ψ i) (H i) ∧ ContDiff ℝ ∞ (B i) ∧
        (∀ t, B i (0, t) = hessian (H i) t) ∧ ∀ τ, IsNondegenerateLoop (T i) fun t => B i (τ, t)) ∧
      (Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j})) ∧
      (∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0)) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ K ∧ (∀ p, ‖K p‖ = 1) ∧ (∀ x, K (0, x) = 1) ∧
      (∀ i t, turnedFrame (fun x => K (1, x)) e 0 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (1, 0) ∧
        turnedFrame (fun x => K (1, x)) e 1 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, 1) ∧
        turnedFrame (fun x => K (1, x)) e 2 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, I)) ∧
      ∀ η > 0, ∃ C', ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ P : (M → ℝ × Space →L[ℝ] ℝ × Space) → Prop,
        P (leftMul he v) →
        (∀ X, IsInvariantStructure X → P X → ∀ τ ∈ Icc (0 : ℝ) 1,
          (∀ i t w, (fderiv ℝ (tubeStructure X (Ψ i)) (t, 0) (0, w) (0, 1, 0)).2.2 = B i (τ, t) w) →
          ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X', IsInvariantStructure X' → IsTubeChange Ψ C η s X X' → P X') →
        ∃ (e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
          (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
          (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v' : M → Fin 3 → ℝ)
          (S : Fin n → LinearTube e'), IsReebFrame o he' α' v' ∧ IsFlatBelow v' L S ∧
          (∀ i, (S i).toFun = Ψ i ∧ (S i).period = T i ∧
            ∀ t z, B i (1, t) z = (S i).rotation t * z - I * (S i).shear t * star z) ∧
          P (leftMul he' v') ∧ IsTubeChange Ψ C C δ (leftMul he v) (leftMul he' v') ∧
          IsFrameChange Ψ C' δ (turnedFrame (fun x => K (1, x)) e) e' α α'
            (fun x => imVec (star (K (1, x)) * imQ (v x) * K (1, x))) v' ∧
          (∀ i, ∃ G', HasNormalDiscs (tubeStructure (leftMul he' v') (Ψ i)) (T i) r C G' ∧
            ∀ p, ‖G' p - G i p‖ ≤ δ) ∧
          ∀ γ T', T' < L → (IsReebOrbit α' γ T' ↔ IsReebOrbit α γ T') := by
  have hα := h.isContactForm
  by_contra hgoal
  obtain ⟨n, T, ρ, Ψ, H, K, hρ, hΨ, hd, hL, hK, hK1, hK0, hKe⟩ := exists_turned_tubes hn hJ h hX L
  have hT (i : Fin n) : 0 < T i := (hΨ i).1.1
  obtain ⟨he₁, hR₁, hX₁⟩ := isReebFrame_turnedFrame h (g := fun x => K (1, x))
    (hK.comp (contMDiff_const.prodMk contMDiff_id)) fun x => hK1 (1, x)
  choose B hB hB' hB0 hB1 using fun i =>
    ((hΨ i).2.2.1.isNondegenerateLoop hα hn (hT i)).exists_path (hT i)
  choose r' hr' C' G hG using fun i => exists_hasNormalDiscs (isInvariantStructure_leftMul h) hα
    (hT i) (hΨ i).2.2.1 fun t a b w => by
      rw [hX]
      exact tubeStructure_axis hα (hΨ i).2.2.1 hJ (hΨ i).2.2.2 t (a, b, w)
  obtain ⟨r₀, hr₀, hr₀0 : 0 < r₀⟩ := ((eventually_all.2 fun i => Ioc_mem_nhdsGT (hr' i)).and
    self_mem_nhdsWithin).exists
  obtain ⟨C₀, hC₀⟩ := Finite.exists_le C'
  obtain ⟨r, hr, C, hC, h1⟩ := exists_isFramedTube_of_forall_eventually hn hJ hR₁ (hX₁.trans hX) hρ
    hT (fun i => (hΨ i).2.2.1) hd hKe (fun i t w => by
      rw [hX₁, hX]
      exact DFunLike.congr_fun (congrFun (normalTerm_tubeStructure hα hJ (hΨ i).2.2.1
        (hΨ i).2.2.2) t) w) hr₀0 (fun i => by
      rw [hX₁]
      exact (hG i).mono (hr₀ i).2 (hC₀ i)) hL hB hB0 hB'
  rw [hX₁] at h1
  refine hgoal ?_
  refine ⟨n, T, fun _ => ρ, Ψ, H, B, r, C, K, G, hr.1, fun i => (hG i).mono (hr.2.trans (hr₀ i).2)
    ((hC₀ i).trans hC), fun i => ⟨(hΨ i).1, (hΨ i).2.1, (hΨ i).2.2.1, hB i, hB0 i, hB' i⟩, hd, hL,
    hK, hK1, hK0, hKe, fun η hη => ?_⟩
  obtain ⟨C'', h2⟩ := h1 η hη
  refine ⟨C'', h2.mono fun δ h3 P hP hpass => ?_⟩
  obtain ⟨e', he', α', v', s, hR, hs, hF, hP', hXX', hfr, hG', hL'⟩ := h3 P hP hpass
  have hsρ (i : Fin n) : Ψ i '' {p | ‖p.2‖ < s} ⊆ Ψ i '' {p | ‖p.2‖ < ρ} :=
    image_mono fun p (hp : ‖p.2‖ < s) => hp.trans_le hs
  obtain ⟨S, hS, hSΨ⟩ := exists_isFlatBelow hR hT hF (fun i j hij => (hd hij).mono (hsρ i) (hsρ j))
    (fun i => hB' i 1) hB1 fun γ T' hγ hT' => hL γ T' ((hL' γ T' hT').1 hγ) hT'
  exact ⟨e', he', α', v', S, hR, hS, fun i => ⟨(hSΨ i).1, (hSΨ i).2.1, (hSΨ i).2.2.2⟩, hP', hXX',
    hfr, hG', hL'⟩

end EmbeddedContact.Flat
