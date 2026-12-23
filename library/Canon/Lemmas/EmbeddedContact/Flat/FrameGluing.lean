/-
Frames that are changed in tubes.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameCoordinates

/-!
# Gluing frames in tubes

Let two contact forms differ only in disjoint tubes, and let an orthonormal frame of the second form
be given in the tubes, which is a given frame of the first form near their boundary.  Then there is
a frame of the second form on the manifold.

## Main results

* `EmbeddedContact.Flat.exists_contMDiff_of_forall_periodic`: functions on disjoint tubes.
* `EmbeddedContact.Flat.exists_isReebFrame_of_isTubeFrame`: frames that are changed in tubes.
-/

open Filter Manifold3 Matrix SeibergWitten.VortexSurface Set Topology
open EmbeddedContact.Ends (modelDeriv)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}
  {ι : Type*} [Finite ι] {T : ι → ℝ} {Ψ : ι → ℝ × ℂ → M}

/-- Periodic functions on disjoint tubes that vanish far from the axes are functions on the
manifold. -/
theorem exists_contMDiff_of_forall_periodic [T2Space M] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {s ρ : ℝ} (hT : ∀ i, 0 < T i) (hs : s < ρ)
    (hΨ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (Ψ i) {p | ‖p.2‖ < ρ})
    (hb : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ s →
      Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) p))
    (hi : ∀ i, ∀ p q : ℝ × ℂ, ‖p.2‖ < ρ → ‖q.2‖ < ρ →
      (Ψ i p = Ψ i q ↔ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k * T i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ}) (Ψ j '' {p | ‖p.2‖ < ρ}))
    {g : ι → ℝ × ℂ → V} (hg : ∀ i, ContDiffOn ℝ ∞ (g i) {p | ‖p.2‖ < ρ})
    (hp : ∀ i t z, ‖z‖ < s → g i (t + T i, z) = g i (t, z))
    (h0 : ∀ i, ∀ p : ℝ × ℂ, s ≤ ‖p.2‖ → ‖p.2‖ < ρ → g i p = 0) :
    ∃ F : M → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ F ∧ (∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < ρ → F (Ψ i p) = g i p) ∧
      ∀ x, (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < s}) → F x = 0 := by
  classical
  have := Fintype.ofFinite ι
  let f (i : ι) (p : ℝ × ℂ) : V := if ‖p.2‖ < s then g i p else 0
  have hfg (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) : f i p = g i p := by
    rcases lt_or_ge ‖p.2‖ s with h | h
    · exact if_pos h
    · rw [h0 i p h hp]
      exact if_neg (not_lt.2 h)
  choose F hF hF' hF0 using fun i => exists_contMDiff_of_periodic (hT i) hs (hΨ i) (hb i) (hi i)
    ((hg i).congr (hfg i)) (fun t z => by
      change (if ‖z‖ < s then g i (t + T i, z) else 0) = if ‖z‖ < s then g i (t, z) else 0
      split_ifs with h
      · exact hp i t z h
      · rfl) fun p hp => if_neg (not_lt.2 hp.le)
  have hF0' (i : ι) (x : M) (hx : x ∉ Ψ i '' {p | ‖p.2‖ < s}) : F i x = 0 := by
    by_cases hx' : x ∈ Ψ i '' {p | ‖p.2‖ ≤ s}
    · obtain ⟨p, hp, rfl⟩ := hx'
      rw [hF' i p (lt_of_le_of_lt hp hs)]
      exact if_neg fun h => hx ⟨p, h, rfl⟩
    · exact hF0 i x hx'
  refine ⟨fun x => ∑ i, F i x, ContMDiff.sum fun i _ => hF i, fun i p hp => ?_, fun x hx =>
    Finset.sum_eq_zero fun i _ => hF0' i x (hx i)⟩
  beta_reduce
  rw [Finset.sum_eq_single i, hF' i p hp, hfg i p hp]
  · rintro j - hj
    refine hF0' j _ ?_
    rintro ⟨q, hq, hq'⟩
    exact (hd hj).le_bot ⟨⟨q, lt_trans hq hs, hq'⟩, p, hp, rfl⟩
  · exact fun h => absurd (Finset.mem_univ i) h

/-- **Frames can be changed in tubes.** -/
theorem exists_isReebFrame_of_isTubeFrame [T2Space M] (h : IsReebFrame o he α v)
    (hα' : IsContactForm o α') (hT : ∀ i, 0 < T i) {s ρ : ℝ} {K : ι → ℝ × ℂ → ℝ} (hs : s < ρ)
    (hΨ : ∀ i, IsContactTube α' (T i) ρ (Ψ i) (K i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ}) (Ψ j '' {p | ‖p.2‖ < ρ}))
    (heq : ∀ x, (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ ≤ s}) → α' x = α x)
    {e₀ E : ι → ℝ × ℂ → Fin 3 → ℝ × ℂ} {V : ι → ℝ × ℂ → Fin 3 → ℝ}
    (he₀ : ∀ i, ContDiff ℝ ∞ (e₀ i)) (he₀p : ∀ i t z, e₀ i (t + T i, z) = e₀ i (t, z))
    (he₀' : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < ρ → Function.Bijective (modelDeriv (Ψ i) p) ∧
      ∀ k, e k (Ψ i p) = modelDeriv (Ψ i) p (e₀ i p k))
    (hE : ∀ i, IsTubeFrame ρ (K i) (E i) (V i))
    (hEp : ∀ i t z, E i (t + T i, z) = E i (t, z) ∧ V i (t + T i, z) = V i (t, z))
    (hEe : ∀ i, ∀ p : ℝ × ℂ, s ≤ ‖p.2‖ → ‖p.2‖ < ρ → E i p = e₀ i p ∧ V i p = v (Ψ i p)) :
    ∃ (e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) (v' : M → Fin 3 → ℝ),
      IsReebFrame o he' α' v' ∧
      (∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < ρ → v' (Ψ i p) = V i p ∧
        ∀ k, e' k (Ψ i p) = modelDeriv (Ψ i) p (E i p k)) ∧
      ∀ x, (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < s}) → v' x = v x ∧ ∀ k, e' k x = e k x := by
  have hopen : IsOpen {q : ℝ × ℂ | ‖q.2‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
  let g (i : ι) (p : ℝ × ℂ) : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    (fun k => (frameSum (e₀ i p)).inverse (E i p k - e₀ i p k), V i p - v (Ψ i p))
  have hinv (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) : (frameSum (e₀ i p)).IsInvertible :=
    isInvertible_frameSum he (he₀' i p hp).2
  have hΨs (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) : ContDiffAt ℝ ∞ (fun q => v (Ψ i q)) p :=
    contMDiffAt_iff_contDiffAt.1 (h.contMDiff.contMDiffAt.comp p ((hΨ i).contMDiffAt hp))
  have hg (i : ι) : ContDiffOn ℝ ∞ (g i) {p | ‖p.2‖ < ρ} := fun p hp => by
    refine ((contDiffAt_pi.2 fun k => ?_).prodMk
      (((hE i).contDiffAt p hp).2.sub (hΨs i p hp))).contDiffWithinAt
    have h1 := ((hinv i p hp).contDiffAt_map_inverse (n := ∞)).comp p
      (contDiff_frameSum.comp (he₀ i)).contDiffAt
    exact h1.clm_apply ((contDiffAt_pi.1 ((hE i).contDiffAt p hp).1 k).sub
      (contDiff_pi.1 (he₀ i) k).contDiffAt)
  have hgp (i : ι) (t : ℝ) (z : ℂ) (hz : ‖z‖ < s) : g i (t + T i, z) = g i (t, z) := by
    have h3 : Ψ i (t + T i, z) = Ψ i (t, z) := (((hΨ i).eq_iff (t, z) (t + T i, z) (hz.trans hs)
      (hz.trans hs)).2 ⟨rfl, 1, by simp⟩).symm
    simp only [g, he₀p, hEp, h3]
  have hg0 (i : ι) (p : ℝ × ℂ) (hp : s ≤ ‖p.2‖) (hp' : ‖p.2‖ < ρ) : g i p = 0 := by
    obtain ⟨h1, h2⟩ := hEe i p hp hp'
    simp only [g, h1, h2, sub_self, map_zero]
    rfl
  obtain ⟨F, hF, hFΨ, hF0⟩ := exists_contMDiff_of_forall_periodic hT hs
    (fun i => (hΨ i).contMDiffOn) (fun i p hp => (he₀' i p (hp.trans_lt hs)).1)
    (fun i => (hΨ i).eq_iff) hd hg hgp hg0
  let e' (k : Fin 3) : (x : M) → TangentSpace (𝓡 3) x := e k + fun x => ∑ j, (F x).1 k j • e j x
  let v' (x : M) : Fin 3 → ℝ := v x + (F x).2
  have hs' (k : Fin 3) : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, e' k x⟩ : TangentBundle (𝓡 3) M) := by
    refine (contMDiffOn_univ.1 (he.contMDiffOn k)).add_section (ContMDiff.sum_section fun j _ =>
      ContMDiff.smul_section ?_ (contMDiffOn_univ.1 (he.contMDiffOn j)))
    exact (contDiff_apply_apply ℝ ℝ k j).comp_contMDiff (contDiff_fst.comp_contMDiff hF)
  have hv' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v' :=
    h.contMDiff.add (contDiff_snd.comp_contMDiff hF)
  have hv'Ψ (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) : v' (Ψ i p) = V i p := by
    simp only [v', hFΨ i p hp, g, add_sub_cancel]
  have he'Ψ (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) (k : Fin 3) :
      e' k (Ψ i p) = modelDeriv (Ψ i) p (E i p k) := by
    have h1 : E i p k = e₀ i p k + frameSum (e₀ i p) ((F (Ψ i p)).1 k) := by
      rw [hFΨ i p hp]
      change _ = _ + frameSum (e₀ i p) ((frameSum (e₀ i p)).inverse (E i p k - e₀ i p k))
      rw [(hinv i p hp).self_apply_inverse, add_sub_cancel]
    rw [h1, map_add, ← (he₀' i p hp).2, frameSum_apply, map_sum]
    refine congrArg (e k (Ψ i p) + ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smul, ← (he₀' i p hp).2]
    rfl
  have hoff (x : M) (hx : ∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < s}) : v' x = v x ∧ ∀ k, e' k x = e k x := by
    have h1 := hF0 x hx
    refine ⟨by simp only [v', h1, Prod.snd_zero, add_zero], fun k => ?_⟩
    refine (congrArg (e k x + ·) (Finset.sum_eq_zero fun j _ => ?_)).trans (add_zero _)
    rw [h1]
    exact zero_smul ℝ (e j x)
  have hsum (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) (c : Fin 3 → ℝ) :
      modelDeriv (Ψ i) p (frameSum (E i p) c) = ∑ k, c k • e' k (Ψ i p) := by
    rw [frameSum_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, he'Ψ i p hp]
      rfl
  have hcase (x : M) : (∃ i p, ‖p.2‖ < ρ ∧ Ψ i p = x) ∨ (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < s}) ∧
      ∀ᶠ y in 𝓝 x, α' y = α y := by
    by_cases hx : ∃ i, x ∈ Ψ i '' {p | ‖p.2‖ ≤ s}
    · obtain ⟨i, p, hp, rfl⟩ := hx
      exact .inl ⟨i, p, lt_of_le_of_lt hp hs, rfl⟩
    · have hx' := not_exists.1 hx
      refine .inr ⟨fun i ⟨p, hp, hpx⟩ => hx' i ⟨p, (le_of_lt hp : ‖p.2‖ ≤ s), hpx⟩, ?_⟩
      have h2 (i : ι) : ∀ᶠ y in 𝓝 x, y ∉ Ψ i '' {p | ‖p.2‖ ≤ s} :=
        ((hΨ i).isClosed_image (hT i) hs).isOpen_compl.mem_nhds (hx' i)
      filter_upwards [eventually_all.2 h2] with y hy using heq y hy
  have h0 (x : M) : v' x ⬝ᵥ v' x = 1 := by
    rcases hcase x with ⟨i, p, hp, rfl⟩ | ⟨hx, -⟩
    · rw [hv'Ψ i p hp, (hE i).dotProduct_self p hp]
    · rw [(hoff x hx).1, h.dotProduct_self]
  have h1 (x : M) : α' x (fun _ => ∑ k, v' x k • e' k x) = 1 := by
    rcases hcase x with ⟨i, p, hp, rfl⟩ | ⟨hx, hx'⟩
    · have h2 : 1 - K i p + ⟪p.2, gradient (fun w => K i (p.1, w)) p.2⟫ / 2 ≠ 0 := fun h3 =>
        (hE i).reebField_ne_zero hp (by
          rw [reebField, h3, _root_.inv_zero, zero_smul, Prod.fst_zero])
      rw [hv'Ψ i p hp, ← hsum i p hp, (hE i).frameSum_eq p hp]
      exact ((hΨ i).isReebVector hp rfl h2).1
    · simp only [(hoff x hx).1, (hoff x hx).2, hx'.self_of_nhds]
      exact h.form_apply x
  have h2 (x : M) (a b : Fin 3) : Manifold.extDeriv (𝓡 3) α' x ![e' a x, e' b x] =
      v' x ⬝ᵥ (Pi.single a 1 ⨯₃ Pi.single b 1) := by
    rcases hcase x with ⟨i, p, hp, rfl⟩ | ⟨hx, hx'⟩
    · have h3 (c : Fin 3) : frameSum (E i p) (Pi.single c 1) = E i p c := by
        simp [frameSum_apply, Pi.single_apply]
      have h4 := (hE i).tubeArea_apply p hp (Pi.single a 1) (Pi.single b 1)
      rw [h3, h3, tubeArea_apply] at h4
      rw [he'Ψ i p hp, he'Ψ i p hp, hv'Ψ i p hp]
      exact ((hΨ i).extDeriv_apply hp (hα'.1.differentiableWithinAt _) _ _).trans h4
    · rw [(hoff x hx).1, (hoff x hx).2, (hoff x hx).2, Manifold.extDeriv_congr_of_eventuallyEq hx']
      have h3 := h.extDeriv_apply x (Pi.single a 1) (Pi.single b 1)
      simpa [Pi.single_apply] using h3
  obtain ⟨he'', hR⟩ := exists_isReebFrame_of_extDeriv hα' hs' hv' h0 h1 h2
  exact ⟨e', he'', v', hR, fun i p hp => ⟨hv'Ψ i p hp, he'Ψ i p hp⟩, hoff⟩

end EmbeddedContact.Flat
