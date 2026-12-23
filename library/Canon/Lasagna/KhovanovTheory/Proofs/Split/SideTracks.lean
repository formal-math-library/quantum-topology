/-
Composites, reverses and translates of tracks.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.TrackEnds
import Canon.Lemmas.Knot.Cobordism.TranslationTrack
import Canon.Lemmas.Knot.OrientedSkeinTriple
import Canon.Lemmas.Lasagna.GlTwo.TrackFacts

/-!
# Composites, reverses and translates of tracks

A track seen backwards is a track, and so are two tracks one after the other.  A track can be
followed at a translated place: the link first slides by a vector and then moves as before, so
that it never leaves the points swept by the slide and the translated points of the track.

## Main results

* `Knot.LinkCobordism.IsTrack.stack`, `Knot.LinkCobordism.IsTrack.reverse`;
* `Knot.LinkCobordism.IsTrack.exists_translate`.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Knot.LinkCobordism.IsTrack

variable {a b c : ℕ} {A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a}
  {B B' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b} {C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c}
  {S : LinkCobordism A B}

/-- A track followed by a track is a track. -/
theorem stack (hS : S.IsTrack) {T : LinkCobordism B C} (hT : T.IsTrack) :
    (S.stack T).IsTrack := by
  obtain ⟨e, f, hf⟩ := hS.exists_isotopy
  obtain ⟨e', g, hg⟩ := hT.exists_isotopy
  subst e e'
  exact ⟨_, f.trans g, Lasagna.GlTwo.isTrackOf_stack hf hg⟩

/-- A track seen backwards is a track. -/
theorem reverse (hS : S.IsTrack) : S.reverse.IsTrack := by
  obtain ⟨e, f, hf⟩ := hS.exists_isotopy
  subst e
  obtain ⟨σ, θ, hθ⟩ := Link.IsReparametrization.symm f.isReparametrization'
  let g : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b := fun t =>
    ((f.toFun (1 - t)).reindex σ).reparam θ (fun i => (hθ i).1) (fun i => (hθ i).2.1)
      fun i => (hθ i).2.2.1
  have hg : ∀ t, (g t).carrier = (f.toFun (1 - t)).carrier := fun t =>
    (Link.carrier_reparam _ _ _ _ _).trans (Link.carrier_reindex _ _)
  obtain ⟨ε, hε, h0⟩ := f.start'
  obtain ⟨ε', hε', h1⟩ := f.finish'
  refine ⟨A, ⟨g, fun i => ?_, ⟨ε', hε', fun t ht => ?_⟩, ⟨ε, hε, fun t ht => ?_⟩, σ, θ,
    fun i => ⟨(hθ i).1, (hθ i).2.1, (hθ i).2.2.1, fun t => ?_⟩⟩, ⟨Equiv.refl _, fun _ _ => rfl⟩,
    fun t x => ?_⟩
  · refine Link.contMDiff_prod_iff_contDiff.2 ?_
    exact (f.contDiff_apply (σ i)).comp
      ((contDiff_const.sub contDiff_fst).prodMk ((hθ i).1.comp contDiff_snd))
  · ext1 i s
    show f.toFun (1 - t) (σ i) (θ i s) = _
    rw [h1 _ (by linarith), (hθ i).2.2.2 s]
  · ext1 i s
    show f.toFun (1 - t) (σ i) (θ i s) = f.toFun (1 - 1) (σ i) (θ i s)
    rw [h0 _ (by linarith), h0 _ (by linarith)]
  · show f.toFun (1 - 1) (σ i) (θ i t) = _
    rw [h0 _ (by linarith)]
  · show (x, t) ∈ S.reverse.carrier ↔ x ∈ (g t).carrier
    rw [mem_reverse_carrier, hf.2, hg]

/-- **A track followed at a translated place.**  From the first link there is a track to the
translate of the last one that sweeps only translates of the first link by `r • v`, `0 ≤ r ≤ 1`,
and points of the given track translated by `v`. -/
theorem exists_translate (hS : S.IsTrack) (v : EuclideanSpace ℝ (Fin 3))
    (hB' : ∀ i s, B' i s = B i s + v) :
    ∃ T : LinkCobordism A B', T.IsTrack ∧ ∀ p ∈ T.carrier,
      (∃ r ∈ Icc (0 : ℝ) 1, p.1 - r • v ∈ A.carrier) ∨ ∃ t, (p.1 - v, t) ∈ S.carrier := by
  obtain ⟨e, f, hf⟩ := hS.exists_isotopy
  subst e
  obtain ⟨ε, hε, h0⟩ := f.start'
  let ρ : ℝ → ℝ := fun t => smoothTransition (6 * t - 1)
  let τ : ℝ → ℝ := fun t => smoothTransition (3 * t - 3 / 2)
  have hρ : ContDiff ℝ ∞ ρ := smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hτ : ContDiff ℝ ∞ τ := smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hρ1 : ∀ t, 1 / 3 ≤ t → ρ t = 1 := fun t ht => smoothTransition.one_of_one_le (by linarith)
  have hτ0 : ∀ t, t ≤ 1 / 2 → τ t = 0 := fun t ht =>
    smoothTransition.zero_of_nonpos (by linarith)
  have hτ1 : ∀ t, 5 / 6 ≤ t → τ t = 1 := fun t ht => smoothTransition.one_of_one_le (by linarith)
  let g : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b := fun t =>
    (f.toFun (τ t)).translate (ρ t • v)
  obtain ⟨σ, θ, hθ⟩ := f.isReparametrization'
  let G : A.Isotopy B' :=
    ⟨g, fun i => Link.contMDiff_prod_iff_contDiff.2
      (((f.contDiff_apply i).comp ((hτ.comp contDiff_fst).prodMk contDiff_snd)).add
        ((hρ.comp contDiff_fst).smul contDiff_const)),
      ⟨1 / 6, by norm_num, fun t ht => Link.ext fun i s => by
        show f.toFun (τ t) i s + smoothTransition (6 * t - 1) • v = A i s
        rw [hτ0 t (by linarith), h0 0 hε, smoothTransition.zero_of_nonpos (by linarith),
          zero_smul, add_zero]⟩,
      ⟨1 / 6, by norm_num, fun t ht => Link.ext fun i s => by
        show f.toFun (τ t) i s + ρ t • v = f.toFun (τ 1) i s + ρ 1 • v
        rw [hτ1 t (by linarith), hτ1 1 (by norm_num), hρ1 t (by linarith), hρ1 1 (by norm_num)]⟩,
      σ, θ, fun i => ⟨(hθ i).1, (hθ i).2.1, (hθ i).2.2.1, fun t => by
        show f.toFun (τ 1) i t + ρ 1 • v = _
        rw [hτ1 1 (by norm_num), hρ1 1 (by norm_num), one_smul, hB', (hθ i).2.2.2 t]⟩⟩
  refine ⟨G.track (Equiv.refl _) fun _ _ => rfl, ⟨_, G, G.isTrackOf_track _ _⟩, fun p hp => ?_⟩
  have hp' : p.1 - ρ p.2 • v ∈ (f.toFun (τ p.2)).carrier :=
    (Link.mem_carrier_translate _ _ _).1 hp
  rcases le_total p.2 (1 / 2) with h | h
  · refine .inl ⟨ρ p.2, ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, ?_⟩
    rwa [hτ0 _ h, h0 0 hε] at hp'
  · refine .inr ⟨τ p.2, (hf.2 _ _).2 ?_⟩
    rwa [hρ1 _ (by linarith), one_smul] at hp'

end Knot.LinkCobordism.IsTrack

end
