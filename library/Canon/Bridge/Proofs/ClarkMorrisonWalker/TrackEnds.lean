/-
The ends of tracks of isotopies, and their inverses.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.IsotopyTracks
import Canon.Bridge.Proofs.Knot.Movie.Exist.SameFrames
import Canon.ClarkMorrisonWalker.Presentation
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.PathTrack
import Canon.Lemmas.Knot.SphereCarrier

/-!
# The ends of tracks

A track is the track of an isotopy onto its last link: the orientation that it carries from the
first link fixes the directions at the top.  So it is a track in the slab.  A track followed by
itself seen backwards is the product up to isotopy, so it can be cancelled.

## Main results

* `Knot.LinkCobordism.IsTrackOf.isReparametrization`;
* `Knot.LinkCobordism.IsTrack.exists_isotopy`, `Knot.LinkCobordism.IsTrack.isTrack_toSlab`;
* `Knot.LinkCobordism.IsTrack.isotopicB_stack_reverse`;
* `Knot.LinkCobordism.IsTrack.exists_stack_isotopicB`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Real

namespace Knot.LinkCobordism

variable {n n' k : ℕ} {A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}
  {C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}

/-- The isotopy of a track arrives at a parametrisation of the last link in the directions of
that link. -/
theorem IsTrackOf.isReparametrization {m : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {S : LinkCobordism A B} {f : L.Isotopy L'} (hf : S.IsTrackOf f) :
    ∃ e : n' = m, (e ▸ B).IsReparametrization (f.toFun 1) := by
  obtain ⟨ε, hε, htop⟩ := S.top'
  obtain ⟨ε', hε', hfin⟩ := f.finish'
  have hcar : B.carrier = (f.toFun 2).carrier :=
    Set.ext fun x => ((htop 2 (by linarith)).1 x).symm.trans (hf.2 2 x)
  have e := Link.eq_of_carrier_eq _ _ hcar
  subst e
  refine ⟨rfl, ?_⟩
  obtain ⟨σ, hσ⟩ := B.exists_perm_range_subset_of_carrier_eq (f.toFun 1) (by
    rw [hcar, hfin 2 (by linarith)])
  have hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => f.toFun p.1 i p.2 := fun i =>
    Link.contMDiff_prod_iff_contDiff.1 (f.contMDiff' i)
  have h0 : ∀ t < 0, ∀ i, ∃ j, ∀ u, f.toFun t i u = A j u := fun t ht i => by
    obtain ⟨δ, hδ, he⟩ := f.start'
    obtain ⟨e, hA⟩ := hf.1
    exact ⟨e i, fun u => by rw [he t (by linarith), hA]⟩
  have key : ∀ i, ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ t, θ (t + 2 * π) = θ t + 2 * π) ∧ ∀ t, f.toFun 1 i t = B (σ i) (θ t) := by
    intro i
    obtain ⟨φ, hφ, hφe⟩ := Link.exists_contDiff_lift_of_range_subset (B.contDiff (σ i))
      (B.periodic (σ i)) (B.deriv_ne_zero (σ i)) (fun s t hst => (B.injective hst).2)
      ((f.toFun 1).contDiff i) (hσ i)
    have hchain : deriv (f.toFun 1 i) 0 = deriv φ 0 • deriv (B (σ i)) (φ 0) := by
      rw [show f.toFun 1 i = B (σ i) ∘ φ from funext hφe]
      exact (((B.contDiff (σ i)).differentiable (by simp) _).hasDerivAt.scomp 0
        (hφ.differentiable (by simp) 0).hasDerivAt).deriv
    have hpos := wedge_coframe_traceMap_pos_of_relabelled S hΦ hf.2 h0 i (0, 2)
    rw [Link.fderiv_traceMap_fst f.toFun (hΦ i), Link.fderiv_traceMap_snd f.toFun (hΦ i)] at hpos
    simp only [hfin 2 (by linarith), hchain] at hpos
    rw [hφe, (htop 2 (by linarith)).2] at hpos
    have hw : ∀ (v a : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
        wedge (collarCoframe v) (r • v, 0) (a, 1) = r * ‖v‖ ^ 2 := fun v a r => by
      simp [wedge, collarCoframe]
    rw [hw] at hpos
    exact Link.exists_reparam_of_range_subset (B.contDiff (σ i)) (B.periodic (σ i))
      (B.deriv_ne_zero (σ i)) (fun s t hst => (B.injective hst).2) ((f.toFun 1).contDiff i)
      ((f.toFun 1).periodic i) ((f.toFun 1).deriv_ne_zero i)
      (fun s t hst => ((f.toFun 1).injective hst).2) (hσ i)
      ⟨0, φ 0, hφe 0, deriv φ 0,
        (mul_pos_iff_of_pos_right (pow_pos (norm_pos_iff.2 (B.deriv_ne_zero _ _)) 2)).1 hpos,
        hchain⟩
  choose θ hθ using key
  exact ⟨σ, θ, hθ⟩

/-- A track is the track of an isotopy onto its last link. -/
theorem IsTrack.exists_isotopy {S : LinkCobordism A B} (h : S.IsTrack) :
    ∃ (e : n' = n) (f : A.Isotopy (e ▸ B)), S.IsTrackOf f := by
  obtain ⟨A', f, hf⟩ := h
  obtain ⟨e, he⟩ := hf.isReparametrization
  exact ⟨e, ⟨f.toFun, f.contMDiff', f.start', f.finish', he⟩, hf.1, hf.2⟩

/-- In the slab a track is a track. -/
theorem IsTrack.isTrack_toSlab {S : LinkCobordism A B} (h : S.IsTrack) : S.toSlab.IsTrack := by
  obtain ⟨e, f, hf⟩ := h.exists_isotopy
  subst e
  exact ⟨_, hf.toSlab⟩

/-- A track followed by itself seen backwards is isotopic to the product. -/
theorem IsTrack.isotopicB_stack_reverse {S : LinkCobordism A B} (h : S.IsTrack) :
    (cylinder A).IsotopicB (S.stack S.reverse) := by
  obtain ⟨A', f, hf⟩ := h
  obtain ⟨ε, hε, h0⟩ := f.start'
  obtain ⟨ε', hε', h1⟩ := f.finish'
  have hp : IsIsotopyPath A (f.toFun 1) f.toFun :=
    ⟨fun i => Link.contMDiff_prod_iff_contDiff.1 (f.contMDiff' i), min ε ε', lt_min hε hε',
      fun t ht => h0 t (ht.trans_le (min_le_left _ _)),
      fun t ht => h1 t (by linarith [min_le_right ε ε'])⟩
  have hc := isotopic_cylinder_track_stack_back hp
  rw [stack_track] at hc
  obtain ⟨hs, δ, hδ, hstart, -⟩ := hp.comp hp.back
  refine hc.comp (isotopic_of_levels _ _ hs (fun _ _ => Iff.rfl) (fun t x => ?_)
    fun t ht => hstart t (ht.trans hδ))
  show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ S.carrier ∨
    1 / 2 ≤ t ∧ (x, 1 - (2 * t - 1)) ∈ S.carrier) ↔ x ∈ (IsotopyPath.comp _ _ t).carrier
  simp only [hf.2, IsotopyPath.comp, IsotopyPath.back]
  rcases lt_trichotomy t (1 / 2) with ht | ht | ht
  · rw [if_pos ht.le]
    simp only [ht.le, not_le.2 ht, true_and, false_and, or_false]
  · subst ht
    norm_num
  · rw [if_neg (not_le.2 ht)]
    simp only [ht.le, not_le.2 ht, true_and, false_and, false_or]

/-- After a track, every cobordism from its first link is one from its last. -/
theorem IsTrack.exists_stack_isotopicB {S : LinkCobordism A B} (h : S.IsTrack)
    (T : LinkCobordism A C) : ∃ T' : LinkCobordism B C, (S.stack T').IsotopicB T :=
  ⟨S.reverse.stack T, ((isotopic_stack_assoc S S.reverse T).symm.comp
    ((h.isotopicB_stack_reverse.symm).stack_left T)).comp (isotopic_cylinder_stack T).symm⟩

end Knot.LinkCobordism

end
