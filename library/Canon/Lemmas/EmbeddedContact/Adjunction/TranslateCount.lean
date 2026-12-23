/-
The number of common points of a holomorphic curve and translates of another one.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.CommonPoints
import Canon.Lemmas.EmbeddedContact.Adjunction.Pushed
import Canon.Lemmas.EmbeddedContact.Adjunction.Translates
import Canon.Lemmas.FloerApplications.Taubes.Frames.Punctures
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Carried

/-!
# Common points of a curve and translates of another one

The number of common points of a holomorphic curve and small translates of another one is bounded by
the relative intersection number of the curves and by the numbers of intersections that their ends
have after a push.

## Main results

* `EmbeddedContact.HasRelativeIntersection.eventually_card_le`
-/

open Filter Manifold3 Set Topology
open FarFloer.Taubes (curveDeriv curveDeriv_shift punctures_nonempty)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M}

/-- If the common points of two curves are compact, the curves have different images. -/
theorem Parametrisation.IsCurve.image_ne_of_isCompact (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J)
    (hc : IsCompact {r ∈ u.interior ×ˢ v.interior | u.map r.1 = v.map r.2}) :
    u.image ≠ v.image := by
  intro h
  have := hu.2.1
  have := hu.2.2.1
  have h1 : Prod.fst '' {r ∈ u.interior ×ˢ v.interior | u.map r.1 = v.map r.2} = u.interior := by
    refine Subset.antisymm (image_subset_iff.2 fun r hr => hr.1.1) fun z hz => ?_
    obtain ⟨w, hw, hwz⟩ := (h ▸ mem_image_of_mem u.map hz : u.map z ∈ v.image)
    exact ⟨(z, w), ⟨⟨hz, hw⟩, hwz.symm⟩, rfl⟩
  have h2 : IsClosed u.interior := h1 ▸ (hc.image continuous_fst).isClosed
  obtain ⟨p, hp⟩ := punctures_nonempty hα hJ hu
  obtain ⟨z, hz, -⟩ := hu.2.2.2.2.2.2.2
  rcases isClopen_iff.1 ⟨h2, hu.isOpen_interior⟩ with h3 | h3
  · exact (h3 ▸ hz : z ∈ (∅ : Set u.Domain))
  · exact (h3 ▸ mem_univ p : p ∈ u.interior) hp

/-- **Common points of a curve and small translates** of another one: their number is bounded by the
relative intersection number and the numbers at the ends. -/
theorem HasRelativeIntersection.eventually_card_le [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hu : u.IsCurve α J)
    (hv : v.IsCurve α J) {q : ℤ} (hq : HasRelativeIntersection α ψ u v q) {σ : u.Domain → ℤˣ}
    {C : u.Domain → Set M} {a : u.Domain → ℕ}
    (hue : ∀ p ∈ u.punctures, u.IsEnd α p (σ p) (C p) (a p)) {σ' : v.Domain → ℤˣ}
    {C' : v.Domain → Set M} {a' : v.Domain → ℕ}
    (hve : ∀ p ∈ v.punctures, v.IsEnd α p (σ' p) (C' p) (a' p)) {W : u.Domain → v.Domain → ℤ}
    (hW : ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures, σ' p' = σ p ∧ C' p' = C p →
      ∀ᶠ c in 𝓝[≠] (0 : ℝ), HasEndNumber α ψ u (v.shift c) p p' (-W p p'))
    (hZ : {z ∈ u.interior | curveDeriv u z = 0}.Finite)
    (hZ' : {z ∈ v.interior | curveDeriv v z = 0}.Finite) :
    ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ S : Finset (u.Domain × v.Domain),
      (∀ r ∈ S, r ∈ u.interior ×ˢ v.interior ∧ u.map r.1 = (v.shift c).map r.2) →
      (S.card : ℤ) ≤ q + ∑ p ∈ u.punctures, ∑ p' ∈ v.punctures with σ' p' = σ p ∧ C' p' = C p,
        W p p' := by
  classical
  have h1 : ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ z ∈ u.interior, ∀ w ∈ v.interior,
      u.map z = (v.shift c).map w → curveDeriv u z ≠ 0 ∨ curveDeriv (v.shift c) w ≠ 0 := by
    filter_upwards [nhdsNE_le_cofinite 0 (((hZ.prod hZ').image fun r =>
      (u.map r.1).1 - (v.map r.2).1).compl_mem_cofinite)] with c hc z hz w hw h
    by_contra! h2
    rw [curveDeriv_shift] at h2
    exact hc ⟨(z, w), ⟨⟨hz, h2.1⟩, hw, h2.2⟩, sub_eq_of_eq_add' (congrArg Prod.fst h)⟩
  have h2 : ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures,
      σ' p' = σ p ∧ C' p' = C p → HasEndNumber α ψ u (v.shift c) p p' (-W p p') :=
    (Finset.eventually_all _).2 fun p hp => (Finset.eventually_all _).2 fun p' hp' =>
      eventually_imp_distrib_left.2 (hW p hp p' hp')
  filter_upwards [h1, h2] with c h1 h2 S hS
  obtain ⟨h3, n, hn, hqn⟩ := (hq.shift_right hα he c).exists_eq_add hα he hue
    (fun p hp => (hve p hp).shift c)
    (k := fun p p' => if σ' p' = σ p ∧ C' p' = C p then -W p p' else 0) fun p hp p' hp' =>
      ⟨fun h => by
        rw [if_pos ⟨h.1.symm, h.2.symm⟩]
        exact h2 p hp p' hp' ⟨h.1.symm, h.2.symm⟩,
      fun h => if_neg fun h' => h ⟨h'.1.symm, h'.2.symm⟩⟩
  have h4 : (S.card : ℤ) ≤ n := hu.card_le hα hJ he (hv.shift c)
    (hu.image_ne_of_isCompact hα hJ h3) h1 h3 hn hS
  have h5 : ∑ p ∈ u.punctures, ∑ p' ∈ v.punctures,
      (if σ' p' = σ p ∧ C' p' = C p then -W p p' else 0) =
      -∑ p ∈ u.punctures, ∑ p' ∈ v.punctures with σ' p' = σ p ∧ C' p' = C p, W p p' := by
    simp only [← Finset.sum_filter, Finset.sum_neg_distrib]
  have h6 := hqn.trans (congrArg (n + ·) h5)
  linarith

end EmbeddedContact
