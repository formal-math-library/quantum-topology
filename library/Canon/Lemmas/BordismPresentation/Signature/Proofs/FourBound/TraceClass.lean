/-
Handles attached to the trace of a framed link make the trace of a larger link.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.GeneralTubes
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.LinkClass
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.ThinTubes
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.TraceFilling
import Canon.Lemmas.BordismPresentation.Signature.FourBound.IsotopicRename
import Canon.Lemmas.BordismPresentation.Signature.FourBound.IsoAlgebra
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Tripod
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgeryCombine
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing

/-!
# Handles on traces

Handles attached to a filling and to the trace of a framed link make, for the classes of glued
fillings, the trace of a larger link: the new tubes are moved off the old cores and the image of
the pole, thinned, and read in space.

## Main results

* `BordismPresentation.Signature.Filling.exists_traceFilling_extend`
-/

open scoped Manifold ContDiff Topology
open Set Function
open Canon hiding ClosedOrientedManifold
open Canon.Link.IsOpenTubeFamily (sphereTube)

noncomputable section

namespace BordismPresentation.Signature

open BordismB

namespace Filling

/-- A filling is isomorphic to its renaming by the identity. -/
theorem nonempty_iso_map_refl {Y : ClosedOrientedManifold 3} (A : Filling Y) :
    Nonempty (Iso A
      (A.map (Diffeomorph.refl (𝓡 3) Y.carrier ∞) (Manifold.Orientation.Preserves.id _))) :=
  ⟨Iso.ofEnd (Diffeomorph.refl (𝓡 4) A.carrier ∞) (Manifold.Orientation.Preserves.id _)
    fun _ _ => rfl⟩

/-- Handles of two surgeries with tubes of the same germs, one moved by a diffeomorphism which
extends over a filling, extend two fillings to two with the same difference. -/
theorem delta_extend_eq_of_germ {N N' : ClosedOrientedManifold 3} [Nonempty N.carrier]
    [Nonempty N'.carrier] {ι κ : Type} {τ : ι → Circle × ℂ → N.carrier}
    {σ : ι → Circle × ℂ → N'.carrier} {ψ : N.carrier → N'.carrier}
    (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ)
    {τ' : κ → Circle × ℂ → N.carrier} {σ' : κ → Circle × ℂ → N'.carrier}
    {ψ' : N.carrier → N'.carrier}
    (g' : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ' σ' ψ')
    (Φ : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier) (hΦ : N.orientation.Preserves N.orientation Φ)
    (e : ι ≃ κ) {δ : ℝ} (hδ : 0 < δ)
    (hgerm : ∀ i (q : Circle × ℂ), ‖q.2‖ < δ → Φ (τ i q) = τ' (e i) q)
    (hψ : ∀ p, p ∉ (⋃ i, coreCircle (τ i)) → ψ p = ψ' (Φ p)) (B : Filling N)
    (C : Filling N) (hC : Nonempty (Iso C (C.map Φ hΦ))) :
    (B.extend (handleCobordism g)).delta (C.extend (handleCobordism g')) = B.delta C := by
  obtain ⟨G⟩ := hC
  obtain ⟨F⟩ := (isHandleModel_handleCobordism g).nonempty_iso_extend_of_germ
    (isHandleModel_handleCobordism g') C Φ hΦ (Diffeomorph.refl (𝓡 3) N'.carrier ∞)
    (Manifold.Orientation.Preserves.id _) e (fun _ => false) (fun _ => false) hδ
    (fun i q hq => by
      simp only [circleFlip, Bool.false_eq_true, if_false, Link.discFlip]
      simpa using hgerm i q hq)
    fun p hp => hψ p hp
  calc (B.extend (handleCobordism g)).delta (C.extend (handleCobordism g'))
      = (B.extend (handleCobordism g)).delta ((C.map Φ hΦ).extend (handleCobordism g')) := by
        rw [← delta_add _ ((C.map Φ hΦ).extend (handleCobordism g')) (C.extend _), delta_extend,
          ← delta_congr_left G, delta_self, add_zero]
    _ = _ := by rw [delta_congr_right _ (F.trans (mapReflIso _)), delta_extend]

/-- Handles on tubes which stay away from the new cores and the image of the pole, attached to a
filling and to the trace of a framed link, make the trace of a larger link. -/
theorem exists_traceFilling_extend_of_disjoint {N N' : ClosedOrientedManifold 3}
    [Nonempty N.carrier] [Nonempty N'.carrier] {F : SpatialFramedLink}
    {T : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → N.carrier}
    {s : Fin F.numComponents → ℝ × ℂ → N.carrier}
    (hg : F.toLink.IsSurgeryGluing N.toOther.orientation T ψ s)
    {σ₀ : Fin F.numComponents → Circle × ℂ → N.carrier}
    (g₀ : IsFramedSurgeryGluing (ClosedOrientedManifold.sphere 3).toOther.orientation
      N.toOther.orientation (sphereTube T) σ₀ ψ)
    {n : ℕ} {θ : Fin n → Circle × ℂ → N.carrier} {σ : Fin n → Circle × ℂ → N'.carrier}
    {χ : N.carrier → N'.carrier}
    (g₁ : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation θ σ χ)
    (hd : ∀ j, Disjoint (closure (range (θ j)))
      (insert (ψ SphereThree.northPole) (tubeCores s))) :
    ∃ (G : SpatialFramedLink) (T' : Fin G.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ' : SphereThree → N'.carrier) (s' : Fin G.numComponents → ℝ × ℂ → N'.carrier)
      (σ' : Fin G.numComponents → Circle × ℂ → N'.carrier)
      (g' : IsFramedSurgeryGluing (ClosedOrientedManifold.sphere 3).toOther.orientation
        N'.toOther.orientation (sphereTube T') σ' ψ'),
      G.toLink.HasTubeFramings T' G.framingNumber ∧
      G.toLink.IsSurgeryGluing N'.toOther.orientation T' ψ' s' ∧
      ∀ A : Filling N, (A.extend (handleCobordism g₁)).delta (traceFilling g') =
        A.delta (traceFilling g₀) := by
  have : Nonempty (ClosedOrientedManifold.sphere 3).carrier := ⟨SphereThree.northPole⟩
  obtain ⟨U, K, hU, hK, hKF, hUK, hUθ⟩ := hg.exists_tubes_space g₁.link hd
  -- the old tubes thinned off the new ones
  have hcore : (⋃ i, coreCircle (sphereTube T i)) = F.toLink.sphereImage := by
    ext q
    simp [coreCircle, hg.tubes.mem_sphereImage_iff]
  obtain ⟨δ, hδ, hoff⟩ := exists_radius_disjoint (τ := sphereTube T)
    (fun i => (g₀.link.tube i).isOpenEmbedding.continuous)
    (hK.image continuous_toSphereThree).isClosed fun i z hz =>
      disjoint_left.1 ((disjoint_image_iff toSphereThree_injective).2 hKF) hz
        (hcore ▸ mem_iUnion.2 ⟨i, z, rfl⟩ : sphereTube T i (z, 0) ∈ F.toLink.sphereImage)
  obtain ⟨τ, σ₁, g₂, hgerm, hclo⟩ := exists_thin_gluing g₀ hδ
  have hrange : ∀ i q, ∃ q', ‖q'.2‖ ≤ δ ∧ sphereTube T i q' = τ i q := fun i q =>
    hclo i (subset_closure (mem_range_self q))
  have ho : (ClosedOrientedManifold.sphere 3).toOther.orientation = ManifoldOrientation.sphere 3 :=
    Manifold.toOther_sphereOrientation 3
  have hdis : ∀ i j, Disjoint (range (τ i)) (range (toSphereThree ∘ U j)) := fun i j =>
    disjoint_left.2 fun x hx ⟨q, hq⟩ => by
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q', hq', he⟩ := hrange i p
      exact hoff i q' hq' ⟨_, hUK j (mem_range_self q), by rw [he]; exact hq⟩
  have hlink : IsFramedLinkTubes (ManifoldOrientation.sphere 3)
      (Sum.elim τ fun j => toSphereThree ∘ U j) := by
    refine
      { tube := ?_
        disjoint := ?_
        finite := inferInstance }
    · rintro (i | j)
      · exact ho ▸ g₂.link.tube i
      · exact (hU.tube j).comp_of_subset (subset_univ _) toSphereThree_injective.injOn
          (fun p _ => CircleSurgery.isLocalDiffeomorphAt_toSphereThree p)
          fun p _ => preservesOrientationAt_toSphereThree p
    · rintro (k | i) (l | j) hne
      · exact g₂.link.disjoint fun h => hne (congrArg _ h)
      · exact hdis k j
      · exact (hdis l i).symm
      · show Disjoint (range (toSphereThree ∘ U i)) (range (toSphereThree ∘ U j))
        rw [range_comp, range_comp, disjoint_image_iff toSphereThree_injective]
        exact hU.disjoint fun h => hne (congrArg _ h)
  have hU' : (fun j => ψ ∘ toSphereThree ∘ U j) = θ := funext hUθ
  have g₁₂ : IsFramedSurgeryGluing (ClosedOrientedManifold.sphere 3).toOther.orientation
      N'.toOther.orientation
      (Sum.elim τ fun j => toSphereThree ∘ U j) (Sum.elim (fun i => χ ∘ σ₁ i) σ) (χ ∘ ψ) := by
    rw [ho]
    refine IsFramedSurgeryGluing.combine (o₁ := N.toOther.orientation) hlink (ho ▸ g₂) ?_
    convert g₁ using 1
    exact hU'
  -- the link of all the tubes
  have g₁₂' := g₁₂.reindex (finSumFinEquiv (m := F.numComponents) (n := n)).symm
  rw [ho] at g₁₂'
  obtain ⟨G, hn, T', hT', hg', hTτ⟩ := g₁₂'.exists_spatialFramedLink_tubes fun i q => by
    show Sum.elim τ (fun j => toSphereThree ∘ U j) _ q ≠ _
    rcases finSumFinEquiv.symm i with k | j
    · obtain ⟨q', -, he⟩ := hrange k q
      show τ k q ≠ _
      rw [← he]
      exact toSphereThree_ne_northPole _
    · exact toSphereThree_ne_northPole _
  let c : Fin F.numComponents ⊕ Fin n ≃ Fin G.numComponents :=
    finSumFinEquiv.trans (finCongr hn.symm)
  have g' : IsFramedSurgeryGluing (ClosedOrientedManifold.sphere 3).toOther.orientation
      N'.toOther.orientation (sphereTube T')
      (Sum.elim (fun i => χ ∘ σ₁ i) σ ∘ c.symm) (χ ∘ ψ) := by
    rw [show sphereTube T' = Sum.elim τ (fun j => toSphereThree ∘ U j) ∘ c.symm from funext hTτ]
    exact g₁₂.reindex c.symm
  refine ⟨G, T', _, _, _, g', hT', hg', fun A => ?_⟩
  have hTc : ∀ x, sphereTube T' (c x) = Sum.elim τ (fun j => toSphereThree ∘ U j) x := fun x =>
    (hTτ (c x)).trans (congrArg (Sum.elim τ _) (c.symm_apply_apply x))
  have hwhole : (traceFilling g').delta
      ((traceFilling g₂).extend (handleCobordism g₁)) = 0 :=
    delta_traceFilling_combine g₂ g₁ hUθ g' c (fun a => hTc (.inl a)) (fun b => hTc (.inr b))
      (fun a => congrArg (Sum.elim _ σ) (c.symm_apply_apply (.inl a)))
      (fun b => congrArg (Sum.elim _ σ) (c.symm_apply_apply (.inr b)))
  have hold : (traceFilling g₀).delta (traceFilling g₂) = 0 := by
    rw [show traceFilling g₀ = ball.extend (handleCobordism g₀) from rfl,
      show traceFilling g₂ = ball.extend (handleCobordism g₂) from rfl,
      delta_extend_eq_of_germ g₀ g₂ (Diffeomorph.refl (𝓡 3) _ ∞)
        (Manifold.Orientation.Preserves.id _) (Equiv.refl _) (by positivity : (0 : ℝ) < δ / 4)
        (fun i q hq => (hgerm i q hq).symm) (fun p _ => rfl) ball ball
        (nonempty_iso_map_refl _), delta_self]
  rw [← delta_add _ ((traceFilling g₂).extend (handleCobordism g₁)) (traceFilling g'),
    delta_extend, delta_symm (traceFilling g'), hwhole, neg_zero, add_zero,
    ← delta_add A (traceFilling g₀) (traceFilling g₂), hold, add_zero]

/-- **Handles on a trace**: handles attached to a filling and to the trace of a framed link make
the trace of a larger link, as far as the classes of glued fillings go. -/
theorem exists_traceFilling_extend {N N' : ClosedOrientedManifold 3} [Nonempty N.carrier]
    [Nonempty N'.carrier] {F : SpatialFramedLink}
    {T : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → N.carrier}
    {s : Fin F.numComponents → ℝ × ℂ → N.carrier}
    (hg : F.toLink.IsSurgeryGluing N.toOther.orientation T ψ s)
    {σ₀ : Fin F.numComponents → Circle × ℂ → N.carrier}
    (g₀ : IsFramedSurgeryGluing (ClosedOrientedManifold.sphere 3).toOther.orientation
      N.toOther.orientation (sphereTube T) σ₀ ψ)
    {ι : Type} {θ : ι → Circle × ℂ → N.carrier} {σ : ι → Circle × ℂ → N'.carrier}
    {χ : N.carrier → N'.carrier}
    (g₁ : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation θ σ χ) :
    ∃ (G : SpatialFramedLink) (T' : Fin G.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ' : SphereThree → N'.carrier) (s' : Fin G.numComponents → ℝ × ℂ → N'.carrier)
      (σ' : Fin G.numComponents → Circle × ℂ → N'.carrier)
      (g' : IsFramedSurgeryGluing (ClosedOrientedManifold.sphere 3).toOther.orientation
        N'.toOther.orientation (sphereTube T') σ' ψ'),
      G.toLink.HasTubeFramings T' G.framingNumber ∧
      G.toLink.IsSurgeryGluing N'.toOther.orientation T' ψ' s' ∧
      ∀ A : Filling N, (A.extend (handleCobordism g₁)).delta (traceFilling g') =
        A.delta (traceFilling g₀) := by
  have := g₁.link.finite
  obtain ⟨Φ, hΦs, hΦs', hΦ0, hΦp, δ, hδ, hoff⟩ := exists_isotopy_thin_disjoint (Y := N)
    g₁.link hg.isClosed_outside hg.coveredByCurves_outside
  obtain ⟨τ, σ₁, g₂, hgerm, hclo⟩ := exists_thin_gluing (g₁.comp_diffeomorph (Φ 1)
    ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hΦp)) hδ
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨G, T', ψ', s', σ', g', hT', hg', hG⟩ :=
    exists_traceFilling_extend_of_disjoint hg g₀ (g₂.reindex e.symm) fun j =>
      disjoint_left.2 fun x hx => by
        obtain ⟨q, hq, rfl⟩ := hclo _ hx
        exact hoff _ q hq
  refine ⟨G, T', ψ', s', σ', g', hT', hg', fun A => ?_⟩
  rw [← hG A, ← delta_add _ (A.extend (handleCobordism (g₂.reindex e.symm))) (traceFilling g'),
    delta_extend_eq_of_germ g₁ (g₂.reindex e.symm) (Φ 1) hΦp e
      (by positivity : (0 : ℝ) < δ / 4) (fun i q hq => by simpa using (hgerm i q hq).symm)
      (fun p _ => by simp) A A (nonempty_iso_map_of_isotopy A Φ hΦs hΦs' hΦ0 hΦp),
    delta_self, zero_add]

end Filling

end BordismPresentation.Signature

end
