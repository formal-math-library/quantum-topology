/-
Traces of framed links isotopic without orientations are near.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Nearness
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.ReversedTubes
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.TraceFilling
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SpatialTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing

/-!
# Traces of isotopic framed links are near

For framed links which are isotopic after some components are reversed, any trace of the one and
any trace of the other differ by a twist class after a renaming.

## Main results

* `BordismPresentation.Signature.orientation_toOther_sphere`.
* `BordismPresentation.Signature.nonempty_iso_handleCobordism`: renamed tubes.
* `BordismPresentation.Signature.isNear_traceFilling_of_isIsotopicUnoriented`.
-/

open scoped Manifold ContDiff
open Set Function Canon
open Canon.Link.IsOpenTubeFamily (sphereTube)

noncomputable section

namespace BordismPresentation.Signature

open Filling

/-- The sphere of the two parts of the library has one orientation. -/
theorem orientation_toOther_sphere :
    (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation = ManifoldOrientation.sphere 3 :=
  Manifold.toOther_sphereOrientation 3

/-- Handles attached along tubes that correspond exactly, up to flips of the core and of the disc,
give isomorphic extensions. -/
theorem nonempty_iso_handleCobordism {N N' N₁ N₁' : BordismB.ClosedOrientedManifold 3}
    [Nonempty N.carrier] [Nonempty N'.carrier] [Nonempty N₁.carrier] {ι ι₁ : Type}
    {τ : ι → Circle × ℂ → N.carrier} {σ : ι → Circle × ℂ → N'.carrier}
    {ψ : N.carrier → N'.carrier} {τ₁ : ι₁ → Circle × ℂ → N₁.carrier}
    {σ₁ : ι₁ → Circle × ℂ → N₁'.carrier} {ψ₁ : N₁.carrier → N₁'.carrier} (A : Filling N)
    (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ)
    (g₁ : IsFramedSurgeryGluing N₁.toOther.orientation N₁'.toOther.orientation τ₁ σ₁ ψ₁)
    (Φ : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N₁.carrier) (hΦ : N.orientation.Preserves N₁.orientation Φ)
    (f : N'.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N₁'.carrier) (hf : N'.orientation.Preserves N₁'.orientation f)
    (e : ι ≃ ι₁) (a b : ι → Bool)
    (hτ : ∀ i (q : Circle × ℂ),
      Φ (τ i q) = τ₁ (e i) (circleFlip (a i) q.1, Link.discFlip (b i) q.2))
    (hψ : ∀ p ∉ (⋃ i, coreCircle (τ i)), f (ψ p) = ψ₁ (Φ p)) :
    Nonempty (Iso ((A.map Φ hΦ).extend (handleCobordism g₁))
      ((A.extend (handleCobordism g)).map f hf)) :=
  (isHandleModel_handleCobordism g).nonempty_iso_extend_of_germ (isHandleModel_handleCobordism g₁)
    A Φ hΦ f hf e a b one_pos (fun i q _ => hτ i q) hψ

/-- A renamed ball extended by a cobordism is near the ball so extended. -/
theorem isNear_extend_map_ball {N : BordismB.ClosedOrientedManifold 3} [Nonempty N.carrier]
    {S : AddSubgroup (BordismB.BordismGroup 4)} (hS : twistClasses ≤ S)
    (H : EndCobordism (BordismB.ClosedOrientedManifold.sphere 3) N)
        (Φ : (BordismB.ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (BordismB.ClosedOrientedManifold.sphere 3).carrier)
    (hΦ : (BordismB.ClosedOrientedManifold.sphere 3).orientation.Preserves
        (BordismB.ClosedOrientedManifold.sphere 3).orientation Φ) :
    IsNear S (ball.extend H) ((ball.map Φ hΦ).extend H) :=
  .of_delta_mem (by rw [delta_extend]; exact hS (delta_map_mem_twistClasses Φ hΦ))

/-- **Traces of framed links isotopic without orientations are near** modulo any group which
contains the twist classes. -/
theorem isNear_traceFilling_of_isIsotopicUnoriented {S : AddSubgroup (BordismB.BordismGroup 4)}
    (hS : twistClasses ≤ S) {L L' : SpatialFramedLink} (h : L.IsIsotopicUnoriented L')
    {N N' : BordismB.ClosedOrientedManifold 3} [Nonempty N.carrier] [Nonempty N'.carrier]
    {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {T' : Fin L'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hT : L.toLink.HasTubeFramings T L.framingNumber)
    (hT' : L'.toLink.HasTubeFramings T' L'.framingNumber)
    {σ : Fin L.numComponents → Circle × ℂ → N.carrier}
        {ψ : (BordismB.ClosedOrientedManifold.sphere 3).carrier → N.carrier}
    {σ' : Fin L'.numComponents → Circle × ℂ → N'.carrier}
        {ψ' : (BordismB.ClosedOrientedManifold.sphere 3).carrier → N'.carrier}
    (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
        N.toOther.orientation (sphereTube T) σ ψ)
    (g' : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
        N'.toOther.orientation (sphereTube T')
      σ' ψ') :
    IsNear S (traceFilling g) (traceFilling g') := by
  obtain ⟨r, hr⟩ := h
  let F : Fin L.numComponents →
      (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) :=
    fun i => if r i then tubeReversal else Diffeomorph.refl _ _ ∞
  have hF : ∀ i q, F i q = (circleFlip (r i) q.1, Link.discFlip (r i) q.2) := fun i q => by
    cases hb : r i <;> simp [F, hb, circleFlip, tubeReversal_apply, Link.discFlip]
  have hF0 : ∀ i q, (F i q).2 = 0 ↔ q.2 = 0 := fun i q => by simp [hF]
  have hl : IsFramedLinkTubes (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation fun i
      => sphereTube T i ∘ F i := by
    refine ⟨fun i => ?_, fun i j hij => (g.link.disjoint hij).mono
      (range_comp_subset_range _ _) (range_comp_subset_range _ _), g.link.finite⟩
    cases hb : r i
    · rw [show F i = Diffeomorph.refl _ _ ∞ by simp [F, hb]]
      exact g.link.tube i
    · simpa [F, hb] using (g.link.tube i).comp_tubeReversal
  have gK' := g.precomp F F hl hF0 hF0 fun i q hq => by
    cases hb : r i
    · simp [F, hb]
    · simpa [F, hb] using tubeReversal_exchangeCircles hq
  have hK : (L.reverseComponents r).toLink.HasTubeFramings
      (fun i : Fin L.numComponents => T i ∘ solidFlip (r i))
      (L.reverseComponents r).framingNumber := by
    rw [show (L.reverseComponents r).framingNumber = L.framingNumber from
      funext (L.framingNumber_reverseComponents r)]
    exact hasTubeFramings_comp_solidFlip hT r
  have htube : sphereTube (L := (L.reverseComponents r).toLink)
      (fun i : Fin L.numComponents => T i ∘ solidFlip (r i)) = fun i => sphereTube T i ∘ F i :=
    funext fun (i : Fin L.numComponents) => funext fun q => by
      refine (sphereTube_comp_solidFlip (L' := (L.reverseComponents r).toLink) (a := r i) (i := i)
        hT.1 hK.1 rfl q).trans ?_
      rw [comp_apply, hF]
      rfl
  have gK : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
      N.toOther.orientation
      (sphereTube (L := (L.reverseComponents r).toLink)
        fun i : Fin L.numComponents => T i ∘ solidFlip (r i)) (fun i => σ i ∘ F i) ψ :=
    htube ▸ gK'
  have hKs := hK.1.isSurgeryGluing_of_isFramedSurgeryGluing (orientation_toOther_sphere ▸ gK)
  have hLs := hT'.1.isSurgeryGluing_of_isFramedSurgeryGluing (orientation_toOther_sphere ▸ g')
  obtain ⟨Φ, hΦ, f, hf, ⟨I⟩⟩ :=
    exists_iso_traceFilling_of_isIsotopic hr hK hKs gK hT' hLs g'
  obtain ⟨J⟩ := nonempty_iso_handleCobordism ball g gK (Diffeomorph.refl (𝓡 3) _ ∞)
    (Manifold.Orientation.Preserves.id _) (Diffeomorph.refl (𝓡 3) _ ∞)
    (Manifold.Orientation.Preserves.id _) (Equiv.refl _) r r (fun i q => by
      have hq : F i (F i q) = q := by cases hb : r i <;> simp [F, hb, tubeReversal_apply]
      show sphereTube T i q = sphereTube (L := (L.reverseComponents r).toLink) _ i _
      rw [htube]
      show sphereTube T i q = sphereTube T i (F i _)
      rw [← hF, hq]) fun _ _ => rfl
  have h₁ : IsNear S (traceFilling g) (traceFilling gK) :=
    ((IsNear.of_map S (traceFilling g) _ _).trans (.of_iso S J.symm)).trans
      (isNear_extend_map_ball hS _ _ _).symm
  exact h₁.trans (((IsNear.of_map S (traceFilling gK) f hf).trans (.of_iso S I.symm)).trans
    (isNear_extend_map_ball hS _ Φ hΦ).symm)

end BordismPresentation.Signature

end
