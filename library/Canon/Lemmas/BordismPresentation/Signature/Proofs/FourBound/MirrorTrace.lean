/-
The traces of the unit circle with framings plus and minus one are opposite.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.BallReflection
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.CircleReflection
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleReverse
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.TwistedLink
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.UnknotTrace
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationTubes

/-!
# The mirror of the trace of the unit circle

The trace of the unit circle with framing `ε = ±1`, with its orientation reversed, is the trace
of the mirror circle, whose framing is `-ε`.  So modulo twist classes the two classes are opposite.

## Main results

* `BordismPresentation.Signature.exists_unknotGluing_along`.
* `BordismPresentation.Signature.exists_delta_unknotTrace_add_mem_twistClasses`.
-/

open scoped Manifold ContDiff
open Set Function Canon Canon.CircleSurgery
open Canon.Link.IsOpenTubeFamily (sphereTube)

noncomputable section

namespace BordismPresentation.Signature

open Filling

/-- Surgery along any oriented tubes of the unit circle with framing `±1` gives the sphere. -/
theorem exists_unknotGluing_along {b : Bool}
    {C : Fin (Link.unlink 1).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hC : (Link.unlink 1).HasTubeFramings C fun _ => twistFraming b)
    (hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube C)) :
    ∃ (σ : Fin (Link.unlink 1).numComponents → Circle × ℂ →
        (BordismB.ClosedOrientedManifold.sphere 3).carrier)
      (p : (BordismB.ClosedOrientedManifold.sphere 3).carrier →
          (BordismB.ClosedOrientedManifold.sphere 3).carrier),
      IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
          (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation (sphereTube C) σ
        p := by
  obtain ⟨v, hv, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply (Link.unlink 1)
    fun _ => twistFraming b
  let L : SpatialFramedLink := ⟨Link.unlink 1, v, hv⟩
  have hL : L.framingNumber = fun _ => twistFraming b := funext hn
  have hp : L.IsSurgeryPresentation (ManifoldOrientation.sphere 3) :=
    ⟨L, SpatialFramedLink.isIsotopicUnoriented_refl L, by
      show (Link.unlink 1).IsIntegralSurgery L.framingNumber _
      rw [hL]
      exact isIntegralSurgery_unlink_one b⟩
  obtain ⟨ψ, s, g⟩ := hp.exists_gluing_along (τ := C) (by rw [hL]; exact hC)
  refine ⟨fun i => Link.onSolidTorus (s i), ψ, ?_⟩
  rw [orientation_toOther_sphere]
  exact g.isFramedSurgeryGluing hl

/-- The difference of two renamed balls is a twist class. -/
theorem delta_map_map_ball_mem_twistClasses {Y : BordismB.ClosedOrientedManifold 3}
    [Nonempty Y.carrier] (f ρ : (BordismB.ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        Y.carrier)
    (hf : (BordismB.ClosedOrientedManifold.sphere 3).orientation.Preserves Y.orientation f)
    (hρ : (BordismB.ClosedOrientedManifold.sphere 3).orientation.Preserves Y.orientation ρ) :
    (ball.map f hf).delta (ball.map ρ hρ) ∈ twistClasses := by
  have F : Iso ((ball.map (f.trans ρ.symm) (hf.diffeomorph_trans hρ.diffeomorph_symm)).map ρ hρ)
      (ball.map f hf) :=
    (mapMapIso ball _ _ ρ hρ).trans (mapCongrIso ball _ hf fun y => ρ.apply_symm_apply (f y))
  rw [← delta_congr_left F, delta_map, delta_symm]
  exact twistClasses.neg_mem (delta_map_mem_twistClasses _ _)

/-- **Modulo twist classes the traces of the unit circle with framings `±1` are opposite.** -/
theorem exists_delta_unknotTrace_add_mem_twistClasses (b : Bool) :
    ∃ (C C' : Fin (Link.unlink 1).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (σ σ' : Fin (Link.unlink 1).numComponents → Circle × ℂ →
          (BordismB.ClosedOrientedManifold.sphere 3).carrier)
      (p p' : (BordismB.ClosedOrientedManifold.sphere 3).carrier →
          (BordismB.ClosedOrientedManifold.sphere 3).carrier)
      (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
          (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation (sphereTube C)
        σ p)
      (g' : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
          (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation (sphereTube C')
        σ' p'),
      (Link.unlink 1).HasTubeFramings C (fun _ => twistFraming b) ∧
      (Link.unlink 1).HasTubeFramings C' (fun _ => twistFraming !b) ∧
        (traceFilling g).delta ball + (traceFilling g').delta ball ∈ twistClasses := by
  have hT : ∀ c, (Link.unlink 1).HasTubeFramings (fun _ => circleTube (twistFraming c))
      fun _ => twistFraming c := fun c => ⟨isOpenTubeFamily_circleTube _, fun i => by
    have h := linkingNumber_circleTube (f := twistFraming c)
      (by cases c <;> simp [twistFraming])
    rw [show i = (⟨0, Nat.zero_lt_one⟩ : Fin (Link.unlink 1).numComponents) from
      Subsingleton.elim (α := Fin 1) _ _]
    simpa [curve_unlink_one] using h⟩
  obtain ⟨r, hr⟩ := exists_isFramedLinkTubes_flippedTubes (isOpenTubeFamily_circleTube
    (twistFraming b))
  have hC := hasTubeFramings_flippedTubes (hT b) r
  obtain ⟨σ, p, g⟩ := exists_unknotGluing_along hC hr
  obtain ⟨C', σ', p', hC', g'⟩ := exists_unknotGluing (!b)
  refine ⟨_, C', σ, σ', p, p', g, g', hC, hC', ?_⟩
  -- the mirror circle
  obtain ⟨v, hv, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply (Link.unlink 1)
    fun _ => twistFraming !b
  let L : SpatialFramedLink := ⟨Link.unlink 1, v, hv⟩
  let T'' : Fin (Link.unlink 1).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    flippedTubes (fun _ => circleTube (twistFraming !b)) r
  have hT'' : (L.reverseComponents fun _ => true).toLink.HasTubeFramings
      (fun i : Fin (Link.unlink 1).numComponents => T'' i ∘ solidFlip true)
      (L.reverseComponents fun _ => true).framingNumber := by
    rw [show (L.reverseComponents fun _ => true).framingNumber = fun _ => twistFraming !b from
      funext fun i => (L.framingNumber_reverseComponents _ i).trans (hn i)]
    exact hasTubeFramings_comp_solidFlip (hasTubeFramings_flippedTubes (hT !b) r) _
  -- the reversed handles, carried by the reflection
  have hrev := (isHandleModel_handleCobordism g).reverse
  obtain ⟨R, hR, hRf⟩ := exists_sphereReflection_circleTube
  have hΦ : (BordismB.ClosedOrientedManifold.sphere 3).reverse.orientation.Preserves
      (BordismB.ClosedOrientedManifold.sphere 3).orientation R.symm := hR.diffeomorph_symm
  have gt := isFramedSurgeryGluing_transport hrev.gluing R.symm
    ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hΦ)
  have htube : sphereTube (L := (L.reverseComponents fun _ => true).toLink)
      (fun i : Fin (Link.unlink 1).numComponents => T'' i ∘ solidFlip true) =
        fun i => R.symm ∘ fun q => sphereTube (flippedTubes
          (fun _ => circleTube (twistFraming b)) r) i (q.1, starRingEnd ℂ q.2) :=
    funext fun (i : Fin (Link.unlink 1).numComponents) => funext fun q => by
      refine (sphereTube_comp_solidFlip (L' := (L.reverseComponents fun _ => true).toLink)
        (a := true) (i := i) (hasTubeFramings_flippedTubes (hT !b) r).1 hT''.1 rfl q).trans ?_
      refine (R.symm_apply_eq.2 ?_).symm
      have key : ∀ (c : ℤ) (x : Circle × ℂ), sphereTube (L := Link.unlink 1)
          (flippedTubes (fun _ => circleTube c) r) i x =
            sphereTube (L := Link.unlink 1) (fun _ => circleTube c) i
              (x.1, Link.discFlip (r i) x.2) := fun c x => by
        simp only [sphereTube, comp_apply, Link.onSolidTorus, flippedTubes, Link.discFlip_apply]
      have hneg : -twistFraming (!b) = twistFraming b := by cases b <;> simp [twistFraming]
      show sphereTube (L := Link.unlink 1) (flippedTubes (fun _ => circleTube (twistFraming b)) r) i
          (q.1, starRingEnd ℂ q.2) =
        R (sphereTube (L := Link.unlink 1) T'' i
          (if true then q.1⁻¹ else q.1, Link.discFlip true q.2))
      simp only [T'', key, hRf, hneg, if_true, inv_inv, Link.discFlip_apply]
  have gt' : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
      (BordismB.ClosedOrientedManifold.sphere 3).reverse.toOther.orientation
      (sphereTube (L := (L.reverseComponents fun _ => true).toLink)
        fun i : Fin (Link.unlink 1).numComponents => T'' i ∘ solidFlip true)
      (fun i q => σ i (q.1⁻¹, q.2)) (p ∘ R.symm.symm) := by
    rw [htube]
    exact gt
  obtain ⟨G⟩ := hrev.nonempty_iso_extend_of_germ (isHandleModel_handleCobordism gt') ball.reverse
    R.symm hΦ (Diffeomorph.refl (𝓡 3) _ ∞) (Manifold.Orientation.Preserves.id _) (Equiv.refl _)
    (fun _ => false) (fun _ => false) one_pos (fun i q _ => by
      rw [htube]
      simp [circleFlip, Link.discFlip]
      rfl)
    fun x _ => congrArg p (R.symm.symm_apply_apply x).symm
  obtain ⟨E⟩ := nonempty_iso_reverse_extend ball (handleCobordism g)
  -- the two traces are near
  have h₁ : IsNear twistClasses (traceFilling g') (traceFilling gt') := by
    refine isNear_traceFilling_of_isIsotopicUnoriented le_rfl (L := L)
      (L' := L.reverseComponents fun _ => true) (T := C')
      (L.isIsotopicUnoriented_reverseComponents _) ?_ hT'' g' gt'
    rw [show L.framingNumber = fun _ => twistFraming !b from funext hn]
    exact hC'
  have h₂ : IsNear twistClasses (traceFilling gt') (traceFilling g).reverse := by
    refine (IsNear.trans (.of_delta_mem ?_) (.of_iso _ G)).trans
      ((IsNear.of_iso _ (mapReflIso _)).trans (.of_iso _ E.symm))
    rw [show traceFilling gt' = ball.extend (handleCobordism gt') from rfl, delta_extend,
      ← delta_congr_right _ (ballReflectionIso.map R.symm hΦ), delta_congr_right _
        (mapMapIso ball (BordismB.sphereReflection 3) (BordismB.preserves_sphereReflection 3)
          R.symm hΦ)]
    exact delta_map_mem_twistClasses _ _
  obtain ⟨u, hu, hmem⟩ := h₁.trans h₂
  have h₃ : (ball.map u hu).delta ball.reverse ∈ twistClasses := by
    rw [← delta_congr_right _ ballReflectionIso]
    exact delta_map_map_ball_mem_twistClasses u _ hu _
  have e₁ : -(traceFilling g).delta ball =
      (traceFilling g).reverse.delta ball.reverse := (delta_reverse _ _).symm
  have key : (traceFilling g).delta ball + (traceFilling g').delta ball =
      ((traceFilling g').map u hu).delta (traceFilling g).reverse -
        (ball.map u hu).delta ball.reverse := by
    rw [← delta_add _ (ball.map u hu) (traceFilling g).reverse, delta_map,
      ← delta_add (ball.map u hu) (traceFilling g).reverse ball.reverse, ← e₁]
    abel
  rw [key]
  exact twistClasses.sub_mem hmem h₃

end BordismPresentation.Signature

end
