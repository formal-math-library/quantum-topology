/-
The filling of the result of surgery on a framed link in the sphere by the trace of the link.
-/
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Ball
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleGerm
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleModelExists
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.TubeCorrespondence
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes

/-!
# The trace of a framed link as a filling

Surgery on framed tubes in the sphere has the result filled by four-space extended by the handles
of the surgery.  Every gluing of integral surgery on a link gives such tubes.  For isotopic framed
links the two fillings agree over diffeomorphisms of the sphere and of the results.

## Main definitions and results

* `BordismPresentation.Signature.Filling.traceFilling g`.
* `BordismPresentation.Signature.Filling.exists_framedSurgeryGluing`: tubes from a gluing.
* `BordismPresentation.Signature.Filling.exists_iso_traceFilling_of_isIsotopic`.
-/

open scoped Manifold ContDiff
open Set Function Canon
open Canon.Link (discFlip onSolidTorus)
open Canon.Link.IsOpenTubeFamily (sphereTube)

noncomputable section

namespace BordismPresentation.Signature.Filling

open BordismB

variable {M M' : BordismB.ClosedOrientedManifold 3}

/-- **The trace of a surgery on the sphere**: four-space extended by the handles. -/
def traceFilling {ι : Type} {τ : ι → Circle × ℂ →
    (BordismB.ClosedOrientedManifold.sphere 3).carrier}
    {σ : ι → Circle × ℂ → M.carrier} {ψ : (BordismB.ClosedOrientedManifold.sphere 3).carrier →
        M.carrier}
    (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
        M.toOther.orientation τ σ ψ) : Filling M :=
  Filling.ball.extend (handleCobordism g)

/-- Every gluing of surgery on a link has oriented tubes with the same framings, whose trace is
defined. -/
theorem exists_framedSurgeryGluing {L : Canon.Link} {f : Fin L.numComponents → ℤ}
    {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → M.carrier} (hT : L.HasTubeFramings T f)
    (g : L.IsSurgeryGluing M.toOther.orientation T ψ σ) :
    ∃ T' σ', L.HasTubeFramings T' f ∧ L.IsSurgeryGluing M.toOther.orientation T' ψ σ' ∧
      IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
          M.toOther.orientation (sphereTube T')
        (fun i => onSolidTorus (σ' i)) ψ := by
  obtain ⟨T', σ', hT', g', hl⟩ := g.exists_oriented hT
  refine ⟨T', σ', hT', g', ?_⟩
  rw [show (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation =
      ManifoldOrientation.sphere 3 from
    Manifold.toOther_sphereOrientation 3]
  exact g'.isFramedSurgeryGluing hl

/-- **Isotopic framed links have the same trace**, up to diffeomorphisms of the sphere and of the
results. -/
theorem exists_iso_traceFilling_of_isIsotopic [Nonempty M.carrier] {K K' : SpatialFramedLink}
    (hKK : K.IsIsotopic K')
    {T : Fin K.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M.carrier}
    {s : Fin K.numComponents → ℝ × ℂ → M.carrier}
    (hT : K.toLink.HasTubeFramings T K.framingNumber)
    (hg : K.toLink.IsSurgeryGluing M.toOther.orientation T ψ s)
    {σ : Fin K.numComponents → Circle × ℂ → M.carrier}
    (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
        M.toOther.orientation (sphereTube T) σ ψ)
    {T' : Fin K'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ' : SphereThree → M'.carrier}
    {s' : Fin K'.numComponents → ℝ × ℂ → M'.carrier}
    (hT' : K'.toLink.HasTubeFramings T' K'.framingNumber)
    (hg' : K'.toLink.IsSurgeryGluing M'.toOther.orientation T' ψ' s')
    {σ' : Fin K'.numComponents → Circle × ℂ → M'.carrier}
    (g' : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
        M'.toOther.orientation (sphereTube T') σ'
      ψ') :
    ∃ (Φ : (BordismB.ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (BordismB.ClosedOrientedManifold.sphere 3).carrier)
      (hΦ : (BordismB.ClosedOrientedManifold.sphere 3).orientation.Preserves
          (BordismB.ClosedOrientedManifold.sphere 3).orientation Φ)
      (f : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'.carrier) (hf : M.orientation.Preserves M'.orientation f),
      Nonempty (Iso ((Filling.ball.map Φ hΦ).extend (handleCobordism g'))
        ((traceFilling g).map f hf)) := by
  obtain ⟨f, Φ, e, b, δ, hδ, hf, hΦ, hgerm, hψ⟩ := exists_tubeCorrespondence hKK hT hg hT' hg'
  have hΦ' : (BordismB.ClosedOrientedManifold.sphere 3).orientation.Preserves
      (BordismB.ClosedOrientedManifold.sphere 3).orientation Φ :=
    (Manifold.Orientation.preserves_toOther_iff (Manifold.sphereOrientation 3)
      (Manifold.sphereOrientation 3) Φ).1 (by rw [Manifold.toOther_sphereOrientation]; exact hΦ)
  have hf' : M.orientation.Preserves M'.orientation f :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).1 hf
  have hcore : (⋃ i, coreCircle (sphereTube T i)) = K.toLink.sphereImage := by
    ext q
    simp [coreCircle, hg.tubes.mem_sphereImage_iff]
  exact ⟨Φ, hΦ', f, hf', (isHandleModel_handleCobordism g).nonempty_iso_extend_of_germ
    (isHandleModel_handleCobordism g') Filling.ball Φ hΦ' f hf' e (fun _ => false) b hδ
    (fun i q hq => by simp only [circleFlip, Bool.false_eq_true, if_false]; exact hgerm i q hq) fun
        p hp => hψ p (hcore ▸ hp)⟩

end BordismPresentation.Signature.Filling
