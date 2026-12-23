import Canon.Bridge.Proofs.LMO.SurgeryExistence
import Canon.Bridge.Proofs.Manifold.HomologySphereModel
import Canon.Lemmas.Kirby.ClosureSurgery
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# Results of surgery over any model as presented manifolds

`Kirby.IsSurgery` speaks of oriented manifolds over any model and in any universe and of framed
links in the 3-sphere; `Canon.ClosedOrientedManifold.IsPresentedBy` of bundled manifolds over `ℝ³`
and of framed links of `ℝ³` with normal fields.  A closed oriented 3-manifold is diffeomorphic to
a bundled one, and through that diffeomorphism every result of surgery is presented by the framed
links that correspond to the surgery links.

## Main results

* `Kirby.IsSurgery.isPresentedBy_other`: a result of surgery is presented.
* `Canon.ClosedOrientedManifold.IsPresentedBy.isSurgery`: conversely, a presented manifold is a
  result of surgery, homeomorphic closed 3-manifolds being diffeomorphic.
* `Manifold.Orientation.exists_homologySphere_other`: the bundled copy of a homology sphere.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Kirby

variable {n m : ℕ} {K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {F : Canon.SpatialFramedLink}
  {e : Fin m ≃ Fin F.numComponents}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A result of surgery on a framed link, copied into a bundled manifold by an
orientation-preserving diffeomorphism, is presented by every framed link that corresponds to a
link of space isotopic to the surgery link. -/
theorem IsSurgery.isPresentedBy_other (h : IsSurgery K M o) {T : Canon.ClosedOrientedManifold 3}
    (hT : o.Diffeomorphic (Manifold.Orientation.ofOther T.orientation))
    (hK : K.IsotopicB L.toSphere) (hl : L.toLink = Knot.Link.ofPeriodOne F.toLink e)
    (hf : ∀ i, L.framing i = F.framingNumber (e i)) : T.IsPresentedBy F :=
  ((h.of_isotopicB hK).of_diffeomorphic hT).exists_isSurgeryPresentation_toSphere hl hf

end Kirby

namespace Canon.ClosedOrientedManifold

variable {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {F : SpatialFramedLink} {e : Fin m ≃ Fin F.numComponents}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {T : ClosedOrientedManifold 3}

/-- A connected manifold presented by a framed link is the result of surgery on every
corresponding link of space, and so is each manifold it is a copy of. -/
theorem IsPresentedBy.isSurgery [ConnectedSpace T.carrier] (h : T.IsPresentedBy F)
    (hT : o.Diffeomorphic (Manifold.Orientation.ofOther T.orientation))
    (hl : L.toLink = Knot.Link.ofPeriodOne F.toLink e)
    (hf : ∀ i, L.framing i = F.framingNumber (e i)) : Kirby.IsSurgery L.toSphere M o := by
  obtain ⟨N, hN, g, hg⟩ := h
  obtain ⟨N', hN', hS⟩ := Kirby.exists_isSurgeryPresentation_and_isSurgery hl hf
  have : ConnectedSpace N.carrier := g.symm.surjective.connectedSpace g.symm.continuous
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_homeomorph _ _ g hg
  obtain ⟨ψ, hψ⟩ := hN'.exists_diffeomorph hN
  obtain ⟨Φ, hΦ⟩ := hT
  exact ((hS.of_diffeomorphic ⟨ψ, (Manifold.Orientation.preserves_ofOther_iff _ _ ψ).2 hψ⟩
    ).of_diffeomorphic ⟨φ, (Manifold.Orientation.preserves_ofOther_iff _ _ φ).2 hφ⟩
    ).of_diffeomorphic ⟨Φ.symm, hΦ.diffeomorph_symm⟩

end Canon.ClosedOrientedManifold

namespace Manifold.Orientation

/-- An oriented smooth integral homology sphere over any model and in any universe has a bundled
copy that is an integral homology sphere of the other part of the library. -/
theorem exists_homologySphere_other {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (o : Orientation I M)
    (hM : Manifold3.IsIntegralHomologySphere I M) :
    ∃ T : Canon.ClosedOrientedManifold 3, Canon.IsIntegralHomologySphere T.carrier ∧
      o.Diffeomorphic (ofOther T.orientation) := by
  have := FiniteDimensional.of_finrank_eq_succ hM.1
  obtain ⟨T, Φ, hΦ⟩ := o.exists_orientedHomologySphere_other hM
  exact ⟨T.toClosedOrientedManifold, T.isIntegralHomologySphere, Φ, hΦ⟩

end Manifold.Orientation
