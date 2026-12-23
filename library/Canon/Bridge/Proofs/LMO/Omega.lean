import Canon.LMO.Universal
import Canon.Bridge.Proofs.Jacobi.Completed
import Canon.Bridge.Proofs.Kirby.Assembly
import Canon.Bridge.Proofs.LMO.Geometry
import Canon.Bridge.Proofs.LMO.OmegaValue
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.OmegaTopologicalInvariance

/-!
# The elements `Ω_n` in the two parts of the library

If the classes `[ι_n(Ž)]` of corresponding Morse framed links agree, the image of
`LMO.omega n L` in the truncated algebra of the other part of the library is the value `Ω_n` there of a
corresponding framed link, so it depends only on the surgered manifold, and its part of degree
`n` is the part that enters the series `LMO.omegaSeries`.

## Main results

* `LMO.omega_eq_of_isSurgery`: `omega n L` depends only on the surgered oriented manifold.
* `LMO.exists_isMorse_isotopicB`: every framed link of the sphere has a Morse representative.
* `LMO.trivalentEquiv_topPart`: the parts of degree `n` agree.
-/

noncomputable section

open scoped Manifold ContDiff
open Jacobi Canon.FiniteType

namespace LMO

/-- The part of degree `n` of a class is that part in the other part of the library. -/
theorem trivalentEquiv_topPart (R : Type) [CommRing R] (n : ℕ) (y : Space.Truncated R n) :
    Space.trivalentEquiv R (omegaSeries.topPart R n y) =
      TruncatedTrivalentAlgebra.component R n n (Space.truncatedEquiv R n y) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (Space.component_truncatedEquiv_mk R le_rfl x).symm

/-- Every framed link of the sphere is isotopic, framings included, to the image of a Morse framed
link of space. -/
theorem exists_isMorse_isotopicB {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    ∃ L₀ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k,
      L₀.toLink.IsMorse ∧ L.IsotopicB L₀.toSphere := by
  obtain ⟨F, e, hF⟩ := L.exists_isotopicB_ofPeriodOne
  obtain ⟨G, hGF, hM⟩ := F.exists_isIsotopic_isMorse
  obtain ⟨a, -⟩ := id hGF
  refine ⟨Knot.IntFramedLink.ofPeriodOne G (e.trans a.symm), ?_, hF.trans
    ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere e (e.trans a.symm)).1
      hGF.symm.isIsotopicUnoriented)⟩
  have h1 : (Knot.Link.ofPeriodOne G.toLink (Equiv.refl _)).IsMorse := by
    rw [← Knot.Link.isMorse_toPeriodOne_iff]
    exact (Knot.Link.toPeriodOne_ofPeriodOne G.toLink).symm ▸ hM
  exact fun i t => h1 ((e.trans a.symm) i) t

variable (n : ℕ)
  (hC : ∀ {k : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (v : Fin k → ℝ → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ i, Canon.IsFraming (L.toLink.toPeriodOne.curve i) (v i)),
    L.toLink.IsMorse →
      (∀ i, (⟨L.toLink.toPeriodOne, v, hv⟩ : Canon.SpatialFramedLink).framingNumber i =
        L.framing i) →
      Canon.FiniteType.LMO.IsIotaValue n ⟨L.toLink.toPeriodOne, v, hv⟩
        (Space.truncatedEquiv ℂ n (omega.iotaClass ℂ n (modifiedIntegral L))))

include hC

/-- Every Morse framed link that presents `M` by surgery has a corresponding framed link that
presents a homeomorphic manifold of the other part of the library and has `omega n L` as its value. -/
theorem exists_isSurgeryPresentation_isOmega {k : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hL : L.toLink.IsMorse)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hM : Kirby.IsSurgery L.toSphere M o) :
    ∃ (F : Canon.SpatialFramedLink) (N : Canon.ClosedOrientedManifold 3),
      F.IsSurgeryPresentation N.orientation ∧
        Canon.AreOrientedHomeomorphic N.orientation o.toOther ∧
        Canon.FiniteType.LMO.IsOmega n F (Space.truncatedEquiv ℂ n (omega n L)) := by
  obtain ⟨v, hv, hf⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply
    L.toLink.toPeriodOne L.framing
  obtain ⟨N, hN, hh⟩ := hM.exists_isSurgeryPresentation_toSphere
    (F := ⟨L.toLink.toPeriodOne, v, hv⟩) (e := Equiv.refl (Fin k))
    (Knot.Link.ofPeriodOne_toPeriodOne _).symm fun i => (hf i).symm
  exact ⟨_, N, hN, hh, isOmega_omega n hC hL hf⟩

/-- The element `Ω_n(L)` depends only on the oriented manifold obtained by surgery on `L`. -/
theorem omega_eq_of_isSurgery {k k' : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k'}
    (hL : L.toLink.IsMorse) (hL' : L'.toLink.IsMorse)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] {o' : Manifold.Orientation (𝓡 3) M'}
    (hM : Kirby.IsSurgery L.toSphere M o) (hM' : Kirby.IsSurgery L'.toSphere M' o')
    {f : M ≃ₜ M'} (hf : o.HomeomorphPreserves o' f) : omega n L = omega n L' := by
  obtain ⟨F, N, hN, hh, hF⟩ := exists_isSurgeryPresentation_isOmega n hC hL hM
  obtain ⟨F', N', hN', hh', hF'⟩ := exists_isSurgeryPresentation_isOmega n hC hL' hM'
  exact (Space.truncatedEquiv ℂ n).injective
    ((Canon.FiniteType.LMO.omega_topological_invariant n).2 F F' N N' hN hN'
      ((hh.trans ⟨f, (o.homeomorphPreserves_toOther_iff o' f).2 hf⟩).trans hh'.symm) _ _ hF hF')

end LMO

end
