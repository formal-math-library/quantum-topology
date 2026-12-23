import Canon.Bridge.Proofs.Jacobi.Completed
import Canon.Bridge.Proofs.LMO.Geometry
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.LMO.Universal
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.OmegaUnique

/-!
# The value `Ω_n` of a framed link in the two parts of the library

If the classes `[ι_n(Ž)]` of corresponding Morse framed links agree, the image of
`LMO.omega n L` in the truncated algebra of the other part of the library is the value `Ω_n` there of every
framed link isotopic to the corresponding one. Kirby's theorem is not needed for this.

## Main results

* `LMO.isOmega_omega`: `omega n L` goes to a value `Ω_n` of a corresponding framed link.
* `LMO.isOmega_omega_of_isotopicB`: the same for a framed link isotopic to it.
-/

noncomputable section

open scoped Manifold ContDiff
open Jacobi Canon.FiniteType

namespace LMO

/-- Every framed unknot of the form `omega.unknot ε` corresponds to an unknot with framing
number `ε`. -/
theorem exists_spatialFramedLink_unknot (ε : ℤ) :
    ∃ (v : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3))
      (hv : ∀ i, Canon.IsFraming ((omega.unknot ε).toLink.toPeriodOne.curve i) (v i)),
      (omega.unknot ε).toLink.toPeriodOne.IsUnknot ∧
        ∀ i, (⟨(omega.unknot ε).toLink.toPeriodOne, v, hv⟩ :
          Canon.SpatialFramedLink).framingNumber i = ε := by
  obtain ⟨v, hv, h⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply
    (omega.unknot ε).toLink.toPeriodOne (omega.unknot ε).framing
  exact ⟨v, hv, Knot.Link.isUnknot_toPeriodOne_iff.2 Kontsevich.Invariance.unknot_isotopic_hump.symm, h⟩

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

/-- The class of an unknot with framing `ε ≠ 0` is a unit, and goes to an unknot class. -/
theorem isUnit_iotaClass_unknot_and {ε : ℤ} (hε : ε ≠ 0) :
    IsUnit (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot ε))) ∧
      Canon.FiniteType.LMO.IsUnknotValue n ε
        (Space.truncatedEquiv ℂ n (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot ε)))) := by
  obtain ⟨v, hv, hu, hf⟩ := exists_spatialFramedLink_unknot ε
  have h := hC (omega.unknot ε) v hv Kontsevich.Invariance.isMorse_hump hf
  refine ⟨(isUnit_map_iff (Space.truncatedEquiv ℂ n) _).1 (h.isUnit rfl fun i => ?_),
    ⟨_, hu, hf, h⟩⟩
  rw [hf i]
  exact hε

/-- The element `Ω_n(L)` goes to a value `Ω_n` of the corresponding framed link. -/
theorem isOmega_omega {k : ℕ} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : L.toLink.IsMorse) {v : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hv : ∀ i, Canon.IsFraming (L.toLink.toPeriodOne.curve i) (v i)}
    (hf : ∀ i, (⟨L.toLink.toPeriodOne, v, hv⟩ : Canon.SpatialFramedLink).framingNumber i =
      L.framing i) :
    Canon.FiniteType.LMO.IsOmega n ⟨L.toLink.toPeriodOne, v, hv⟩
      (Space.truncatedEquiv ℂ n (omega n L)) := by
  obtain ⟨hpu, hp⟩ := isUnit_iotaClass_unknot_and n hC one_ne_zero
  obtain ⟨hmu, hm⟩ := isUnit_iotaClass_unknot_and n hC (neg_ne_zero.2 one_ne_zero)
  obtain ⟨a, ha⟩ := hpu
  obtain ⟨b, hb⟩ := hmu
  rw [← ha] at hp
  rw [← hb] at hm
  let φ := (Space.truncatedEquiv ℂ n : Space.Truncated ℂ n →* TruncatedTrivalentAlgebra ℂ n)
  refine ⟨Units.map φ a, Units.map φ b, _, hp, hm, hC L v hv hL hf, ?_⟩
  have he : L.toLink = Knot.Link.ofPeriodOne L.toLink.toPeriodOne (Equiv.refl (Fin k)) :=
    (Knot.Link.ofPeriodOne_toPeriodOne _).symm
  rw [omega, ← ha, ← hb, Ring.inverse_unit, Ring.inverse_unit,
    Knot.IntFramedLink.posInertia_eq_sigmaPos
      (F := ⟨L.toLink.toPeriodOne, v, hv⟩) (e := Equiv.refl (Fin k)) he fun i => (hf i).symm,
    Knot.IntFramedLink.negInertia_eq_sigmaNeg
      (F := ⟨L.toLink.toPeriodOne, v, hv⟩) (e := Equiv.refl (Fin k)) he fun i => (hf i).symm]
  simp [φ, map_mul, map_pow]

/-- The element `Ω_n(L)` of a Morse framed link goes to a value `Ω_n` of every framed link whose
integer-framed link is isotopic to `L`. -/
theorem isOmega_omega_of_isotopicB {k : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hL : L.toLink.IsMorse)
    {F : Canon.SpatialFramedLink} {e : Fin k ≃ Fin F.numComponents}
    (h : (Knot.IntFramedLink.ofPeriodOne F e).IsotopicB L) :
    Canon.FiniteType.LMO.IsOmega n F (Space.truncatedEquiv ℂ n (omega n L)) := by
  obtain ⟨v, hv, hf⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply
    L.toLink.toPeriodOne L.framing
  have hG : Knot.IntFramedLink.ofPeriodOne ⟨L.toLink.toPeriodOne, v, hv⟩ (Equiv.refl (Fin k)) =
      L := by
    obtain ⟨K, f⟩ := L
    exact congr (congrArg Knot.IntFramedLink.mk (Knot.Link.ofPeriodOne_toPeriodOne K)) (funext hf)
  exact (isOmega_omega n hC hL hf).of_isIsotopicUnoriented
    ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB e (Equiv.refl (Fin k))).2
      (hG.symm ▸ h)).symm

end LMO

end
