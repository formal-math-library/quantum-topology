import Canon.Bridge.Proofs.Kontsevich.Integral
import Canon.Bridge.Proofs.LMO.Iota
import Canon.Lemmas.Kontsevich.FramedLinkInvariant
import Canon.Lemmas.FurtherNotions.ModifiedIntegral
import Canon.Other.Proofs.FiniteType.LMO.Omega
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Convergence
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedLink
import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy

/-!
# The modified Kontsevich integral in the two parts of the library

For a Morse link with integer framings, and the link of period one with a framing field of those
framing numbers, the modified integral of the other part of the library, read here, is `LMO.modifiedIntegral`;
so the classes of their images under `ι_n` agree.

## Main results

* `Kontsevich.exists_isModifiedKontsevichIntegral`
* `LMO.isIotaValue_iotaClass_modifiedIntegral`
-/

noncomputable section

open scoped Manifold ContDiff
open ChordDiagram
open Canon.FiniteType (Skeleton FramedChordSpace ChordSpace CircleChordSeries UnframedCircleSeries)

namespace ChordDiagram

variable {k : ℕ} {R : Type*} [CommRing R]

/-- The actions at the components of a list are the connected sums along its circles. -/
theorem Space.Completed.ofFramedTerms_foldr (z : Fin k → CircleChordSeries R) (l : List (Fin k))
    (Y : ∀ m, FramedChordSpace R (Skeleton.circles k) m) :
    Space.Completed.ofFramedTerms
        (l.foldr (fun i => CircleChordSeries.connectSumAt (.inl i) (z i)) Y) =
      l.foldr (fun i x =>
          Space.Completed.connectedSum i (Space.Completed.ofCircleSeries (z i)) x)
        (Space.Completed.ofFramedTerms Y) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, Space.Completed.ofFramedTerms_connectSumAt, ih]

/-- The actions of unframed series at the components of a list are the connected sums along its
circles. -/
theorem Completed.ofUnframedTerms_foldr (z : Fin k → UnframedCircleSeries R) (l : List (Fin k))
    (Y : ∀ m, ChordSpace R (Skeleton.circles k) m) :
    Completed.ofUnframedTerms
        (l.foldr (fun i => UnframedCircleSeries.connectSumAt (.inl i) (z i)) Y) =
      l.foldr (fun i x => Completed.connectedSum i (Completed.ofCircleSeries (z i)) x)
        (Completed.ofUnframedTerms Y) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, Completed.ofUnframedTerms_connectSumAt, ih]

end ChordDiagram

namespace Kontsevich

/-- The inverse of the integral of the hump in the other part of the library is the inverse here. -/
theorem ofCircleSeries_nu {H : ∀ m, ChordSpace ℂ Skeleton.circle m} {ν : UnframedCircleSeries ℂ}
    (hH : Canon.Kontsevich.hump.IsKontsevichIntegral H)
    (hν : ν * UnframedCircleSeries.mk H = 1) :
    Completed.ofCircleSeries ν = Ring.inverse (integral hump) := by
  have h := congrArg Completed.ofCircleSeries hν
  rw [Completed.ofCircleSeries_mul, Completed.ofCircleSeries_one, Completed.ofCircleSeries_mk,
    ofUnframedTerms_eq_integral_hump hH] at h
  rw [← one_mul (Ring.inverse (integral hump)), ← h, mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_integral hump), mul_one]

variable {k : ℕ}

/-- The lifted inverse of the integral of the hump is `ν`. -/
theorem ofCircleSeries_deframe_nu {H : ∀ m, ChordSpace ℂ Skeleton.circle m}
    {ν : UnframedCircleSeries ℂ} (hH : Canon.Kontsevich.hump.IsKontsevichIntegral H)
    (hν : ν * UnframedCircleSeries.mk H = 1) :
    Space.Completed.ofCircleSeries ν.deframe = LMO.modifiedIntegral.nu := by
  rw [framedIntegral.toFramed_ofCircleSeries, ofCircleSeries_nu hH hν,
    framedIntegral.toFramed_ringInverse (isUnit_integral hump), LMO.modifiedIntegral.nu,
    framedIntegral_hump_zero_eq_toFramed]

/-- The maxima correction of the link of period one is the quotient by powers of the integral of
the hump. -/
theorem ofUnframedTerms_maximaCorrection
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hL : L.IsMorse)
    {Z : ∀ m, ChordSpace ℂ (Skeleton.circles k) m} (hZ : L.toPeriodOne.IsKontsevichIntegral Z)
    {H : ∀ m, ChordSpace ℂ Skeleton.circle m} {ν : UnframedCircleSeries ℂ}
    (hH : Canon.Kontsevich.hump.IsKontsevichIntegral H)
    (hν : ν * UnframedCircleSeries.mk H = 1) :
    Completed.ofUnframedTerms (L.toPeriodOne.maximaCorrection ν Z) =
      finalIntegral.ofMorse L := by
  refine (Completed.ofUnframedTerms_foldr (k := k)
    (fun i => ν ^ (L.toPeriodOne.numCriticalPoints i / 2)) (List.finRange k) Z).trans ?_
  rw [ofUnframedTerms_eq_integral L hL hZ]
  simp only [Completed.ofCircleSeries_pow, ofCircleSeries_nu hH hν,
    Knot.Link.numCriticalPoints_toPeriodOne]
  rfl

/-- A Morse link with integer framings has a modified integral in the other part of the library, which read
here is the modified integral. -/
theorem exists_isModifiedKontsevichIntegral
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL : L.toLink.IsMorse)
    (v : Fin k → ℝ → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ i, Canon.IsFraming (L.toLink.toPeriodOne.curve i) (v i))
    (hf : ∀ i, (⟨L.toLink.toPeriodOne, v, hv⟩ : Canon.SpatialFramedLink).framingNumber i =
      L.framing i) :
    ∃ J : ∀ m, FramedChordSpace ℂ (Skeleton.circles k) m,
      (⟨L.toLink.toPeriodOne, v, hv⟩ : Canon.SpatialFramedLink).IsModifiedKontsevichIntegral J ∧
        Space.Completed.ofFramedTerms J = LMO.modifiedIntegral L := by
  obtain ⟨Z, hZ⟩ := Canon.Link.exists_isKontsevichIntegral
    ((Knot.Link.isMorse_toPeriodOne_iff L.toLink).2 hL)
  obtain ⟨H, ν, hH, hν⟩ := Canon.SpatialFramedLink.exists_nu
  refine ⟨_, ⟨_, H, ν, ⟨Z, H, ν, hZ, hH, hν, rfl⟩, hH, hν, rfl⟩, ?_⟩
  refine (Space.Completed.ofFramedTerms_foldr (k := k) (fun _ => ν.deframe) (List.finRange k)
    _).trans ?_
  simp only [ofCircleSeries_deframe_nu hH hν, FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse hL]
  congr 1
  refine (Space.Completed.ofFramedTerms_foldr (k := k)
    (fun i => Canon.FiniteType.framingFactor
      ((⟨L.toLink.toPeriodOne, v, hv⟩ : Canon.SpatialFramedLink).framingNumber i))
    (List.finRange k) _).trans ?_
  simp only [framedIntegral.ofCircleSeries_framingFactor, finalFramedIntegral_eq_foldr_toFramed]
  rw [← ofUnframedTerms_maximaCorrection hL hZ hH hν]
  erw [← framedIntegral.toFramed_ofUnframedTerms]
  refine congrArg (fun f => List.foldr f _ (List.finRange k)) (funext fun i => funext fun x => ?_)
  exact congrArg
    (fun w : ℤ => Space.Completed.connectedSum i (framedIntegral.expTheta ((w : ℂ) / 2)) x) (hf i)

end Kontsevich

namespace LMO

/-- The class of the image under `ι_n` of the modified integral goes to the value of the framed
link of period one. -/
theorem isIotaValue_iotaClass_modifiedIntegral (n : ℕ) {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (v : Fin k → ℝ → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ i, Canon.IsFraming (L.toLink.toPeriodOne.curve i) (v i)) (hL : L.toLink.IsMorse)
    (hf : ∀ i, (⟨L.toLink.toPeriodOne, v, hv⟩ : Canon.SpatialFramedLink).framingNumber i =
      L.framing i) :
    Canon.FiniteType.LMO.IsIotaValue n ⟨L.toLink.toPeriodOne, v, hv⟩
      (Jacobi.Space.truncatedEquiv ℂ n (omega.iotaClass ℂ n (modifiedIntegral L))) := by
  obtain ⟨J, hJ, e⟩ := Kontsevich.exists_isModifiedKontsevichIntegral L hL v hv hf
  refine ⟨_, J, Canon.SpatialFramedLink.isIsotopic_refl _, hJ, ?_⟩
  rw [← e, truncatedEquiv_iotaClass]
  exact congrArg (Canon.FiniteType.LMO.iotaSeries n)
    (funext fun d => (Space.toFramed_ofFramed k d ℂ (J d)).symm)

end LMO

end
