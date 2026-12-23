import Canon.Lemmas.ComplementaryLemmas.PeriodRing.AdicDerivation
import Mathlib.RingTheory.Perfectoid.FontaineTheta

/-!
# Fontaine's map as a map of algebras over the Witt vectors

Let `O` be a `p`-adically complete ring and `k → O^♭` a map of rings, for instance the map from the
field with `p` elements. It makes `𝔸_inf = W(O^♭)` and, through `θ`, also `O` algebras over `W(k)`,
and `θ : 𝔸_inf → O` is a map of algebras.
-/

noncomputable section

open Ideal WittVector

namespace ComplementaryLemmas

section Theta

variable {O k : Type*} [CommRing O] [CommRing k] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]

variable (O p) in
/-- The map from the field with `p` elements to the tilt of `O`. -/
abbrev primeFieldToTilt : ZMod p →+* PreTilt O p :=
  ZMod.castHom dvd_rfl _

variable (f : k →+* PreTilt O p)

/-- The ring `𝔸_inf = W(O^♭)` as an algebra over `W(k)`, for a map `k → O^♭`. -/
abbrev algebraInf : Algebra (WittVector p k) (WittVector p (PreTilt O p)) :=
  (WittVector.map f).toAlgebra

variable [IsAdicComplete (span {(p : O)}) O]

/-- The ring `O` as an algebra over `W(k)`, for a map `k → O^♭`. -/
abbrev algebraTheta : Algebra (WittVector p k) O :=
  ((fontaineTheta O p).comp (WittVector.map f)).toAlgebra

/-- Fontaine's `θ : 𝔸_inf → O` as a map of algebras over `W(k)`. -/
def thetaAlgHom :
    letI := algebraInf f
    letI := algebraTheta f
    WittVector p (PreTilt O p) →ₐ[WittVector p k] O :=
  letI := algebraInf f
  letI := algebraTheta f
  { fontaineTheta O p with commutes' := fun _ => rfl }

end Theta

section Completion

variable {W A O : Type*} [CommRing W] [CommRing A] [CommRing O] [Algebra W A] [Algebra W O] (p : ℕ)
  [IsAdicComplete (span {(p : O)}) O]

/-- The extension of a map `A → O` of `W`-algebras to the `p`-adic completion of `A`, for a
`p`-adically complete `W`-algebra `O`. -/
def completionLift (f : A →ₐ[W] O) : AdicCompletion (span {(p : A)}) A →ₐ[W] O where
  toRingHom := adicLift p f.toRingHom
  commutes' w := (adicLift_of p _ (algebraMap W A w)).trans (f.commutes w)

theorem completionLift_algebraMap (f : A →ₐ[W] O) (a : A) :
    completionLift p f (algebraMap A _ a) = f a :=
  adicLift_of p _ a

end Completion

end ComplementaryLemmas
