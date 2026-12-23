/-
The image of a coherent system of orientations under a diffeomorphism.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# Images of systems of orientations

A diffeomorphism that carries two submanifolds to two others carries the classes of discs between
them, the representatives of these classes and their operators.  So it carries a coherent system of
orientations to another one, its image.

## Main definitions

* `FarFloer.ContactIndependence.IsImageOrientation`: one system is the image of another.
-/

open scoped Manifold ContDiff
open Set SingularInstanton HeegaardFloer

noncomputable section

namespace FarFloer.ContactIndependence

variable {d d' : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace (Fin d' → ℂ) X']

/-- The vectors of `ℂ^d` as vectors of `ℂ^{d'}`, for equal `d` and `d'`. -/
def castVectors (h : d = d') : (Fin d → ℂ) ≃L[ℝ] (Fin d' → ℂ) :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℂ) (finCongr h)

/-- The *image* of the representative `r` under the diffeomorphism `Φ`: its map is that of `r`
followed by `Φ`, its frame that of `r` followed by the differential of `Φ`, and its potential that
of `r`. -/
def imageRep (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d' → ℂ)⟯ X') (h : d = d')
    (r : StripRep d X) : StripRep d' X' :=
  let R : (Fin d → ℂ) →L[ℝ] (Fin d' → ℂ) := castVectors h
  let R' : (Fin d' → ℂ) →L[ℝ] (Fin d → ℂ) := (castVectors h).symm
  let A (x : X) : (Fin d → ℂ) →L[ℝ] (Fin d' → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) Φ x
  let A' (x : X') : (Fin d' → ℂ) →L[ℝ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d' → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ.symm x
  (fun p => Φ (r.map p), fun p => A (r.map p) ∘L r.frame p ∘L R',
    fun p => R ∘L r.coframe p ∘L A' (Φ (r.map p)), fun p => R ∘L r.potential p ∘L R')

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X']
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X')} {Tα Tβ : Set X} {Tα' Tβ' : Set X'}

/-- The coherent system `o'` of orientations is the *image* of the system `o` under the
diffeomorphism `Φ`, for a path `J` of almost complex structures and its image `J'`.  The
diffeomorphism carries the two subsets of `o` to those of `o'`, so it carries a class of discs `φ`
to a class `φ'` and the operators over `φ` to operators over `φ'`.  An operator over `φ` is oriented
by `o` as its image is by `o'`.  Where framings can be carried along all deformations of the
operators, the two paths may be deformed together, by
`Supplements.ContactIndependence.isImageOrientation_of_joined`; in a Heegaard diagram of positive
genus the signs at one path fix those at all, by
`Supplements.ContactIndependence.sign_eq_of_sign_eq_diagram`.

See more: standard textbooks
Convention: one pair of paths `J`, `J'` is compared, as the orientations depend continuously on the path; in a Heegaard diagram this fixes the signs at all its paths, which are almost complex; in general `J` may be any path of endomorphisms for which `o` is a system. -/
structure IsImageOrientation (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d' → ℂ)⟯ X')
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X')
    (o : CoherentOrientation 𝒥 Tα Tβ) (o' : CoherentOrientation 𝒥' Tα' Tβ') : Prop where
  /-- The two manifolds have one dimension. -/
  dim_eq : d = d'
  /-- The first subset goes to the first one. -/
  image_lower : Φ '' Tα = Tα'
  /-- The second subset goes to the second one. -/
  image_upper : Φ '' Tβ = Tβ'
  /-- The path `J` is one of `o`. -/
  mem : J ∈ 𝒥
  /-- The path `J'` is one of `o'`. -/
  mem' : J' ∈ 𝒥'
  /-- The differential carries `J` to `J'`. -/
  intertwines : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (v : Fin d → ℂ),
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) Φ x (J s x v) =
      J' s (Φ x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) Φ x v)
  /-- A framing over a class has in `o` the sign that it has over the image class in `o'`. -/
  sign_eq ⦃x y : ↥(Tα ∩ Tβ)⦄ ⦃x' y' : ↥(Tα' ∩ Tβ')⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
    (φ' : WhitneyClass Tα' Tβ' (x' : X') y') (r : StripRep d X) (b : StripBorder d) :
    r.IsOver φ → (imageRep Φ dim_eq r).IsOver φ' →
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      o'.sign φ' J' (imageRep Φ dim_eq r) (dim_eq ▸ b) = o.sign φ J r b

end FarFloer.ContactIndependence

end
