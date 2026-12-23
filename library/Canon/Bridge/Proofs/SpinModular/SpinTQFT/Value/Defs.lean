/-
The spin value of a closed manifold with a coloured framed link.
-/
import Canon.Bridge.Proofs.SpinModular.FrameClasses.Matrix
import Canon.Bridge.Proofs.SpinModular.Link.Apart
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Colour
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PresentationFunctional

/-!
# The spin value of a manifold with a coloured link

Let `L` be a framed link in a closed oriented 3-manifold with polynomial colours of given parities
and let `s` be a class on the frames of the complement of `L`.  On a surgery presentation with `L`
read in space off the surgery link the class has linking parities with the surgery components,
and the spin value is the normalised bracket of the surgery link coloured by the parts of the
Kirby colour of these parities, beside `L` with its colours.

## Main definitions

* `Canon.SpinModular.HasParitiesBeside`: the class has given parities about a link and beside
  another one.
* `Canon.SpinModular.IsSpinPairValue`: the spin values.
-/

noncomputable section

open Polynomial Function Set
open scoped Manifold ContDiff

namespace Canon.SpinModular

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The normalisation of a bracket beside the surgery link `F` at level `p`. -/
def surgeryNorm (a : ℂˣ) (p : ℕ) (F : SpatialFramedLink) : ℂ :=
  LinkDiagram.so3Eta p a ^ (1 + F.numComponents) *
    LinkDiagram.bhmvKappa p a ^ (-(IntegralForm.signature F.linkingMatrix))

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

/-- The first homology of the frames off a subset `X`. -/
abbrev OffClass (o : ManifoldOrientation (𝓡 3) M) (X : Set M) :=
  singularHomology 1 ↥(framesOver o Xᶜ) →+ ZMod 2

/-- On the frames of every framed knot off the links `F` and `R` of space, carried by `ψ`, the
class `s` is one more than the framing number, plus the parities `v` and `e` weighted by the
linking numbers of the knot with `F` and with `R`. -/
def HasParitiesBeside (F R : SpatialFramedLink) (ψ : SphereThree → M) {X : Set M}
    (s : OffClass o X) (v : Fin F.numComponents → ZMod 2) (e : Fin R.numComponents → ZMod 2) :
    Prop :=
  ∀ (K : SpatialFramedLink) (i : Fin K.numComponents),
    (∀ t, K.curve i t ∉ F.toLink.image) → (∀ t, K.curve i t ∉ R.toLink.image) →
    ∀ γ : C(Circle, ↥(framesOver o Xᶜ)),
    K.IsFrameCurve (ψ ∘ toSphereThree) i
      ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(framesOver o Xᶜ), PositiveFrames o 3)).comp γ) →
    ∀ (lk : Fin F.numComponents → ℤ) (lk' : Fin R.numComponents → ℤ),
      (∀ j, (lk j : ℝ) = gaussLinkingIntegral (K.curve i) (F.curve j)) →
      (∀ j, (lk' j : ℝ) = gaussLinkingIntegral (K.curve i) (R.curve j)) →
      s (closedCurveClass γ) = 1 + (K.framingNumber i : ZMod 2) +
        ∑ j, (lk j : ZMod 2) * v j + ∑ j, (lk' j : ZMod 2) * e j

/-- The parities `v` of the surgery components are admissible beside `R` with the parities `e`:
each component links the parities as often as its framing number, modulo two. -/
def IsAdmissibleBeside {F R : SpatialFramedLink} (h : R.IsApart F)
    (v : Fin F.numComponents → ZMod 2) (e : Fin R.numComponents → ZMod 2) : Prop :=
  ∀ i, (F.framingNumber i : ZMod 2) + ∑ j, (F.linkingMatrix i j : ZMod 2) * v j +
    ∑ j, (loopLinking h j i : ZMod 2) * e j = 0

/-- The number `z` is a spin value of the manifold with the link `L` coloured by the polynomials
`P` of parities `e`, at the class `s` on the frames of the complement of `L`: on a gluing along a
link `F` with `L` read off `F` as `R`, the class has admissible parities `v` about `F` and the
parities `e` about `R`, and `z` is the normalised bracket of the union, `R` coloured by `P` and
`F` by the parts `v` of the Kirby colour. -/
def IsSpinPairValue (r : ℕ) (a : ℂˣ) (o : ManifoldOrientation (𝓡 3) M) (L : FramedLink (𝓡 3) M)
    (P : Fin L.numComponents → ℂ[X]) (e : Fin L.numComponents → ZMod 2)
    (s : OffClass o L.image) (z : ℂ) : Prop :=
  ∃ (F R : SpatialFramedLink) (h : R.IsApart F)
    (τ : Fin F.numComponents → ℝ × ℂ → E3) (ψ : SphereThree → M)
    (σ : Fin F.numComponents → ℝ × ℂ → M) (ι : Fin L.numComponents ≃ Fin R.numComponents)
    (v : Fin F.numComponents → ZMod 2),
    F.toLink.HasTubeFramings τ F.framingNumber ∧ F.toLink.IsSurgeryGluing o τ ψ σ ∧
      (∀ j t, L.band j t =
        tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band (ι j) t)) ∧
      HasParitiesBeside F R ψ s v (e ∘ ι.symm) ∧ IsAdmissibleBeside h v (e ∘ ι.symm) ∧
      z = surgeryNorm a (2 * r) F * Skein.SpaceBracket.threadValue a (R.join F h).toFramedLink
        (Fin.append (P ∘ ι.symm) fun i => spinKirbyColour a r (v i) :
          Fin (R.numComponents + F.numComponents) → ℂ[X])

end Canon.SpinModular

end
