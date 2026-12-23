/-
The exterior of a link inside the result of surgery on it, and the values of classes on the
meridians.
-/
import Canon.Kirby.Surgery
import Canon.Manifold.GeneralisedSpinStructure
import Canon.Manifold3.OrientedSurgery

/-!
# Meridians of a surgery

Surgery on a framed link `L` in the 3-sphere gives a manifold `M` that contains the exterior of
the link.  A class on `M`, or on its frame bundle, is described by its values on the meridians of
the components: a class in `H¹(M; G)` by the values on the meridians themselves, and a
`(G, c)`-spin structure by the values of its difference from that of the sphere on the exterior.

## Main definitions

* `Knot.Tube.positiveMeridian T i`: the meridian of a component outside the closed tube, linking
  the component positively.
* `Kirby.IsSurgeryExterior L T M o g`: the map `g` of the exterior into `M` exhibits `(M, o)` as
  the result of surgery on `L` along the tube `T`.
* `Kirby.IsMeridianClassValue h g T i a`: the class `h` of `M` has the value `a` on a meridian.
* `Manifold.GeneralisedSpinStructure.IsMeridianValue σ g T i a`: the difference of `σ` and the
  structure of the sphere has the value `a` on a meridian.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

open Classical in
/-- The positive meridian of the `i`-th component of a link in the 3-sphere, at radius `2` in the
coordinates of the tube `T`, so outside the closed tube: the closed curve `z ↦ T i (0, 2 z)` of
the unit circle if the parametrisation `T i` preserves orientation, and `z ↦ T i (0, 2 z̄)`
otherwise.  Its linking number with the component is `1`. -/
def positiveMeridian (T : Tube L) (i : Fin n) :
    C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun z :=
    if (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
        (Manifold.sphereOrientation 3) (T i) then
      T i (0, 2 * (z : ℂ))
    else T i (0, 2 * (starRingEnd ℂ) (z : ℂ))
  continuous_toFun := by
    split_ifs
    · exact (T.contMDiff i).continuous.comp
        (continuous_const.prodMk (continuous_const.mul continuous_subtype_val))
    · exact (T.contMDiff i).continuous.comp (continuous_const.prodMk
        (continuous_const.mul (Complex.continuous_conj.comp continuous_subtype_val)))

end Knot.Tube

namespace Kirby

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The map `g` exhibits the oriented manifold `(M, o)` as the result of surgery on the framed
link `L` along the tube `T`: the parallels of the tube have the framings as linking numbers with
their components, a homeomorphism of `M` onto the boundary of the trace of the surgery carries
`g x` to the point `x` of that boundary for every `x` of the sphere outside the open tube, and
outside the closed tube `g` is smooth and carries the orientation of the sphere to `o`.  So `g`
is the inclusion of the exterior of the link in `M`.  These are the data whose existence
`Kirby.IsSurgery` asserts.

See more: lyubashenko-invariants-mcg p.51
See more: lyubashenko-invariants-mcg p.52
Convention: the data of `Kirby.IsSurgery`, named; the values of `g` inside the open tube carry no meaning. -/
def IsSurgeryExterior (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (T : Knot.Tube L.toLink) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Prop :=
  (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
    (∃ h : M ≃ₜ Trace.surgeredSphere (attachingMap T),
      ∀ x, x ∉ T.openTube →
        (h (g x) : Trace (attachingMap T)) =
          Trace.ball (attachingMap T) ⟨x, sphere_subset_closedBall x.2⟩) ∧
    ContMDiffOn (𝓡 3) I ∞ g T.closedTubeᶜ ∧
    ∀ x, x ∉ T.closedTube → (Manifold.sphereOrientation 3).PreservesAt o g x

/-- The class `h ∈ H¹(M; G)`, a homomorphism from the fundamental group of the connected manifold
`M` to the abelian group `G`, has the value `a` on the meridian of the `i`-th component of the
link: the map `g` of the exterior makes of the positive meridian of the tube `T` a closed curve of
`M`, and an element of the fundamental group that is freely homotopic to this curve goes to `a`.
There is at most one such value, and none when the image of the meridian is no closed curve in
the component of the base point.

See more: bbc-spin-modular-categories p.20
Convention: the meridian links its component `+1` and is read in the manifold through the inclusion `g` of the exterior; a homomorphism to an abelian group takes one value on a free loop. -/
def IsMeridianClassValue {M : Type*} [TopologicalSpace M] {x₀ : M} {G : Type*} [CommGroup G]
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : FundamentalGroup M x₀ →* G) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (T : Knot.Tube L) (i : Fin n) (a : G) : Prop :=
  ∃ (γ : C(Circle, M)) (u : FundamentalGroup M x₀),
    (∀ z, γ z = g (T.positiveMeridian i z)) ∧ FundamentalGroup.RepresentsLoop u γ ∧ h u = a

end Kirby

namespace Manifold.GeneralisedSpinStructure

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [ConnectedSpace M] {o : Orientation (𝓡 3) M}
  {p₀ : OrientedFrameBundle o} {G : Type*} [CommGroup G] {c : G}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The difference of the `(G, c)`-spin structure `σ` of `M` and the one `σ₀` of the 3-sphere,
on the exterior of the link, has the value `a` on the meridian of the `i`-th component: some loop
`γ` of frames of the sphere over the positive meridian of the tube `T` has an image `γ'` under the
differential of the map `g` of the exterior into `M`, both read by elements of the fundamental
groups, and for every such pair of loops one has `σ γ' = a * σ₀ γ`.

The 3-sphere has one `(G, c)`-spin structure when `c * c = 1`, and the differences of `σ` and
`σ₀` on loops of frames over one curve agree, so there is one such value.  Without a pair of
loops, as when the differential of `g` degenerates on the meridian, there is none.

See more: bbc-spin-modular-categories p.21
Convention: the coefficient `s_i` of the source is this value; the meridian links its component `+1`; the difference is `σ` divided by the structure of the sphere, in multiplicative notation. -/
def IsMeridianValue (σ : GeneralisedSpinStructure o p₀ c)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (T : Knot.Tube L) (i : Fin n) (a : G) :
    Prop :=
  (∃ (q₀ : OrientedFrameBundle (sphereOrientation 3))
    (σ₀ : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀ →* G),
    IsGeneralisedSpinClass c σ₀ ∧
      ∃ (γ : C(Circle, OrientedFrameBundle (sphereOrientation 3)))
        (γ' : C(Circle, OrientedFrameBundle o)),
        (∀ z, (γ z).1.1 = T.positiveMeridian i z) ∧ OrientedFrameBundle.IsImageLoop g γ γ' ∧
          (∃ u : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀,
            FundamentalGroup.RepresentsLoop u γ) ∧
          ∃ u' : FundamentalGroup (OrientedFrameBundle o) p₀,
            FundamentalGroup.RepresentsLoop u' γ') ∧
  ∀ (q₀ : OrientedFrameBundle (sphereOrientation 3))
    (σ₀ : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀ →* G),
    IsGeneralisedSpinClass c σ₀ →
      ∀ (γ : C(Circle, OrientedFrameBundle (sphereOrientation 3)))
        (γ' : C(Circle, OrientedFrameBundle o)),
        (∀ z, (γ z).1.1 = T.positiveMeridian i z) → OrientedFrameBundle.IsImageLoop g γ γ' →
          ∀ (u : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀)
            (u' : FundamentalGroup (OrientedFrameBundle o) p₀),
            FundamentalGroup.RepresentsLoop u γ → FundamentalGroup.RepresentsLoop u' γ' →
              σ.1 u' = a * σ₀ u

end Manifold.GeneralisedSpinStructure
