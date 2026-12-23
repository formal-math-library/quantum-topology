import Canon.AlgebraicTopology.InstantonFloer.Singular.KnotHomology
import Canon.AlgebraicTopology.InstantonFloer.Functor
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.Away.Basic

open Set Topology TensorProduct
open scoped Manifold ContDiff Real

namespace InstantonFloer

/-- A framed knot `K` in `Y`: a closed tubular neighbourhood `τ : S¹ × D² → Y` (a topological
embedding on `|w| ≤ 1`); `K = τ(S¹ × 0)`, the framing longitude is `z ↦ τ(z, 1)` and the meridian
`w ↦ τ(1, w)`, `|w| = 1`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.4, unnumbered.
Catalogue: qt-con-the-3-manifold-t-k-3-associated-to-a-framed-knot. -/
structure FramedKnot (Y : OrientedThreeManifold) where
  /-- The tube `τ`. -/
  tube : Circle × ℂ → Y.Y
  isEmbedding : IsEmbedding ((univ ×ˢ Metric.closedBall (0 : ℂ) 1).domRestrict tube)

/-- The open tube `τ(S¹ × {|w| < 1})`; its complement is the knot exterior `Y ∖ int N(K)`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.4, unnumbered.
Catalogue: qt-con-the-3-manifold-t-k-3-associated-to-a-framed-knot. -/
def FramedKnot.openTube {Y : OrientedThreeManifold} (K : FramedKnot Y) : Set Y.Y :=
  K.tube '' (univ ×ˢ Metric.ball 0 1)

/-- The tube around the coordinate circle `C = S¹ × 1 × 1` of `T³ = S¹ × S¹ × S¹`:
`(z, w) ↦ (z, e^{i Re w / 2}, e^{i Im w / 2})`, with the product framing.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.4, unnumbered.
Catalogue: qt-con-the-3-manifold-t-k-3-associated-to-a-framed-knot. -/
noncomputable def coordinateTube (p : Circle × ℂ) : Circle × Circle × Circle :=
  (p.1, Circle.exp (p.2.re / 2), Circle.exp (p.2.im / 2))

/-- `T³_K`: a closed connected oriented 3-manifold `Z` with closed embeddings of the exterior of
`K` and of `T³ ∖ int N(C)`, covering `Z`, meeting exactly in the boundary torus, glued by
`τ(a, b) ~ N_C(b, a)` (longitude of `K` to meridian of `C`, meridian of `K` to longitude of `C`);
the first is smooth and orientation-preserving off the closed tube, which orients `Z`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.4, unnumbered.
Catalogue: qt-con-the-3-manifold-t-k-3-associated-to-a-framed-knot. -/
structure TorusSurgery {N : OrientedThreeManifold} (K : FramedKnot N) extends OrientedThreeManifold
    where
  /-- The inclusion of the knot exterior. -/
  inclKnot : N.Y → Y
  /-- The inclusion of `T³ ∖ int N(C)`. -/
  inclTorus : Circle × Circle × Circle → Y
  isClosedEmbedding_knot : IsClosedEmbedding (K.openTubeᶜ.domRestrict inclKnot)
  isClosedEmbedding_torus :
    IsClosedEmbedding ((coordinateTube '' (univ ×ˢ Metric.ball 0 1))ᶜ.domRestrict inclTorus)
  union_eq : inclKnot '' K.openTubeᶜ ∪ inclTorus '' (coordinateTube '' (univ ×ˢ Metric.ball 0 1))ᶜ =
    univ
  inter_eq : inclKnot '' K.openTubeᶜ ∩ inclTorus '' (coordinateTube '' (univ ×ˢ Metric.ball 0 1))ᶜ =
    range fun q : Circle × Circle => inclKnot (K.tube (q.1, q.2))
  glue : ∀ a b : Circle, inclKnot (K.tube (a, b)) = inclTorus (coordinateTube (b, a))
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ inclKnot (K.tube '' (univ ×ˢ Metric.closedBall 0 1))ᶜ
  isPreserving : ∀ y ∉ K.tube '' (univ ×ˢ Metric.closedBall 0 1),
    0 < (((N.orientation.sign y * orientation.sign (inclKnot y) : ℤˣ) : ℤ) : ℝ) *
      LinearMap.det (show _ →L[ℝ] _ from mfderiv (𝓡 3) (𝓡 3) inclKnot y).toLinearMap

/-- The coordinate torus `{x₃ = -1}` of `T³`, parallel to `C` and disjoint from it.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.4, unnumbered.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
def torusModelR : Set (Circle × Circle × Circle) := {x | x.2.2 = Circle.exp π}

/-- The coordinate circle `{x₁ = 1, x₂ = -1}` of `T³`, transverse to `{x₃ = -1}`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.4, unnumbered.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
def circleModelOmegaOne : Set (Circle × Circle × Circle) := {x | x.1 = 1 ∧ x.2.1 = Circle.exp π}

namespace TorusSurgery

variable {N : OrientedThreeManifold} {K : FramedKnot N} (S : TorusSurgery K)

/-- The torus `R ⊆ T³_K`, the image of the coordinate torus `{x₃ = -1}` of the `T³` summand.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.4, unnumbered.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
def torusR : Set S.Y := S.inclTorus '' torusModelR

/-- The circle `ω₁ ⊆ T³_K`, the image of the coordinate circle `{x₁ = 1, x₂ = -1}`, meeting `R`
once.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.4, unnumbered.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
def circleOmegaOne : Set S.Y := S.inclTorus '' circleModelOmegaOne

/-- The base point `(1, -1, 1)` of the `T³` summand, off `R`, at which `H¹(T³_K; ℤ/2)` is read.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.4, unnumbered.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
noncomputable def basePoint : S.Y := S.inclTorus (1, Circle.exp π, 1)

/-- `γ` crosses `R` at `t`: near `t` it runs through the collar `(a, b, r) ↦ (a, b, e^{i(π + r)})`,
`|r| < 1`, with `r` strictly monotone.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.4, unnumbered.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
def IsCrossingR (γ : unitInterval → S.Y) (t : unitInterval) : Prop :=
  ∃ U ∈ 𝓝 t, ∃ (u : unitInterval → Circle × Circle) (r : unitInterval → ℝ),
    (∀ s ∈ U, γ s = S.inclTorus ((u s).1, (u s).2, Circle.exp (π + r s)) ∧ |r s| < 1) ∧
      (StrictMonoOn r U ∨ StrictAntiOn r U)

/-- `h ∈ H¹(T³_K; ℤ/2) = Hom(π₁, ℤ/2)` is dual to `[R]`: on every loop meeting `R` finitely often,
each time crossing it, `h` is the parity of the number of meetings.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.4, unnumbered.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
def IsDualToR (h : FundamentalGroup S.Y S.basePoint →* Multiplicative (ZMod 2)) : Prop :=
  ∀ γ : Path S.basePoint S.basePoint, (γ ⁻¹' S.torusR).Finite →
    (∀ t ∈ γ ⁻¹' S.torusR, S.IsCrossingR γ t) →
      h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        Multiplicative.ofAdd ((γ ⁻¹' S.torusR).ncard : ZMod 2)

/-- `ψ ⊆ H¹(T³_K; ℤ/2)`, the subgroup generated by the class dual to `[R]`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.4, unnumbered.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
noncomputable def psi : Subgroup (FundamentalGroup S.Y S.basePoint →* Multiplicative (ZMod 2)) :=
  Subgroup.closure {h | S.IsDualToR h}

/-- `(T³_K, ω₁)` is an object of `w`: `ω₁` is smoothly embedded (`IsSmoothSubmanifold`: slice
charts of the smooth atlas of `T³_K`) and non-integral, so that `I : w → p-group`
is defined on it.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, p. 74, prose.
Catalogue: qt-def-instanton-knot-homology-khi. -/
def OmegaOneAdmissible : Prop :=
  IsSmoothSubmanifold (𝓡 3) S.circleOmegaOne ∧
    ∃ T F, IsTransverseSurface S.circleOmegaOne T F ∧ Odd F.card

/-- `(T³_K, ω₁)` as an object of `w`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, p. 74, prose.
Catalogue: qt-def-instanton-knot-homology-khi. -/
def withOmegaOne (h : S.OmegaOneAdmissible) : {X : ThreeManifoldWithCurve // X.IsNonIntegral} :=
  ⟨{ S.toOrientedThreeManifold with curve := S.circleOmegaOne, isSmoothSubmanifold := h.1 }, h.2⟩

end TorusSurgery

/-- The group `I^{ω₁}(T³_K)` of the functor data `I`, `W` on closed 3-manifolds with a curve. It is
Floer's knot homology `I^Floer(Y, K)` when these data are the instanton homology and the maps of
cobordisms that Floer constructs; they are an input here. Other data satisfy the laws of
`InstantonFunctor` as well, for instance data without critical points, for which the group is zero,
so the group depends on the data and is not an invariant of the knot by itself. Instanton homology
formed from connections is `InstantonFloer.Admissible.OrientationData.homology`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, p. 74, prose.
Catalogue: qt-def-instanton-knot-homology-khi. -/
abbrev floerKnotHomology {I : InstantonFunctor} (W : InstantonFunctorW I)
    {N : OrientedThreeManifold} {K : FramedKnot N} (S : TorusSurgery K)
    (h : S.OmegaOneAdmissible) : Type :=
  InstantonFloerHomology (I.floer ⟨(S.withOmegaOne h).1.1, W.bundle _, W.isNonIntegral _⟩)

/-- `µ(point)` as functor data on `w` (analytic, an input, not constructed here): for each object
`X = (Y, ω)` of `w` an endomorphism `µ_X` of `ℤ[1/2] ⊗ I^ω(Y)` (`µ(point)` is not assumed to
preserve the integral lattice), with its law (`µ(point)² - 4` nilpotent, so its generalized
eigenvalues are `±2`), its degree `4`: an involution `ε_X = (-1)^⌊deg/4⌋` of the relative `ℤ/8`
grading of `I^ω(Y)` with `(1 ⊗ ε) µ = -µ (1 ⊗ ε)`, and, up to sign, commuting with
`1 ⊗ I^ω(W, ω)` on connected cobordisms (the points of a connected `W` are homologous).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, p. 74, prose; §1.1.
Catalogue: qt-def-instanton-knot-homology-khi. -/
structure PointOperator {I : InstantonFunctor} (W : InstantonFunctorW I) where
  /-- The endomorphism `µ(point)` of `ℤ[1/2] ⊗ I^ω(Y)`. -/
  toEnd : ∀ X : {X : ThreeManifoldWithCurve // X.IsNonIntegral}, Module.End (Localization.Away (2 : ℤ))
    (Localization.Away (2 : ℤ) ⊗[ℤ]
      InstantonFloerHomology (I.floer ⟨X.1.1, W.bundle X, W.isNonIntegral X⟩))
  /-- The grading involution `ε = (-1)^⌊deg/4⌋` of `I^ω(Y)`. -/
  gradingSign : ∀ X : {X : ThreeManifoldWithCurve // X.IsNonIntegral},
    Module.End ℤ (InstantonFloerHomology (I.floer ⟨X.1.1, W.bundle X, W.isNonIntegral X⟩))
  isNilpotent : ∀ X, IsNilpotent (toEnd X ^ 2 - 4)
  gradingSign_mul_self : ∀ X, gradingSign X * gradingSign X = 1
  gradingSign_mul : ∀ X v, LinearMap.lTensor (Localization.Away (2 : ℤ)) (gradingSign X)
    (toEnd X v) = -toEnd X (LinearMap.lTensor (Localization.Away (2 : ℤ)) (gradingSign X) v)
  map_comp : ∀ {X₁ X₀ : {X : ThreeManifoldWithCurve // X.IsNonIntegral}}
    (c : CurveCobordism X₁.1 X₀.1), ConnectedSpace c.W →
    signRel (AddCommGrpCat.ofHom
        ((LinearMap.lTensor (Localization.Away (2 : ℤ))
          (W.map c).toIntLinearMap).toAddMonoidHom.comp (toEnd X₁).toAddMonoidHom))
      (AddCommGrpCat.ofHom ((toEnd X₀).toAddMonoidHom.comp
        (LinearMap.lTensor (Localization.Away (2 : ℤ)) (W.map c).toIntLinearMap).toAddMonoidHom))

/-- The generalized eigenspace for the eigenvalue `+2` of the base change `R ⊗ µ(point)` along
`ℤ[1/2] → R` of the functor's `µ(point)` to
`I^Floer(Y, K; R) = R ⊗_{ℤ[1/2]} (ℤ[1/2] ⊗ I^{ω₁}(T³_K))`, `R` any `ℤ[1/2]`-algebra. It is
`KHI(Y, K; R)` when the functor data and `µ(point)` are those of instanton homology; they are an
input here. For other data with the same laws it may be zero for every knot, while `KHI` of the
unknot has rank one. The instanton knot homology formed from connections is
`InstantonFloer.Admissible.KnotData.knotHomology`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, p. 74, prose; §1.1.
Catalogue: qt-def-instanton-knot-homology-khi. -/
def knotHomology (R : Type) [CommRing R] [Algebra (Localization.Away (2 : ℤ)) R]
    {I : InstantonFunctor} {W : InstantonFunctorW I} (μ : PointOperator W)
    {N : OrientedThreeManifold} {K : FramedKnot N} (S : TorusSurgery K)
    (h : S.OmegaOneAdmissible) :
    Submodule R (R ⊗[Localization.Away (2 : ℤ)]
      (Localization.Away (2 : ℤ) ⊗[ℤ] floerKnotHomology W S h)) :=
  Module.End.maxGenEigenspace ((μ.toEnd (S.withOmegaOne h)).baseChange R) 2

end InstantonFloer
