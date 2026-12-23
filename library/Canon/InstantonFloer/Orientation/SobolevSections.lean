/-
Weighted spaces of sections over the cylinder on the 3-sphere, and the framings of the elliptic
operators that act on them.
-/
import Canon.InstantonFloer.Orientation
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Elliptic operators on weighted Sobolev spaces over `ℝ × S³`

The operators that orient the trajectories of the perturbed Chern-Simons flow act on sections over
`ℝ × S³`, away from a singular set of codimension two, with a small weight: from the Sobolev space
`exp(-ε t) L²₁` to `exp(-ε t) L²`.  They are given by formulas on the smooth sections with compact
support away from the singular set, which are dense in both spaces, and are extended by continuity.
For an elliptic operator of first order the Sobolev norm is equivalent to the graph norm, so that
`exp(-ε t) L²₁` is the domain of the closure of the operator in `exp(-ε t) L²`: this is
`SingularInstanton.SobolevData.IsElliptic.domain_eq`.  The operators over the orbifold of a
cobordism are elliptic in this sense, by `FurtherProofs.Orbifold.IsCobordism.isElliptic`.

The framings that orient an operator are made of smooth sections with compact support: these are the
vectors of the border, and its functions integrate against such sections.  So a border does not
depend on the weight, and it is a framing when it is one for all small weights.

## Main definitions

* `SingularInstanton.SectionClass`: the measurable sections over `ℝ × S³`.
* `SingularInstanton.SobolevData`: a part of `ℝ × S³` with a density and the lengths of sections.
* `SingularInstanton.SobolevData.domain`, `SingularInstanton.SobolevData.values`: the spaces between
  which an operator acts.
* `SingularInstanton.SobolevData.extend`: the operator between these spaces.
* `SingularInstanton.SobolevData.IsFraming`, `SingularInstanton.SobolevData.HasRelSign`: framings
  for all small weights and their relative signs.
* `SingularInstanton.SobolevData.IsTransportSign`: their transport along families of operators.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open MeasureTheory Filter

noncomputable section

namespace SingularInstanton

/-- The measure of the cylinder `ℝ × S³` over the round sphere, as a measure on `ℝ × ℝ⁴`. -/
def cylinderMeasure : Measure (ℝ × EuclideanSpace ℝ (Fin 4)) :=
  (volume : Measure ℝ).prod ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.map Subtype.val)

/-- The measurable sections over `ℝ × S³`, up to equality almost everywhere: the value at `(t, x)`
is that of a pair of a function and a 1-form, its components in the left-invariant frame. -/
abbrev SectionClass : Type :=
  (ℝ × EuclideanSpace ℝ (Fin 4)) →ₘ[cylinderMeasure] ℍ[ℝ] × (Fin 3 → ℍ[ℝ])

/-- The value of the path `u` of pairs at the time `p.1` and the point `p.2`. -/
def valueAt (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)) : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) :=
  ((u p.1).1 (toQuaternion p.2), fun a => (u p.1).2 a (toQuaternion p.2))

open Classical in
/-- The class of a path of pairs, and zero if the path is not measurable. -/
def toClass (u : PairPath) : SectionClass :=
  if h : AEStronglyMeasurable (valueAt u) cylinderMeasure then AEEqFun.mk _ h else 0

/-- A path of pairs in the class `u`. -/
def ofClass (u : SectionClass) : PairPath := fun t =>
  (fun x => (u (t, Quaternion.linearIsometryEquivTuple x)).1,
    fun a x => (u (t, Quaternion.linearIsometryEquivTuple x)).2 a)

/-- The map `F` of paths of pairs on classes: it is applied to a representative.  It is used for
maps that carry paths equal almost everywhere to such paths. -/
def mapClass (F : PairPath → PairPath) (u : SectionClass) : SectionClass := toClass (F (ofClass u))

/-- The integral over `ℝ × S³` of the inner product of the sections `η` and `u`, taken by
components. -/
def integralAgainst (η u : PairPath) : ℝ :=
  ∫ p, ⟪(valueAt η p).1, (valueAt u p).1⟫ + ∑ a, ⟪(valueAt η p).2 a, (valueAt u p).2 a⟫
    ∂cylinderMeasure

/-- The border of classes given by the border `b` of paths. -/
def classBorder (b : Border PairPath PairPath) : Border SectionClass SectionClass :=
  ⟨b.m, b.n, fun j => toClass (b.ψ j), fun u => b.Q (ofClass u), b.M⟩

/-- The function `N` measures the values of sections at points by quadratic forms: it is the square
root of a quadratic form in the value of the section at the point, and zero where the form is
negative. -/
def IsPointwiseNorm (N : PairPath → ℝ → ℍ[ℝ] → ℝ) : Prop :=
  ∃ q : ℝ → ℍ[ℝ] → QuadraticForm ℝ (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])),
    ∀ u t x, N u t x = Real.sqrt (q t x ((u t).1 x, fun a => (u t).2 a x))

/-- Parameters of weighted spaces of sections over a part of `ℝ × S³`: the slices of the part, a
density that is not negative, and the lengths of a section and of its image at each point, which are
square roots of quadratic forms in the value there, and zero where a form is negative.  They are
arbitrary otherwise, and the spaces are defined for all of them.  A Riemannian metric on an open
part gives its volume and forms that are positive definite there, and the spaces are then those of
the square integrable sections.  The domain of an elliptic operator of first order is then the
Sobolev space `exp(-ε t) L²₁` of the metric, by
`SingularInstanton.SobolevData.IsElliptic.domain_eq`. -/
structure SobolevData where
  /-- The slice of the part at each time. -/
  slice : ℝ → Set ℍ[ℝ]
  /-- The density of the volume for that of the round metric. -/
  density : ℝ → ℍ[ℝ] → ℝ
  density_nonneg (t : ℝ) (x : ℍ[ℝ]) : 0 ≤ density t x
  /-- The length at each point of the sections on which operators act. -/
  norm : PairPath → ℝ → ℍ[ℝ] → ℝ
  isPointwiseNorm_norm : IsPointwiseNorm norm
  /-- The length at each point of their images. -/
  valueNorm : PairPath → ℝ → ℍ[ℝ] → ℝ
  isPointwiseNorm_valueNorm : IsPointwiseNorm valueNorm

namespace SobolevData

variable (S : SobolevData)

/-- The smooth sections with compact support in the open part and values in the imaginary
quaternions. -/
def testSections : Set PairPath :=
  {φ | ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (φ p.1).1 (‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0} ∧
    (∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (φ p.1).2 a (‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0}) ∧
    (∀ t x, ((φ t).1 x).re = 0 ∧ ∀ a, ((φ t).2 a x).re = 0) ∧
    ∃ K : Set (ℝ × ℍ[ℝ]), IsCompact K ∧ (∀ p ∈ K, p.2 ∈ S.slice p.1) ∧
      ∀ t x, (t, x) ∉ K → (φ t).1 x = 0 ∧ ∀ a, (φ t).2 a x = 0}

/-- The linear forms on sections that integrate against a smooth section with compact support. -/
def testForms : Set (PairPath → ℝ) := integralAgainst '' S.testSections

/-- The integral of `exp(2 ε t) |u|²` over `ℝ × S³`, for the pointwise norm `N`. -/
def normSq (N : PairPath → ℝ → ℍ[ℝ] → ℝ) (ε : ℝ) (u : SectionClass) : ENNReal :=
  ∫⁻ p, ENNReal.ofReal (Real.exp (2 * ε * p.1) * S.density p.1 (toQuaternion p.2) *
    N (ofClass u) p.1 (toQuaternion p.2) ^ 2) ∂cylinderMeasure

/-- The space `exp(-ε t) L²` for the pointwise norm `N`: the sections `u` over the open part with
values in the imaginary quaternions for which `exp(ε t) u` is square integrable. -/
def squareIntegrable (N : PairPath → ℝ → ℍ[ℝ] → ℝ) (ε : ℝ) : Set SectionClass :=
  {u | (∀ᵐ p ∂cylinderMeasure, (u p).1.re = 0 ∧ (∀ a, ((u p).2 a).re = 0) ∧
      (toQuaternion p.2 ∉ S.slice p.1 → u p = 0)) ∧
    S.normSq N ε u < ⊤}

/-- The space `exp(-ε t) L²` in which operators take their values. -/
def values (ε : ℝ) : Set SectionClass := S.squareIntegrable S.valueNorm ε

/-- The section `w` is the image of the section `u` under the operator `D`, given on the smooth
sections with compact support, in the spaces `exp(-ε t) L²`: there are such sections `φₙ` that tend
to `u` while `D φₙ` tends to `w`. -/
def IsImage (D : PairPath → PairPath) (ε : ℝ) (u w : SectionClass) : Prop :=
  u ∈ S.squareIntegrable S.norm ε ∧ w ∈ S.values ε ∧
    ∃ φ : ℕ → PairPath, (∀ n, φ n ∈ S.testSections) ∧
      Tendsto (fun n => S.normSq S.norm ε (toClass (φ n) - u)) atTop (𝓝 0) ∧
      Tendsto (fun n => S.normSq S.valueNorm ε (toClass (D (φ n)) - w)) atTop (𝓝 0)

/-- The sections on which the operator `D` acts for the weight `ε`: the completion of the smooth
sections with compact support in the graph norm of `exp(-ε t) L²`.  For an elliptic operator of
first order it is the Sobolev space `exp(-ε t) L²₁`, by
`SingularInstanton.SobolevData.IsElliptic.domain_eq`. -/
def domain (D : PairPath → PairPath) (ε : ℝ) : Set SectionClass := {u | ∃ w, S.IsImage D ε u w}

open Classical in
/-- The operator `D` on its domain for the weight `ε`: `u` goes to its only image, and to zero if
it has no image or several.  For an elliptic operator of first order it is the extension by
continuity to `exp(-ε t) L²₁`, by `SingularInstanton.SobolevData.IsElliptic.tendsto_extend`. -/
def extend (D : PairPath → PairPath) (ε : ℝ) (u : SectionClass) : SectionClass :=
  if h : ∃! w, S.IsImage D ε u w then h.choose else 0

/-- The linear forms of `SobolevData.testForms` on classes. -/
def forms : Set (SectionClass → ℝ) := {q | ∃ r ∈ S.testForms, q = fun u => r (ofClass u)}

/-- The vectors of the border `b` are smooth sections with compact support, and its functions
integrate against such sections. -/
def IsTestBorder (b : Border PairPath PairPath) : Prop :=
  (∀ j, b.ψ j ∈ S.testSections) ∧ ∀ i, (fun u => b.Q u i) ∈ S.testForms

/-- The border `b` of smooth sections with compact support is a framing of the operator `D` for
all small positive weights: for each small `ε > 0` the operator from the Sobolev space
`exp(-ε t) L²₁` to `exp(-ε t) L²` becomes a bijection when the unknowns and the equations of `b` are
added.  So it is a Fredholm operator, and `b` orients its determinant line
(`SingularInstanton.SobolevData.HasUniformSigns.existsUnique_framing_ray`).  That `exp(-ε t) L²₁` is
the domain of an elliptic operator `D` of first order is
`SingularInstanton.SobolevData.IsElliptic.domain_eq`, and
`SingularInstanton.SobolevData.isFraming_iff_sobolevSpace` says it of framings.

See more: standard textbooks
Convention: the operator is the closure of `D` in `exp(-ε t) L²`; for an elliptic operator of first order its domain is `exp(-ε t) L²₁`; one border serves for all small weights. -/
def IsFraming (D : PairPath → PairPath) (b : Border PairPath PairPath) : Prop :=
  S.IsTestBorder b ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    (classBorder b).IsFraming (S.extend D ε) (S.domain D ε) (S.values ε) S.forms

/-- The border `b` of smooth sections with compact support is a complex framing of the operator `D`
for all small positive weights, for the complex structures `J` on the sections and `JT` on the
values: it is a framing of `D` that comes from complex unknowns and complex linear equations.  When
`D` is complex linear, it orients the determinant line of `D` by the complex structure:
`SingularInstanton.SobolevData.IsComplexFraming.eventually_isInducedBy_iff`.  For an elliptic
operator of first order the spaces are `exp(-ε t) L²₁` and `exp(-ε t) L²`, by
`SingularInstanton.SobolevData.isComplexFraming_iff_sobolevSpace`.

See more: standard textbooks
Convention: a complex unknown or equation is two real ones, the real and the imaginary part in this order; the spaces are `exp(-ε t) L²₁` and `exp(-ε t) L²`; one border serves for all small weights. -/
def IsComplexFraming (D J JT : PairPath → PairPath) (b : Border PairPath PairPath) : Prop :=
  S.IsTestBorder b ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    (classBorder b).IsComplexFraming (S.extend D ε) (mapClass J) (mapClass JT) (S.domain D ε)
      (S.values ε) S.forms

/-- The relative sign of the borders `b` and `b'` over the operator `D` is `s` for all small
positive weights `ε`, in the spaces `exp(-ε t) L²₁` and `exp(-ε t) L²`.  For two framings of `D` of
the same index the sign is `1` if they give the same orientation of the determinant line of `D`, and
`-1` if they give opposite ones
(`SingularInstanton.SobolevData.HasUniformSigns.existsUnique_framing_ray`); it is `0` if one of the
borders is no framing on classes of sections.  For an elliptic operator of first order the spaces
are the ones named, by `SingularInstanton.SobolevData.hasRelSign_iff_sobolevSpace`.

See more: standard textbooks
Convention: the sign of the determinant that compares the two extended operators, `SingularInstanton.relSign`; the same sign for all small weights. -/
def HasRelSign (D : PairPath → PairPath) (b b' : Border PairPath PairPath) (s : ℤ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    relSign (S.extend D ε) (S.domain D ε) (S.values ε) S.forms (classBorder b) (classBorder b') = s

/-- For each small positive weight and then for all large `T`, transport along the operators
`D T r`, `0 ≤ r ≤ 1`, carries the framing `b T` of `D T 0` to the framing `b' T` of `D T 1` with the
sign `s`: the orientation of the determinant line of `D T 0` that `b T` gives is carried to `s`
times the orientation of that of `D T 1` that `b' T` gives.  For `s` one or minus one this holds
exactly if a continuous family of orientations of these lines joins the first to `s` times the
second (`SingularInstanton.SobolevData.isTransportSign_iff_exists_ray`).  Elliptic operators of
first order have the one domain `exp(-ε t) L²₁`, by
`SingularInstanton.SobolevData.isTransportSign_iff_sobolevSpace`.

See more: standard textbooks
Convention: transport of orientations along a path of Fredholm operators, `SingularInstanton.TransportSign`, from `exp(-ε t) L²₁`, the common domain of the closures, to `exp(-ε t) L²`. -/
def IsTransportSign (D : ℝ → ℝ → PairPath → PairPath) (b b' : ℝ → Border PairPath PairPath)
    (s : ℤ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ T₀ : ℝ, ∀ T ≥ T₀,
    TransportSign (fun r => S.extend (D T r) ε) (⋂ r ∈ Set.Icc (0 : ℝ) 1, S.domain (D T r) ε)
      (S.values ε) S.forms (classBorder (b T)) (classBorder (b' T)) s

variable {S}

/-- A relative sign is zero, one or minus one. -/
theorem HasRelSign.eq_zero_or {D : PairPath → PairPath} {b b' : Border PairPath PairPath} {s : ℤ}
    (h : S.HasRelSign D b b' s) : s = 0 ∨ s = 1 ∨ s = -1 := by
  obtain ⟨ε, rfl⟩ := Eventually.exists h
  unfold relSign
  split_ifs
  · exact (by decide : ∀ σ : SignType, (σ : ℤ) = 0 ∨ (σ : ℤ) = 1 ∨ (σ : ℤ) = -1) _
  · exact Or.inl rfl

end SobolevData

end SingularInstanton
