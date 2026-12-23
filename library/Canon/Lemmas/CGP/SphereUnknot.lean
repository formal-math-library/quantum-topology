/-
The round unknot of the 3-sphere charted over the half-space, and the classes of its complement.
-/
import Canon.Lemmas.AlgebraicTopology.RelativePath
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.RibbonGraph.RoundMeridian
import Canon.Lemmas.RibbonGraph.RoundSphere
import Canon.Lemmas.SingularCohomology.Relative

/-!
# The round unknot in the 3-sphere over the half-space

Bordisms are manifolds charted over the half-space; the 3-sphere enters them through
`Manifold.OverHalfSpace`, as in `BordismB.sphere 2`.  This file reads the round annulus of
`RibbonGraphB.roundGraph` in that manifold and collects what a decorated cobordism on it needs.

## Main definitions and results

* `CGP.SphereUnknot.chart`: the chart `RibbonGraphB.roundChart`, with values in the 3-sphere over
  the half-space; it is smooth and injective and preserves orientation.
* `CGP.SphereUnknot.circle`: the great circle on which the last two coordinates vanish, the
  image of the round circle of the cube.
* `CGP.SphereUnknot.IsMeridianLoop X d γ`: the loop `γ` of the complement of a set of the
  3-sphere is the image of the boundary of a meridian disc of the round annulus.
* `CGP.SphereUnknot.exists_isMeridianLoop`: the explicit meridian disc gives such a loop.
* `CGP.SphereUnknot.evalLoop_eq_of_isMeridianLoop`: a class of the complement of the circle
  takes the same value on all these loops.
* `CGP.SphereUnknot.exists_class`: for every `a` there is a class, relative to an empty set of
  base points, that takes the value `a` on the meridian loops of the annulus directed as its
  parametrization and `-a` on those of the annulus directed against it.
* `AlgebraicTopology.relativeCohomology.exists_forget_eq`: relative to the empty set, every
  class of the space is the image of a relative class.
-/

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory MonoidalCategory RibbonGraphB Set Metric

universe v u

noncomputable section

namespace AlgebraicTopology

variable {R : Type*} [CommRing R] {X : Type*} [TopologicalSpace X] {A : Type*} [AddCommGroup A]
  [Module R A]

/-- Relative to a set without points, every class of the cohomology of the space comes from a
relative class: every cochain vanishes on the simplices of the empty subspace. -/
theorem relativeCohomology.exists_forget_eq {S : Set X} (hS : S = ∅) (n : ℕ)
    (w : singularCohomologyB R X A n) :
    ∃ c : relativeCohomology R X A S n, relativeCohomology.forget R X A S n c = w := by
  subst hS
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq w
  have hφ : (φ : singularCochain X A n) ∈ relativeCocycles R X A (∅ : Set X) n :=
    ⟨LinearMap.mem_ker.2 (singularCochainMap_restrict_empty R n _), φ.2⟩
  exact ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, rfl⟩

end AlgebraicTopology

namespace CGP

namespace SphereUnknot

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The 3-sphere charted over the half-space of dimension three: the manifold of the bordism
`BordismB.sphere 2`. -/
abbrev Carrier : Type :=
  Manifold.OverHalfSpace (2 + 1) (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1)

/-- The identity of the 3-sphere, as a homeomorphism onto the 3-sphere over the half-space. -/
def toHalf : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ Carrier :=
  Manifold.ModelChange.homeomorph _ _ _

/-- The chart `RibbonGraphB.roundChart` of the 3-sphere, with values in the 3-sphere over the
half-space. -/
def chart (p : ℝ × ℝ × ℝ) : Carrier :=
  toHalf (roundChart p)

theorem contMDiff_chart : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ chart :=
  (Manifold.OverHalfSpace.diffeomorph (2 + 1)
    (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞).contMDiff.comp contMDiff_roundChart

theorem injective_chart : Function.Injective chart :=
  toHalf.injective.comp injective_roundChart

/-- The chart carries the standard orientation of space to the orientation of the 3-sphere over
the half-space. -/
theorem preserves_chart :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.OverHalfSpace.orientation (2 + 1) (Manifold.sphereOrientation (2 + 1))) chart :=
  (Manifold.ModelChange.preserves_equiv_comp_iff _ _
    (contMDiff_roundChart.mdifferentiable (by simp))).2 preserves_roundChart

/-- The great circle on which the last two coordinates vanish, in the 3-sphere over the
half-space. -/
def circle : Set Carrier :=
  toHalf '' Sphere3.greatCircle

/-- The chart takes the round annulus of the cube onto the great circle. -/
theorem chart_image_support (X : C) (d : Bool) :
    chart '' (Diagram.roundAnnulus X d).support = circle := by
  rw [Diagram.roundAnnulus_support, circle, ← roundChart_image_range_roundStrand, image_image]
  rfl

/-- The round annulus lies in the open cube. -/
theorem support_inter_openCube (X : C) (d : Bool) :
    (Diagram.roundAnnulus X d).support ∩ openCube = (Diagram.roundAnnulus X d).support := by
  rw [inter_eq_left, Diagram.roundAnnulus_support]
  rintro _ ⟨s, rfl⟩
  exact roundStrand_mem_openCube s

/-- A point of the 3-sphere over the half-space lies on the great circle exactly when it does
as a point of the 3-sphere. -/
theorem toHalf_mem_circle_iff {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    toHalf x ∈ circle ↔ x ∈ Sphere3.greatCircle :=
  toHalf.injective.mem_set_image

/-- The complement of the great circle of the 3-sphere, as a subspace of the complement of a
set `P` of the 3-sphere over the half-space that is the great circle. -/
def toCompl {P : Set Carrier} (hP : P = circle) (X : C) (d : Bool) :
    C(↥((roundGraph X d).support)ᶜ, ↥Pᶜ) :=
  ⟨fun x => ⟨toHalf x.1, fun h => x.2 ((roundGraph_support X d).ge
      (toHalf_mem_circle_iff.1 (hP.le h)))⟩,
    (toHalf.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The complement of a set `P` of the 3-sphere over the half-space that is the great circle, as
a subspace of the complement of the great circle of the 3-sphere. -/
def ofCompl {P : Set Carrier} (hP : P = circle) (X : C) (d : Bool) :
    C(↥Pᶜ, ↥((roundGraph X d).support)ᶜ) :=
  ⟨fun x => ⟨toHalf.symm x.1, fun h => x.2 (hP.ge
      ⟨_, (roundGraph_support X d).le h, toHalf.apply_symm_apply _⟩)⟩,
    (toHalf.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The loop `γ` of the complement of `P` runs once around the boundary of a meridian disc of
the round annulus coloured by `X` and directed by `d`, read through the chart: there is a flat
disc with centre `p` and radii `u`, `v` that the annulus crosses once, positively, and
`γ t = chart (p + cos (2πt) u + sin (2πt) v)`. -/
def IsMeridianLoop (X : C) (d : Bool) {P : Set Carrier} {y : ↥Pᶜ} (γ : Path y y) : Prop :=
  ∃ (ρ : Fin (Diagram.roundAnnulus X d).graph.ribbons) (p u v : ℝ × ℝ × ℝ),
    (Diagram.roundAnnulus X d).IsMeridianDisc ρ p u v ∧
      ∀ t : unitInterval, (γ t : Carrier) =
        chart (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)

/-- A meridian loop is the image of a meridian of the round annulus of the 3-sphere. -/
theorem IsMeridianLoop.exists_isMeridian {X : C} {d : Bool} {P : Set Carrier} (hP : P = circle)
    {y : ↥Pᶜ} {γ : Path y y} (h : IsMeridianLoop X d γ) :
    ∃ (e : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (μ : C(Circle, ↥((roundGraph X d).support)ᶜ)), (roundGraph X d).IsMeridian e μ ∧
      ∀ t : unitInterval, γ t = toCompl hP X d (FundamentalGroup.circleLoop μ t) := by
  obtain ⟨ρ, p, u, v, hdisc, hγ⟩ := h
  obtain ⟨μ, hμ, hμz⟩ := (roundDrawing X d).exists_isMeridian_of_isMeridianDisc (ρ := ρ) hdisc
    (fun _ _ _ => mem_univ _)
  refine ⟨_, μ, hμ, fun t => Subtype.ext ?_⟩
  rw [hγ t]
  show chart _ = toHalf ((μ (Circle.exp (2 * Real.pi * t)) : ↥((roundGraph X d).support)ᶜ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  rw [hμz, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rfl

/-- The explicit meridian disc of the round annulus, the vertical disc of radius `1/8` centred
at the point `(1/4, 1/2, 1/2)`, gives a meridian loop in the complement of the great circle. -/
theorem exists_isMeridianLoop (X : C) (d : Bool) {P : Set Carrier} (hP : P = circle) :
    ∃ (y : ↥Pᶜ) (γ : Path y y), IsMeridianLoop X d γ ∧
      ∀ t : unitInterval, (γ t : Carrier) =
        chart ((1 / 4, 1 / 2, 1 / 2) + Real.cos (2 * Real.pi * t) • ((1 / 8, 0, 0) : ℝ × ℝ × ℝ) +
          Real.sin (2 * Real.pi * t) • ((0, 0, outward d * (1 / 8)) : ℝ × ℝ × ℝ)) := by
  obtain ⟨μ, -, hμz⟩ := (roundDrawing X d).exists_isMeridian_of_isMeridianDisc
    (Diagram.isMeridianDisc_roundAnnulus X d (0 : Fin 1)) (fun _ _ _ => mem_univ _)
  have key : ∀ t : unitInterval,
      ((((FundamentalGroup.circleLoop μ).map (toCompl hP X d).continuous) t : ↥Pᶜ) : Carrier) =
        chart ((1 / 4, 1 / 2, 1 / 2) + Real.cos (2 * Real.pi * t) • ((1 / 8, 0, 0) : ℝ × ℝ × ℝ) +
          Real.sin (2 * Real.pi * t) • ((0, 0, outward d * (1 / 8)) : ℝ × ℝ × ℝ)) := by
    intro t
    show toHalf ((μ (Circle.exp (2 * Real.pi * t)) : ↥((roundGraph X d).support)ᶜ) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
    rw [hμz, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rfl
  exact ⟨_, (FundamentalGroup.circleLoop μ).map (toCompl hP X d).continuous,
    ⟨(0 : Fin 1), _, _, _, Diagram.isMeridianDisc_roundAnnulus X d (0 : Fin 1), key⟩, key⟩

variable {A : Type*} [AddCommGroup A]

/-- **All meridian loops carry the same value.**  A class of the complement of the great circle
in the 3-sphere over the half-space, relative to any set, takes the same value on any two
meridian loops of the round annulus. -/
theorem evalLoop_eq_of_isMeridianLoop {X : C} {d : Bool} {P : Set Carrier} (hP : P = circle)
    (T : Set ↥Pᶜ) (c : relativeCohomology ℤ ↥Pᶜ A T 1) {y y' : ↥Pᶜ} {γ : Path y y}
    {γ' : Path y' y'} (h : IsMeridianLoop X d γ) (h' : IsMeridianLoop X d γ') :
    relativeCohomology.evalLoop ℤ A T γ c = relativeCohomology.evalLoop ℤ A T γ' c := by
  obtain ⟨e, μ, hμ, hγ⟩ := h.exists_isMeridian hP
  obtain ⟨e', μ', hμ', hγ'⟩ := h'.exists_isMeridian hP
  have hmaps : MapsTo (toCompl hP X d) (∅ : Set ↥((roundGraph X d).support)ᶜ) T :=
    fun _ hx => (notMem_empty _ hx).elim
  have key : ∀ (ν : C(Circle, ↥((roundGraph X d).support)ᶜ)) {z : ↥Pᶜ} (δ : Path z z),
      (∀ t : unitInterval, δ t = toCompl hP X d (FundamentalGroup.circleLoop ν t)) →
      relativeCohomology.evalLoop ℤ A T δ c =
        singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop ν)
          (relativeCohomology.forget ℤ _ A ∅ 1
            (relativeCohomology.map ℤ A 1 (toCompl hP X d) hmaps c)) := by
    intro ν z δ hδ
    rw [singularCohomologyB.evalLoop_forget, relativeCohomology.evalLoop_map]
    exact relativeCohomology.evalLoop_congr T _ _ hδ c
  rw [key μ γ hγ, key μ' γ' hγ']
  exact evalLoop_circleLoop_eq_of_isMeridian X d _ e e' μ μ' hμ hμ'

/-- **A class with a given value on the meridians.**  For every element `a` of `A` there is a
class of the complement of the great circle in the 3-sphere over the half-space, relative to an
empty set of base points, that takes on every meridian loop of the round annulus the value `a`
when the annulus is directed as its parametrization, and `-a` when it is directed against it. -/
theorem exists_class (X : C) (d : Bool) {P : Set Carrier} (hP : P = circle) {T : Set ↥Pᶜ}
    (hT : T = ∅) (a : A) :
    ∃ c : relativeCohomology ℤ ↥Pᶜ A T 1, ∀ {y : ↥Pᶜ} (γ : Path y y), IsMeridianLoop X d γ →
      relativeCohomology.evalLoop ℤ A T γ c = roundSign d • a := by
  obtain ⟨c₀, hc₀⟩ := relativeCohomology.exists_forget_eq
    (S := (∅ : Set ↥((roundGraph X d).support)ᶜ)) rfl 1 (roundClass X d A a)
  have hmaps : MapsTo (ofCompl hP X d) T (∅ : Set ↥((roundGraph X d).support)ᶜ) := by
    rw [hT]
    exact fun _ hx => (notMem_empty _ hx).elim
  refine ⟨relativeCohomology.map ℤ A 1 (ofCompl hP X d) hmaps c₀, fun {y} γ hγ => ?_⟩
  obtain ⟨e, μ, hμ, hγμ⟩ := hγ.exists_isMeridian hP
  rw [relativeCohomology.evalLoop_map,
    relativeCohomology.evalLoop_congr ∅ (γ.map (ofCompl hP X d).continuous)
      (FundamentalGroup.circleLoop μ) (fun t => by
        show ofCompl hP X d (γ t) = _
        rw [hγμ t]
        exact Subtype.ext (toHalf.symm_apply_apply _)) c₀,
    ← singularCohomologyB.evalLoop_forget, hc₀]
  exact evalLoop_roundClass_of_isMeridian X d a e μ hμ

end SphereUnknot

end CGP
