/-
Orientations of the ends of holomorphic currents in a symplectisation and the sign of a current
of embedded contact index one.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Signs of currents

Orientation data choose for every closed Reeb orbit a starting point, a unit frame of the contact
planes along it and, for the covers that occur at ends of currents between admissible orbit sets,
a framing of the operator of the end.  On an elliptic orbit the framing is the canonical one; on
a hyperbolic orbit, which occurs once, it is free.  An order of the orbits says in which order the
framings of the ends are written.  Every framing has an even number of added unknowns, so writing
framings one after the other is the product of graded lines: blocks of even index commute and
two of odd index anticommute.

The orientations of the ends determine an orientation of the normal operator of immersed curves,
the coherent one, by gluing.  Glued to the operators of the negative ends, the normal operator can
be deformed to a complex linear operator glued to the operators of the positive ends.  So along a
family of operators a coherent framing of the normal operator, followed by the framings of the
negative ends, is carried to a complex framing followed by the framings of the positive ends.

For a rigid current the translation spans the kernel of the normal operator, and the sign of the
current compares the coherent orientation with the direction of translation.

## Main definitions

* `FarFloer.Taubes.OrientationData α J`: the choices.
* `FarFloer.Taubes.IsCoherentOrientation d u b`: the framing `b` gives the coherent orientation.
* `FarFloer.Taubes.HasCurrentSign d p m 𝒞 σ`: the sign of a current.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter EmbeddedContact
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)

/-- The cover of degree `k` of the orbit `C` can be an end of a current between admissible orbit
sets: `k` is positive and is one if `C` is hyperbolic. -/
def IsEndCover (C : Set M) (k : ℕ) : Prop :=
  0 < k ∧ (Manifold3.IsHyperbolicOrbit α C → k = 1)

/-- *Orientation data* for embedded contact homology: for every closed Reeb orbit a parametrisation,
given by its starting point and period, a section of `ker α` with `dα (ψ, J ψ) = 1` on the orbit,
and for its covers framings of the operators of the ends, canonical unless the orbit is hyperbolic;
and a linear order of the orbits.  The framings of an end are the orientations of the determinant
line of the Cauchy-Riemann operator of its capping plane
(`FarFloer.Taubes.OrientationData.exists_equiv_ray_planeOperator`).

See more: Hutchings–Taubes, Gluing pseudoholomorphic curves along branched covered cylinders II, §9 ; standard
Convention: a cylinder, complex linear before time -1, linearised after 0, stands for the source's capping plane; sections decay forward, subexponential backward; framings have evenly many unknowns, of compact support: appending is the graded product; elliptic ones are the complex orientation, hyperbolic free. -/
structure OrientationData where
  /-- The point at which an orbit starts; arbitrary on other sets. -/
  start : Set M → Option M
  /-- The period of an orbit. -/
  period : Set M → ℝ
  /-- The frame along an orbit. -/
  frame : Set M → (x : M) → TangentSpace (𝓡 3) x
  /-- The framing of the operator of a cover. -/
  framing : Set M → ℕ → Border CylinderField CylinderField
  /-- The order in which the ends are written. -/
  order : LinearOrder (Set M)
  /-- The starting points and periods parametrise the orbits. -/
  isReebOrbit : ∀ C ∈ Manifold3.reebOrbits α,
    ∃ γ, Manifold3.IsReebOrbit α γ (period C) ∧ range γ = C ∧ start C = some (γ 0)
  /-- The frames are smooth sections of the planes, of area one on their orbits. -/
  isFrame : ∀ C ∈ Manifold3.reebOrbits α,
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, frame C x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, α x (fun _ => frame C x) = 0) ∧
      ∀ y ∈ C, Manifold.extDeriv (𝓡 3) α y ![frame C y, J y (frame C y)] = 1
  /-- The framings frame the operators of the ends, with evenly many unknowns, of compact
  support. -/
  isFraming : ∀ C ∈ Manifold3.reebOrbits α, ∀ k : ℕ, IsEndCover α C k →
    ∀ φ, Manifold3.IsReebFlow α φ → ∀ x ∈ start C,
      (framing C k).IsFraming (endOperator α J (frame C) φ x (k * period C))
          cylinderFields cylinderFields cylinderForms ∧
        Even (framing C k).m ∧
        ∀ j, ∃ R : ℝ, ∀ s t : ℝ, R < |s| → (framing C k).ψ j s t = 0
  /-- On an orbit that is not hyperbolic the framings are canonical. -/
  isCanonical : ∀ C ∈ Manifold3.reebOrbits α, ¬ Manifold3.IsHyperbolicOrbit α C → ∀ k : ℕ, 0 < k →
    ∀ φ, Manifold3.IsReebFlow α φ → ∀ x ∈ start C,
      IsCanonicalFraming (asymptoticPotential α J (frame C) φ x (k * period C))
        (framing C k)

variable (ψ : (x : M) → TangentSpace (𝓡 3) x)

/-- The tangent vector `(0, a ψ + b J ψ)` of the symplectisation over `y` of the plane point
`a + b i`. -/
def frameMap (y : M) : ℂ →L[ℝ] ℝ × Space :=
  Complex.reCLM.smulRight ((0 : ℝ), (show Space from ψ y)) +
    Complex.imCLM.smulRight ((0 : ℝ), (show Space from J y (ψ y)))

/-- The coordinates `a + b i` of a vector at `y` in the frame `(ψ, J ψ)`, read with `dα`. -/
def frameCoordinate (y : M) (w : Space) : ℂ :=
  let a : Space := ψ y
  let b : Space := J y (ψ y)
  let dα : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α y
  ⟨-dα ![b, w] / dα ![a, b], dα ![a, w] / dα ![a, b]⟩

/-- The coordinate `S + i t` of an end near the puncture `p`: the point at radius `exp (-2π σ S)`
and angle `-σ 2π t` round `p` in the chart there has it. -/
def endCoordinate (v : Parametrisation M) (p : v.Domain) (σ : ℤˣ) (z : v.Domain) : ℂ :=
  -(((σ : ℤ) : ℂ) / (2 * Real.pi)) * Complex.log (chartAt ℂ p z - chartAt ℂ p p)

/-- The differential of the coordinate of an end. -/
def endCoordinateDeriv (v : Parametrisation M) (p : v.Domain) (σ : ℤˣ) (z : v.Domain) :
    ℂ →L[ℝ] ℂ :=
  (-(((σ : ℤ) : ℂ) / (2 * Real.pi)) * (chartAt ℂ p z - chartAt ℂ p p)⁻¹) •
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) z)

variable {α J} {ι : Type*} (u : ι → Parametrisation M)

/-- Labels of the punctures of the curves `u`: the sign and orbit of an end, the degree of the
cover, and the turn that matches the angle at the puncture with the parametrisation of the
orbit. -/
abbrev EndLabels : Type _ := (k : ι) → (u k).Domain → ℤˣ × Set M × ℕ × ℝ

namespace EndLabels

variable {u} (lab : EndLabels u)

/-- The sign of an end. -/
def sign (k : ι) (p : (u k).Domain) : ℤˣ := (lab k p).1

/-- The orbit of an end. -/
def orbit (k : ι) (p : (u k).Domain) : Set M := (lab k p).2.1

/-- The degree of the cover at an end. -/
def cover (k : ι) (p : (u k).Domain) : ℕ := (lab k p).2.2.1

/-- The turn of the angle at an end. -/
def turn (k : ι) (p : (u k).Domain) : ℝ := (lab k p).2.2.2

end EndLabels

variable {u} (d : OrientationData α J) (lab : EndLabels u)

/-- The labels are those of the ends: each puncture is an end with its sign at the cover of its
orbit, and its angle, turned, converges to the parametrisation that the data give. -/
def EndLabels.IsLabelling : Prop :=
  ∀ k, ∀ p ∈ (u k).punctures,
    (u k).IsEnd α p (lab.sign k p) (lab.orbit k p) (lab.cover k p) ∧
      ∀ φ, Manifold3.IsReebFlow α φ → ∀ x ∈ d.start (lab.orbit k p), ∀ W ∈ 𝓝ˢ (diagonal M),
        ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
          (((u k).map ((u k).endPoint p (lab.sign k p) (r, t))).2,
            φ (lab.cover k p * d.period (lab.orbit k p) * (t + lab.turn k p)) x) ∈ W

/-- The element `a` comes before `b` or is `b`, in the linear order `o`. -/
def Precedes {β : Type*} (o : LinearOrder β) (a b : β) : Prop :=
  o.le a b

/-- The list has the punctures with the sign `σ`, each once, their orbits in the order of the
data. -/
def EndLabels.IsListing (σ : ℤˣ) (L : List (Σ k, (u k).Domain)) : Prop :=
  L.Nodup ∧ (∀ e, e ∈ L ↔ e.2 ∈ (u e.1).punctures ∧ lab.sign e.1 e.2 = σ) ∧
    L.Pairwise fun e e' => Precedes d.order (lab.orbit e.1 e.2) (lab.orbit e'.1 e'.2)

open Classical in
/-- A right-hand side on the cylinder carried to the end `e`, `shift` later in time: the form with
normal values whose value on `∂/∂S`, for the coordinate `S + i t` of the end, is, in the frame,
the value on the cylinder. -/
def EndLabels.carryTarget (e : Σ k, (u k).Domain) (shift : ℝ) (f : CylinderField) : FormAlong u :=
  Function.update (0 : FormAlong u) e.1 fun z =>
    if z ∈ (u e.1).interior ∧ z ∈ (chartAt ℂ e.2).source then
      let ζ := endCoordinate (u e.1) e.2 (lab.sign e.1 e.2) z
      (normalPart α J (u e.1) z).comp
        ((frameMap J (d.frame (lab.orbit e.1 e.2)) ((u e.1).map z).2).comp
          ((f (ζ.re - shift) (ζ.im + lab.turn e.1 e.2) • ContinuousLinearMap.id ℝ ℂ).comp
            (Complex.conjCLE.toContinuousLinearMap.comp
              (endCoordinateDeriv (u e.1) e.2 (lab.sign e.1 e.2) z))))
    else 0

/-- A section along the curves read on the cylinder of the end `e`, `shift` earlier in time. -/
def EndLabels.readSection (e : Σ k, (u k).Domain) (shift : ℝ) (η : SectionAlong u) :
    CylinderField := fun s t =>
  let σ := lab.sign e.1 e.2
  let z := (u e.1).endPoint e.2 σ
    (Real.exp (-((σ : ℤ) : ℝ) * (2 * Real.pi) * (s + shift)), t - lab.turn e.1 e.2)
  frameCoordinate α J (d.frame (lab.orbit e.1 e.2)) ((u e.1).map z).2 (η e.1 z).2

/-- The framing of the cover at the end `e`, carried to that end `shift` later in time. -/
def EndLabels.endBorder (e : Σ k, (u k).Domain) (shift : ℝ) :
    Border (SectionAlong u) (FormAlong u) :=
  let b := d.framing (lab.orbit e.1 e.2) (lab.cover e.1 e.2)
  ⟨b.m, b.n, fun j => lab.carryTarget d e shift (b.ψ j),
    fun η => b.Q (lab.readSection d e shift η), b.M⟩

open Classical in
/-- At the parameter zero the deformation is made on the negative ends alone, between the times
`-T` and `-T - 1`, and is complete further out; at one it is undone on the positive ends alone,
between the times `T - 1` and `T`; between, the two are combined linearly. -/
def EndLabels.switchFunction (T r : ℝ) (k : ι) (z : (u k).Domain) : ℝ :=
  (1 - r) * ∑ p ∈ (u k).punctures with lab.sign k p = -1,
      (if z ∈ (chartAt ℂ p).source then
        Real.smoothTransition (-((endCoordinate (u k) p (-1) z).re + T)) else 0) +
    r * (1 - ∑ p ∈ (u k).punctures with lab.sign k p = 1,
      (if z ∈ (chartAt ℂ p).source then
        1 - Real.smoothTransition (T - (endCoordinate (u k) p 1 z).re) else 0))

variable (α J u) in
/-- The border `c` gives the *complex orientation* of the complex linear part of the normal operator
of the curves `u`: it frames this operator and is the real border of a complex one, whose equations
are complex linear.  Two such borders give one orientation, by
`FarFloer.Taubes.IsComplexNormalFraming.relSign_eq_one`.

See more: standard textbooks
Convention: sections decay at positive ends and grow subexponentially at negative ones; a complex unknown or equation gives its real, then its imaginary part; `i` acts by `(a, v) ↦ (-α v, a R + J v)`; meant for immersed holomorphic curves, where all such borders give one orientation. -/
def IsComplexNormalFraming (c : Border (SectionAlong u) (FormAlong u)) : Prop :=
  c.IsComplexFraming (normalOperator α J u 1) (rotateSection α J u) (rotateForm α J u)
    (normalSections α J u) (normalTargets α J u) (normalForms u)

/-- The framing `b` of the normal operator of the immersed holomorphic curves `u` gives their
*coherent orientation* for the data `d`, the one that gluing determines from the orientations of the
ends: followed by the framings of the negative ends, far out at time `-T`, it is carried with the
sign one to a complex framing followed by those of the positive ends, at time `T`, along operators
that switch to the complex linear part. On a closed manifold with a nondegenerate contact form,
every nonempty finite family of immersed curves between admissible orbit sets has exactly one
coherent orientation (`FarFloer.Taubes.exists_isCoherentOrientation`,
`FarFloer.Taubes.IsCoherentOrientation.iff_relSign_eq_one`).

See more: Hutchings–Taubes, Gluing pseudoholomorphic curves along branched covered cylinders II, §9 ; standard
Convention: an end's time `S` is radius `exp (∓2π S)` in its puncture's chart, in disjoint discs for large `T`; switches lie in `[-T-1,-T]` (negative), `[T-1,T]` (positive ends), linear between, so limits stay; evenly many unknowns, then the ends in the order of their orbits; for ends that the data frame. -/
def IsCoherentOrientation (d : OrientationData α J) (u : ι → Parametrisation M)
    (b : Border (SectionAlong u) (FormAlong u)) : Prop :=
  (∀ k, (u k).IsCurve α J ∧ ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z)) ∧
    Even b.m ∧
    b.IsFraming (normalOperator α J u 0) (normalSections α J u) (normalTargets α J u)
      (normalForms u) ∧
    ∃ (lab : EndLabels u) (neg pos : List (Σ k, (u k).Domain))
      (c : Border (SectionAlong u) (FormAlong u)),
      lab.IsLabelling d ∧ lab.IsListing d (-1) neg ∧ lab.IsListing d 1 pos ∧
        IsComplexNormalFraming α J u c ∧ ∀ᶠ T : ℝ in atTop,
          TransportSign (fun r => normalOperator α J u (lab.switchFunction T r))
            (normalSections α J u) (normalTargets α J u) (normalForms u)
            (neg.foldl (fun b e => b.append (lab.endBorder d e (-T))) b)
            (pos.foldl (fun c e => c.append (lab.endBorder d e T)) c) 1

variable (α J u) in
/-- Every equation of the border `b` has the sign `σ` on the translation of the curves. -/
def HasSignOnTranslation (b : Border (SectionAlong u) (FormAlong u)) (σ : ℤ) : Prop :=
  ∀ i, 0 < σ * b.Q (translationField α J u) i

/-- The unit `σ` is *given by some choices* for the current `𝒞` from `p` to `m`: for curves that
parametrise it the coherent orientation is given by one equation, which has the sign `σ` on their
translation. -/
def IsGivenSign (d : OrientationData α J) (p m : Set M →₀ ℕ) (𝒞 : Set (ℝ × M) →₀ ℕ) (σ : ℤ) :
    Prop :=
  IsUnit σ ∧ ∃ (u : ↥𝒞.support → Parametrisation M) (b : Border (SectionAlong u) (FormAlong u)),
    Parametrises α J p m 𝒞 u ∧ IsCoherentOrientation d u b ∧ b.m = 0 ∧ b.n = 1 ∧
      HasSignOnTranslation α J u b σ

/-- The integer `σ` is the *sign of the current* `𝒞` from the orbit set `p` to the orbit set `m`
for the orientation data `d`: one if the coherent orientation of the normal operator of immersed
curves that parametrise it is that of the direction of translation, minus one if it is the opposite,
where no such choices give another sign.  A current of immersed curves between admissible orbit sets
has exactly one sign if their normal operator is onto and the translation spans its kernel
(`FarFloer.Taubes.existsUnique_hasCurrentSign`).  For a regular structure this holds for every
current of index one: `EmbeddedContact.IsRegularStructure.hasSigns`.

See more: Hutchings–Taubes, Gluing pseudoholomorphic curves along branched covered cylinders II, §9 ; standard
Convention: complex linear operators have their complex orientation; translation is first, then the negative ends in the order of their orbits; a component enters once whatever its multiplicity, as only cylinders over elliptic orbits repeat; disagreeing choices give no sign; for regular currents of index one. -/
def HasCurrentSign (d : OrientationData α J) (p m : Set M →₀ ℕ) (𝒞 : Set (ℝ × M) →₀ ℕ) (σ : ℤ) :
    Prop :=
  IsGivenSign d p m 𝒞 σ ∧ ∀ τ : ℤ, IsGivenSign d p m 𝒞 τ → τ = σ

end FarFloer.Taubes

end
