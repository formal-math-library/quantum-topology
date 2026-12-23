/-
The Legendrian contact homology algebra of the unit conormal lift of a link.
-/
import Canon.KnotContact.ConormalDGA
import Canon.KnotContact.LinkDisc

/-!
# The differential graded algebra of the conormal tori of a link

The unit conormal lift of a link with `n` components is the union of `n` tori, and its algebra is
free on the Reeb chords from one torus to another or the same, over the group ring of
`H₂(ST*ℝ³, Λ) = ℤ^(2n+1)`, with a longitude and a meridian for each component and the fibre sphere.
The definitions are those for a knot, with the component named at each end of a chord.  For one
component the algebra is that of the knot, as is proved among the tests
(`KnotContact.ConormalDGASanity.isConormalDifferential_iff_links`).

## Main definitions

* `KnotContact.Links.Chord L`: the Reeb chords of the link of tori, with their degrees.
* `KnotContact.Links.Disc L J`: the holomorphic discs with one positive puncture.
* `KnotContact.Links.CappingOperator J c`, `KnotContact.Links.Disc.HasSign`: signs.
* `KnotContact.Links.ArcDisc`, `KnotContact.Links.ArcDisc.HasWeight`: classes in `H₂(ST*ℝ³, Λ)`.
* `KnotContact.Links.IsConormalDifferential L J d`: `d` gives the differential on the generators.
-/

open scoped RealInnerProductSpace ContDiff Topology Manifold

noncomputable section

namespace KnotContact

open SingularInstanton

/-- The links of three-space with `n` components. -/
abbrev SpaceLink (n : ℕ) : Type := Knot.Link 𝓘(ℝ, Space) Space n

namespace Links

variable {n : ℕ}

/-! ### Reeb chords -/

/-- A Reeb chord of the unit conormal lift of a link: a segment of the Reeb flow, of positive
length, from the torus of one component to that of another or the same.

See more: aenv-topological-strings-d p.26
Convention: it is given by the components at its ends, its starting point and its length. -/
@[ext]
structure Chord (L : SpaceLink n) where
  /-- The component where the chord begins. -/
  source : Fin n
  /-- The component where the chord ends. -/
  target : Fin n
  /-- The point of the lift where the chord begins. -/
  start : Phase
  /-- The time for which the chord follows the flow. -/
  length : ℝ
  /-- The time is positive. -/
  length_pos : 0 < length
  /-- The chord begins on the lift. -/
  start_mem : start ∈ unitConormal (L.component source)
  /-- The chord ends on the lift. -/
  finish_mem : reebFlow length start ∈ unitConormal (L.component target)

variable {L : SpaceLink n}

namespace Chord

variable (c : Chord L)

/-- The point of the lift where a chord ends. -/
def finish : Phase :=
  reebFlow c.length c.start

/-- The Hessian of half the squared distance of two points of the link at the ends of a chord. -/
def hessian : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := parameter (L.component c.source) c.start.1
  let t := parameter (L.component c.target) c.finish.1
  let v := deriv (L c.source) s
  let w := deriv (L c.target) t
  let d := c.start.1 - c.finish.1
  !![⟪v, v⟫ + ⟪d, deriv (deriv (L c.source)) s⟫, -⟪v, w⟫;
    -⟪v, w⟫, ⟪w, w⟫ - ⟪d, deriv (deriv (L c.target)) t⟫]

/-- The degree of a chord: the Morse index of the squared distance of two points of the link. -/
def degree : ℕ :=
  if c.hessian.det < 0 then 1 else if c.hessian.trace < 0 then 2 else 0

/-- The cylinder over a chord in strip coordinates. -/
def cylinder : ℂ → Phase :=
  flowCylinder c.start c.length

/-- The vector of translation in the symplectisation at a chord, in the complex frame of `J`. -/
def radial (J : Phase → Phase →L[ℝ] Phase) : Vec :=
  (complexFrame J c.start).inverse (0, c.start.2)

end Chord

/-- The unit conormal lift is in general position for the projection along the Reeb flow.

See more: eens-knot-contact-homology p.9
See more: eens-knot-contact-homology p.10
Convention: read as for a knot in `KnotContact.HasNondegenerateChords`. -/
structure HasNondegenerateChords (L : SpaceLink n) : Prop where
  /-- Each line of the flow meets the lift in at most two points. -/
  encard_le_two (x : Phase) :
    ((⋃ i, unitConormal (L.component i)) ∩ Set.range fun τ => reebFlow τ x).encard ≤ 2
  /-- The chords are nondegenerate. -/
  det_ne_zero (c : Chord L) : c.hessian.det ≠ 0

/-! ### Holomorphic discs -/

/-- A holomorphic disc in the symplectisation of `ST*ℝ³` with boundary on the symplectisation of the
unit conormal lift of a link, one positive puncture and any number of negative ones, each asymptotic
to a Reeb chord.

See more: aenv-topological-strings-d p.26
Convention: domain, punctures and equation are those of `KnotContact.ConeDisc`, in `ST*ℝ³`. -/
structure Disc (L : SpaceLink n) (J : Phase → Phase →L[ℝ] Phase) where
  /-- The number of negative punctures. -/
  arity : ℕ
  /-- The negative punctures. -/
  puncture : Fin arity → ℝ
  /-- They are listed along the boundary. -/
  puncture_strictMono : StrictMono puncture
  /-- The map. -/
  toFun : ℂ → Phase
  /-- The chord at the positive puncture. -/
  positive : Chord L
  /-- The chords at the negative punctures. -/
  negative : Fin arity → Chord L
  /-- The map is smooth up to the boundary. -/
  contDiffOn : ContDiffOn ℝ ∞ toFun (puncturedHalf puncture)
  /-- It avoids the zero section. -/
  fibre_ne_zero : ∀ z ∈ puncturedHalf puncture, (toFun z).2 ≠ 0
  /-- It is holomorphic. -/
  holomorphic : ∀ z ∈ puncturedHalf puncture,
    fderivWithin ℝ toFun upperHalf z 1 +
      J (toFun z) (fderivWithin ℝ toFun upperHalf z Complex.I) = 0
  /-- The boundary is on the cones over the tori. -/
  boundary : ∀ s : ℝ, (∀ i, s ≠ puncture i) → ∃ j, toFun s ∈ conormalCone (L.component j)
  /-- At infinity it tends to the positive chord. -/
  asymptotic_positive : IsAsymptoticToCylinder toFun 0 1 positive.cylinder
  /-- At the removed points it tends to the negative chords. -/
  asymptotic_negative : ∀ i, IsAsymptoticToCylinder toFun (puncture i) (-1) (negative i).cylinder
  /-- The structure is cylindrical. -/
  cylindrical : IsCylindrical J

variable {J : Phase → Phase →L[ℝ] Phase}

/-- Far out the boundary condition `F` and the term of order zero `B` on the half plane are exactly
those of the cylinder over the chord. -/
def IsStatic (J : Phase → Phase →L[ℝ] Phase) (c : Chord L) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec)
    (B : ℂ → Vec →L[ℝ] Vec) : Prop :=
  ∃ R : ℝ, (∀ s ≥ R, F s = coneCondition (L.component c.source) J c.start) ∧
    (∀ s ≤ -R, F s = coneCondition (L.component c.target) J c.finish) ∧
    ∀ z ∈ upperHalf, R ≤ ‖z‖ → ∀ v, B z v = ((starRingEnd ℂ) z)⁻¹ •
      linearPotential J c.cylinder endStrip (z.arg * Complex.I) v

/-- A capping operator at a chord: an oriented Cauchy-Riemann operator on the half plane with one
end, at the chord.

See more: eens-knot-contact-homology p.85
See more: ens-complete-knot-invariant p.16
Convention: those of `KnotContact.CappingOperator`, also for chords between two components. -/
structure CappingOperator (J : Phase → Phase →L[ℝ] Phase) (c : Chord L) where
  /-- The boundary condition. -/
  frame : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec
  /-- The term of order zero. -/
  potential : ℂ → Vec →L[ℝ] Vec
  /-- The orientation of the determinant. -/
  orientation :
    Orientation ℝ (halfPlaneSolutions frame potential (c.radial J)) (Fin (c.degree + 2))
  /-- The boundary condition is smooth. -/
  contDiff_frame : ContDiff ℝ ∞ frame
  /-- It is Lagrangian. -/
  lagrangian : ∀ s, IsLagrangianFrame (frame s)
  /-- The term of order zero is smooth. -/
  contDiffOn_potential : ContDiffOn ℝ ∞ potential upperHalf
  /-- The structure is an almost complex one, cylindrical and compatible. -/
  cylindrical : IsCylindrical J
  /-- Far out the boundary condition and the operator are those of the cylinder over the chord. -/
  static : IsStatic J c frame potential
  /-- The operator is onto. -/
  surjective : ∀ f ∈ discTargets (Fin.elim0 : Fin 0 → ℝ),
    ∃ ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) frame (c.radial J),
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) potential ξ = f
  /-- Its index is the degree plus two. -/
  finrank_eq : Module.finrank ℝ (halfPlaneSolutions frame potential (c.radial J)) = c.degree + 2

/-- The equations `Q` carry the orientation of the capping operator. -/
def CappingOperator.IsPositive {c : Chord L} (C : CappingOperator J c)
    (Q : Fin (c.degree + 2) → (ℂ → Vec) → ℝ) : Prop :=
  (∀ i, Q i ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) ∧ CarryOrientation Q C.orientation

namespace Disc

variable (D : Disc L J)

/-- The discs `D` and `D'` are the same up to an automorphism of the domain that fixes the positive
puncture and a translation in the symplectisation. -/
def IsSame (D D' : Disc L J) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, ∃ c : ℝ, 0 < c ∧ ∃ h : D.arity = D'.arity,
    D.positive = D'.positive ∧
    (∀ i, D'.negative (Fin.cast h i) = D.negative i ∧
      D.puncture i = a * D'.puncture (Fin.cast h i) + b) ∧
    ∀ z ∈ puncturedHalf D'.puncture,
      D'.toFun z = ((D.toFun (a * z + b)).1, c • (D.toFun (a * z + b)).2)

/-- A disc is rigid when the degree of the positive chord is one more than the sum of the degrees of
the negative chords. -/
def IsRigid : Prop :=
  D.positive.degree = ∑ i, (D.negative i).degree + 1

/-- The boundary condition of the linearised equation at the disc: that of the torus on whose cone
the point of the boundary lies. -/
def boundaryFrame (s : ℝ) : (Fin 3 → ℝ) →L[ℝ] Vec :=
  ∑ j, coneCondition (L.component j) J (D.toFun s)

/-- The term of order zero of the linearised equation at the disc. -/
def potential : ℂ → Vec →L[ℝ] Vec :=
  linearPotential J D.toFun upperHalf

/-- A positive radius less than a quarter of the distance of any two negative punctures. -/
def cutoffRadius : ℝ :=
  sInf (insert 1 {r | ∃ i j, i ≠ j ∧ r = |D.puncture i - D.puncture j|}) / 5

/-- A velocity along the disc in the complex frame, zero off the domain. -/
def field (V : ℂ → Phase) : ℂ → Vec :=
  frameField J D.toFun (puncturedHalf D.puncture) V

/-- The velocity of translation of the domain. -/
def translationField : ℂ → Vec :=
  D.field fun z => fderivWithin ℝ D.toFun upperHalf z 1

/-- The velocity of scaling of the domain about the origin. -/
def scalingField : ℂ → Vec :=
  D.field fun z => fderivWithin ℝ D.toFun upperHalf z z

/-- The velocity of translation in the symplectisation. -/
def radialField : ℂ → Vec :=
  D.field fun z => (0, (D.toFun z).2)

/-- The variations added at the negative punctures, two at each: translation in the symplectisation
and then the motion of the puncture. -/
def endVariation (j : Fin (D.arity * 2)) (z : ℂ) : Vec :=
  Real.smoothTransition (2 - ‖z - D.puncture j.divNat‖ / D.cutoffRadius) •
    if (j.modNat : ℕ) = 0 then D.radialField z else D.translationField z

/-- The images of the added variations under the linearised operator. -/
def endImage (j : Fin (D.arity * 2)) : ℂ → Vec :=
  dbarOperator D.puncture D.potential (D.endVariation j)

/-- The admitted unknowns of the linearised equation, decaying at the negative ends. -/
def sections : Set (ℂ → Vec) :=
  discSections D.puncture D.boundaryFrame (D.positive.radial J)

/-- The disc is regular: the linearised equation, with the motions of the punctures and the
translations at the ends, is surjective. -/
def IsRegular : Prop :=
  ∀ f ∈ discTargets D.puncture, ∃ ξ ∈ D.sections, ∃ v : Fin (D.arity * 2) → ℝ,
    dbarOperator D.puncture D.potential ξ + ∑ j, v j • D.endImage j = f

/-- Equations that orient the linearised equation of a rigid disc. -/
def IsSymmetryFraming (Q : Fin 3 → (ℂ → Vec) → ℝ) : Prop :=
  (∀ i, ∀ j, Q i (D.endVariation j) = 0) ∧
  Border.IsFraming
    (⟨D.arity * 2, 3, D.endImage, fun ξ i => Q i ξ, 0⟩ : Border (ℂ → Vec) (ℂ → Vec))
    (dbarOperator D.puncture D.potential) D.sections (discTargets D.puncture)
    (discForms D.puncture) ∧
  IsPositiveOn Q ![D.translationField, D.scalingField, D.radialField]

variable (cap : ∀ c : Chord L, CappingOperator J c)

/-- The boundary condition of the disc with the capping operators of its negative chords inserted
at the scale `ε`, and made that of the positive capping operator far out. -/
def cappedFrame (ε : ℝ) (s : ℝ) : (Fin 3 → ℝ) →L[ℝ] Vec :=
  D.boundaryFrame s +
    ∑ i, Real.smoothTransition (2 - |s - D.puncture i| / ε) •
      ((cap (D.negative i)).frame (insertedCoord (D.puncture i) ε s).re - D.boundaryFrame s) +
    Real.smoothTransition (2 * |s| * ε - 1) • ((cap D.positive).frame s - D.boundaryFrame s)

/-- The term of order zero of the disc with the capping operators inserted at the scale `ε`. -/
def cappedPotential (ε : ℝ) (z : ℂ) : Vec →L[ℝ] Vec :=
  D.potential z +
    ∑ i, Real.smoothTransition (2 - ‖z - D.puncture i‖ / ε) •
      (insertedPotential (D.puncture i) ε (cap (D.negative i)).potential z - D.potential z) +
    Real.smoothTransition (2 * ‖z‖ * ε - 1) • ((cap D.positive).potential z - D.potential z)

/-- The equations `Q` of the disc followed by the equations `P` of its negative capping operators,
in the order of the punctures, moved to the punctures at the scale `ε`. -/
def cappedForms (Q : Fin 3 → (ℂ → Vec) → ℝ)
    (P : ∀ c : Chord L, Fin (c.degree + 2) → (ℂ → Vec) → ℝ) (ε : ℝ) : List ((ℂ → Vec) → ℝ) :=
  List.ofFn Q ++ (List.ofFn fun i => List.ofFn fun l (ξ : ℂ → Vec) =>
    P (D.negative i) l fun ζ => ξ (insertedPoint (D.puncture i) ε ζ)).flatten

/-- A change of complex frame on the half plane that is the identity far out and carries the
boundary condition of the positive capping operator to that of the capped disc. -/
def IsGauge (ε : ℝ) (Φ : ℂ → Vec →L[ℂ] Vec) : Prop :=
  ContDiffOn ℝ ∞ Φ upperHalf ∧ (∀ z ∈ upperHalf, Function.Bijective (Φ z)) ∧
    IsIdFarOut Φ ∧
    ∀ (s : ℝ) v, D.cappedFrame cap ε s v = Φ s ((cap D.positive).frame s v)

/-- The operator of the capped disc in the frame `Φ`, as a term of order zero. -/
def gaugedPotential (ε : ℝ) (Φ : ℂ → Vec →L[ℂ] Vec) : ℂ → Vec →L[ℝ] Vec :=
  gaugePotential Φ (D.cappedPotential cap ε)

/-- A rigid regular disc has the sign `σ` for the capping operators `cap`, by the comparison with
the capping operator of its positive chord that gives the sign for a knot. -/
def HasSign (σ : ℤˣ) : Prop :=
  (∃ Q, D.IsSymmetryFraming Q) ∧
  ∀ Q : Fin 3 → (ℂ → Vec) → ℝ, D.IsSymmetryFraming Q →
  ∀ P : ∀ c : Chord L, Fin (c.degree + 2) → (ℂ → Vec) → ℝ, (∀ c, (cap c).IsPositive (P c)) →
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, (∃ Φ, D.IsGauge cap ε Φ) ∧
      ∀ Φ : ℂ → Vec →L[ℂ] Vec, D.IsGauge cap ε Φ →
      let none : Fin 0 → ℝ := Fin.elim0
      let F := D.cappedForms Q P ε
      TransportSign
        (fun r => dbarOperator none fun z =>
          (1 - r) • D.gaugedPotential cap ε Φ z + r • (cap D.positive).potential z)
        (discSections none (cap D.positive).frame (D.positive.radial J))
        (discTargets none) (discForms none)
        ⟨D.arity * 2, F.length, fun j z => (Φ z).inverse (D.endImage j z),
          fun ξ i => F.get i fun z => Φ z (ξ z), 0⟩
        ⟨0, D.positive.degree + 2, Fin.elim0, fun ξ i => P D.positive i ξ, 0⟩
        (σ : ℤ)

end Disc

/-! ### Relative homology classes -/

/-- The endpoint paths of a Reeb chord: paths on the tori of its two ends from the ends to the base
points of these tori.

See more: eens-knot-contact-homology p.13
See more: aenv-topological-strings-d p.24
Convention: one base point on each torus. -/
structure CappingPath (b : ∀ j, unitConormal (L.component j)) (c : Chord L) where
  /-- The path from the beginning of the chord. -/
  start : Path ⟨c.start, c.start_mem⟩ (b c.source)
  /-- The path from the end of the chord. -/
  finish : Path ⟨c.finish, c.finish_mem⟩ (b c.target)

/-- The boundary arcs of the disc, run from `+∞` to `-∞` and numbered in this order, represent the
classes `A` when they are closed up by the endpoint paths: the arc `i` turns `A i 0` times along its
component and `A i 1` times about it. -/
def Disc.HasArcClasses {N : Fin n → ℝ → Space} {b : ∀ j, unitConormal (L.component j)}
    (D : Disc L J) (_ : ∀ j, IsSeifertNormal (L.component j) (N j)) (path : ∀ c, CappingPath b c)
    (A : Fin (D.arity + 1) → Fin 2 → ℤ) : Prop :=
  ∃ (lift : ℝ → Fin 2 → ℝ) (top bot : Fin 2 → ℝ) (left right : Fin D.arity → Fin 2 → ℝ)
    (start finish : Chord L → Fin 2 → ℝ),
    (∀ s : ℝ, (∀ i, s ≠ D.puncture i) → ContinuousAt lift s ∧ ∃ j,
      torusPoint (L.component j) (N j) (lift s 0) (lift s 1) =
        ((D.toFun s).1, direction (D.toFun s))) ∧
    Filter.Tendsto lift Filter.atTop (𝓝 top) ∧ Filter.Tendsto lift Filter.atBot (𝓝 bot) ∧
    (∀ i, Filter.Tendsto lift (𝓝[<] D.puncture i) (𝓝 (left i)) ∧
      Filter.Tendsto lift (𝓝[>] D.puncture i) (𝓝 (right i))) ∧
    (∀ c, ChangesBy (N c.source) (path c).start (start c) ∧
      ChangesBy (N c.target) (path c).finish (finish c)) ∧
    IsTurnCount
      (Fin.cons (top + start D.positive) fun i => left i.rev + finish (D.negative i.rev))
      (Fin.snoc (fun i => right i.rev + start (D.negative i.rev)) (bot + finish D.positive)) A

/-- A disc together with the classes of its boundary arcs, each in `H₁` of its torus.

See more: eens-knot-contact-homology p.15
See more: aenv-topological-strings-d p.26
Convention: one type for all `M_A`, each disc with its `A`; upper half plane, positive puncture at `∞`; the discs are in the symplectisation, as on the second page; the first has their projections to `T*S²`, with `J` compatible with `-dα`, so its order runs down the real line, as the arcs do here. -/
structure ArcDisc (J : Phase → Phase →L[ℝ] Phase) {N : Fin n → ℝ → Space}
    (hN : ∀ j, IsSeifertNormal (L.component j) (N j)) {b : ∀ j, unitConormal (L.component j)}
    (path : ∀ c : Chord L, CappingPath b c) extends Disc L J where
  /-- The classes of the boundary arcs. -/
  arcClass : Fin (arity + 1) → Fin 2 → ℤ
  /-- The arcs represent them. -/
  hasArcClasses : toDisc.HasArcClasses hN path arcClass

/-- The rays of the nowhere vanishing vector field `w` form the 4-cycle dual to the fibre sphere, in
a position that gives the splitting of `H₂(ST*ℝ³, Λ)`.  The field is negative on the tangent vectors
of the link, so the cycle misses the tori; it also misses the Reeb chords; and a field normal to `w`
pushes each component off to a curve that has linking number `-1` with it. -/
def IsDualField (L : SpaceLink n) (w : Space → Space) : Prop :=
  ContDiff ℝ ∞ w ∧ (∀ q, w q ≠ 0) ∧ (∀ j s, ⟪w (L j s), deriv (L j) s⟫ < 0) ∧
    (∀ c : Chord L, ∀ τ ∈ Set.Icc 0 c.length, reebFlow τ c.start ∉ Set.range (rays w)) ∧
    ∃ v : Space → Space, ContDiff ℝ ∞ v ∧ (∀ q, v q ≠ 0 ∧ ⟪v q, w q⟫ = 0) ∧
      ∀ j, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        Knot.lk (L j) (fun s => L j s + ε • v (L j s)) = -1

/-- The exponents are those of `λ₁, μ₁, …, λₙ, μₙ` and `U`, in this order; here those of the
component `j`, of `λ` for `l = 0` and of `μ` for `l = 1`. -/
def torusIndex (j : Fin n) (l : Fin 2) : Fin (2 * n + 1) :=
  ⟨2 * j + l, by omega⟩

/-- The disc on the open half plane, on which `(x, y)` are coordinates of `x + i eʸ`. -/
def Disc.interior (D : Disc L J) (a : ℝ × ℝ) : Phase :=
  D.toFun ⟨a.1, Real.exp a.2⟩

namespace ArcDisc

variable {N : Fin n → ℝ → Space} {hN : ∀ j, IsSeifertNormal (L.component j) (N j)}
  {b : ∀ j, unitConormal (L.component j)} {path : ∀ c : Chord L, CappingPath b c}

/-- The component of each boundary arc: the first leaves the positive chord at its beginning, and
the others leave the negative chords at their ends. -/
def side (D : ArcDisc J hN path) : Fin (D.arity + 1) → Fin n :=
  Fin.cons D.positive.source fun i => (D.negative i.rev).target

/-- The disc has the exponents `m`: those of the longitude and the meridian of a component are the
sums over its arcs, and that of `U` is the intersection number of the disc with the 4-cycle of the
rays of `w`.  The disc and `T*ℝ³` are oriented by `-J`, so that the boundary of the disc runs
through the arcs in their order. -/
def HasWeight (D : ArcDisc J hN path) {w : Space → Space} (_ : IsDualField L w)
    (m : Fin (2 * n + 1) → ℤ) : Prop :=
  (∀ j l, m (torusIndex j l) = ∑ i, if D.side i = j then D.arcClass i l else 0) ∧
  Manifold.Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) D.interior (rays w) ∧
  Manifold.intersectionNumber
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (-(lineOrientation.prod lineOrientation)))
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineOrientation.prod spaceOrientation))
    (Manifold.Orientation.ofModel 𝓘(ℝ, Phase) (-(spaceOrientation.prod spaceOrientation)))
    D.interior (rays w) = m (Fin.last (2 * n))

end ArcDisc

/-! ### The differential -/

/-- The group ring of `H₂(ST*ℝ³, Λ)` for a link with `n` components. -/
abbrev Coefficient (n : ℕ) : Type := AddMonoidAlgebra ℤ (Fin (2 * n + 1) →₀ ℤ)

/-- The word of the chords `c` at the negative punctures, which increase.  The boundary is run from
the beginning of the positive chord on, through its arcs in their order, so the chord at the last
puncture comes first. -/
def boundaryWord {k : ℕ} (c : Fin k → Chord L) : FreeAlgebra (Coefficient n) (Chord L) :=
  (List.ofFn fun i => FreeAlgebra.ι (Coefficient n) (c i.rev)).prod

/-- Generic data for the Legendrian algebra of the conormal of a link.  Far away in `ℝ³` the
structure `J` is the standard one; if it is lifted from `T*S²`, far away there.  The discs are those
of the symplectisation; for a cylindrical structure lifted from `T*S²` and standard far away there,
the data are regular exactly if the chords are nondegenerate and every disc in `T*S²` is regular
(`KnotContact.Links.isRegularStructure_iff_sphereDisc`).

See more: eens-knot-contact-homology p.15
Convention: generic is the transversality that the algebra uses; dimension, compactness and orientations of the moduli spaces are theorems about such data; as `ST*ℝ³` is not compact, `J` is asked to be `(v, w) ↦ (w/‖p‖, -‖p‖ v)` where `‖q‖` is large; a `J` lifted from `T*S²`, as on the page, only where `q` is normal to `p`, that is, on `T*S²`. -/
structure IsRegularStructure (L : SpaceLink n) (J : Phase → Phase →L[ℝ] Phase) : Prop where
  /-- The chords are nondegenerate. -/
  nondegenerate : HasNondegenerateChords L
  /-- Every disc is regular. -/
  regular : ∀ D : Disc L J, D.IsRegular
  /-- The structure is cylindrical. -/
  cylindrical : IsCylindrical J
  /-- Far away it is standard. -/
  standard : IsStandardFar J Set.univ ∨ IsLifted J ∧ IsStandardFar J {x | ⟪x.1, x.2⟫ = 0}

/-- The values `d` on the chords are those of the differential of the Legendrian algebra of the unit
conormal lift of a link over `ℤ[λ₁^±1, μ₁^±1, …, λₙ^±1, μₙ^±1, U^±1]`, for generic data `J` and some
choice of Seifert normal fields, of capping operators and paths and of a field `w` whose rays are
the 4-cycle dual to the fibre sphere: `d` is the sum over the classes of rigid discs positive at the
chord of sign, weight and word.

See more: aenv-topological-strings-d p.26
See more: aenv-topological-strings-d p.27
Convention: `V = ST*ℝ³`; values on generators, extended by signed Leibniz; relative to the choices; each component has self-linking number `-1` for `w`; exponents in the order `λ₁, μ₁, …, λₙ, μₙ, U`; degrees of chords between components are Morse indices too; words from the chord's start on, as on EENS p. 15. -/
def IsConormalDifferential (L : SpaceLink n) (J : Phase → Phase →L[ℝ] Phase)
    (d : Chord L → FreeAlgebra (Coefficient n) (Chord L)) : Prop :=
  IsRegularStructure L J ∧
  ∃ (N : Fin n → ℝ → Space) (hN : ∀ j, IsSeifertNormal (L.component j) (N j))
    (cap : ∀ c : Chord L, CappingOperator J c) (b : ∀ j, unitConormal (L.component j))
    (path : ∀ c : Chord L, CappingPath b c) (w : Space → Space) (hw : IsDualField L w),
    ∀ c : Chord L, ∃ (k : ℕ) (D : Fin k → ArcDisc J hN path) (σ : Fin k → ℤˣ)
      (m : Fin k → Fin (2 * n + 1) → ℤ),
      (∀ i, (D i).positive = c ∧ (D i).IsRigid ∧ (D i).HasSign cap (σ i) ∧
        (D i).HasWeight hw (m i)) ∧
      (∀ i j, (D i).IsSame (D j).toDisc → i = j) ∧
      (∀ E : ArcDisc J hN path, E.positive = c → E.IsRigid →
        ∃ i, (D i).IsSame E.toDisc ∧ E.HasSign cap (σ i) ∧ E.HasWeight hw (m i)) ∧
      d c = ∑ i, (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm (m i)) ((σ i : ℤ)) :
        Coefficient n) • boundaryWord (D i).negative

end Links

end KnotContact
