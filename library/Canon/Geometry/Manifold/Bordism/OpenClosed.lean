import Canon.Geometry.Manifold.Bordism.TwoBordism
import Canon.Geometry.Manifold.Corners.CriticalPoint


open Set Topology Manifold Module
open scoped ContDiff

noncomputable section

universe u v

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

structure JanichSurface where
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanQuadrant 2) carrier]
  [isManifold : IsManifold (𝓠 2) ∞ carrier]
  [t2Space : T2Space carrier]
  [secondCountableTopology : SecondCountableTopology carrier]
  faces : ChartedSpace.JanichStructure (m := 2) carrier 2

attribute [instance] JanichSurface.topologicalSpace JanichSurface.chartedSpace
  JanichSurface.isManifold JanichSurface.t2Space JanichSurface.secondCountableTopology

structure OpenClosedCobordism (S : Type v) extends JanichSurface.{u} where
  [compactSpace : CompactSpace carrier]
  orientation : TangentOrientation (𝓠 2) carrier 2
  colouring : ConnectedComponents (faces.face 1) → S

attribute [instance] OpenClosedCobordism.compactSpace

def EuclideanQuadrant.IsOutward {m : ℕ} (y v : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ i, y i = 0 ∧ v i < 0

def stdOneManifold (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) : Set ℝ² :=
  ⋃ j : Fin k, if n j = 0 then {p | (p 0 - (a + (j : ℕ) + 1 : ℝ)) ^ 2 + p 1 ^ 2 = (1 / 4) ^ 2}
    else {p | p 1 = 0 ∧ p 0 ∈ Icc ((a + (j : ℕ) + 1 : ℝ) - 1 / 4) (a + (j : ℕ) + 1 + 1 / 4)}

/-- The orientation of the standard one-manifold: at a point of one of its circles the unit tangent
vector that runs counterclockwise, at a point of one of its intervals the vector `(1, 0)`.

See more: lauda-pfeiffer-open-closed-strings p.15
Convention: circles are oriented as boundaries of the discs that they bound, intervals to the right; off the one-manifold, where the source has no value, the vector is `(1, 0)`. -/
def stdTangent (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) (p : ℝ²) : ℝ² :=
  open Classical in
  if ∃ j, n j = 0 ∧ (p 0 - (a + (j : ℕ) + 1 : ℝ)) ^ 2 + p 1 ^ 2 = (1 / 4) ^ 2 then
    !₂[-(4 * p 1), 4 * (p 0 - round (p 0))] else !₂[1, 0]

namespace OpenClosedCobordism

variable {S : Type v}

/-- `Φ` maps the subset `B` of the plane, oriented by the tangent vectors `τ`, by an orientation
preserving diffeomorphism onto `A`, a union of components of the black boundary of `C`. The black
boundary carries the orientation induced by `C` with the outward vector first: at a point that
is no corner, an outward vector followed by the image of `τ` is a positive basis. -/
def IsBoundaryChart (C : OpenClosedCobordism.{u} S) (B : Set ℝ²) (τ : ℝ² → ℝ²)
    (Φ : B → C.carrier) (A : Set C.carrier) : Prop :=
  A ⊆ C.faces.face 0 ∧ IsClopen (((↑) : C.faces.face 0 → C.carrier) ⁻¹' A) ∧ range Φ = A ∧
    (∃ Ψ : C.carrier → ℝ², ContMDiffOn (𝓠 2) (𝓡 2) ∞ Ψ A ∧ ∀ p, Ψ (Φ p) = p) ∧
    ∀ p : B, ContMDiffWithinAt (𝓡 2) (𝓠 2) ∞ (Function.extend Subtype.val Φ fun _ => Φ p) B p ∧
      (ChartedSpace.cornerIndex (m := 2) (Φ p) = 1 →
        ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓠 2) (Φ p)),
          b 1 = mfderivWithin (𝓡 2) (𝓠 2) (Function.extend Subtype.val Φ fun _ => Φ p) B p
            (τ p) →
          EuclideanQuadrant.IsOutward (extChartAt (𝓠 2) (Φ p) (Φ p)) (b 0) →
            b.orientation = C.orientation.toFun (Φ p))

def Equivalent (C D : OpenClosedCobordism.{u} S) (B : Set ℝ²) (Φ : B → C.carrier)
    (Ψ : B → D.carrier) : Prop :=
  ∃ h : ChartedSpace.JanichStructure.Diffeomorph C.faces D.faces,
    C.orientation.IsPreservedBy D.orientation h.toDiffeomorph ∧ h.toDiffeomorph ∘ Φ = Ψ ∧
      ∀ (x : C.faces.face 1) (y : D.faces.face 1), (y : D.carrier) = h.toDiffeomorph x →
        D.colouring (.mk y) = C.colouring (.mk x)





def IsGluing (M N T : OpenClosedCobordism.{u} S) (B : Set ℝ²) (τ : ℝ² → ℝ²)
    (f : B → M.carrier) (g : B → N.carrier) (j : M.carrier → T.carrier)
    (j' : N.carrier → T.carrier) : Prop :=
  M.IsBoundaryChart B τ f (range f) ∧ N.IsBoundaryChart B (-τ) g (range g) ∧
    ContMDiff (𝓠 2) (𝓠 2) ∞ j ∧ IsClosedEmbedding j ∧
      (∀ x, Function.Injective (mfderiv (𝓠 2) (𝓠 2) j x)) ∧
    ContMDiff (𝓠 2) (𝓠 2) ∞ j' ∧ IsClosedEmbedding j' ∧
      (∀ x, Function.Injective (mfderiv (𝓠 2) (𝓠 2) j' x)) ∧
    M.orientation.IsPreservedBy T.orientation j ∧ N.orientation.IsPreservedBy T.orientation j' ∧
    range j ∪ range j' = univ ∧ range j ∩ range j' = range (j ∘ f) ∧ j ∘ f = j' ∘ g ∧
    T.faces.face 0 = j '' (M.faces.face 0 \ range f) ∪ j' '' (N.faces.face 0 \ range g) ∧
    T.faces.face 1 = j '' M.faces.face 1 ∪ j' '' N.faces.face 1 ∧
    (∀ (x : T.faces.face 1) (y : M.faces.face 1), (x : T.carrier) = j y →
      T.colouring (.mk x) = M.colouring (.mk y)) ∧
    ∀ (x : T.faces.face 1) (y : N.faces.face 1), (x : T.carrier) = j' y →
      T.colouring (.mk x) = N.colouring (.mk y)

def IsCircleGluing (M N T : OpenClosedCobordism.{u} S) (f : stdOneManifold 0 ![0] → M.carrier)
    (g : stdOneManifold 0 ![0] → N.carrier) (j : M.carrier → T.carrier)
    (j' : N.carrier → T.carrier) : Prop :=
  M.IsGluing N T (stdOneManifold 0 ![0]) (stdTangent 0 ![0]) f g j j'

end OpenClosedCobordism






structure OpenClosedObject (S : Type v) where
  length : ℕ
  seq : Fin length → Fin 2
  colourPlus : Fin length → Option S
  colourMinus : Fin length → Option S
  isSome_colourPlus : ∀ j, (colourPlus j).isSome ↔ seq j = 1
  isSome_colourMinus : ∀ j, (colourMinus j).isSome ↔ seq j = 1

namespace OpenClosedObject

variable {S : Type v}

def permute (x : OpenClosedObject S) (σ : Equiv.Perm (Fin x.length)) : OpenClosedObject S where
  length := x.length
  seq := x.seq ∘ σ.symm
  colourPlus := x.colourPlus ∘ σ.symm
  colourMinus := x.colourMinus ∘ σ.symm
  isSome_colourPlus _ := x.isSome_colourPlus _
  isSome_colourMinus _ := x.isSome_colourMinus _

def ofSeq {k : ℕ} (n : Fin k → Fin 2) : OpenClosedObject Unit where
  length := k
  seq := n
  colourPlus j := if n j = 1 then some () else none
  colourMinus j := if n j = 1 then some () else none
  isSome_colourPlus j := by by_cases h : n j = 1 <;> simp [h]
  isSome_colourMinus j := by by_cases h : n j = 1 <;> simp [h]

/-- The disjoint union `C_x ⊔ C_y` in the plane: the standard one-manifold of the source next to
that of the target moved right by the length of the source, the domain of the boundary
parametrisation of a morphism.

See more: lauda-pfeiffer-open-closed-strings p.15 -/
def blackBoundary (x y : OpenClosedObject S) : Set ℝ² :=
  stdOneManifold 0 x.seq ∪ stdOneManifold x.length y.seq

def blackTangent (x y : OpenClosedObject S) (p : ℝ²) : ℝ² :=
  open Classical in
  if p ∈ stdOneManifold 0 x.seq then -stdTangent 0 x.seq p else stdTangent x.length y.seq p

/-- A representative of a morphism of `2Cob^ext(S)` from `x` to `y`: a coloured open-closed
cobordism with an orientation preserving diffeomorphism `chart` from the disjoint union of the
reversed source manifold `C_x*` and the target manifold `C_y` in the plane onto its black
boundary, such that the intervals carry the colours of the objects: at the right end of each
standard interval, source or target, lies the colour `γ₊`, at the left end the colour `γ₋`.

See more: lauda-pfeiffer-open-closed-strings p.15
See more: lauda-pfeiffer-open-closed-strings p.16
Convention: outward vector first on the boundary, so source pieces are run against, target pieces along their standard direction; read literally, the printed colour clause makes no cylinder an identity, so a source interval's pair along the induced direction is `(γ₋, γ₊)`, as gluing needs. -/
structure HomRep (x y : OpenClosedObject.{v} S) where
  /-- The cobordism. -/
  cob : OpenClosedCobordism.{u} S
  chart : x.blackBoundary y → cob.carrier
  isBoundaryChart :
    cob.IsBoundaryChart (x.blackBoundary y) (x.blackTangent y) chart (cob.faces.face 0)
  equips_source : ∀ j, x.seq j = 1 → ∃ a b, x.colourPlus j = some a ∧
    x.colourMinus j = some b ∧ ∃ φ : unitInterval → cob.carrier,
      (∃ (h₁ : φ 1 ∈ cob.faces.face 1) (h₀ : φ 0 ∈ cob.faces.face 1),
        cob.colouring (.mk ⟨φ 1, h₁⟩) = b ∧ cob.colouring (.mk ⟨φ 0, h₀⟩) = a) ∧
      ∀ (t : unitInterval) (h : !₂[(j : ℕ) + 5 / 4 - (t : ℝ) / 2, 0] ∈ x.blackBoundary y),
        φ t = chart ⟨_, h⟩
  equips_target : ∀ j, y.seq j = 1 → ∃ a b, y.colourPlus j = some a ∧
    y.colourMinus j = some b ∧ ∃ φ : unitInterval → cob.carrier,
      (∃ (h₁ : φ 1 ∈ cob.faces.face 1) (h₀ : φ 0 ∈ cob.faces.face 1),
        cob.colouring (.mk ⟨φ 1, h₁⟩) = a ∧ cob.colouring (.mk ⟨φ 0, h₀⟩) = b) ∧
      ∀ (t : unitInterval)
        (h : !₂[x.length + (j : ℕ) + 3 / 4 + (t : ℝ) / 2, 0] ∈ x.blackBoundary y),
        φ t = chart ⟨_, h⟩

/-- A morphism of `2Cob^ext(S)`: a class of representatives up to diffeomorphisms that preserve
orientation and colours and commute with the boundary parametrisations.

This is the set of morphisms alone.  Gluing, identities and the laws of a category are the fields of
`OpenClosedCobordismCategory`; for a single colour `CompactOrientedCurve.category` constructs them.

See more: lauda-pfeiffer-open-closed-strings p.15
See more: lauda-pfeiffer-open-closed-strings p.16 -/
def Hom (x y : OpenClosedObject.{v} S) : Type (max (u + 1) v) :=
  Quot fun P Q : HomRep.{u, v} x y => P.cob.Equivalent Q.cob (x.blackBoundary y) P.chart Q.chart

/-- The map of the black boundary that translates the component in place `j` of the target copy
onto place `σ j`: by it the chart of the identity becomes that of a symmetry morphism.

See more: lauda-pfeiffer-open-closed-strings p.16
Convention: away from the target copy, on the source copy and in the rest of the plane, where the source has no value, the map is the identity. -/
def permuteShift (x : OpenClosedObject S) (σ : Equiv.Perm (Fin x.length)) (p : ℝ²) : ℝ² :=
  open Classical in
  if h : ∃ j : Fin x.length, p ∈ stdOneManifold (x.length + j) ![x.seq j] then
    p + !₂[((σ h.choose : ℕ) : ℝ) - (h.choose : ℕ), 0] else p

end OpenClosedObject

open OpenClosedObject in
/-- A category whose morphisms are the classes `OpenClosedObject.Hom` of open-closed cobordisms with
colours in `S`, composed by gluing, together with its symmetries.

The source constructs one category.  Here identities, composition, symmetries and their laws are
fields: nothing proves that gluing respects classes and is associative, or that such a structure
exists, and the identity is not said to be the class of the cylinder.  For a single colour the
category is constructed in `CompactOrientedCurve.category`, with the cylinder as identity. -/
structure OpenClosedCobordismCategory (S : Type v) where
  id : ∀ x : OpenClosedObject S, Hom.{u, v} x x
  comp : ∀ {x y z : OpenClosedObject S}, Hom.{u, v} x y → Hom.{u, v} y z → Hom.{u, v} x z
  exists_isGluing : ∀ {x y z : OpenClosedObject S} (P : HomRep.{u, v} x y) (Q : HomRep.{u, v} y z),
    ∃ (T : HomRep.{u, v} x z) (f : stdOneManifold 0 y.seq → P.cob.carrier)
      (g : stdOneManifold 0 y.seq → Q.cob.carrier) (j : P.cob.carrier → T.cob.carrier)
      (j' : Q.cob.carrier → T.cob.carrier),
      (∀ p hp hq, f ⟨p, hp⟩ = P.chart ⟨p + !₂[(x.length : ℝ), 0], hq⟩) ∧
      (∀ p hp hq, g ⟨p, hp⟩ = Q.chart ⟨p, hq⟩) ∧
      P.cob.IsGluing Q.cob T.cob (stdOneManifold 0 y.seq) (stdTangent 0 y.seq) f g j j' ∧
      (∀ p, p ∈ stdOneManifold 0 x.seq → ∀ hp hq, T.chart ⟨p, hp⟩ = j (P.chart ⟨p, hq⟩)) ∧
      (∀ p, p ∈ stdOneManifold x.length z.seq → ∀ hp hq,
        T.chart ⟨p, hp⟩ = j' (Q.chart ⟨p + !₂[(y.length : ℝ) - x.length, 0], hq⟩)) ∧
      comp (Quot.mk _ P) (Quot.mk _ Q) = Quot.mk _ T
  id_comp : ∀ {x y : OpenClosedObject S} (f : Hom.{u, v} x y), comp (id x) f = f
  comp_id : ∀ {x y : OpenClosedObject S} (f : Hom.{u, v} x y), comp f (id y) = f
  assoc : ∀ {w x y z : OpenClosedObject S} (f : Hom.{u, v} w x) (g : Hom.{u, v} x y)
    (h : Hom.{u, v} y z), comp (comp f g) h = comp f (comp g h)
  symm : ∀ (x : OpenClosedObject S) (σ : Equiv.Perm (Fin x.length)), Hom.{u, v} x (x.permute σ)
  exists_rep_symm : ∀ (x : OpenClosedObject S) (σ : Equiv.Perm (Fin x.length)),
    ∃ (P : HomRep.{u, v} x (x.permute σ)) (Q : HomRep.{u, v} x x)
      (Ψ : x.blackBoundary x → P.cob.carrier), Quot.mk _ P = symm x σ ∧ Quot.mk _ Q = id x ∧
      (∀ p hp hq, Ψ ⟨p, hp⟩ = P.chart ⟨x.permuteShift σ p, hq⟩) ∧
      Q.cob.Equivalent P.cob (x.blackBoundary x) Q.chart Ψ
  symm_comp : ∀ (x : OpenClosedObject S) (σ τ : Equiv.Perm (Fin x.length)),
    comp (symm x σ) (symm (x.permute σ) τ) = symm x (τ * σ)
