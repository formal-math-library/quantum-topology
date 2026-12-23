/-
Faces of configuration spaces where a subgraph collapses.
-/
import Canon.FieldTheory.BVBFV.FeynmanState
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Collapsing subgraphs

The boundary of a compactified configuration space has faces where several points come together.
Where they meet at a point of the boundary of `M`, the fibre of the face is the space of their
relative positions in the half space modulo translations along the boundary and scalings; where
they meet in the interior, modulo all translations and scalings.  The integral over the fibre of
the limit of the integrand of the collapsed subgraph is a form on the place of collapse.

The first collapsing bulk point fixes the translations and scalings at the boundary: it has
relative position `(1, 0)`.  In the interior the first two points do: the first has relative
position `0`, the second one first coordinate `1` or `-1`, which leaves out a null set.

## Main definitions

* `BVBFV.IsCollapsedGraph`: the joins inside a subgraph collapsing at the boundary.
* `BVBFV.boundaryFaceForm`: its form on the boundary.
* `BVBFV.hiddenFaceTotal`: the sum of the contributions of the faces at interior points.
* `BVBFV.HiddenFacesVanish`: these vanish, save for two points joined by one edge.
-/

open scoped Manifold ContDiff
open MeasureTheory

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N)
  {k : ℕ} (τ : Fin k → V.Monomial) (S : List (G.variables ι).Point)

/-- The joins `P` of a collapsing subgraph: an insertion is joined to another one of the subgraph
or is external, `none`. -/
def IsJoining (P : HalfEdge V G τ S → Option (HalfEdge V G τ S)) : Prop :=
  ∀ h h', P h = some h' → P h' = some h ∧ h.CanJoin h'

/-- A subgraph that may collapse to a point of the part of the boundary in the representation
`inA`: all its external insertions are the fields that do not vanish there, `B`-fields on the
`A`-part and `A`-fields on the `B`-part.

See more: cmr-perturbative-quantum-gauge p.63
Convention: with named vertices, any number of boundary vertices and composite fields, and not necessarily connected; the boundary variables `S` are meant to lie on the part `inA`, which is asked where the notion is used. -/
def IsCollapsedGraph (inA : Bool) (P : HalfEdge V G τ S → Option (HalfEdge V G τ S)) : Prop :=
  IsJoining V G τ S P ∧
    ∀ h, P h = none → ∃ i, h.field = if inA then Sum.inr i else Sum.inl i

variable (P : HalfEdge V G τ S → Option (HalfEdge V G τ S))

/-- The external insertions, in order. -/
def externalInsertions : List (HalfEdge V G τ S) :=
  (insertionList V G τ S).filter fun h => (P h).isNone

/-- The word of the components of the external insertions. -/
def externalWord : List ι :=
  (externalInsertions V G τ S P).map fun h => h.field.elim id id

/-- The number of internal edges. -/
def internalEdgeCount : ℕ :=
  (Finset.univ.filter fun h => (P h).isSome).card / 2

/-- The rank of an insertion for a collapsed subgraph: internal edges first, each at its `A`-end,
then the external insertions, ordered by `key`. -/
def collapsedRank (key : HalfEdge V G τ S → ℕ) (h : HalfEdge V G τ S) : ℕ :=
  k + boundaryCount G S +
    match P h, h.field with
    | some h', Sum.inr _ => 2 * h'.position + 1
    | some _, Sum.inl _ => 2 * h.position
    | none, _ => 2 * (∑ v : Fin k, V.arity (τ v) +
        ∑ b : Fin (boundaryCount G S), (blockAt G S b).2.length) + key h

/-- The internal factors: coefficients, boundary fields and propagators. -/
def internalFactors (x : Fin k → M) (y : Fin (boundaryCount G S) → N) :
    List (Factor n k (boundaryCount G S) S.length) :=
  vertexFactors V G τ S x y ++
    (insertionList V G τ S).filterMap fun h =>
      match P h, h.field with
      | some h', Sum.inl _ => some (h.edgeForm x y h', none)
      | _, _ => none

/-- The form degree of the product of the internal factors. -/
def internalDegree : ℕ :=
  (∑ v, V.coeffDegree (τ v)) +
    (∑ b : Fin (boundaryCount G S),
      ((S.get ((boundaryPositions G S).get b)).1.elim (fun _ => 0) fun c => c.2.2)) +
    internalEdgeCount V G τ S P * n

/-- The alternating map with the given values, zero if there is none. -/
def formOfValues {d q : ℕ} (f : (Fin q → EuclideanSpace ℝ (Fin d)) → ℝ) :
    EuclideanSpace ℝ (Fin d) [⋀^Fin q]→L[ℝ] ℝ :=
  open Classical in
    if h : ∃ α : EuclideanSpace ℝ (Fin d) [⋀^Fin q]→L[ℝ] ℝ, ∀ v, α v = f v then h.choose else 0

section Boundary

variable {k' : ℕ}

/-- The horizontal part of a relative position in the half space. -/
def horizontalPart (u : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => u i.succ

/-- The base point of a collapse near `y`, moved by `h`. -/
def collapseBase (y : N) (h : EuclideanSpace ℝ (Fin n)) : N :=
  (extChartAt (𝓡 n) y).symm (extChartAt (𝓡 n) y y + h)

/-- The bulk point at relative position `u` and scale `t` from the base point moved by `h`, in
the chart of `M` at the point `G.incl y`. -/
def collapseBulk (y : N) (t : ℝ) (h : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin (n + 1))) : M :=
  (extChartAt (𝓡∂ (n + 1)) (G.incl y)).symm
    (extChartAt (𝓡∂ (n + 1)) (G.incl y) (G.incl (collapseBase y h)) +
      t • (u 0 • EuclideanSpace.single 0 1 +
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv (𝓡 n) (𝓡∂ (n + 1)) G.incl y) (horizontalPart u)))

/-- The relative positions of the bulk points, the first one at `(1, 0)`. -/
def boundaryRelative {m : ℕ} (u : ConfigurationVector n k' m) :
    Fin (k' + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
  Fin.cons (EuclideanSpace.single 0 1) u.1

/-- The configuration of the collapse at scale `t`: base displacement and relative positions. -/
def collapsePoints {m : ℕ} (y : N) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' m) :
    (Fin (k' + 1) → M) × (Fin m → N) :=
  (fun v => collapseBulk G y t z.1 (boundaryRelative z.2 v),
    fun b => collapseBase y (z.1 + t • z.2.2 b))

/-- The differential of `BVBFV.collapsePoints` in base and relative positions. -/
def collapseDeriv {m : ℕ} (y : N) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' m) :
    (EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' m) →L[ℝ]
      ConfigurationVector n (k' + 1) m :=
  (ContinuousLinearMap.pi fun v =>
      (show (EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' m) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' m) (𝓡∂ (n + 1))
          (fun z' => (collapsePoints G y t z').1 v) z)).prod
    (ContinuousLinearMap.pi fun b =>
      (show (EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' m) →L[ℝ]
          EuclideanSpace ℝ (Fin n) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' m) (𝓡 n)
          (fun z' => (collapsePoints G y t z').2 b) z))

/-- The coordinate frame of the relative positions, with the outward normal `-e₀` in place of
`e₀`. -/
def relativeFrame {m : ℕ} (i : Fin (k' * (n + 1) + m * n)) : ConfigurationVector n k' m :=
  match coordinateIndex n k' m i with
  | Sum.inl (v, a) =>
      (Pi.single v (EuclideanSpace.single a (if a = 0 then (-1 : ℝ) else 1)), 0)
  | Sum.inr (v, a) => (0, Pi.single v (EuclideanSpace.single a 1))

variable (τ' : Fin (k' + 1) → V.Monomial) (P' : HalfEdge V G τ' S → Option (HalfEdge V G τ' S))

/-- The coefficient, at relative positions `u` and scale `t`, of the internal product on the
horizontal vectors `v` followed by the frame of the relative positions.

See more: cmr-perturbative-quantum-gauge p.63
Convention: the product of propagators and vertex tensors at the scale `t > 0`, near the point of collapse, pulled back by the collapse coordinates; the limit is taken in `BVBFV.boundaryFaceForm`; the frame has the outward normal in place of the first basis vector; meant for a `P'` with `BVBFV.IsCollapsedGraph`. -/
def boundaryFaceIntegrand {q : ℕ} (y : N) (v : Fin q → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (u : ConfigurationVector n k' (boundaryCount G S)) : ℝ :=
  wedgeValue
    ((internalFactors V G τ' S P' (collapsePoints G y t (0, u)).1
        (collapsePoints G y t (0, u)).2).map fun f =>
      (⟨f.1.1, f.1.2.compContinuousLinearMap (collapseDeriv G y t (0, u))⟩ :
        HomForm (EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' (boundaryCount G S))))
    (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i))

/-- The relative positions of distinct points in the half space, the bulk ones off the boundary
and different from the first. -/
def relativeDomain (m : ℕ) : Set (ConfigurationVector n k' m) :=
  {u | (∀ v, 0 < u.1 v 0) ∧ Function.Injective (boundaryRelative u) ∧
    Function.Injective u.2}

/-- The orientation sign of the coordinates of the relative positions at `y`. -/
def relativeSign (oN : Manifold.Orientation (𝓡 n) N) (y : N) (j : ℕ) : ℝ :=
  Manifold.frameSign (oN.toFun y)
    (fun a => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 :
      EuclideanSpace ℝ (Fin n))) ^ j

/-- The exponent of the Koszul sign of the internal parameters: out of the product of the
internal factors, to the left. -/
def internalParity (y : N) : ℤˣ :=
  parameterSign
    (internalFactors V G τ' S P' (fun _ => G.incl y) fun _ => y : List (Factor n _ _ _)) 0

/-- The degree of the form of a boundary face: the degree of the internal product less the
dimension of the fibre. -/
def boundaryFaceDegree : ℕ :=
  internalDegree V G τ' S P' - (k' * (n + 1) + boundaryCount G S * n)

open Classical in
/-- The form on the boundary of a collapse of a subgraph at a point of the part in the
representation `inA`: the integral over the relative positions, oriented as the boundary of the
configuration space with the point of collapse first, of the limit at scale zero of the product of
the internal factors, with the Koszul signs of moving the external insertions behind it and the
parameters in front.  It is zero off that part, and where the degree of the product is less than
the dimension of the fibre.

See more: cmr-perturbative-quantum-gauge p.63
Convention: translation and scale are fixed by the first bulk point at normal coordinate one; limits in the charts at the point; products are oriented in list order as in `BVBFV.configurationIntegral`; meant for convergent integrals and `P'` with `BVBFV.IsCollapsedGraph`; values not an alternating map: zero. -/
def boundaryFaceForm (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool) :
    (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (boundaryFaceDegree V G S τ' P')]→L[ℝ] ℝ :=
  fun y =>
    if y ∈ (bif inA then G.aPart else G.aPartᶜ) ∧
        k' * (n + 1) + boundaryCount G S * n ≤ internalDegree V G τ' S P' then
      show EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryFaceDegree V G S τ' P')]→L[ℝ] ℝ from
      formOfValues fun v =>
        (((sortingSign (actionOrder V G τ' S
              (collapsedRank V G τ' S P' HalfEdge.position)) *
            internalParity V G S τ' P' y : ℤˣ) : ℤ) : ℝ) *
          relativeSign oN y (k' + boundaryCount G S) *
          ∫ u in relativeDomain (boundaryCount G S),
            Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun t =>
              boundaryFaceIntegrand V G S τ' P' y v t u
    else 0

/-- The integrals of a boundary face converge: the limits exist and are integrable.  Smoothness of the propagator on the compactified two point space gives this. -/
def BoundaryFaceConverges : Prop :=
  ∀ (y : N) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin n)),
    (∀ᵐ u ∂(volume.restrict (relativeDomain (n := n) (k' := k') (boundaryCount G S))),
      ∃ c, Filter.Tendsto (fun t => boundaryFaceIntegrand V G S τ' P' y v t u)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds c)) ∧
    IntegrableOn
      (fun u => Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun t =>
        boundaryFaceIntegrand V G S τ' P' y v t u)
      (relativeDomain (boundaryCount G S))

end Boundary

section Hidden

variable {j : ℕ}

/-- The relative positions of a collapse in the interior: the first point at `0`, the second with
first coordinate `ε`. -/
def interiorRelative (ε : ℝ) (u : ConfigurationVector n j 1) :
    Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1)) :=
  Fin.cons 0 (Fin.cons (WithLp.toLp 2 (Fin.cons ε fun i => u.2 0 i)) u.1)

/-- The configuration of a collapse at `x` at scale `t`, in the chart at `x`. -/
def interiorPoints (x : M) (ε t : ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1) : Fin (j + 2) → M :=
  fun v => (extChartAt (𝓡∂ (n + 1)) x).symm
    (extChartAt (𝓡∂ (n + 1)) x x + z.1 + t • interiorRelative ε z.2 v)

variable (τ'' : Fin (j + 2) → V.Monomial)
  (Q : HalfEdge V G τ'' ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G τ'' ([] : List (G.variables ι).Point)))

/-- The coefficient of the internal product of a collapse at the interior point `x`. -/
def hiddenFaceIntegrand {q : ℕ} (x : M) (ε : ℝ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))
    (t : ℝ) (u : ConfigurationVector n j 1) : ℝ :=
  wedgeValue
    ((internalFactors V G τ'' [] Q (interiorPoints x ε t (0, u)) (fun b => b.elim0)).map fun f =>
      (⟨f.1.1, f.1.2.compContinuousLinearMap
        ((ContinuousLinearMap.pi fun w =>
            (show (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1) →L[ℝ]
                EuclideanSpace ℝ (Fin (n + 1)) from
              mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1)
                (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z w) (0, u))).prod 0)⟩ :
        HomForm (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1)))
    (Fin.append (fun i => (v i, 0)) fun i =>
      (0, match coordinateIndex n j 1 i with
        | Sum.inl (w, a) => (Pi.single w (EuclideanSpace.single a 1), 0)
        | Sum.inr (w, a) => (0, Pi.single w (EuclideanSpace.single a 1))))

/-- The relative positions of distinct points in a collapse in the interior. -/
def interiorDomain (ε : ℝ) : Set (ConfigurationVector n j 1) :=
  {u | Function.Injective (interiorRelative ε u)}

/-- The integral over the fibre of a collapse at the interior point `x`: the piece `ε = 1` less
the piece `ε = -1`, as oriented by the configuration space. -/
def hiddenFaceIntegral {q : ℕ} (x : M) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (∫ u in interiorDomain 1, Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun t =>
      hiddenFaceIntegrand V G τ'' Q x 1 v t u) -
    ∫ u in interiorDomain (-1), Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun t =>
      hiddenFaceIntegrand V G τ'' Q x (-1) v t u

end Hidden

variable [Fintype ι] [DecidableEq ι]

open Classical in
/-- The sum, over all subgraphs on `j + 2` bulk vertices collapsing at the interior point `x` that
leave external fields of the word `w`, for two vertices only those with more than one edge, of
their weights and fibre integrals, evaluated on `v`. -/
def hiddenFaceTotal (j : ℕ) (w : List (ι ⊕ ι)) (x : M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : LaurentPolynomial ℂ :=
  ∑ τ'' : Fin (j + 2) → V.Monomial,
    ∑ Q ∈ Finset.univ.filter (fun Q => IsJoining V G τ'' ([] : List (G.variables ι).Point) Q ∧
        (1 ≤ j ∨ 2 ≤ internalEdgeCount V G τ'' [] Q)),
      ∑ σ : {h // Q h = none} → Fin w.length,
        if Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field then
          hbarMonomial
            (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ'' [] Q *
              (((sortingSign (actionOrder V G τ'' []
                (collapsedRank V G τ'' [] Q fun h =>
                  if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)) : ℤˣ) : ℤ) : ℂ) *
              (hiddenFaceIntegral V G τ'' Q x v : ℂ))
            (internalEdgeCount V G τ'' [] Q)
        else 0

/-- **The hidden faces contribute zero**: apart from the faces where two bulk points joined by
one edge meet, which the master equation cancels, the contributions of the subgraphs collapsing at
an interior point vanish in total, for each number of points and each word of external fields.

See more: cmr-perturbative-quantum-gauge p.59
Convention: an assumption (p.59); totals over subgraphs with equal external fields, the least the proof needs; two points joined by several edges count too, else the master equation fails for `d = 1` or non-symmetric propagators; fibre pieces at `±1` make the sphere up to a null set; divergent: read as zero. -/
def HiddenFacesVanish : Prop :=
  ∀ (j : ℕ) (w : List (ι ⊕ ι)) (x : M),
    (𝓡∂ (n + 1)).IsInteriorPoint x →
    ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))), hiddenFaceTotal V G j w x v = 0

end BVBFV
