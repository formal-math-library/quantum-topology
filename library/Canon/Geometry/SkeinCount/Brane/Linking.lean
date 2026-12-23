/-
Linking numbers of curves with branes.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.Manifold.Orientation.Line

/-!
# Linking numbers of curves with branes

The linking number of a curve with a brane counts the points of the curve on the four-chain `C`.
When `C` comes back to the Lagrangian `L`, in a curve `γ`, such a point is won or lost as the
boundary of the curve crosses `γ`.  To make up for this the points of the boundary on a two-chain
`σ` in `L` with boundary `γ` are counted too.  A brane with such a chain is *admissible*.

## Main definitions

* `SkeinsOnBranes.BraneFamily.IsTransverse`: transversality of curves to a brane.
* `SkeinsOnBranes.BraneFamily.Film`: the two-chains `σ` of a family of branes.
* `SkeinsOnBranes.BraneFamily.Film.linkingNumber`: the linking numbers.
* `SkeinsOnBranes.BraneFamily.emptyFilm`: the empty chain, if there is no curve `γ`.
* `SkeinsOnBranes.RadialBraneFamily.film`: the empty chain, for radial branes.
-/

open Module Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}

namespace BraneFamily

variable (B : BraneFamily σ IM M)

/-- The places where the chain at `s` **comes back to the Lagrangian**, each as a point of the
chain off its boundary with a point of `L`.  They make up the curve `γ = (C - Δ_{±ξ}) ∩ L`.  The
fibres of `Δ_{±ξ}` over the zeros of `ξ` are no part of it, but it may go through a zero. -/
def crossing (s : P) : Set (B.Chain × M) :=
  {q | q.1 ∉ range B.boundaryParam ∧ q ∈ closure {p | p.1 ∉ range B.boundaryParam ∧
    B.chainMap s p.1 = B.map s p.2 ∧ B.vectorField s p.2 ≠ 0}}

/-- The map `u` is **transverse to the brane** at `s`: its boundary is mapped to `L_s`, is
symplectic there, has its tangent everywhere linearly independent of `ξ_s` and misses the curve `γ`;
its interior misses `L_s` and is transverse to the chain.

See more: ekholm-shende-skeins-branes p.20
Convention: symplectic near the boundary is the same as symplectic at the boundary points. -/
def IsTransverse (s : P) (u : NodalMap E X) : Prop :=
  MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) (range (B.map s)) ∧
    (∀ p ∈ (𝓡∂ 2).boundary u.carrier,
      0 < (σ s).toFun (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0] ∧
      ∀ m, B.map s m = u.toFun p → LinearIndependent ℝ ![u.partialDeriv p 1,
        (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))] ∧
        ∀ w, (w, m) ∉ B.crossing s) ∧
    ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∉ range (B.map s) ∧
      ∀ w, u.toFun p = B.chainMap s w → Function.Surjective
        (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u.toFun (B.chainMap s) p w)

open Classical in
/-- At its boundary point `b` the oriented surface `f` in `L` **is bounded by `γ`**, where the chain
comes back to `L` in its point `w`: the boundary of the surface, with the surface on its left, runs
along `γ`, and forwards.  For this `γ` has the direction which, followed by vectors tangent to the
chain that are dual to a positive frame of `L`, gives a positive frame of the chain. -/
def IsBoundedAt (s : P) {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] (o : Manifold.Orientation (𝓡∂ 2) S) (f : S → M) (b : S)
    (w : B.Chain) : Prop :=
  ∃ (h : finrank ℝ F + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4)))
    (e : Basis (Fin (finrank ℝ F)) ℝ (TangentSpace IM (f b)))
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (TangentSpace (𝓡∂ 4) w)),
    e.orientation = B.orientation.toFun (f b) ∧ c.orientation = B.chainOrientation.toFun w ∧
      (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) w (c (Fin.cast h 0))) =
        (if o.toFun b = halfPlaneFrame.orientation then 1 else -1 : ℝ) •
          (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) (f b)
            (mfderiv (𝓡∂ 2) IM f b (EuclideanSpace.single 1 (1 : ℝ)))) ∧
      ∀ i j, (σ s).toFun (B.map s (f b)) ![mfderiv IM 𝓘(ℝ, E) (B.map s) (f b) (e i),
        mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) w (c (Fin.cast h j.succ))] = if i = j then 1 else 0

/-- A **film** of the branes: a two-chain `σ` in `L_s` whose boundary is the curve `γ` in which the
four-chain `C_s` comes back to `L_s`.

* The part `C_j` of the four-chain belongs to the component `L_j` of `L`, and `∂C_j = 2 L_j`.
* At `s` the film is the image under `toFun s` of an oriented surface with a locally constant
  integer weight.  Its boundary points are the places where `C_s` comes back to `L_s`, each with its
  weight.  The part `σ_j` of the film is bounded by those of `C_j`.

See more: ekholm-shende-skeins-branes p.20
See more: ekholm-shende-skeins-branes p.22
Convention: a smooth proper chain of weighted oriented surfaces, whose boundary points are the places of γ, one each; it moves smoothly with s; σ_j has as its boundary all places where C_j comes back to L, on any component. -/
structure Film where
  /-- The component of `L` to which a part of the four-chain belongs. -/
  chainComponent : LocallyConstant B.Chain (ConnectedComponents M)
  chainComponent_boundaryParam : ∀ m, chainComponent (B.boundaryParam m) = (Sum.elim id id m : M)
  /-- The domain of the films. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier]
  /-- The orientation of the domain. -/
  orientation : Manifold.Orientation (𝓡∂ 2) carrier
  /-- The multiplicities. -/
  weight : LocallyConstant carrier ℤ
  /-- The component of `L` to which a part of the film belongs. -/
  component : LocallyConstant carrier (ConnectedComponents M)
  /-- The films. -/
  toFun : P → carrier → M
  contMDiff_toFun : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ 2)) IM ∞ fun p : P × carrier => toFun p.1 p.2
  isProperMap_toFun : IsProperMap fun p : P × carrier => (p.1, toFun p.1 p.2)
  exists_boundary_equiv : ∀ s, ∃ e : (𝓡∂ 2).boundary carrier ≃ B.crossing s, ∀ b,
    (e b).1.2 = toFun s b ∧ B.chainWeight (e b).1.1 = weight b ∧
      chainComponent (e b).1.1 = component b ∧
      B.IsBoundedAt s orientation (toFun s) b (e b).1.1

namespace Film

variable {B} (φ : B.Film) (s : P) (u : NodalMap E X)

instance : TopologicalSpace φ.carrier := φ.topologicalSpace

instance : T2Space φ.carrier := φ.t2Space

instance : ChartedSpace (EuclideanHalfSpace 2) φ.carrier := φ.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ φ.carrier := φ.isManifold

/-- The numbers of points in which the closed curve `c` in `L`, of period one, meets the parts of
the film at `s`, with signs and weights. -/
def curveNumber (c : ℝ → M) : ConnectedComponents M →₀ ℤ :=
  ∑ᶠ q ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set φ.carrier), Finsupp.single (φ.component q.2)
    (φ.weight q.2 * Manifold.intersectionSign Manifold.lineOrientation φ.orientation B.orientation c
      (φ.toFun s) q.1 q.2)

/-- `N` is **the intersection number `∂u · σ`** of the boundary of the map `u` with each part of the
film at `s`.  The closed curves `c`, of period one, run once through each boundary circle with
the surface on the left.  Their images are moved in `L_s`, off `γ`, to closed curves transverse to
the film, whose points on it are counted. -/
def IsBoundaryNumber (N : ConnectedComponents M →₀ ℤ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ → u.carrier) (h : Fin n → ℝ × ℝ → M),
    (∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (c k) ∧ ∀ θ, c k (θ + 1) = c k θ ∧
      c k θ ∈ (𝓡∂ 2).boundary u.carrier ∧
      0 < BorderedRiemannSurface.boundarySpeed (c k) univ θ) ∧
    (∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∃! kθ : Fin n × ℝ, kθ.2 ∈ Ico 0 1 ∧ c kθ.1 kθ.2 = p) ∧
    (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) IM ∞ (h k) ∧
      Manifold.Transverse 𝓘(ℝ, ℝ) (𝓡∂ 2) IM (fun θ => h k (1, θ)) (φ.toFun s) ∧
      ∀ θ, B.map s (h k (0, θ)) = u.toFun (c k θ) ∧ ∀ t, h k (t, θ + 1) = h k (t, θ) ∧
        (t ∈ Icc (0 : ℝ) 1 → ∀ w, (w, h k (t, θ)) ∉ B.crossing s)) ∧
    N = ∑ k, φ.curveNumber s fun θ => h k (1, θ)

open Classical in
/-- The **linking numbers** `u_{Jν} · C_j + ∂u · σ_j` of a curve `u` with the components `L_j` of an
admissible brane at `s`: the intersection numbers of the curve, shifted slightly along `Jν` near its
boundary, with the parts `C_j` of the four-chain, and the intersection numbers of its boundary with
the parts `σ_j` of the film.

See more: ekholm-shende-skeins-branes p.20
See more: ekholm-shende-skeins-branes p.19
See more: ekholm-shende-skeins-branes p.22
Convention: ∂u is first made transverse to σ by a homotopy off γ; the curve comes first in the signs; for maps that are not transverse to the brane the first number may be that of their own interior points on C, and the second one zero, by default. -/
def linkingNumber : ConnectedComponents M →₀ ℤ :=
  u.shiftNumber B s φ.chainComponent +
    if h : ∃ N, φ.IsBoundaryNumber s u N then h.choose else 0

end Film

/-- The **empty film** of branes without a curve `γ`, where `c` gives the component of `L` to which
a part of the four-chain belongs. -/
def emptyFilm (c : LocallyConstant B.Chain (ConnectedComponents M))
    (hc : ∀ m, c (B.boundaryParam m) = (Sum.elim id id m : M)) (h : ∀ s, B.crossing s = ∅) :
    B.Film :=
  letI : ChartedSpace (EuclideanHalfSpace 2) Empty := .empty _ _
  haveI : IsManifold (𝓡∂ 2) ∞ Empty := { compatible := fun he _ => absurd he (notMem_empty _) }
  { chainComponent := c
    chainComponent_boundaryParam := hc
    carrier := Empty
    orientation := ⟨fun x => x.elim, fun x => x.elim⟩
    weight := .const _ 1
    component := ⟨Empty.elim, fun _ => isOpen_discrete _⟩
    toFun := fun _ => Empty.elim
    contMDiff_toFun := fun x => x.2.elim
    isProperMap_toFun :=
      Topology.IsClosedEmbedding.isProperMap ⟨.of_subsingleton _, by simp [range_eq_empty]⟩
    exists_boundary_equiv := fun s =>
      haveI := isEmpty_coe_sort.2 (h s)
      ⟨Equiv.equivOfIsEmpty _ _, fun b => b.1.elim⟩ }

end BraneFamily

namespace RadialBraneFamily

variable (B : RadialBraneFamily σ IM M)

/-- The chain of a radial brane never comes back to the Lagrangian. -/
theorem crossing_eq_empty (s : P) : B.crossing s = ∅ := by
  refine eq_empty_of_forall_notMem fun q h => ?_
  obtain ⟨p, hp, h, -⟩ := closure_nonempty_iff.1 ⟨q, h.2⟩
  exact B.chainMap_notMem s p.1 hp ⟨p.2, h.symm⟩

/-- The **empty film** of a radial brane, which has no curve `γ`. -/
def film : B.Film :=
  B.emptyFilm B.chainComponent B.chainComponent_boundaryParam B.crossing_eq_empty

end RadialBraneFamily

end SkeinsOnBranes
