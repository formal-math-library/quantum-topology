/-
Lemmas only: the value of a curve in the skein of a threefold.
-/
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.BareCurves.Part
import Canon.Lemmas.BareCurves.SkeinValue

/-!
# The value of a curve with boundary on a threefold

The threefold is a thickened surface, which may have several parts.  Each part bounds a four-chain.
A curve has the value `z ^ (-χ) a ^ (u · C) ⟨∂u⟩`, where the framing variable `a` and the chain `C`
depend on the part.  The boundary `∂u` is framed by a vector field, to which it may be tangent; then
a field nearby is taken, together with a chain that leaves the threefold in its direction.

## Main definitions

* `BareCurves.ChainSystem`: chains for the parts of a threefold and for all fields near a given one.
* `BareCurves.ChainSystem.value`: the value of a curve.

This file contains definitions for lemmas only.
-/

open AlgebraicTopology Filter Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

section Hits

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]

/-- The number of hits, in the sense of `BareCurves.HasHits`. -/
def hitNumber (o : Manifold.Orientation (𝓡∂ 4) W) (K : Set S) (f : S → Room) (g : W → Room) :
    ℤ := by
  classical exact if h : ∃ n, HasHits o K f g n then h.choose else 0

variable (S) in
/-- The union of the components with boundary. -/
def openPart : Set S := {p | (connectedComponent p ∩ (𝓡∂ 2).boundary S).Nonempty}

end Hits

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The vectors `J di η` in six-space, for the tangent vectors `η` of the threefold `i` at `m`. -/
def normalMap {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] (room : X → Room)
    (J : EndoField E X) (i : M → X) (m : M) : R3 →L[ℝ] Room :=
  (show E →L[ℝ] Room from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) room (i m)).comp
    ((show E →L[ℝ] E from J (i m)).comp (show R3 →L[ℝ] E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m))

variable [IsManifold 𝓘(ℝ, E) ∞ X] {F : Set ℂ} {ι : Type}

/-- The restriction of a vector field on a thickened surface to an open part. -/
def restrictField (v : ∀ m : thickening F, TangentSpace (𝓡 3) m) {U : Opens R3}
    (hU : U ≤ thickening F) (m : U) : TangentSpace (𝓡 3) m :=
  v ⟨m, hU m.2⟩

/-- **Four-chains for the parts of a threefold** at each time `t`, and for all vector fields
`direction (t, η)`, `‖η‖ < 1`, near the vector field `direction (t, 0)`.  They are taken in
six-space, of which `X` is an open part. -/
structure ChainSystem (part : R3 → ι) (J : ℝ → EndoField E X) (i : thickening F → X) where
  /-- The embedding in six-space. -/
  room : X → Room
  /-- The parts of the threefold. -/
  piece : ι → Opens R3
  piece_le : ∀ k, piece k ≤ thickening F
  /-- The length of the change of the vector field. -/
  scale : ℝ × R3 → ℝ
  /-- The vector fields. -/
  direction : ℝ × R3 → R3 → R3
  /-- The domains of the chains. -/
  carrier : ι → Type
  /-- The topologies of the domains. -/
  [topologicalSpace : ∀ k, TopologicalSpace (carrier k)]
  [t2Space : ∀ k, T2Space (carrier k)]
  /-- The charts of the domains. -/
  [chartedSpace : ∀ k, ChartedSpace (EuclideanHalfSpace 4) (carrier k)]
  [isManifold : ∀ k, IsManifold (𝓡∂ 4) ∞ (carrier k)]
  /-- The orientations of the chains. -/
  orientation : ∀ k, Manifold.Orientation (𝓡∂ 4) (carrier k)
  /-- The boundaries of the chains. -/
  edge : ∀ k, ℝ → piece k ⊕ piece k → carrier k
  /-- The chains. -/
  toFun : ∀ k, ℝ × R3 → carrier k → Room
  isOpenEmbedding_room : IsOpenEmbedding room
  contMDiff_room : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ room
  mem_piece_iff : ∀ m ∈ thickening F, ∀ k, m ∈ piece k ↔ part m = k
  isCore : ∀ t k, IsCore (fun m : piece k => room (i ⟨m, piece_le k m.2⟩))
    fun m => normalMap room (J t) i ⟨m, piece_le k m.2⟩
  scale_pos : ∀ q, 0 < scale q
  contDiffOn_scale : ContDiffOn ℝ ∞ scale (univ ×ˢ thickening F)
  direction_eq : ∀ t η m, direction (t, η) m = direction (t, 0) m + scale (t, m) • η
  direction_ne_zero : ∀ t, ∀ η ∈ ball 0 1, ∀ m ∈ thickening F, direction (t, η) m ≠ 0
  contDiffOn_direction : ContDiffOn ℝ ∞ (fun q : ℝ × R3 => direction (q.1, 0) q.2)
    (univ ×ˢ thickening F)
  isWall : ∀ k t, ∀ η ∈ ball 0 1, IsWall (fun m : piece k => room (i ⟨m, piece_le k m.2⟩))
    (fun m => normalMap room (J t) i ⟨m, piece_le k m.2⟩) univ (fun m => direction (t, η) m)
    (orientation k) (edge k t) (toFun k (t, η))
  contMDiffOn_toFun : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ × R3).prod (𝓡∂ 4)) 𝓘(ℝ, Room) ∞
    (fun q : (ℝ × R3) × carrier k => toFun k q.1 q.2) ((univ ×ˢ ball 0 1) ×ˢ univ)
  notMem : ∀ k t, ∀ η ∈ ball 0 1, ∀ w, ∀ m : thickening F, part m ≠ k →
    toFun k (t, η) w ≠ room (i m)
  exists_isCompact : ∀ k, ∀ T : Set ℝ, IsCompact T → ∀ Z ⊆ range room, IsCompact Z →
    ∃ Y, IsCompact Y ∧ ∀ t ∈ T, ∀ η ∈ ball 0 1, ∀ w, toFun k (t, η) w ∈ Z → w ∈ Y

/-- The component of `p` as a bare map of a closed surface, if it has no boundary. -/
def closedComponent {L : Set X} (u : BareMap L) (p : u.carrier) (hp : p ∉ openPart u.carrier) :
    BareMap (∅ : Set X) :=
  haveI := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  BareCurves.part u ⟨connectedComponent p, isOpen_connectedComponent⟩ isClosed_connectedComponent
    fun _ hq hq' => hp ⟨_, hq, hq'⟩

/-- The function `b` of closed surfaces in `X` is an invariant of homotopy. -/
def IsHomotopyInvariant {R : Type*} (b : BareMap (∅ : Set X) → R) : Prop :=
  ∀ (v v' : BareMap (∅ : Set X)) (e : v.carrier → v'.carrier), IsOrientedDiffeo e →
    ∀ H : ℝ × v.carrier → X, Continuous H → (∀ p, H (0, p) = v.toFun p) →
      (∀ p, H (1, p) = v'.toFun (e p)) → b v = b v'

namespace ChainSystem

variable {part : R3 → ι} {J : ℝ → EndoField E X} {i : thickening F → X} (C : ChainSystem part J i)

instance (k : ι) : TopologicalSpace (C.carrier k) := C.topologicalSpace k

instance (k : ι) : T2Space (C.carrier k) := C.t2Space k

instance (k : ι) : ChartedSpace (EuclideanHalfSpace 4) (C.carrier k) := C.chartedSpace k

instance (k : ι) : IsManifold (𝓡∂ 4) ∞ (C.carrier k) := C.isManifold k

/-- The number of hits of the part `K` of the curve `u` with a chain. -/
def hits (k : ι) (q : ℝ × R3) (u : BareMap (range i)) (K : Set u.carrier) : ℤ :=
  hitNumber (C.orientation k) K (C.room ∘ u.toFun) (C.toFun k q)

/-- The boundary of the curve `u` is nowhere tangent to the vector field `direction q`. -/
def IsSkew (q : ℝ × R3) (u : BareMap (range i)) : Prop :=
  ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∃ m, i m = u.toFun p ∧ LinearIndependent ℝ
    ![(show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (C.direction q m))]

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι] (a : ι → Rˣ) (z : Rˣ)
  (b : BareMap (∅ : Set X) → R) (Φ : Homfly.ClosedLink F → V)

/-- The factor of the component of `p`: for a closed surface `v` of genus `g` it is
`a ^ (v · C) - b v`, times `(-1) ^ (g - 1)`. -/
def factor (q : ℝ × R3) (u : BareMap (range i)) (p : u.carrier) : R := by
  classical exact if hp : p ∈ openPart u.carrier then 1 else
    ((closedSign p : ℤ) : R) * (((∏ k, a k ^ C.hits k q u (connectedComponent p) : Rˣ) : R) -
      b (closedComponent u p hp))

/-- The class of the boundary of `u`, framed by the vector field `direction q`. -/
def boundaryClass (q : ℝ × R3) (u : BareMap (range i)) : V := by
  classical exact if h : ∃ D, IsBoundaryLink i (fun m => C.direction q m) u.toFun D then Φ h.choose
    else 0

/-- The value of the curve `u` for the vector field `direction q`. -/
def valueAt (q : ℝ × R3) (u : BareMap (range i)) : V :=
  (∏ᶠ K : ConnectedComponents u.carrier, C.factor a b q u (Quotient.out K)) •
    (z ^ (-eulerCharacteristic u.carrier) * ∏ k, a k ^ C.hits k q u (openPart u.carrier)) •
      C.boundaryClass Φ q u

/-- **The value of a curve** at a time. -/
def value (q : ℝ × BareMap (range i)) : V := by
  classical exact if h : ∃ η ∈ ball 0 1, C.IsSkew (q.1, η) q.2 then
    C.valueAt a z b Φ (q.1, h.choose) q.2 else 0

end ChainSystem

end BareCurves
