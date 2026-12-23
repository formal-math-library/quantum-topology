/-
Pointed diagrams placed on the boundary of a side of a three-manifold, and moves of sides which
keep a knot.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Joined
import Canon.Bridge.Proofs.Heegaard.KnotFlowDisc
import Canon.FloerAnalysis.Diagram

/-!
# Diagrams on the boundary of a side

The proof that moves connect pointed diagrams compares the diagrams through the sides of middle
surfaces.  An open set `U` of a closed oriented three-manifold is a side when flows move the low
side of a node onto it; relative to a knot the node carries the knot and the flows keep it.  A
diagram is placed at `U` when its surface is identified with the frontier of `U` so that the
circles bound discs off the knot in the two closed sides.

This is bookkeeping of the proof; the notions of moves and of diagrams of a manifold are those
of `Canon.FloerAnalysis.Moves`.

## Main definitions

* `FloerAnalysis.MOV.IsFlowMovableKeeping K U V`: `U` is moved to `V` by flows which keep `K`.
* `FloerAnalysis.MOV.IsSide U`, `FloerAnalysis.MOV.IsKnotSide K U`: the sides.
* `FloerAnalysis.MOV.IsBendOff K U V`: a bend of `U` in a chart which misses `K`.
* `FloerAnalysis.MOV.CrossesOut K U p`, `FloerAnalysis.MOV.CrossesIn K U p`: crossings of a knot.
* `FloerAnalysis.MOV.IsPlaced D K U e`, `FloerAnalysis.MOV.IsKnotPlaced D z K U e`: placed
  diagrams.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

open Canon

variable {M : ClosedOrientedManifold 3}

/-- A finite chain of times-one maps of flows, each of which keeps the set `K` at all times,
carries `U` onto `V`. -/
def IsFlowMovableKeeping (K U V : Set M.carrier) : Prop :=
  Relation.ReflTransGen
    (fun A B => ∃ (ψ : ℝ → M.carrier → M.carrier) (Y : M.carrier → EuclideanSpace ℝ (Fin 3)),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧
        IsFlowOf ψ Y ∧ (∀ t, ψ t '' K = K) ∧ ψ 1 '' A = B) U V

/-- Flows move the low side of some node onto `U`. -/
def IsSide (U : Set M.carrier) : Prop :=
  ∃ N : SplittingNode M, IsFlowMovable 3 N.middle.lowSide U

/-- Flows which keep the knot move the low side of some node which carries it onto `U`. -/
def IsKnotSide (K : Circle → M.carrier) (U : Set M.carrier) : Prop :=
  ∃ N : SplittingNode M, N.flow.toLinearZeroFlow.CarriesKnot K ∧
    IsFlowMovableKeeping (range K) N.middle.lowSide U

open BirthModel in
/-- The set `V` is a bend of `U` in a smooth chart which misses `K`. -/
def IsBendOff (K U V : Set M.carrier) : Prop :=
  ∃ ψ : OpenPartialHomeomorph M.carrier Space,
    ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier ∧
    Metric.closedBall 0 128 ⊆ ψ.target ∧
    (∀ x ∈ ψ.source, (x ∈ U ↔ flat 1 (-1) (ψ x) < 0) ∧
      (x ∈ V ↔ height 1 (-1) 0 (ψ x) < 0)) ∧
    (∀ x ∉ ψ.source, (x ∈ V ↔ x ∈ U)) ∧ Disjoint ψ.source K

/-- Run in the positive direction the knot passes at `p` from `U` out of its closure. -/
def CrossesOut (K : Circle → M.carrier) (U : Set M.carrier) (p : M.carrier) : Prop :=
  ∃ θ : ℝ, K (Circle.exp θ) = p ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ),
    K (Circle.exp (θ + u)) ∉ closure U ∧ K (Circle.exp (θ - u)) ∈ U

/-- Run in the positive direction the knot passes at `p` from outside the closure of `U`
into `U`. -/
def CrossesIn (K : Circle → M.carrier) (U : Set M.carrier) (p : M.carrier) : Prop :=
  ∃ θ : ℝ, K (Circle.exp θ) = p ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ),
    K (Circle.exp (θ + u)) ∈ U ∧ K (Circle.exp (θ - u)) ∉ closure U

/-- The diagram `D` is *placed at* `U` by `e`, off the set `K`: `e` embeds the surface smoothly
as the frontier of `U`, oriented with the normal out of `U` last, every lower circle bounds a
disc in the closure of `U` off `K` and every upper circle one in the complement of `U` off `K`.
The discs are continuous only. -/
structure IsPlaced (D : PointedDiagram) (K U : Set M.carrier) (e : D.Surface → M.carrier) :
    Prop where
  isEmbedding : Topology.IsEmbedding e
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e
  injective_mfderiv : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x)
  range_eq : range e = frontier U
  oriented : ∀ (x : D.Surface) (v : EuclideanSpace ℝ (Fin 3)),
    (∃ h : M.carrier → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (e x) ∧
      (∀ᶠ y in 𝓝 (e x), y ∈ U ↔ h y < 0) ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h (e x) v) →
    IsPositiveFrame (M.orientation.orient (e x)) fun i =>
      ![differential 𝓘(ℝ, ℂ) (𝓡 3) e x 1, differential 𝓘(ℝ, ℂ) (𝓡 3) e x Complex.I, v]
        (Fin.cast finrank_euclideanSpace_fin i)
  lower_null : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier),
    range F ⊆ closure U \ K ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (D.lower i u)
  upper_null : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier),
    range F ⊆ Uᶜ \ K ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (D.upper i u)

/-- The doubly pointed diagram `(D, z)` is placed at `U` for the knot `K`: it is placed off the
knot, which leaves `U` at the basepoint, comes back at `z`, and meets the frontier nowhere
else. -/
structure IsKnotPlaced (D : PointedDiagram) (z : Set D.Surface) (K : Circle → M.carrier)
    (U : Set M.carrier) (e : D.Surface → M.carrier) : Prop extends IsPlaced D (range K) U e where
  k_eq_one : D.k = 1
  subsingleton : z.Subsingleton
  crossesOut : ∀ i, CrossesOut K U (e (D.w i))
  crossesIn : ∀ x ∈ z, CrossesIn K U (e x)
  inter_eq : range K ∩ frontier U = e '' (range D.w ∪ z)

/-- Not moving keeps everything. -/
theorem IsFlowMovableKeeping.refl (K U : Set M.carrier) : IsFlowMovableKeeping K U U :=
  Relation.ReflTransGen.refl

/-- Moves which keep a set compose. -/
theorem IsFlowMovableKeeping.trans {K U V W : Set M.carrier} (h : IsFlowMovableKeeping K U V)
    (h' : IsFlowMovableKeeping K V W) : IsFlowMovableKeeping K U W :=
  Relation.ReflTransGen.trans h h'

/-- Moves which keep a set are moves. -/
theorem IsFlowMovableKeeping.isFlowMovable {K U V : Set M.carrier}
    (h : IsFlowMovableKeeping K U V) : IsFlowMovable 3 U V :=
  Relation.ReflTransGen.mono (fun _ _ ⟨ψ, Y, hY, hψ, _, he⟩ => ⟨ψ, Y, hY, hψ, he⟩) _ _ h

/-- Keeping the empty set asks nothing. -/
theorem isFlowMovableKeeping_empty {U V : Set M.carrier} :
    IsFlowMovableKeeping ∅ U V ↔ IsFlowMovable 3 U V :=
  ⟨IsFlowMovableKeeping.isFlowMovable, Relation.ReflTransGen.mono
    (fun _ _ ⟨ψ, Y, hY, hψ, he⟩ => ⟨ψ, Y, hY, hψ, fun t => image_empty (ψ t), he⟩) _ _⟩

/-- The reversed flows move back and keep the set. -/
theorem IsFlowMovableKeeping.symm {K U V : Set M.carrier} (h : IsFlowMovableKeeping K U V) :
    IsFlowMovableKeeping K V U := by
  induction h with
  | refl => exact .refl K U
  | @tail A B _ hAB ih =>
    obtain ⟨ψ, Y, hY, hψ, hK, rfl⟩ := hAB
    refine .trans (Relation.ReflTransGen.single ?_) ih
    obtain ⟨ψ', Y', hY', hψ', heq⟩ : ∃ ψ' Y',
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞
          (fun x => (⟨x, Y' x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧
        IsFlowOf ψ' Y' ∧ ∀ t, ψ' t = ψ (-t) :=
      ⟨fun t => ψ (-t), fun x => -Y x, hY.neg_section, hψ.reverse, fun t => rfl⟩
    refine ⟨ψ', Y', hY', hψ', fun t => by rw [heq]; exact hK _, ?_⟩
    rw [heq, image_image]
    simp [hψ.neg_apply]

/-- A bend in a chart off a set is a bend. -/
theorem IsBendOff.isBend {K U V : Set M.carrier} (h : IsBendOff K U V) :
    Bridge.Stable.IsBend U V := by
  obtain ⟨ψ, h₁, h₂, h₃, h₄, -⟩ := h
  exact ⟨ψ, h₁, h₂, h₃, h₄⟩

/-- A bend is one off the empty set. -/
theorem isBendOff_empty {U V : Set M.carrier} :
    IsBendOff ∅ U V ↔ Bridge.Stable.IsBend U V :=
  ⟨IsBendOff.isBend, fun ⟨ψ, h₁, h₂, h₃, h₄⟩ => ⟨ψ, h₁, h₂, h₃, h₄, disjoint_empty _⟩⟩

/-- A node is a side. -/
theorem isSide_lowSide (N : SplittingNode M) : IsSide N.middle.lowSide :=
  ⟨N, .refl⟩

/-- A side relative to a knot is a side. -/
theorem IsKnotSide.isSide {K : Circle → M.carrier} {U : Set M.carrier} (h : IsKnotSide K U) :
    IsSide U :=
  let ⟨N, _, hN⟩ := h
  ⟨N, hN.isFlowMovable⟩

/-- Sides relative to a knot follow the moves which keep it. -/
theorem IsKnotSide.of_isFlowMovableKeeping {K : Circle → M.carrier} {U V : Set M.carrier}
    (h : IsKnotSide K U) (h' : IsFlowMovableKeeping (range K) U V) : IsKnotSide K V :=
  let ⟨N, hc, hN⟩ := h
  ⟨N, hc, hN.trans h'⟩

end FloerAnalysis.MOV

end
