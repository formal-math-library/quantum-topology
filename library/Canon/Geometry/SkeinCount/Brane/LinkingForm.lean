/-
Linking forms of families of branes whose four-chains come back to the Lagrangian.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Homfly.FramedAnnulus.SkeinCount.CurveClass
import Canon.Lemmas.SingularHomology.LoopChainBoundary

/-!
# Linking forms

The four-chain `C` of a brane may come back to the Lagrangian `L`, in a curve `γ`.  Then a point of
a curve `u` on `C` is won or lost as the boundary of `u` passes `γ`.  To make up for this the source
adds the linking number of `∂u` with `γ` in `L`, which is the number of points of `∂u` on a
two-chain `σ` with boundary `γ`.  These linking numbers make up a homomorphism on the first homology
of the points of `L` off `γ`, the *linking form*.  In a family of branes it is one homomorphism for
all times.  So `γ` may also appear, vanish or change its shape, as it does while a part of `C`
passes through `L`.

## Main definitions

* `SkeinsOnBranes.BraneFamily.offReturn`: the points of the moving Lagrangians off `γ`.
* `SkeinsOnBranes.BraneFamily.LinkingForm`: linking forms.
* `SkeinsOnBranes.BraneFamily.LinkingForm.linkingNumber`: the linking numbers of curves with branes.
-/

open AlgebraicTopology Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}

/-- The complex plane with its usual orientation. -/
abbrev planeOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℂ)
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation

namespace BraneFamily

variable (B : BraneFamily σ IM M)

/-- The **points off `γ`**, each with its time: the points of the moving Lagrangian to which the
chain does not come back and at which the vector field is not zero. -/
def offReturn : Set (X × P) :=
  {q | ∃ m, B.map q.2 m = q.1 ∧ B.vectorField q.2 m ≠ 0 ∧
    ∀ w, B.chainMap q.2 w = q.1 → w ∈ range B.boundaryParam}

variable {B} in
/-- Where a curve transverse off `Z` meets the Lagrangian, outside `Z`, the chain does not come back
and the vector field is not zero. -/
theorem _root_.SkeinsOnBranes.NodalMap.IsTransverseOff.mem_offReturn {u : NodalMap E X} {s : P}
    {Z : Set u.carrier} (h : u.IsTransverseOff B s Z) {p : u.carrier} (hZ : p ∉ Z)
    (hp : u.toFun p ∈ range (B.map s)) : (u.toFun p, s) ∈ B.offReturn := by
  obtain ⟨m, hm⟩ := hp
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p with hi | hb
  · exact absurd ⟨m, hm⟩ (h.2.2 p ⟨hi, hZ⟩).1
  · obtain ⟨⟨-, -, h1⟩, h2⟩ := h.2.1 p ⟨hb, hZ⟩
    refine ⟨m, hm, fun h0 => (h2 m hm).ne_zero 1 ?_, h1⟩
    exact (congrArg (mfderiv IM 𝓘(ℝ, E) (B.map s) m) h0).trans (map_zero _)

/-- The class of a closed curve in the first homology.

See more: standard textbooks -/
def loopClass {Y : Type} [TopologicalSpace Y] (c : C(Circle, Y)) :
    (singularChainComplexB ℤ Y).homology 1 :=
  cycleClass ℤ (singularChainComplexB ℤ Y) 1
    ((singularChainLinearEquivFinsupp ℤ Y 1).symm (loopChain c))

/-- A **linking form** of a family of branes: the linking numbers, in the Lagrangian `L_s`, of the
closed curves off `γ` with `γ`, where `γ` is the curve in which the four-chain `C_s` comes back to
`L_s`.

* The part `C_j` of the chain belongs to the component `L_j` of `L`, and has its own linking
  numbers.
* The numbers of a closed curve depend only on its class in the homology of the points off `γ`, and
  add up.
* When a closed curve moves in `L_s` across `γ`, its linking numbers change by the intersection
  numbers of its track with the chain: `c₀ · σ - c₁ · σ = H · C` for a homotopy `H` from `c₀` to
  `c₁`.

Each two-chain `σ` with boundary `γ`, as a film of the branes, gives a linking form
(`SkeinsOnBranes.BraneFamily.Film.linkingForm`), for which the linking numbers of curves are those
with `σ` (`SkeinsOnBranes.BraneFamily.Film.linkingNumber_linkingForm`).

See more: ekholm-shende-skeins-branes p.20
See more: ekholm-shende-skeins-branes p.22
Convention: the numbers c · σ of closed curves c with a two-chain σ that bounds γ, in place of σ itself, which enters through them alone; they move with the branes. -/
structure LinkingForm where
  /-- The component of `L` to which a part of the chain belongs. -/
  chainComponent : LocallyConstant B.Chain (ConnectedComponents M)
  chainComponent_boundaryParam : ∀ m, chainComponent (B.boundaryParam m) = (Sum.elim id id m : M)
  /-- The linking numbers of a class, one for each part of the chain. -/
  toFun : (singularChainComplexB ℤ B.offReturn).homology 1 →+ (ConnectedComponents M →₀ ℤ)
  passing : ∀ (s : P) (H : ℂ → M) (c : Fin 2 → C(Circle, B.offReturn)),
    ContMDiff 𝓘(ℝ, ℂ) IM ∞ H → (∀ z, H (z + Complex.I) = H z) →
    (∀ i θ, (c i (Circle.exp (2 * Real.pi * θ)) : X × P) = (B.map s (H (i + θ * Complex.I)), s)) →
    (∀ z, z.re ∈ Icc (0 : ℝ) 1 → B.vectorField s (H z) ≠ 0) →
    (∀ z, z.re ∈ Icc (0 : ℝ) 1 → ∀ w ∉ range B.boundaryParam, B.map s (H z) = B.chainMap s w →
      Function.Surjective (Manifold.sumDeriv 𝓘(ℝ, ℂ) (𝓡∂ 4) 𝓘(ℝ, E) (fun z => B.map s (H z))
        (B.chainMap s) z w)) →
    toFun (loopClass (c 0)) - toFun (loopClass (c 1)) =
      ∑ᶠ q ∈ {q : ℂ × B.Chain | q.1.re ∈ Icc (0 : ℝ) 1 ∧ q.1.im ∈ Ico (0 : ℝ) 1 ∧
          q.2 ∉ range B.boundaryParam},
        Finsupp.single (chainComponent q.2) (B.chainWeight q.2 * Manifold.intersectionSign
          planeOrientation B.chainOrientation B.ambientOrientation (fun z => B.map s (H z))
          (B.chainMap s) q.1 q.2)

namespace LinkingForm

variable {B} (κ : B.LinkingForm)

/-- `N` is **the value of the form on the boundary of the curve** `u` at the time `s`, for the
boundary of the class of `u` relative to the points off `γ`. -/
def IsBoundaryValue (s : P) (u : NodalMap E X) (N : ConnectedComponents M →₀ ℤ) : Prop :=
  ∃ A : relativeHomology ℤ (univ : Set (X × P)) B.offReturn (subset_univ _) 2,
    SkeinCount.HasClass B.offReturn (fun p => (u.toFun p, s)) A ∧
      N = κ.toFun ((relativeHomology.boundary ℤ (univ : Set (X × P)) B.offReturn
        (subset_univ _) 1).hom A)

open Classical in
/-- The **linking numbers** `u_{Jν} · C_j + ∂u · γ_j` of a curve `u` with the components `L_j` of
the brane at the time `s`: the intersection numbers of the curve, shifted slightly along `Jν` near
its boundary, with the parts `C_j` of the four-chain, and the linking numbers of its boundary with
`γ`.

See more: ekholm-shende-skeins-branes p.20
See more: ekholm-shende-skeins-branes p.22
Convention: the curve comes first in the signs; for maps that are not transverse to the brane the first number may be that of their own interior points on C, and the second one zero, by default. -/
def linkingNumber (s : P) (u : NodalMap E X) : ConnectedComponents M →₀ ℤ :=
  u.shiftNumber B s κ.chainComponent +
    if h : ∃ N, κ.IsBoundaryValue s u N then h.choose else 0

end LinkingForm

end BraneFamily

end SkeinsOnBranes
