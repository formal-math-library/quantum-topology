/-
Crossings in families of curves with boundary on a brane.
-/
import Canon.Geometry.SkeinCount.Models

/-!
# Crossings

Over a path of parameters the curves on a brane cross it, or each other, in four ways.  Let each
parameter of a space `P` have a time, at which the brane is taken, and a set of curves, which are
points of a space `Ω`, with weights in a ring `R`.  For the opposite orientation of the brane the
crossings are the same, with the weights times the signs of the Euler characteristics.

## Main definitions

* `SkeinsOnBranes.IsHyperbolicCrossing`: two boundary points meet.
* `SkeinsOnBranes.IsEllipticCrossing`: an interior point meets the Lagrangian.
* `SkeinsOnBranes.IsFramingChange`: the boundary becomes tangent to the vector field.
* `SkeinsOnBranes.IsReturnCrossing`: the boundary meets the part of the four-chain that comes back
  to the Lagrangian.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} (B : BraneFamily σ IM M)
  {P Ω R : Type*} [TopologicalSpace Ω] [Ring R] (time : P → ℝ) (curve : Ω → NodalMap E X)
  (moduli : P → Set Ω) (w : P → Ω → R)

/-- The maps `Φ t` **identify the open sets `U t` with the model** of the brane at the time of
`γ t`, for `t` in `T`, continuously in `t` with their first derivatives. -/
def IsMovingChart (γ : ℝ → P) (T : Set ℝ) (U : ℝ → Set X) (Φ : ℝ → X → Fin 3 → ℂ) : Prop :=
  (∀ t ∈ T, B.IsAdaptedChart (time (γ t)) (U t) (Φ t)) ∧
    IsOpen {q : ℝ × X | q.1 ∈ T ∧ q.2 ∈ U q.1} ∧
    ContinuousOn (fun q : ℝ × TangentBundle 𝓘(ℝ, E) X => (Φ q.1 q.2.proj,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ q.1) q.2.proj q.2.2 : Fin 3 → ℂ)))
      {q | q.1 ∈ T ∧ q.2.proj ∈ U q.1}

/-- The function `g` is a **change of time** on the open set `T` about `t₀`: it is continuous and
strictly monotone there, and vanishes at `t₀` with a derivative other than zero. -/
def IsTimeChange (g : ℝ → ℝ) (T : Set ℝ) (t₀ : ℝ) : Prop :=
  IsOpen T ∧ t₀ ∈ T ∧ ContinuousOn g T ∧ (StrictMonoOn g T ∨ StrictAntiOn g T) ∧ g t₀ = 0 ∧
    deriv g t₀ ≠ 0

/-- The function `r` is a **change of radius**: it is continuous and strictly increasing on the
numbers `x ≥ 0`, and vanishes at zero. -/
def IsRadiusChange (r : ℝ → ℝ) : Prop :=
  ContinuousOn r (Ici 0) ∧ StrictMonoOn r (Ici 0) ∧ r 0 = 0

/-- The smooth curve `c₀` at time `t₀` and the curve with one pair `node` of its points identified
form a **standard degeneration** with branches `f` on `D` and smoothing `h` on `D'`.  In coordinates
about the node the map `a t` near `c₀` at each time `t` near `t₀` is the branches at the parameter
`g t`, for a change of time `g`.  The maps near the nodal one lie on one side of the crossing, that
of `g t > 0` or that of `g t < 0`; the sign `ε` is `1` or `-1` accordingly.  They are absent on the
other side, and on this one they are one map `b t`, the smoothing at radius `r |g t|`, for a change
of radius `r`.

The source takes the radius `e^{-1/x}` at `x = |g t|`, while holomorphic curves which are glued at
the node have about the radius `√x`.  Both are changes of radius: the smoothed curves may run
through their model at any speed.

The maps `a t` have one weight `W`.  So have the maps `b t` as an oriented arc, which leaves the
nodal map if `g` grows and runs into it if `g` falls.  Hence `b t` itself has the weight `W` or
`-W`, with the sign `ε`. -/
def IsStandardDegeneration (γ : ℝ → P) (t₀ : ℝ) (c₀ : Ω) (node : Sym2 (curve c₀).carrier)
    {ι κ : Type} (D : Set ℂ) (f : ℝ → ι → ℂ → Fin 3 → ℂ) (D' : ℝ → Set ℂ)
    (h : ℝ → κ → ℂ → Fin 3 → ℂ) : Prop :=
  ∃ (a b : ℝ → Ω) (O : Bool → Set Ω) (r : ℝ → ℝ) (T : Set ℝ) (W : R) (ε : ℤˣ) (g : ℝ → ℝ)
    (U : ℝ → Set X) (Φ : ℝ → X → Fin 3 → ℂ),
    a t₀ = c₀ ∧ (curve (b t₀)).IsomorphicWithNodes (curve c₀) {node} ∧
    ContinuousAt a t₀ ∧ ContinuousWithinAt b {t | 0 ≤ ε • g t} t₀ ∧ (∀ i, IsOpen (O i)) ∧
    IsRadiusChange r ∧ IsTimeChange g T t₀ ∧ IsMovingChart B time γ T U Φ ∧
    (∀ p ∈ node, (curve c₀).toFun p ∈ U t₀) ∧
    ∀ t ∈ T, O false ∩ moduli (γ t) = {a t} ∧ O true ∩ moduli (γ t) = {c | c = b t ∧ 0 ≤ ε • g t} ∧
      (curve (a t)).IsModelPiece (U t) (Φ t) D (f (g t)) ∧ (t ≠ t₀ → w (γ t) (a t) = W) ∧
      (0 < ε • g t → w (γ t) (b t) = ε • W ∧
        (curve (b t)).IsModelPiece (U t) (Φ t) (D' (r |g t|)) (h (r |g t|)))

/-- The curve `c` at time `t` is a **hyperbolic crossing**: an immersion, injective but for two
boundary points `p ≠ q` with one image, at which the two boundary tangents and `ξ` are linearly
independent; it is otherwise transverse to the brane, and with its nodal curve it is a standard
hyperbolic degeneration.  The smoothed curves lie on either side of the crossing.  The two tangents
and the first order variation of the curves span the tangent space of the Lagrangian
(`SkeinsOnBranes.IsHyperbolicCrossing.span_variation_eq_range`).

See more: ekholm-shende-skeins-branes p.25
See more: ekholm-shende-skeins-branes p.23
Convention: with gluing, brane moving; smoothed curves have any radius r(t) growing from 0 (p.23: e^(-1/t)); weights equal as oriented arcs (p.25): W, smoothed ±W by side; first order span read in p.23's model, half-planes for strips, -t for t (the side p.41 needs); ξ is ±∂₃ up to scale; charts move in time. -/
def IsHyperbolicCrossing (γ : ℝ → P) (t : ℝ) (c : Ω) : Prop :=
  let u := curve c
  let s := time (γ t)
  u.nodes = ∅ ∧ (∀ x, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun x)) ∧
  u.IsTransverse B s ∧
  ∃ p q, p ≠ q ∧ p ∈ (𝓡∂ 2).boundary u.carrier ∧ q ∈ (𝓡∂ 2).boundary u.carrier ∧
    (∀ x y, u.toFun x = u.toFun y ↔ x = y ∨ s(x, y) = s(p, q)) ∧
    (∀ m, B.map s m = u.toFun p → LinearIndependent ℝ ![u.partialDeriv p 1, u.partialDeriv q 1,
      (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))]) ∧
    IsStandardDegeneration B time curve moduli w γ t c s(p, q) upperPlane hyperbolicBranches
      (fun _ => hyperbolicDomain) (fun r (_ : Unit) => hyperbolicSmoothing r)

/-- The curve `c` at time `t` is an **elliptic crossing**: an embedding with one interior point `p`
on the Lagrangian, transverse to the chain there, and transverse to the brane elsewhere; with its
nodal curve it is a standard elliptic degeneration.  The smoothed curves lie on either side of the
crossing.  The vectors tangent to the curve and to the Lagrangian and the first order variation of
the curves span the tangent space of `X`
(`SkeinsOnBranes.IsEllipticCrossing.sup_span_variation_eq_top`).

See more: ekholm-shende-skeins-branes p.25
See more: ekholm-shende-skeins-branes p.23
Convention: with gluing, brane moving; smoothed curves have any radius r(t) growing from 0 (p.23: e^(-1/t)); weights equal as oriented arcs (p.25): W, smoothed ±W by side; first order span read in p.23's model, node added, -i for i in the smoothing (as its limit needs); ξ is ±∂₃ up to scale; charts move in time. -/
def IsEllipticCrossing (γ : ℝ → P) (t : ℝ) (c : Ω) : Prop :=
  let u := curve c
  let s := time (γ t)
  u.IsEmbedded ∧ ∃ p ∈ (𝓡∂ 2).interior u.carrier,
    u.toFun p ∈ B.offReturnAt s ∧ u.IsTransverseOff B s {p} ∧
    (∀ w, u.toFun p = B.chainMap s w → Function.Surjective
      (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u.toFun (B.chainMap s) p w)) ∧
    IsStandardDegeneration B time curve moduli w γ t c s(p, p) univ
      (fun r (_ : Unit) => ellipticBranch r) ellipticDomain
      (fun r (_ : Unit) => ellipticSmoothing r)

/-- In the coordinates `Φ` the part of the boundary of the curve in `U` **is the arc** `f`: a smooth
parametrisation of this part by the real line, which runs with the surface on its left, goes to
`f`. -/
def NodalMap.IsBoundaryArc (u : NodalMap E X) (U : Set X) (Φ : X → Fin 3 → ℂ)
    (f : ℝ → Fin 3 → ℂ) : Prop :=
  ∃ δ : ℝ → u.carrier, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ δ ∧
    BijOn δ univ ((𝓡∂ 2).boundary u.carrier ∩ u.toFun ⁻¹' U) ∧
    ∀ x, 0 < BorderedRiemannSurface.boundarySpeed δ univ x ∧ Φ (u.toFun (δ x)) = f x

/-- The curve `c` at time `t₀` is a **framing change**: an embedding, symplectic along the boundary,
whose boundary is tangent to `ξ` at one point `p` and which is otherwise transverse to the brane,
the tangency being generic: in coordinates about the point the boundary of the map `a t` near `c` at
each time `t` near `t₀` is that of the versal tangency at the parameter `g t`, for a change of time
`g`. Projected along `ξ` it is the versal deformation `x ↦ (x², x (x² + g t))` of a semi-cubical
cusp. Every generic tangency is one: `SkeinsOnBranes.isFramingChange_of_versal_cusp`.

See more: ekholm-shende-skeins-branes p.25
See more: ekholm-shende-skeins-branes p.21
Convention: for a moving brane; ξ is ±∂₃ up to positive factors in the family of p.21, and charts move in time. The other framing changes of p.25, through γ, are return crossings. -/
def IsFramingChange (γ : ℝ → P) (t₀ : ℝ) (c : Ω) : Prop :=
  let u := curve c
  let s := time (γ t₀)
  u.IsEmbedded ∧ ∃ p ∈ (𝓡∂ 2).boundary u.carrier,
    (u.IsTransverseOff B s {p} ∧
      0 < (σ s).toFun (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0] ∧
      u.toFun p ∈ B.offReturnAt s) ∧
    (∃ m, B.map s m = u.toFun p ∧ ¬ LinearIndependent ℝ ![u.partialDeriv p 1,
      (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))]) ∧
    ∃ (a : ℝ → Ω) (e : ℝ) (O : Set Ω) (T : Set ℝ) (g : ℝ → ℝ) (U : ℝ → Set X)
      (Φ : ℝ → X → Fin 3 → ℂ),
      a t₀ = c ∧ ContinuousAt a t₀ ∧ IsOpen O ∧ (e = 1 ∨ e = -1) ∧ IsTimeChange g T t₀ ∧
      IsMovingChart B time γ T U Φ ∧ u.toFun p ∈ U t₀ ∧
      ∀ t ∈ T, O ∩ moduli (γ t) = {a t} ∧
        (curve (a t)).IsBoundaryArc (U t) (Φ t) fun x => tangencyCurve e (g t) x

/-- The curve `c` at time `t` is a **return crossing**: an embedding whose boundary meets, in one
point `p`, the curve `γ` in which the four-chain comes back to the Lagrangian, and which is
otherwise transverse to the brane.  At `p` its boundary is not tangent to `ξ`, one sheet of the
chain comes back, and the curve and the Lagrangian are both transverse to this sheet.

See more: ekholm-shende-skeins-branes p.25
See more: ekholm-shende-skeins-branes p.20
Convention: these are the framing changes of p.25 at which ∂u intersects γ; the family of curves may pass γ at any speed, or touch it. -/
def IsReturnCrossing (γ : ℝ → P) (t : ℝ) (c : Ω) : Prop :=
  let u := curve c
  let s := time (γ t)
  u.IsEmbedded ∧ ∃ p ∈ (𝓡∂ 2).boundary u.carrier, ∃ w ∉ range B.boundaryParam,
    u.toFun p = B.chainMap s w ∧
    (∀ w' ∉ range B.boundaryParam, u.toFun p = B.chainMap s w' → w' = w) ∧
    u.IsTransverseOff B s {p} ∧
    0 < (σ s).toFun (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0] ∧
    (∀ m, B.map s m = u.toFun p → LinearIndependent ℝ ![u.partialDeriv p 1,
        (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))] ∧
      Function.Surjective
        (Manifold.sumDeriv IM (𝓡∂ 4) 𝓘(ℝ, E) (B.map s) (B.chainMap s) m w)) ∧
    Function.Surjective
      (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u.toFun (B.chainMap s) p w)

end SkeinsOnBranes
