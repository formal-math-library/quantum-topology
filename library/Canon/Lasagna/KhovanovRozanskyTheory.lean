/-
Vertically framed links in the 3-sphere and cobordisms put in shells, for the lasagna algebras of
`gl_N` link homology.
-/
import Canon.Lasagna.KhovanovTheory

/-!
# Vertical links and shells

To compare a lasagna algebra with a homology of diagrams in `ℝ³`, a link is carried to the
3-sphere with its vertical framing and a cobordism is put in the shell between the spheres of
radius `1/2` and `1`, without mirroring. The algebras of `gl_N` Khovanov–Rozansky homology,
`FoamCat.IsFoamKhRAlgebra`, are compared with foam homology in this way.

## Main definitions

* `Lasagna.IsVerticalLink K L`: the framed link `K` is the link `L` of `ℝ³`, vertically framed.
* `Lasagna.Diagram.IsShellOver`: a cobordism put in a shell.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna

/-- The oriented framed link `K` of the 3-sphere is the link `L` of `ℝ³` with the vertical
framing, carried to the sphere by inverse stereographic projection. -/
def IsVerticalLink {n : ℕ} (K : SphereLink)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v =
    ⟨L.toSphere i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩} ∧
  K.framing = {v | ∃ i t, v = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
    ⟨L i t, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩}

/-- The point of the shell `1/2 ≤ ‖v‖ ≤ 1` for the point `x` at height `t`: radius `(1 + t)/2`
over `x`. -/
def radialPoint (q : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  ((1 + q.2) / 2) • (Knot.stereoInv q.1 : EuclideanSpace ℝ (Fin 4))

/-- A one-ball diagram is the cobordism `S` put in the shell `1/2 ≤ ‖v‖ ≤ 1` by `radialPoint`. -/
def Diagram.IsShellOver {K K' : SphereLink} (D : Diagram (fun _ : Unit => K) K') {m m' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} (S : Knot.LinkCobordism L L') : Prop :=
  (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (D.ball ()).toFun p = (1 / 2 : ℝ) • p) ∧
    D.surface.carrier = radialPoint '' S.surface

end Lasagna

end
