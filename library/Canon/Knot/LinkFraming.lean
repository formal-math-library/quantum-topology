/-
Framings of a link in a 3-manifold: classes of parallels on the boundary tori of a tube.
-/
import Canon.Knot.Tube

/-!
# Framings of a link as classes of parallels

Let `L` be a link in a 3-manifold and let `T` be a tube around it, so that each component `K_i`
of `L` is the core of a solid torus `N_i`, the solid tori being pairwise disjoint.  A parallel of
`K_i` is a knot on the boundary torus `∂N_i` that is isotopic to `K_i` inside `N_i`; two parallels
are equivalent if they are homotopic as closed curves within `∂N_i`.  A framing of `L` selects one
class of parallels for each component.

## Main definitions

* `Knot.Tube.Framing.IsParallel T i c`: the knot `c` is a parallel of the `i`-th component.
* `Knot.Tube.Framing.HomotopicOnTorus T i c c'`: the closed curves `c` and `c'` are homotopic
  within the `i`-th boundary torus.
* `Knot.Tube.Framing.ParallelClass T i`: the classes of parallels of the `i`-th component, and
  `Knot.Tube.Framing.ParallelClass.mk c hc`: the class of a parallel.
* `Knot.Tube.Framing T`: the framings of the link, relative to the tube `T`.
-/

open scoped Manifold ContDiff

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The knot `c` is a parallel of the `i`-th component of the link with respect to the tube `T`:
it lies on the `i`-th boundary torus, and a smooth isotopy of knots carries it to the `i`-th
component inside the `i`-th solid torus.  The isotopy is a family `F u` of knots that depends
smoothly on the real parameter `u` jointly with the parameter of the circle, with `F 0 = c` and
`F 1` the component, and for `0 ≤ u ≤ 1` the knot `F u` lies in the solid torus, the image of the
points `(t, w)` with `‖w‖ ≤ 1`.

The knot `c` is parametrised, and the isotopy ends at the component with its parametrisation, so
a parallel runs along the component in the same direction. -/
def Framing.IsParallel (T : Tube L) (i : Fin n) (c : Link (𝓡 3) M 1) : Prop :=
  c.carrier ⊆ T.boundaryTorus i ∧
    ∃ F : ℝ → Link (𝓡 3) M 1,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (fun p : ℝ × ℝ => F p.1 0 p.2) ∧
        F 0 = c ∧ F 1 = L.component i ∧
          ∀ u ∈ Set.Icc (0 : ℝ) 1,
            (F u).carrier ⊆ T i '' (Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1)

/-- The closed curves `c` and `c'` are homotopic within the `i`-th boundary torus of the tube
`T`: there is a continuous family `t ↦ H (s, t)` of closed curves on that torus, each of period
`2π` like the knots themselves, which is `c` for `s = 0` and `c'` for `s = 1`. -/
def Framing.HomotopicOnTorus (T : Tube L) (i : Fin n) (c c' : Link (𝓡 3) M 1) : Prop :=
  ∃ H : ℝ × ℝ → M, Continuous H ∧ (∀ s t, H (s, t + 2 * Real.pi) = H (s, t)) ∧
    (∀ s t, H (s, t) ∈ T.boundaryTorus i) ∧ (∀ t, H (0, t) = c 0 t) ∧ ∀ t, H (1, t) = c' 0 t

/-- The classes of parallels of the `i`-th component with respect to the tube `T`: the parallels
of the component up to homotopy within the `i`-th boundary torus.  It is the quotient of the
parallels by the relation `Knot.Tube.Framing.HomotopicOnTorus`, which is an equivalence relation
on them. -/
def Framing.ParallelClass (T : Tube L) (i : Fin n) : Type _ :=
  Quot fun c c' : {c : Link (𝓡 3) M 1 // Framing.IsParallel T i c} =>
    Framing.HomotopicOnTorus T i c.1 c'.1

/-- The class of the parallel `c` of the `i`-th component with respect to the tube `T`. -/
def Framing.ParallelClass.mk {T : Tube L} {i : Fin n} (c : Link (𝓡 3) M 1)
    (hc : Framing.IsParallel T i c) : Framing.ParallelClass T i :=
  Quot.mk _ ⟨c, hc⟩

/-- A framing of the link `L`, relative to the tube `T`: for each component of `L`, one class of
parallels of that component.  A parallel of the `i`-th component is a knot on the `i`-th boundary
torus of the tube that is isotopic to the component inside the `i`-th solid torus
(`Knot.Tube.Framing.IsParallel`), and two parallels are in the same class if they are homotopic as
closed curves within that torus (`Knot.Tube.Framing.ParallelClass`).

A framed link is then a link with a tube and a framing.  For each component the classes of
parallels correspond to the integers: the class of a parallel is given by the number of times
that it turns around the component.

See more: standard textbooks
Convention: the neighbourhoods N_i are the solid tori of a given tube T of the link, in any 3-manifold; a framed link is a link with a tube and an element of this type. Parallels are parametrised knots running along the component, equivalent if homotopic as closed curves within the boundary torus. -/
def Framing (T : Tube L) : Type _ :=
  ∀ i : Fin n, Framing.ParallelClass T i

end Knot.Tube
